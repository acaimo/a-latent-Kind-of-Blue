
##
## A latent Kind of Blue: a hidden Markov model for improvisation phrases
## Alberto Caimo
##

library(DBI); library(RSQLite); library(rstan); library(loo); library(clue)

rstan_options(auto_write = TRUE)
options(mc.cores = if (.Platform$OS.type == "windows") 1 else min(4, parallel::detectCores()))

dir.create("output", showWarnings = FALSE)

cfg <- list(alpha = 0.5, beta = 1, kappa = 4, chains = 4, warmup = 1000, iter = 1000,
            seed = 20261123, tempo_break = 220, ioi_breaks = c(-Inf, 0.375, 0.75, 1.5, 3, Inf))

cached <- function(name, expr) {  # evaluates expr once and keeps it in output/
  file <- file.path("output", paste0(name, ".rds"))
  if (file.exists(file)) return(readRDS(file))
  value <- expr
  saveRDS(value, file)
  value
}

## 1. Data: each phrase as a pitch network and a rhythm network

if (!file.exists("wjazzd.db"))
  download.file("https://jazzomat.hfm-weimar.de/download/downloads/wjazzd.db", "wjazzd.db", mode = "wb")
con <- dbConnect(SQLite(), "wjazzd.db", flags = SQLITE_RO)
solos <- dbGetQuery(con, "SELECT s.melid, s.performer, s.title, s.style, s.key, s.avgtempo, s.instrument,
  t.recordingdate FROM solo_info s LEFT JOIN track_info t ON s.trackid = t.trackid
  WHERE s.performer IN ('Miles Davis', 'John Coltrane')")
solos$player <- ifelse(solos$performer == "Miles Davis", 1L, 2L)       # 1 = Davis, 2 = Coltrane
solos$main   <- solos$player == 2L | solos$style %in% c("HARDBOP", "POSTBOP")
solos$year   <- as.integer(sub("^.*?((19|20)[0-9]{2}).*$", "\\1", solos$recordingdate, perl = TRUE))
solos <- solos[order(solos$player, solos$melid), ]
query <- function(sql) dbGetQuery(con, sprintf(sql, paste(solos$melid, collapse = ",")))
notes    <- query("SELECT eventid, melid, onset, pitch, beatdur FROM melody WHERE melid IN (%s) ORDER BY melid, eventid")
sections <- query("SELECT melid, type, start, \"end\" AS stop, value FROM sections
                   WHERE melid IN (%s) AND type IN ('PHRASE', 'CHORD')")
ideas    <- query("SELECT melid, start, \"end\" AS stop, value FROM sections WHERE type = 'IDEA' AND melid IN (%s)")
beats    <- query("SELECT melid, onset, chord FROM beats WHERE melid IN (%s) ORDER BY melid, onset")
dbDisconnect(con)

# Chord of each note
notes$idx <- ave(notes$eventid, notes$melid, FUN = function(x) seq_along(x) - 1L)   # 0-based, as in sections
notes$chord <- NA_character_
for (r in which(sections$type == "CHORD"))
  notes$chord[notes$melid == sections$melid[r] & notes$idx >= sections$start[r] &
              notes$idx <= sections$stop[r]] <- sections$value[r]
miss <- is.na(notes$chord) | notes$chord == ""
for (m in unique(notes$melid[miss])) {
  b <- beats[beats$melid == m & !is.na(beats$chord) & beats$chord != "", ]
  r <- which(notes$melid == m & miss)
  pos <- findInterval(notes$onset[r], b$onset)
  notes$chord[r[pos > 0]] <- b$chord[pos[pos > 0]]
}

root_pc <- function(label) {                           # "Bb7" -> 10; NA without a root
  pc <- c(C = 0, D = 2, E = 4, F = 5, G = 7, A = 9, B = 11)[substr(label, 1, 1)] +
    (substr(label, 2, 2) == "#") - (substr(label, 2, 2) == "b")
  ifelse(grepl("^[A-G]", label), pc %% 12, NA)
}
chord_quality <- function(label) {                     # used only for the shares of chord tones
  q <- rep(NA_character_, length(label))
  ok <- grepl("^[A-G]", label)
  rest <- sub("/.*$", "", sub("^[A-G][b#]?", "", label[ok]))
  q[ok] <- ifelse(grepl("m7b5|-7b5|\u00f8", rest), "half-diminished",
           ifelse(grepl("^o|dim", rest), "diminished",
           ifelse(grepl("^(-|m(?!aj))", rest, perl = TRUE), "minor",
           ifelse(grepl("^j|maj|\\^|^6|^$", rest), "major",
           ifelse(grepl("7|9|11|13|alt|sus", rest), "dominant", "other")))))
  q
}
notes$quality <- chord_quality(notes$chord)
notes$root <- root_pc(notes$chord)
# no chord label > the tonic of the key
# no key either > the most common chord root of the solo 
# no chord labels > its most common pitch class
tonic <- setNames(root_pc(sub("-.*$", "", solos$key)), solos$melid)
notes$root <- ifelse(is.na(notes$root), tonic[as.character(notes$melid)], notes$root)
most_common <- function(x) if (all(is.na(x))) NA else as.numeric(names(which.max(table(x))))
fallback <- sapply(split(seq_len(nrow(notes)), notes$melid), function(r) {
  m <- most_common(root_pc(notes$chord[r]))
  if (is.na(m)) most_common(round(notes$pitch[r]) %% 12) else m
})
notes$root <- ifelse(is.na(notes$root), fallback[as.character(notes$melid)], notes$root)
notes$cpc <- (round(notes$pitch) - notes$root) %% 12   # chord-relative pitch class

ph <- sections[sections$type == "PHRASE", ]
ph <- ph[order(match(ph$melid, solos$melid), ph$start), ]
rows <- lapply(seq_len(nrow(ph)), function(r)
  which(notes$melid == ph$melid[r] & notes$idx >= ph$start[r] & notes$idx <= ph$stop[r]))
ok <- lengths(rows) > 0 & !sapply(rows, function(r) anyNA(notes$cpc[r]))
ph <- ph[ok, ]; rows <- rows[ok]

pitch_counts <- function(y) { # walk B -> y_1 -> ... -> y_N -> B
  v <- c(13L, y + 1L, 13L)
  tabulate(13L * (v[-length(v)] - 1L) + v[-1], 169)
}
ioi_classes <- function(r) {  # inter-onset intervals in beats, in five classes
  beat <- notes$beatdur[r[-length(r)]]
  beat[is.na(beat) | beat <= 0] <- 60 / solos$avgtempo[solos$melid == notes$melid[r[1]]]
  cut(diff(notes$onset[r]) / beat, cfg$ioi_breaks, labels = FALSE, right = FALSE)
}
rhythm_counts <- function(cl)
  if (length(cl) < 2) integer(25) else tabulate(5L * (cl[-length(cl)] - 1L) + cl[-1], 25)

seqs <- lapply(rows, function(r) as.integer(notes$cpc[r]))
phrases <- data.frame(melid = ph$melid, phrase_no = ave(ph$start, ph$melid, FUN = seq_along),
                      phrase_start = ph$start, phrase_end = ph$stop, n_notes = lengths(rows))
solos$n_phrases <- tabulate(match(phrases$melid, solos$melid), nrow(solos))
solos$n_notes <- as.vector(tapply(phrases$n_notes, factor(phrases$melid, solos$melid), sum, default = 0))

types <- c("line", "lick", "melody", "rhythm", "expressive", "theme", "quote", "fragment", "void")
main_type <- function(value) {                         # mid-level units: first category other than void
  first <- unlist(lapply(strsplit(value, "->", fixed = TRUE)[[1]], function(x)
    types[sapply(types, grepl, x = x, fixed = TRUE)][1]))
  first <- first[!is.na(first)]
  c(first[first != "void"], first, NA)[1]
}
ideas$type <- vapply(ideas$value, main_type, "", USE.NAMES = FALSE)

dat <- list(solos = solos[solos$n_phrases > 0, ], phrases = phrases, notes = notes,
            ideas = ideas[!is.na(ideas$type), ], NY = t(sapply(seqs, pitch_counts)),
            ND = t(sapply(lapply(rows, ioi_classes), rhythm_counts)), seqs = seqs,
            quals = lapply(rows, function(r) notes$quality[r]))

take <- function(d, keep) {                            # the solos with keep = TRUE and their phrases
  k <- rep(keep, d$solos$n_phrases)
  list(solos = d$solos[keep, ], phrases = d$phrases[k, ], NY = d$NY[k, , drop = FALSE],
       ND = d$ND[k, , drop = FALSE], seqs = d$seqs[k], quals = d$quals[k])
}

d_main <- take(dat, dat$solos$main)
n_solo <- nrow(d_main$solos)
davis  <- d_main$solos$player == 1
print(aggregate(cbind(solos = 1, phrases = n_phrases, 
                      notes = n_notes, 
                      fast = avgtempo >= cfg$tempo_break) ~ performer, d_main$solos, sum))



## 2. Stan programme

stan_code <- r"---(
functions {
  // log emission probabilities (phrases x states); the counts are flattened by rows
  matrix emission_loglik(matrix NY, 
                         matrix ND, 
                         array[,] vector A, 
                         array[] vector A0,
                         array[,] vector R, 
                         int K) {
    matrix[169, K] LA = rep_matrix(0, 169, K);
    matrix[25, K] LR;
    for (s in 1:K) {
      for (j in 1:12)
        LA[(13 * (j - 1) + 1):(13 * j), s] = log(A[s, j]);
      LA[157:168, s] = log(A0[s]);  // move B -> B can't occur
      for (e in 1:5)
        LR[(5 * (e - 1) + 1):(5 * e), s] = log(R[s, e]);
    }
    return NY * LA + ND * LR;
  }
}
data {
  int<lower=2> K;
  int<lower=1> n_solo;
  int<lower=1> n_phr;                          // phrases, ordered by solo
  array[n_solo] int<lower=1> start;            // first phrase of each solo
  array[n_solo] int<lower=1> len;              // number of phrases of each solo
  int<lower=1> n_grp;
  array[n_solo] int<lower=1, upper=n_grp> grp; // switching group of each solo
  matrix<lower=0>[n_phr, 169] NY;              // pitch networks
  matrix<lower=0>[n_phr, 25] ND;               // rhythm networks
  vector<lower=0, upper=1>[n_solo] w;
  real<lower=0> alpha;
  real<lower=0> beta;
  real<lower=0> kappa;
  int<lower=0, upper=1> save_states;
}
parameters {
  array[K, 12] simplex[13] A;       // pitch rows of the 12 pitch classes
  array[K] simplex[12] A0;          // pitch row of B (1st notes)
  array[K, 5] simplex[5] R;         // rhythm rows
  array[n_grp, K] simplex[K] Gam;   // switching matrices
  array[n_grp] simplex[K] rho;      // initial probabilities
}
transformed parameters {
  vector[n_solo] log_lik;
  {
    matrix[n_phr, K] LF = emission_loglik(NY, ND, A, A0, R, K);
    for (i in 1:n_solo) {
      matrix[K, K] Gm;
      for (r in 1:K)
        Gm[r] = Gam[grp[i], r]';
      log_lik[i] = hmm_marginal(block(LF, start[i], 1, len[i], K)', Gm, rho[grp[i]]);
    }
  }
}
model {
  for (s in 1:K) {
    for (j in 1:12)
      A[s, j] ~ dirichlet(rep_vector(alpha, 13));
    A0[s] ~ dirichlet(rep_vector(alpha, 12));
    for (e in 1:5)
      R[s, e] ~ dirichlet(rep_vector(alpha, 5));
  }
  for (c in 1:n_grp) {
    rho[c] ~ dirichlet(rep_vector(1, K));
    for (r in 1:K) {
      vector[K] a = rep_vector(beta, K);
      a[r] += kappa;
      Gam[c, r] ~ dirichlet(a);
    }
  }
  target += dot_product(w, log_lik);
}
generated quantities {
  array[save_states ? n_phr : 0] int z;  // one joint draw of the states of all phrases
  if (save_states == 1) {
    matrix[n_phr, K] LF = emission_loglik(NY, ND, A, A0, R, K);
    for (i in 1:n_solo) {
      matrix[K, K] Gm;
      for (r in 1:K)
        Gm[r] = Gam[grp[i], r]';
      z[start[i]:(start[i] + len[i] - 1)] = hmm_latent_rng(block(LF, start[i], 1, len[i], K)', Gm, rho[grp[i]]);
    }
  }
}
)---"
model <- stan_model(model_code = stan_code, model_name = "hmm_phrases")


## 3. Fitting

group_names <- function(groups) if (groups == "tempo")
  c("Davis slow", "Davis fast", "Coltrane slow", "Coltrane fast") else c("Davis", "Coltrane")

group_of <- function(s, groups) # switching group: player, or player x tempo band
  if (groups == "tempo") 2L * s$player - 1L + (s$avgtempo >= cfg$tempo_break) else s$player

stan_data <- function(d, K, groups, held_out, save_states, alpha, kappa) {
  len <- d$solos$n_phrases
  list(K = as.integer(K), n_solo = length(len), n_phr = nrow(d$NY), start = cumsum(c(1L, head(len, -1))),
       len = len, n_grp = length(group_names(groups)), grp = group_of(d$solos, groups), NY = d$NY, ND = d$ND,
       w = as.numeric(!seq_along(len) %in% held_out), alpha = alpha, beta = cfg$beta, kappa = kappa,
       save_states = as.integer(save_states))
}

# Initial values: one k-means clustering of the phrases per chain, turned into smoothed networks
inits <- function(d, K, groups, chains) {
  X <- cbind(d$NY / pmax(rowSums(d$NY), 1), d$ND / pmax(rowSums(d$ND), 1))
  grp <- group_of(d$solos, groups)
  ph_solo <- rep(seq_len(nrow(d$solos)), d$solos$n_phrases)
  norm_rows <- function(M) M / rowSums(M)
  lapply(seq_len(chains), function(ch) {
    set.seed(cfg$seed + ch)
    cl <- kmeans(X, centers = K, nstart = 5, iter.max = 50)$cluster
    A <- array(0, c(K, 12, 13)); A0 <- matrix(0, K, 12); R <- array(0, c(K, 5, 5))
    for (s in 1:K) {
      MY <- matrix(colSums(d$NY[cl == s, , drop = FALSE]), 13, 13, byrow = TRUE) + 1
      MD <- matrix(colSums(d$ND[cl == s, , drop = FALSE]), 5, 5, byrow = TRUE) + 1
      A[s, , ] <- norm_rows(MY[1:12, ]); A0[s, ] <- MY[13, 1:12] / sum(MY[13, 1:12]); R[s, , ] <- norm_rows(MD)
    }
    n_grp <- length(group_names(groups))
    Gam <- array(0, c(n_grp, K, K)); rho <- matrix(0, n_grp, K)
    for (c in 1:n_grp) {
      n <- matrix(1, K, K) + diag(cfg$kappa, K); h <- rep(1, K)
      for (i in which(grp == c)) {
        z <- cl[ph_solo == i]; h[z[1]] <- h[z[1]] + 1
        for (p in seq_along(z)[-1]) n[z[p - 1], z[p]] <- n[z[p - 1], z[p]] + 1
      }
      Gam[c, , ] <- norm_rows(n); rho[c, ] <- h / sum(h)
    }
    list(A = A, A0 = A0, R = R, Gam = Gam, rho = rho)
  })
}

# Chains run in parallel; a chain stuck in a minor mode is dropped, at most max_drop chains
fit_hmm <- function(d, K, groups = "player", held_out = integer(0), save_states = 1L, alpha = cfg$alpha,
                    kappa = cfg$kappa, chains = cfg$chains, warmup = cfg$warmup, iter = cfg$iter,
                    max_drop = 1, control = NULL, thin = 1) {
  data <- stan_data(d, K, groups, held_out, save_states, alpha, kappa)
  init <- inits(d, K, groups, chains)
  run <- function(ch) tryCatch(suppressWarnings(
    sampling(model, data = data, init = init[ch], chains = 1, chain_id = ch, iter = warmup + iter, warmup = warmup,
             thin = thin, seed = cfg$seed, refresh = 0, control = control)), error = function(e) NULL)
  fits <- parallel::mclapply(seq_len(chains), run, mc.cores = getOption("mc.cores"))
  ok <- sapply(fits, function(f) inherits(f, "stanfit") && f@mode == 0)
  if (sum(!ok) > max_drop) stop(sum(!ok), " chains produced no draws")
  lp <- lapply(fits[ok], function(f) as.vector(rstan::extract(f, "lp__", permuted = FALSE)))
  gap <- max(sapply(lp, mean)) - sapply(lp, mean)
  stuck <- which(ok)[gap > 2 * max(sapply(lp, sd))]
  if (sum(!ok) + length(stuck) > max_drop || length(stuck) == sum(ok)) stuck <- integer(0)
  keep <- setdiff(which(ok), stuck)
  fit <- if (length(keep) == 1) fits[[keep]] else sflist2stanfit(fits[keep])
  assign("dropped", c(which(!ok), stuck), envir = fit@.MISC)
  fit
}

# Label-invariant checks: log posterior and total log-likelihood
check_fit <- function(fit) {
  lp  <- as.matrix(rstan::extract(fit, "lp__", permuted = FALSE)[, , 1])   # iterations x chains
  tot <- apply(extract_log_lik(fit, merge_chains = FALSE), c(1, 2), sum)
  chk <- list(divergent = get_num_divergent(fit), max_treedepth = get_num_max_treedepth(fit),
              lp_mean = colMeans(lp), lp_sd = apply(lp, 2, sd), rhat_lp = Rhat(lp), rhat_loglik = Rhat(tot),
              ess_lp = ess_bulk(lp), dropped = get0("dropped", fit@.MISC))
  chk$failed <- chk$rhat_lp > 1.01 || chk$rhat_loglik > 1.01 || chk$ess_lp < 400 || chk$divergent > 0 ||
    diff(range(chk$lp_mean)) > 2 * max(chk$lp_sd)
  chk
}

fit_checked <- function(d, K, ...) { # refit longer if the checks fail
  fit <- fit_hmm(d, K, ...)
  if (check_fit(fit)$failed)
    fit <- fit_hmm(d, K, ..., warmup = 2 * cfg$warmup, iter = 2 * cfg$iter,
                   control = list(max_treedepth = 12, adapt_delta = 0.9))
  fit
}

draws <- function(fit, par) {   # draws (chains stacked) x parameter dimensions
  a <- rstan::extract(fit, par, permuted = FALSE)
  out <- array(a, c(dim(a)[1] * dim(a)[2], fit@par_dims[[par]]))
  attr(out, "chain") <- rep(seq_len(dim(a)[2]), each = dim(a)[1])
  out
}


##  4. Model comparison by loo across solos

lbeta_multi <- function(a) sum(lgamma(a)) - lgamma(sum(a))
dm_logpred <- function(rest, new, drop = rep(NA, nrow(new)))   # Dirichlet-Multinomial, row by row
  sum(vapply(which(rowSums(new) > 0), function(j) {
    cols <- if (is.na(drop[j])) seq_len(ncol(new)) else -drop[j]
    a <- cfg$alpha + rest[j, cols]
    lbeta_multi(a + new[j, cols]) - lbeta_multi(a)
  }, 0))
order2_counts <- function(seqs) {                   
  idx <- unlist(lapply(seqs, function(y) {
    v <- c(13L, 13L, y + 1L, 13L); n <- length(v)
    13L * (v[1:(n - 2)] - 1L) + v[2:(n - 1)] + 169L * (v[3:n] - 1L)
  }))
  matrix(tabulate(idx, 169 * 13), 169, 13)
}
# Closed-form baselines: K = 1, or a second-order chain on pitch with the same rhythm network
loo_closed_form <- function(d, order2 = FALSE) {
  ph_solo <- rep(seq_len(nrow(d$solos)), d$solos$n_phrases)
  solo <- seq_len(nrow(d$solos))
  pitch <- lapply(solo, function(i) if (order2) order2_counts(d$seqs[ph_solo == i]) else
    matrix(colSums(d$NY[ph_solo == i, , drop = FALSE]), 13, byrow = TRUE))
  rhythm <- lapply(solo, function(i) matrix(colSums(d$ND[ph_solo == i, , drop = FALSE]), 5, byrow = TRUE))
  drop <- if (order2) ifelse(0:168 %% 13 == 12, 13, NA) else c(rep(NA, 12), 13)   # B never follows B
  P <- Reduce(`+`, pitch); R <- Reduce(`+`, rhythm)
  sapply(solo, function(i) dm_logpred(P - pitch[[i]], pitch[[i]], drop) + dm_logpred(R - rhythm[[i]], rhythm[[i]]))
}

log_mean_exp <- function(x) max(x) + log(mean(exp(x - max(x))))
elpd_loo <- function(fit, d, K, groups = "player") {   # PSIS, with exact refits where Pareto k > 0.7
  ll <- extract_log_lik(fit, merge_chains = FALSE)
  psis <- loo::loo(ll, r_eff = relative_eff(exp(sweep(ll, 3, apply(ll, 3, max)))))
  pw <- psis$pointwise[, "elpd_loo"]
  redo <- which(psis$diagnostics$pareto_k > 0.7)
  failed <- 0
  for (i in redo) {
    f <- fit_checked(d, K, groups, held_out = i, save_states = 0L)
    pw[i] <- log_mean_exp(rstan::extract(f, "log_lik")$log_lik[, i])
    failed <- failed + check_fit(f)$failed
  }
  structure(pw, refits = length(redo), failed = failed)
}

compare <- function(a, b) c(diff = sum(a - b), se = sqrt(length(a) * var(a - b)))
bits <- function(pw, d) -sum(pw) / (log(2) * sum(d$solos$n_notes))    # predictive cost in bits per note
# Eligible: at most max_failed refits failed. Chosen: smallest K within two SE of the best eligible K.
select_K <- function(pw, d = d_main, max_failed = 0.1 * n_solo) {
  pw <- Filter(Negate(is.null), pw)
  failed <- sapply(pw, function(x) sum(attr(x, "failed")))
  eligible <- names(pw)[failed <= max_failed]
  best <- eligible[which.max(sapply(pw[eligible], sum))]
  cmp <- sapply(pw, compare, b = pw[[best]])
  chosen <- eligible[cmp["diff", eligible] >= -2 * cmp["se", eligible]][1]
  list(K = as.integer(sub("K", "", chosen)), best = best, pw = pw,
       table = data.frame(elpd = sapply(pw, sum), bits_per_note = sapply(pw, bits, d = d),
                          diff = cmp["diff", ], se = cmp["se", ], refits = sapply(pw, function(x) sum(attr(x, "refits"))),
                          failed = failed, eligible = names(pw) %in% eligible))
}

# Number of states, with switching per player (main model) and per player x tempo band
models <- list(main = list(groups = "player", K = 2:7), tempo = list(groups = "tempo", K = 2:6))
pw_K1 <- loo_closed_form(d_main)
pw <- lapply(models, function(m) c(list(K1 = pw_K1), setNames(lapply(m$K, function(K)
  cached(sprintf("loo_%s_K%d", m$groups, K), {
    fit <- fit_checked(d_main, K, m$groups)
    if (check_fit(fit)$failed) NULL else elpd_loo(fit, d_main, K, m$groups)   # not converged: not compared
  })), paste0("K", m$K))))
sel <- lapply(pw, select_K)
K_main <- sel$main$K
pw_order2 <- loo_closed_form(d_main, order2 = TRUE)
order2 <- c(elpd = sum(pw_order2), bits_per_note = bits(pw_order2, d_main), compare(pw_order2, sel$main$pw[[sel$main$best]]))
tempo_vs_player <- t(sapply(intersect(names(sel$main$pw), names(sel$tempo$pw))[-1],
                            function(k) compare(sel$tempo$pw[[k]], sel$main$pw[[k]])))
print(lapply(sel, `[[`, "table")); print(order2); print(tempo_vs_player)

# Shared states against one model per player
separate <- lapply(1:2, function(pl) {
  d <- take(d_main, d_main$solos$player == pl)
  select_K(c(list(K1 = loo_closed_form(d)), setNames(lapply(2:5, function(K)
    cached(sprintf("loo_separate%d_K%d", pl, K), {
      fit <- fit_checked(d, K, save_states = 0L)
      if (check_fit(fit)$failed) NULL else elpd_loo(fit, d, K)
    })), paste0("K", 2:5))), d, max_failed = Inf)
})
by_player <- function(a, b)
  rbind(all = compare(a, b), Davis = compare(a[davis], b[davis]), Coltrane = compare(a[!davis], b[!davis]))
pw_shared <- sel$main$pw[[paste0("K", K_main)]]
shared_vs_separate <- list(
  rule = by_player(pw_shared, unlist(lapply(separate, function(s) s$pw[[paste0("K", s$K)]]))),
  best = by_player(pw_shared, unlist(lapply(separate, function(s) s$pw[[s$best]]))))
print(lapply(separate, `[[`, "table")); print(shared_vs_separate)

# Player identification: solo i and a copy labelled with the other player, both held out
append_flipped <- function(d, i) {
  r <- rep(seq_len(nrow(d$solos)), d$solos$n_phrases) == i
  s <- d$solos[i, ]; s$player <- 3L - s$player
  d$solos <- rbind(d$solos, s)
  d$NY <- rbind(d$NY, d$NY[r, , drop = FALSE]); d$ND <- rbind(d$ND, d$ND[r, , drop = FALSE])
  d
}
player_id <- function(groups, K) sapply(seq_len(n_solo), function(i) {   # > 0: own player predicts better
  fit <- fit_hmm(append_flipped(d_main, i), K, groups, held_out = c(i, n_solo + 1), save_states = 0L)
  ll <- rstan::extract(fit, "log_lik")$log_lik
  log_mean_exp(ll[, i]) - log_mean_exp(ll[, n_solo + 1])
})
player_ids <- list(main = cached(sprintf("player_id_K%d", K_main), player_id("player", K_main)),
                   tempo = cached(sprintf("player_id_tempo_K%d", sel$tempo$K), player_id("tempo", sel$tempo$K)))
player_id_summary <- t(sapply(player_ids, function(x) c(
  own = mean(x > 0), Davis = mean(x[davis] > 0), Coltrane = mean(x[!davis] > 0),
  p_value = binom.test(sum(x > 0), length(x), alternative = "greater")$p.value)))
print(player_id_summary)


## 5 Posterior summaries

stat_dist <- function(P) { e <- eigen(t(P)); v <- Re(e$vectors[, which.max(Re(e$values))]); v / sum(v) }
plogp <- function(P) ifelse(P > 0, P * log2(P), 0)
entropy_rate <- function(P) -sum(stat_dist(P) * rowSums(plogp(P)))
ent <- function(p) { p <- p[p > 0]; -sum(p * log2(p)) }
circ <- abs(outer(0:11, 0:11, "-")); circ <- pmin(circ, 12 - circ)   # semitones between pitch classes
pc_step <- function(x) { s <- abs(diff(x)) %% 12; pmin(s, 12 - s) }
summ <- function(x) c(mean = mean(x), q2.5 = unname(quantile(x, 0.025)), q97.5 = unname(quantile(x, 0.975)))
nmi <- function(x, y) {    # NMI = 2I / (H1 + H2)
  p <- table(x, y) / length(x); px <- rowSums(p); py <- colSums(p); nz <- p > 0
  H <- function(q) -sum(q[q > 0] * log(q[q > 0]))
  2 * sum(p[nz] * log(p[nz] / outer(px, py)[nz])) / (H(px) + H(py))
}
ari <- function(x, y) {                                # adjusted Rand index
  tab <- table(x, y); s2 <- function(v) sum(choose(v, 2))
  a <- s2(rowSums(tab)); b <- s2(colSums(tab)); e <- a * b / choose(sum(tab), 2)
  (s2(tab) - e) / ((a + b) / 2 - e)
}

summarise <- function(fit, d, groups = "player") {
  K <- fit@par_dims$rho[2]
  dr <- sapply(c("A", "A0", "R", "Gam", "rho", "z"), draws, fit = fit, simplify = FALSE)
  chain <- attr(dr$A, "chain"); lp <- draws(fit, "lp__"); D <- length(chain)

  # Relabelling: the states of each draw are matched to a pivot (mean networks of the best chain,
  # then of all relabelled draws) by the Hungarian algorithm
  sig <- lapply(seq_len(D), function(i) t(sapply(1:K, function(s) c(dr$A[i, s, , ], dr$A0[i, s, ], dr$R[i, s, , ]))))
  best <- which.max(tapply(lp, chain, mean))
  pivot <- Reduce(`+`, sig[chain == best]) / sum(chain == best)
  perm <- matrix(1:K, D, K, byrow = TRUE)              # draw i: state s becomes perm[i, s]
  for (it in 1:3) {
    for (i in seq_len(D)) perm[i, ] <- solve_LSAP(as.matrix(dist(rbind(sig[[i]], pivot)))[1:K, K + 1:K]^2)
    pivot <- Reduce(`+`, lapply(seq_len(D), function(i) sig[[i]][order(perm[i, ]), ])) / D
  }
  rl <- dr
  for (i in seq_len(D)) {
    p <- perm[i, ]
    rl$A[i, p, , ] <- dr$A[i, , , ]; rl$A0[i, p, ] <- dr$A0[i, , ]; rl$R[i, p, , ] <- dr$R[i, , , ]
    rl$Gam[i, , p, p] <- dr$Gam[i, , , ]; rl$rho[i, , p] <- dr$rho[i, , ]; rl$z[i, ] <- p[dr$z[i, ]]
  }
  # States numbered by expected phrase length (Kac), shortest first
  ord <- order(sapply(1:K, function(s)
    1 / stat_dist(rbind(apply(rl$A[, s, , ], 2:3, mean), c(colMeans(rl$A0[, s, ]), 0)))[13] - 1))
  rl$A <- rl$A[, ord, , , drop = FALSE]; rl$A0 <- rl$A0[, ord, , drop = FALSE]; rl$R <- rl$R[, ord, , , drop = FALSE]
  rl$Gam <- rl$Gam[, , ord, ord, drop = FALSE]; rl$rho <- rl$rho[, , ord, drop = FALSE]; rl$z[] <- order(ord)[rl$z]
  P <- function(i, s) rbind(rl$A[i, s, , ], c(rl$A0[i, s, ], 0))   # 13 x 13 pitch layer of state s, draw i

  # State networks, from 1,000 draws
  keep <- round(seq(1, D, length.out = min(D, 1000)))
  state_measures <- function(M) {
    mu <- stat_dist(M); F <- (mu * M)[1:12, 1:12]      # stationary flow between pitch classes
    c(entropy_rate = -sum(mu * rowSums(plogp(M))), semitone_share = sum(F[circ == 1]) / sum(F),
      notes_per_phrase = 1 / mu[13] - 1, setNames(mu[1:12] / sum(mu[1:12]), paste0("pc", 0:11)))
  }
  meas <- lapply(1:K, function(s) t(sapply(keep, function(i) state_measures(P(i, s)))))
  networks <- lapply(1:K, function(s) Reduce(`+`, lapply(keep, P, s = s)) / length(keep))
  step_shares <- t(sapply(networks, function(M) {     # shares of the flow of the posterior mean networks
    F <- (stat_dist(M) * M)[1:12, 1:12]
    c(repeated = sum(F[circ == 0]), semitone = sum(F[circ == 1]), whole_tone = sum(F[circ == 2]),
      three_or_more = sum(F[circ >= 3])) / sum(F)
  }))
  rhythm <- t(sapply(1:K, function(s) rowMeans(sapply(keep, function(i) stat_dist(rl$R[i, s, , ])))))

  # Switching groups: long-run state shares, run lengths, within-state and effective entropy
  group_measures <- function(i, g) {
    G <- rl$Gam[i, g, , ]; omega <- stat_dist(G); nets <- lapply(1:K, P, i = i)
    npp <- sapply(nets, function(M) 1 / stat_dist(M)[13] - 1)
    w <- omega * npp / sum(omega * npp)               # share of notes in each state
    c(setNames(omega, paste0("share_state", 1:K)), setNames(1 / (1 - diag(G)), paste0("run_length_state", 1:K)),
      within_state_entropy = sum(w * sapply(nets, entropy_rate)),
      effective_entropy = entropy_rate(Reduce(`+`, Map(`*`, w, nets))))
  }
  gm <- setNames(lapply(seq_along(group_names(groups)), function(g) t(sapply(keep, group_measures, g = g))),
                 group_names(groups))
  weights <- if (groups == "tempo") list(
    "Davis - Coltrane, slow" = c(1, 0, -1, 0), "Davis - Coltrane, fast" = c(0, 1, 0, -1),
    "Davis - Coltrane, tempo-standardised" = c(1, 1, -1, -1) / 2,
    "Davis, fast - slow" = c(-1, 1, 0, 0), "Coltrane, fast - slow" = c(0, 0, -1, 1)) else
    list("Davis - Coltrane" = c(1, -1))
  differences <- lapply(weights, function(w) apply(Reduce(`+`, Map(`*`, w, gm)), 2, summ))
  rhat_chain <- function(x) {                          # R-hat after relabelling
    sp <- split(x, chain[keep]); L <- min(lengths(sp))
    if (length(sp) < 2 || L < 4 || !is.finite(sd(x)) || sd(x) == 0) NA else Rhat(sapply(sp, head, L))
  }
  rhat <- list(states = sapply(meas, apply, 2, rhat_chain), groups = sapply(gm, apply, 2, rhat_chain))

  # Phrases and solos
  prob <- sapply(1:K, function(s) colMeans(rl$z == s)); colnames(prob) <- paste0("state", 1:K)
  tones <- list(major = c(0, 4, 7, 11), dominant = c(0, 4, 7, 10), minor = c(0, 3, 7, 10),
                `half-diminished` = c(0, 3, 6, 10), diminished = c(0, 3, 6, 9))
  n_tones <- mapply(function(y, q) sum(mapply(function(v, qq) qq %in% names(tones) && v %in% tones[[qq]], y, q)),
                    d$seqs, d$quals)
  nt <- dat$notes; by_solo <- split(seq_len(nrow(nt)), nt$melid)
  st <- t(sapply(seq_len(nrow(d$phrases)), function(p) {
    r <- by_solo[[as.character(d$phrases$melid[p])]]
    r <- r[nt$idx[r] >= d$phrases$phrase_start[p] & nt$idx[r] <= d$phrases$phrase_end[p]]
    c(steps = length(r) - 1, relative = sum(pc_step(nt$cpc[r]) == 1), melodic = sum(pc_step(round(nt$pitch[r])) == 1),
      root_changes = sum(diff(nt$root[r]) != 0, na.rm = TRUE), unlabelled = sum(!grepl("^[A-G]", nt$chord[r])),
      notes = length(r))
  }))
  ph_solo <- rep(seq_len(nrow(d$solos)), d$solos$n_phrases)
  wmean <- function(x, w) colSums(prob * x) / colSums(prob * w)    # weighted by state probabilities
  phrase_stats <- cbind(semitone_chord_relative = wmean(st[, "relative"], st[, "steps"]),
                        semitone_actual_pitch = wmean(st[, "melodic"], st[, "steps"]),
                        root_change_rate = wmean(st[, "root_changes"], st[, "steps"]),
                        unlabelled_notes = wmean(st[, "unlabelled"], st[, "notes"]),
                        chord_tones = wmean(n_tones, lengths(d$seqs)),
                        mean_tempo = wmean(d$solos$avgtempo[ph_solo], 1))
  shares <- rowsum(prob, ph_solo) / d$solos$n_phrases
  solos <- data.frame(d$solos[, c("performer", "title", "year", "avgtempo", "n_phrases")], shares, row.names = NULL)
  solo_level <- function(r) {                          # share of the state uncertainty removed by knowing the solo
    n <- d$solos$n_phrases[r]; sh <- shares[r, , drop = FALSE]
    1 - sum(n * apply(sh, 1, ent)) / sum(n) / ent(colSums(sh * n) / sum(n))
  }
  dv <- d$solos$player == 1
  solo_level_info <- c(all = solo_level(seq_along(dv)), Davis = solo_level(which(dv)), Coltrane = solo_level(which(!dv)))
  tempo_cor <- sapply(1:2, function(pl) {             # phrase-weighted, within player
    r <- d$solos$player == pl
    apply(shares[r, , drop = FALSE], 2, function(x)
      cov.wt(cbind(x, log(d$solos$avgtempo[r])), d$solos$n_phrases[r], cor = TRUE)$cor[1, 2])
  })
  colnames(tempo_cor) <- c("Davis", "Coltrane")
  band_shares <- aggregate(shares, list(group = group_names("tempo")[group_of(d$solos, "tempo")]), mean)

  # Posterior predictive checks (100 draws)
  set.seed(cfg$seed)
  grp <- group_of(d$solos, groups)
  sim_phrase <- function(M) {
    y <- integer(0); node <- 13L
    repeat {
      node <- sample.int(13, 1, prob = M[node, ])
      if (node == 13L || length(y) >= 200) break
      y <- c(y, node - 1L)
    }
    y
  }
  ppc_stats <- function(seqs) {
    len <- lengths(seqs)
    c(mean_length = mean(len), semitone_steps = mean(unlist(lapply(seqs[len > 1], pc_step)) == 1),
      opening_entropy = ent(tabulate(sapply(seqs, `[`, 1) + 1, 12) / length(seqs)))
  }
  run_lengths <- function(z, len) unlist(lapply(split(z, rep(seq_along(len), len)), function(v) rle(v)$lengths))
  ppc_draws <- sample(keep, min(100, length(keep)))
  ppc <- lapply(1:2, function(pl) {
    r <- which(d$solos$player == pl); len <- d$solos$n_phrases[r]; obs_ph <- ph_solo %in% r
    reps <- t(sapply(ppc_draws, function(i) {
      sim <- lapply(r, function(j) {
        z <- sample.int(K, 1, prob = rl$rho[i, grp[j], ])
        for (p in seq_len(d$solos$n_phrases[j] - 1)) z[p + 1] <- sample.int(K, 1, prob = rl$Gam[i, grp[j], z[p], ])
        list(z = z, y = lapply(z, function(s) sim_phrase(P(i, s))))
      })
      y <- do.call(c, lapply(sim, `[[`, "y"))
      c(ppc_stats(y[lengths(y) > 0]), mean_run = mean(run_lengths(unlist(lapply(sim, `[[`, "z")), len)))
    }))
    obs <- c(ppc_stats(d$seqs[obs_ph]),
             mean_run = mean(sapply(ppc_draws, function(i) mean(run_lengths(rl$z[i, obs_ph], len)))))
    data.frame(observed = obs, replicated = colMeans(reps), p_value = colMeans(sweep(reps, 2, obs, ">=")))
  })
  names(ppc) <- c("Davis", "Coltrane")

  # Agreement with the mid-level units, against 1,000 permutations of the labels within solos
  ideas <- dat$ideas
  label <- sapply(seq_len(nrow(d$phrases)), function(p) {   # category of the unit covering most notes
    u <- ideas[ideas$melid == d$phrases$melid[p], ]
    cover <- pmax(0, pmin(u$stop, d$phrases$phrase_end[p]) - pmax(u$start, d$phrases$phrase_start[p]) + 1)
    if (any(cover > 0)) u$type[which.max(cover)] else NA
  })
  ok <- !is.na(label); state <- apply(prob, 1, which.max); solo_ok <- d$phrases$melid[ok]
  agreement <- c(nmi = nmi(label[ok], state[ok]), ari = ari(label[ok], state[ok]))
  set.seed(cfg$seed)
  null <- t(replicate(1000, {
    sh <- label[ok]
    for (m in unique(solo_ok)) { i <- which(solo_ok == m); sh[i] <- sh[i][sample.int(length(i))] }
    c(nmi = nmi(sh, state[ok]), ari = ari(sh, state[ok]))
  }))
  ph_player <- rep(d$solos$player, d$solos$n_phrases)
  mlu <- list(agreement = agreement, null_mean = colMeans(null), null_q95 = apply(null, 2, quantile, 0.95),
              p_value = colMeans(sweep(null, 2, agreement, ">=")), n_labelled = sum(ok),
              nmi_by_player = sapply(1:2, function(pl) { o <- ok & ph_player == pl; nmi(label[o], state[o]) }),
              categories = rowsum(prob[ok, ], label[ok]))   # expected phrases of each category in each state

  list(states = lapply(meas, apply, 2, summ), step_shares = step_shares, rhythm = rhythm, networks = networks,
       groups = sapply(gm, colMeans), group_draws = gm, differences = differences, rhat = rhat,
       phrase_stats = phrase_stats, phrase_prob = prob, solos = solos, solo_level_info = solo_level_info,
       tempo_cor = tempo_cor, band_shares = band_shares, ppc = ppc, mlu = mlu)
}

# Final fits of both models with the selected number of states
final <- lapply(c(main = "player", tempo = "tempo"), function(g) cached(paste0("final_", g), {
  fit <- fit_hmm(d_main, K_main, g, warmup = 2 * cfg$warmup, iter = 4 * cfg$iter, thin = 2,
                 control = list(adapt_delta = 0.9, max_treedepth = 12))
  c(summarise(fit, d_main, g), check = list(check_fit(fit)))
}))


## 6. Sensitivity analysis

sets <- list(main = d_main, all = take(dat, rep(TRUE, nrow(dat$solos))),
             no_soprano = take(dat, dat$solos$main & !(dat$solos$instrument %in% "ss")))
variants <- list(alpha_0.1  = list(set = "main", alpha = 0.1, kappa = 4),
                 alpha_1    = list(set = "main", alpha = 1, kappa = 4),
                 kappa_0    = list(set = "main", alpha = 0.5, kappa = 0),
                 kappa_8    = list(set = "main", alpha = 0.5, kappa = 8),
                 all_39     = list(set = "all", alpha = 0.5, kappa = 4),
                 no_soprano = list(set = "no_soprano", alpha = 0.5, kappa = 4))
sens <- lapply(setNames(names(variants), names(variants)), function(v) cached(paste0("sens_", v), {
  d <- sets[[variants[[v]]$set]]; a <- variants[[v]]$alpha; k <- variants[[v]]$kappa
  fit <- fit_checked(d, K_main, alpha = a, kappa = k)
  if (check_fit(fit)$failed)                           # eight chains, of which up to four may be dropped
    fit <- fit_hmm(d, K_main, alpha = a, kappa = k, chains = 8, max_drop = 4, warmup = 2 * cfg$warmup,
                   iter = 2 * cfg$iter, control = list(adapt_delta = 0.99, max_treedepth = 12))
  c(summarise(fit, d), check = list(check_fit(fit)))
}))

# States of each variant matched to the main states by their pitch networks
main_dif <- final$main$differences[["Davis - Coltrane"]]
sensitivity <- lapply(sens, function(s) {
  ref <- final$main$networks
  p <- as.integer(solve_LSAP(outer(1:K_main, 1:K_main, Vectorize(function(i, j) sum(abs(ref[[i]] - s$networks[[j]]))))))
  dif <- s$differences[["Davis - Coltrane"]][, c(paste0("share_state", p), paste0("run_length_state", p),
                                                 "within_state_entropy", "effective_entropy")]
  colnames(dif) <- colnames(main_dif)
  reported <- c(paste0("share_state", 1:K_main), "within_state_entropy")
  list(matched = p, failed = s$check$failed, divergent = s$check$divergent, dropped = s$check$dropped,
       max_rhat = max(unlist(s$rhat), na.rm = TRUE), nmi = s$mlu$agreement[["nmi"]],
       distance = max(sapply(1:K_main, function(k) mean(rowSums(abs(ref[[k]] - s$networks[[p[k]]])) / 2))),
       differences = dif, max_change = max(abs(dif["mean", reported] - main_dif["mean", reported])),
       notes_per_phrase = sapply(s$states[p], function(m) m["mean", "notes_per_phrase"]))
})


## 7. Save the results

results <- list(solos = d_main$solos, 
                loo = sel, 
                order2 = order2, 
                tempo_vs_player = tempo_vs_player,
                separate = separate, 
                shared_vs_separate = shared_vs_separate, 
                player_id = player_ids,
                player_id_summary = player_id_summary, 
                main = final$main, tempo = final$tempo,
                sensitivity = sensitivity)

saveRDS(results, "output/results.rds")
write.csv(data.frame(d_main$phrases[, c("melid", "phrase_no", "phrase_start", "phrase_end")], final$main$phrase_prob),
          "output/phrase_states.csv", row.names = FALSE)
