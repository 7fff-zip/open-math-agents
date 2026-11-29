import OMAReductions.R_OeisA234694_conjecture_4_R1

/-!
A complete certificate for every n from 22 through 4000, inclusive.
Prime indices are certified by exact prime counts in consecutive blocks
of at most 100 integers. Each count block is proved by norm_num.
Explicit witnesses then establish all 3979 required cases.

Credit: @Dolcruz
-/

namespace A234694FourCertificate

private theorem count_step (a b c d : ℕ)
    (h : Nat.count Nat.Prime a = c)
    (hb : Nat.count (fun k => Nat.Prime (a + k)) b = d) :
    Nat.count Nat.Prime (a + b) = c + d := by
  rw [Nat.count_add, h, hb]

private theorem count0 : Nat.count Nat.Prime 0 = 0 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2 : Nat.count Nat.Prime 2 = 0 :=
  count_step 0 2 0 0 count0
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5 : Nat.count Nat.Prime 5 = 2 :=
  count_step 2 3 0 2 count2
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7 : Nat.count Nat.Prime 7 = 3 :=
  count_step 5 2 2 1 count5
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11 : Nat.count Nat.Prime 11 = 4 :=
  count_step 7 4 3 1 count7
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13 : Nat.count Nat.Prime 13 = 5 :=
  count_step 11 2 4 1 count11
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17 : Nat.count Nat.Prime 17 = 6 :=
  count_step 13 4 5 1 count13
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19 : Nat.count Nat.Prime 19 = 7 :=
  count_step 17 2 6 1 count17
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23 : Nat.count Nat.Prime 23 = 8 :=
  count_step 19 4 7 1 count19
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29 : Nat.count Nat.Prime 29 = 9 :=
  count_step 23 6 8 1 count23
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31 : Nat.count Nat.Prime 31 = 10 :=
  count_step 29 2 9 1 count29
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37 : Nat.count Nat.Prime 37 = 11 :=
  count_step 31 6 10 1 count31
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41 : Nat.count Nat.Prime 41 = 12 :=
  count_step 37 4 11 1 count37
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43 : Nat.count Nat.Prime 43 = 13 :=
  count_step 41 2 12 1 count41
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count47 : Nat.count Nat.Prime 47 = 14 :=
  count_step 43 4 13 1 count43
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count53 : Nat.count Nat.Prime 53 = 15 :=
  count_step 47 6 14 1 count47
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count59 : Nat.count Nat.Prime 59 = 16 :=
  count_step 53 6 15 1 count53
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count61 : Nat.count Nat.Prime 61 = 17 :=
  count_step 59 2 16 1 count59
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count67 : Nat.count Nat.Prime 67 = 18 :=
  count_step 61 6 17 1 count61
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count71 : Nat.count Nat.Prime 71 = 19 :=
  count_step 67 4 18 1 count67
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count73 : Nat.count Nat.Prime 73 = 20 :=
  count_step 71 2 19 1 count71
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count79 : Nat.count Nat.Prime 79 = 21 :=
  count_step 73 6 20 1 count73
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count83 : Nat.count Nat.Prime 83 = 22 :=
  count_step 79 4 21 1 count79
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count89 : Nat.count Nat.Prime 89 = 23 :=
  count_step 83 6 22 1 count83
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count97 : Nat.count Nat.Prime 97 = 24 :=
  count_step 89 8 23 1 count89
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count101 : Nat.count Nat.Prime 101 = 25 :=
  count_step 97 4 24 1 count97
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count103 : Nat.count Nat.Prime 103 = 26 :=
  count_step 101 2 25 1 count101
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count107 : Nat.count Nat.Prime 107 = 27 :=
  count_step 103 4 26 1 count103
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count109 : Nat.count Nat.Prime 109 = 28 :=
  count_step 107 2 27 1 count107
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count113 : Nat.count Nat.Prime 113 = 29 :=
  count_step 109 4 28 1 count109
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count127 : Nat.count Nat.Prime 127 = 30 :=
  count_step 113 14 29 1 count113
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count131 : Nat.count Nat.Prime 131 = 31 :=
  count_step 127 4 30 1 count127
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count137 : Nat.count Nat.Prime 137 = 32 :=
  count_step 131 6 31 1 count131
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count139 : Nat.count Nat.Prime 139 = 33 :=
  count_step 137 2 32 1 count137
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count149 : Nat.count Nat.Prime 149 = 34 :=
  count_step 139 10 33 1 count139
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count151 : Nat.count Nat.Prime 151 = 35 :=
  count_step 149 2 34 1 count149
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count157 : Nat.count Nat.Prime 157 = 36 :=
  count_step 151 6 35 1 count151
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count163 : Nat.count Nat.Prime 163 = 37 :=
  count_step 157 6 36 1 count157
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count167 : Nat.count Nat.Prime 167 = 38 :=
  count_step 163 4 37 1 count163
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count173 : Nat.count Nat.Prime 173 = 39 :=
  count_step 167 6 38 1 count167
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count179 : Nat.count Nat.Prime 179 = 40 :=
  count_step 173 6 39 1 count173
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count181 : Nat.count Nat.Prime 181 = 41 :=
  count_step 179 2 40 1 count179
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count191 : Nat.count Nat.Prime 191 = 42 :=
  count_step 181 10 41 1 count181
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count193 : Nat.count Nat.Prime 193 = 43 :=
  count_step 191 2 42 1 count191
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count197 : Nat.count Nat.Prime 197 = 44 :=
  count_step 193 4 43 1 count193
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count199 : Nat.count Nat.Prime 199 = 45 :=
  count_step 197 2 44 1 count197
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count211 : Nat.count Nat.Prime 211 = 46 :=
  count_step 199 12 45 1 count199
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count223 : Nat.count Nat.Prime 223 = 47 :=
  count_step 211 12 46 1 count211
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count227 : Nat.count Nat.Prime 227 = 48 :=
  count_step 223 4 47 1 count223
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count229 : Nat.count Nat.Prime 229 = 49 :=
  count_step 227 2 48 1 count227
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count233 : Nat.count Nat.Prime 233 = 50 :=
  count_step 229 4 49 1 count229
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count239 : Nat.count Nat.Prime 239 = 51 :=
  count_step 233 6 50 1 count233
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count241 : Nat.count Nat.Prime 241 = 52 :=
  count_step 239 2 51 1 count239
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count251 : Nat.count Nat.Prime 251 = 53 :=
  count_step 241 10 52 1 count241
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count257 : Nat.count Nat.Prime 257 = 54 :=
  count_step 251 6 53 1 count251
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count263 : Nat.count Nat.Prime 263 = 55 :=
  count_step 257 6 54 1 count257
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count269 : Nat.count Nat.Prime 269 = 56 :=
  count_step 263 6 55 1 count263
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count271 : Nat.count Nat.Prime 271 = 57 :=
  count_step 269 2 56 1 count269
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count277 : Nat.count Nat.Prime 277 = 58 :=
  count_step 271 6 57 1 count271
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count281 : Nat.count Nat.Prime 281 = 59 :=
  count_step 277 4 58 1 count277
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count283 : Nat.count Nat.Prime 283 = 60 :=
  count_step 281 2 59 1 count281
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count293 : Nat.count Nat.Prime 293 = 61 :=
  count_step 283 10 60 1 count283
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count307 : Nat.count Nat.Prime 307 = 62 :=
  count_step 293 14 61 1 count293
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count311 : Nat.count Nat.Prime 311 = 63 :=
  count_step 307 4 62 1 count307
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count313 : Nat.count Nat.Prime 313 = 64 :=
  count_step 311 2 63 1 count311
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count317 : Nat.count Nat.Prime 317 = 65 :=
  count_step 313 4 64 1 count313
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count331 : Nat.count Nat.Prime 331 = 66 :=
  count_step 317 14 65 1 count317
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count337 : Nat.count Nat.Prime 337 = 67 :=
  count_step 331 6 66 1 count331
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count347 : Nat.count Nat.Prime 347 = 68 :=
  count_step 337 10 67 1 count337
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count349 : Nat.count Nat.Prime 349 = 69 :=
  count_step 347 2 68 1 count347
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count353 : Nat.count Nat.Prime 353 = 70 :=
  count_step 349 4 69 1 count349
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count359 : Nat.count Nat.Prime 359 = 71 :=
  count_step 353 6 70 1 count353
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count367 : Nat.count Nat.Prime 367 = 72 :=
  count_step 359 8 71 1 count359
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count373 : Nat.count Nat.Prime 373 = 73 :=
  count_step 367 6 72 1 count367
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count379 : Nat.count Nat.Prime 379 = 74 :=
  count_step 373 6 73 1 count373
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count383 : Nat.count Nat.Prime 383 = 75 :=
  count_step 379 4 74 1 count379
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count389 : Nat.count Nat.Prime 389 = 76 :=
  count_step 383 6 75 1 count383
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count397 : Nat.count Nat.Prime 397 = 77 :=
  count_step 389 8 76 1 count389
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count401 : Nat.count Nat.Prime 401 = 78 :=
  count_step 397 4 77 1 count397
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count409 : Nat.count Nat.Prime 409 = 79 :=
  count_step 401 8 78 1 count401
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count419 : Nat.count Nat.Prime 419 = 80 :=
  count_step 409 10 79 1 count409
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count421 : Nat.count Nat.Prime 421 = 81 :=
  count_step 419 2 80 1 count419
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count431 : Nat.count Nat.Prime 431 = 82 :=
  count_step 421 10 81 1 count421
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count433 : Nat.count Nat.Prime 433 = 83 :=
  count_step 431 2 82 1 count431
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count439 : Nat.count Nat.Prime 439 = 84 :=
  count_step 433 6 83 1 count433
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count443 : Nat.count Nat.Prime 443 = 85 :=
  count_step 439 4 84 1 count439
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count449 : Nat.count Nat.Prime 449 = 86 :=
  count_step 443 6 85 1 count443
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count457 : Nat.count Nat.Prime 457 = 87 :=
  count_step 449 8 86 1 count449
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count461 : Nat.count Nat.Prime 461 = 88 :=
  count_step 457 4 87 1 count457
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count463 : Nat.count Nat.Prime 463 = 89 :=
  count_step 461 2 88 1 count461
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count467 : Nat.count Nat.Prime 467 = 90 :=
  count_step 463 4 89 1 count463
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count479 : Nat.count Nat.Prime 479 = 91 :=
  count_step 467 12 90 1 count467
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count487 : Nat.count Nat.Prime 487 = 92 :=
  count_step 479 8 91 1 count479
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count491 : Nat.count Nat.Prime 491 = 93 :=
  count_step 487 4 92 1 count487
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count499 : Nat.count Nat.Prime 499 = 94 :=
  count_step 491 8 93 1 count491
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count503 : Nat.count Nat.Prime 503 = 95 :=
  count_step 499 4 94 1 count499
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count509 : Nat.count Nat.Prime 509 = 96 :=
  count_step 503 6 95 1 count503
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count521 : Nat.count Nat.Prime 521 = 97 :=
  count_step 509 12 96 1 count509
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count523 : Nat.count Nat.Prime 523 = 98 :=
  count_step 521 2 97 1 count521
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count541 : Nat.count Nat.Prime 541 = 99 :=
  count_step 523 18 98 1 count523
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count547 : Nat.count Nat.Prime 547 = 100 :=
  count_step 541 6 99 1 count541
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count557 : Nat.count Nat.Prime 557 = 101 :=
  count_step 547 10 100 1 count547
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count563 : Nat.count Nat.Prime 563 = 102 :=
  count_step 557 6 101 1 count557
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count569 : Nat.count Nat.Prime 569 = 103 :=
  count_step 563 6 102 1 count563
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count571 : Nat.count Nat.Prime 571 = 104 :=
  count_step 569 2 103 1 count569
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count577 : Nat.count Nat.Prime 577 = 105 :=
  count_step 571 6 104 1 count571
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count587 : Nat.count Nat.Prime 587 = 106 :=
  count_step 577 10 105 1 count577
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count593 : Nat.count Nat.Prime 593 = 107 :=
  count_step 587 6 106 1 count587
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count599 : Nat.count Nat.Prime 599 = 108 :=
  count_step 593 6 107 1 count593
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count601 : Nat.count Nat.Prime 601 = 109 :=
  count_step 599 2 108 1 count599
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count607 : Nat.count Nat.Prime 607 = 110 :=
  count_step 601 6 109 1 count601
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count613 : Nat.count Nat.Prime 613 = 111 :=
  count_step 607 6 110 1 count607
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count617 : Nat.count Nat.Prime 617 = 112 :=
  count_step 613 4 111 1 count613
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count619 : Nat.count Nat.Prime 619 = 113 :=
  count_step 617 2 112 1 count617
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count631 : Nat.count Nat.Prime 631 = 114 :=
  count_step 619 12 113 1 count619
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count641 : Nat.count Nat.Prime 641 = 115 :=
  count_step 631 10 114 1 count631
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count643 : Nat.count Nat.Prime 643 = 116 :=
  count_step 641 2 115 1 count641
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count647 : Nat.count Nat.Prime 647 = 117 :=
  count_step 643 4 116 1 count643
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count653 : Nat.count Nat.Prime 653 = 118 :=
  count_step 647 6 117 1 count647
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count661 : Nat.count Nat.Prime 661 = 120 :=
  count_step 653 8 118 2 count653
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count673 : Nat.count Nat.Prime 673 = 121 :=
  count_step 661 12 120 1 count661
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count677 : Nat.count Nat.Prime 677 = 122 :=
  count_step 673 4 121 1 count673
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count683 : Nat.count Nat.Prime 683 = 123 :=
  count_step 677 6 122 1 count677
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count691 : Nat.count Nat.Prime 691 = 124 :=
  count_step 683 8 123 1 count683
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count701 : Nat.count Nat.Prime 701 = 125 :=
  count_step 691 10 124 1 count691
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count719 : Nat.count Nat.Prime 719 = 127 :=
  count_step 701 18 125 2 count701
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count727 : Nat.count Nat.Prime 727 = 128 :=
  count_step 719 8 127 1 count719
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count733 : Nat.count Nat.Prime 733 = 129 :=
  count_step 727 6 128 1 count727
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count739 : Nat.count Nat.Prime 739 = 130 :=
  count_step 733 6 129 1 count733
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count743 : Nat.count Nat.Prime 743 = 131 :=
  count_step 739 4 130 1 count739
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count751 : Nat.count Nat.Prime 751 = 132 :=
  count_step 743 8 131 1 count743
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count757 : Nat.count Nat.Prime 757 = 133 :=
  count_step 751 6 132 1 count751
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count769 : Nat.count Nat.Prime 769 = 135 :=
  count_step 757 12 133 2 count757
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count773 : Nat.count Nat.Prime 773 = 136 :=
  count_step 769 4 135 1 count769
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count787 : Nat.count Nat.Prime 787 = 137 :=
  count_step 773 14 136 1 count773
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count821 : Nat.count Nat.Prime 821 = 141 :=
  count_step 787 34 137 4 count787
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count827 : Nat.count Nat.Prime 827 = 143 :=
  count_step 821 6 141 2 count821
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count853 : Nat.count Nat.Prime 853 = 146 :=
  count_step 827 26 143 3 count827
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count857 : Nat.count Nat.Prime 857 = 147 :=
  count_step 853 4 146 1 count853
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count863 : Nat.count Nat.Prime 863 = 149 :=
  count_step 857 6 147 2 count857
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count883 : Nat.count Nat.Prime 883 = 152 :=
  count_step 863 20 149 3 count863
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count887 : Nat.count Nat.Prime 887 = 153 :=
  count_step 883 4 152 1 count883
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count911 : Nat.count Nat.Prime 911 = 155 :=
  count_step 887 24 153 2 count887
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count937 : Nat.count Nat.Prime 937 = 158 :=
  count_step 911 26 155 3 count911
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count941 : Nat.count Nat.Prime 941 = 159 :=
  count_step 937 4 158 1 count937
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count947 : Nat.count Nat.Prime 947 = 160 :=
  count_step 941 6 159 1 count941
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count953 : Nat.count Nat.Prime 953 = 161 :=
  count_step 947 6 160 1 count947
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count971 : Nat.count Nat.Prime 971 = 163 :=
  count_step 953 18 161 2 count953
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count991 : Nat.count Nat.Prime 991 = 166 :=
  count_step 971 20 163 3 count971
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count997 : Nat.count Nat.Prime 997 = 167 :=
  count_step 991 6 166 1 count991
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1009 : Nat.count Nat.Prime 1009 = 168 :=
  count_step 997 12 167 1 count997
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1031 : Nat.count Nat.Prime 1031 = 172 :=
  count_step 1009 22 168 4 count1009
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1033 : Nat.count Nat.Prime 1033 = 173 :=
  count_step 1031 2 172 1 count1031
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1051 : Nat.count Nat.Prime 1051 = 176 :=
  count_step 1033 18 173 3 count1033
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1069 : Nat.count Nat.Prime 1069 = 179 :=
  count_step 1051 18 176 3 count1051
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1123 : Nat.count Nat.Prime 1123 = 187 :=
  count_step 1069 54 179 8 count1069
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1129 : Nat.count Nat.Prime 1129 = 188 :=
  count_step 1123 6 187 1 count1123
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1163 : Nat.count Nat.Prime 1163 = 191 :=
  count_step 1129 34 188 3 count1129
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1201 : Nat.count Nat.Prime 1201 = 196 :=
  count_step 1163 38 191 5 count1163
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1213 : Nat.count Nat.Prime 1213 = 197 :=
  count_step 1201 12 196 1 count1201
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1229 : Nat.count Nat.Prime 1229 = 200 :=
  count_step 1213 16 197 3 count1213
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1249 : Nat.count Nat.Prime 1249 = 203 :=
  count_step 1229 20 200 3 count1229
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1349 : Nat.count Nat.Prime 1349 = 217 :=
  count_step 1249 100 203 14 count1249
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1427 : Nat.count Nat.Prime 1427 = 224 :=
  count_step 1349 78 217 7 count1349
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1439 : Nat.count Nat.Prime 1439 = 227 :=
  count_step 1427 12 224 3 count1427
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1453 : Nat.count Nat.Prime 1453 = 230 :=
  count_step 1439 14 227 3 count1439
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1531 : Nat.count Nat.Prime 1531 = 241 :=
  count_step 1453 78 230 11 count1453
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1631 : Nat.count Nat.Prime 1631 = 258 :=
  count_step 1531 100 241 17 count1531
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1693 : Nat.count Nat.Prime 1693 = 263 :=
  count_step 1631 62 258 5 count1631
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1789 : Nat.count Nat.Prime 1789 = 277 :=
  count_step 1693 96 263 14 count1693
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1831 : Nat.count Nat.Prime 1831 = 281 :=
  count_step 1789 42 277 4 count1789
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count1931 : Nat.count Nat.Prime 1931 = 293 :=
  count_step 1831 100 281 12 count1831
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2029 : Nat.count Nat.Prime 2029 = 307 :=
  count_step 1931 98 293 14 count1931
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2129 : Nat.count Nat.Prime 2129 = 319 :=
  count_step 2029 100 307 12 count2029
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2229 : Nat.count Nat.Prime 2229 = 331 :=
  count_step 2129 100 319 12 count2129
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2329 : Nat.count Nat.Prime 2329 = 344 :=
  count_step 2229 100 331 13 count2229
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2347 : Nat.count Nat.Prime 2347 = 347 :=
  count_step 2329 18 344 3 count2329
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2383 : Nat.count Nat.Prime 2383 = 353 :=
  count_step 2347 36 347 6 count2347
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2423 : Nat.count Nat.Prime 2423 = 359 :=
  count_step 2383 40 353 6 count2383
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2523 : Nat.count Nat.Prime 2523 = 369 :=
  count_step 2423 100 359 10 count2423
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2617 : Nat.count Nat.Prime 2617 = 379 :=
  count_step 2523 94 369 10 count2523
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2657 : Nat.count Nat.Prime 2657 = 383 :=
  count_step 2617 40 379 4 count2617
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2687 : Nat.count Nat.Prime 2687 = 389 :=
  count_step 2657 30 383 6 count2657
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2753 : Nat.count Nat.Prime 2753 = 401 :=
  count_step 2687 66 389 12 count2687
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2853 : Nat.count Nat.Prime 2853 = 414 :=
  count_step 2753 100 401 13 count2753
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count2953 : Nat.count Nat.Prime 2953 = 424 :=
  count_step 2853 100 414 10 count2853
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3011 : Nat.count Nat.Prime 3011 = 431 :=
  count_step 2953 58 424 7 count2953
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3111 : Nat.count Nat.Prime 3111 = 443 :=
  count_step 3011 100 431 12 count3011
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3181 : Nat.count Nat.Prime 3181 = 449 :=
  count_step 3111 70 443 6 count3111
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3281 : Nat.count Nat.Prime 3281 = 462 :=
  count_step 3181 100 449 13 count3181
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3301 : Nat.count Nat.Prime 3301 = 463 :=
  count_step 3281 20 462 1 count3281
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3401 : Nat.count Nat.Prime 3401 = 478 :=
  count_step 3301 100 463 15 count3301
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3501 : Nat.count Nat.Prime 3501 = 489 :=
  count_step 3401 100 478 11 count3401
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3601 : Nat.count Nat.Prime 3601 = 503 :=
  count_step 3501 100 489 14 count3501
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3701 : Nat.count Nat.Prime 3701 = 516 :=
  count_step 3601 100 503 13 count3601
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3739 : Nat.count Nat.Prime 3739 = 521 :=
  count_step 3701 38 516 5 count3701
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3839 : Nat.count Nat.Prime 3839 = 532 :=
  count_step 3739 100 521 11 count3739
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count3939 : Nat.count Nat.Prime 3939 = 546 :=
  count_step 3839 100 532 14 count3839
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4039 : Nat.count Nat.Prime 4039 = 557 :=
  count_step 3939 100 546 11 count3939
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4049 : Nat.count Nat.Prime 4049 = 557 :=
  count_step 4039 10 557 0 count4039
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4093 : Nat.count Nat.Prime 4093 = 563 :=
  count_step 4049 44 557 6 count4049
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4193 : Nat.count Nat.Prime 4193 = 574 :=
  count_step 4093 100 563 11 count4093
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4293 : Nat.count Nat.Prime 4293 = 589 :=
  count_step 4193 100 574 15 count4193
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4393 : Nat.count Nat.Prime 4393 = 598 :=
  count_step 4293 100 589 9 count4293
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4423 : Nat.count Nat.Prime 4423 = 601 :=
  count_step 4393 30 598 3 count4393
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4523 : Nat.count Nat.Prime 4523 = 614 :=
  count_step 4423 100 601 13 count4423
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4561 : Nat.count Nat.Prime 4561 = 617 :=
  count_step 4523 38 614 3 count4523
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4661 : Nat.count Nat.Prime 4661 = 630 :=
  count_step 4561 100 617 13 count4561
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4761 : Nat.count Nat.Prime 4761 = 641 :=
  count_step 4661 100 630 11 count4661
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4861 : Nat.count Nat.Prime 4861 = 650 :=
  count_step 4761 100 641 9 count4761
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count4951 : Nat.count Nat.Prime 4951 = 661 :=
  count_step 4861 90 650 11 count4861
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5023 : Nat.count Nat.Prime 5023 = 673 :=
  count_step 4951 72 661 12 count4951
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5123 : Nat.count Nat.Prime 5123 = 685 :=
  count_step 5023 100 673 12 count5023
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5223 : Nat.count Nat.Prime 5223 = 693 :=
  count_step 5123 100 685 8 count5123
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5323 : Nat.count Nat.Prime 5323 = 704 :=
  count_step 5223 100 693 11 count5223
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5423 : Nat.count Nat.Prime 5423 = 716 :=
  count_step 5323 100 704 12 count5323
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5443 : Nat.count Nat.Prime 5443 = 719 :=
  count_step 5423 20 716 3 count5423
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5543 : Nat.count Nat.Prime 5543 = 732 :=
  count_step 5443 100 719 13 count5443
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5643 : Nat.count Nat.Prime 5643 = 741 :=
  count_step 5543 100 732 9 count5543
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5653 : Nat.count Nat.Prime 5653 = 743 :=
  count_step 5643 10 741 2 count5643
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5753 : Nat.count Nat.Prime 5753 = 757 :=
  count_step 5653 100 743 14 count5653
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5779 : Nat.count Nat.Prime 5779 = 757 :=
  count_step 5753 26 757 0 count5753
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5857 : Nat.count Nat.Prime 5857 = 769 :=
  count_step 5779 78 757 12 count5779
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count5957 : Nat.count Nat.Prime 5957 = 781 :=
  count_step 5857 100 769 12 count5857
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6057 : Nat.count Nat.Prime 6057 = 790 :=
  count_step 5957 100 781 9 count5957
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6121 : Nat.count Nat.Prime 6121 = 797 :=
  count_step 6057 64 790 7 count6057
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6221 : Nat.count Nat.Prime 6221 = 809 :=
  count_step 6121 100 797 12 count6121
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6321 : Nat.count Nat.Prime 6321 = 822 :=
  count_step 6221 100 809 13 count6221
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6359 : Nat.count Nat.Prime 6359 = 827 :=
  count_step 6321 38 822 5 count6321
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6459 : Nat.count Nat.Prime 6459 = 838 :=
  count_step 6359 100 827 11 count6359
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6559 : Nat.count Nat.Prime 6559 = 847 :=
  count_step 6459 100 838 9 count6459
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6659 : Nat.count Nat.Prime 6659 = 857 :=
  count_step 6559 100 847 10 count6559
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6673 : Nat.count Nat.Prime 6673 = 859 :=
  count_step 6659 14 857 2 count6659
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6773 : Nat.count Nat.Prime 6773 = 871 :=
  count_step 6673 100 859 12 count6673
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6873 : Nat.count Nat.Prime 6873 = 885 :=
  count_step 6773 100 871 14 count6773
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count6973 : Nat.count Nat.Prime 6973 = 896 :=
  count_step 6873 100 885 11 count6873
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7073 : Nat.count Nat.Prime 7073 = 908 :=
  count_step 6973 100 896 12 count6973
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7173 : Nat.count Nat.Prime 7173 = 916 :=
  count_step 7073 100 908 8 count7073
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7207 : Nat.count Nat.Prime 7207 = 919 :=
  count_step 7173 34 916 3 count7173
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7297 : Nat.count Nat.Prime 7297 = 929 :=
  count_step 7207 90 919 10 count7207
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7397 : Nat.count Nat.Prime 7397 = 939 :=
  count_step 7297 100 929 10 count7297
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7433 : Nat.count Nat.Prime 7433 = 941 :=
  count_step 7397 36 939 2 count7397
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7533 : Nat.count Nat.Prime 7533 = 954 :=
  count_step 7433 100 941 13 count7433
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7621 : Nat.count Nat.Prime 7621 = 967 :=
  count_step 7533 88 954 13 count7533
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7721 : Nat.count Nat.Prime 7721 = 979 :=
  count_step 7621 100 967 12 count7621
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7821 : Nat.count Nat.Prime 7821 = 988 :=
  count_step 7721 100 979 9 count7721
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count7921 : Nat.count Nat.Prime 7921 = 1000 :=
  count_step 7821 100 988 12 count7821
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8021 : Nat.count Nat.Prime 8021 = 1010 :=
  count_step 7921 100 1000 10 count7921
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8121 : Nat.count Nat.Prime 8121 = 1021 :=
  count_step 8021 100 1010 11 count8021
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8221 : Nat.count Nat.Prime 8221 = 1030 :=
  count_step 8121 100 1021 9 count8121
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8321 : Nat.count Nat.Prime 8321 = 1044 :=
  count_step 8221 100 1030 14 count8221
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8421 : Nat.count Nat.Prime 8421 = 1052 :=
  count_step 8321 100 1044 8 count8321
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8521 : Nat.count Nat.Prime 8521 = 1061 :=
  count_step 8421 100 1052 9 count8421
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8621 : Nat.count Nat.Prime 8621 = 1072 :=
  count_step 8521 100 1061 11 count8521
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8721 : Nat.count Nat.Prime 8721 = 1087 :=
  count_step 8621 100 1072 15 count8621
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8731 : Nat.count Nat.Prime 8731 = 1087 :=
  count_step 8721 10 1087 0 count8721
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8831 : Nat.count Nat.Prime 8831 = 1099 :=
  count_step 8731 100 1087 12 count8731
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8861 : Nat.count Nat.Prime 8861 = 1103 :=
  count_step 8831 30 1099 4 count8831
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count8961 : Nat.count Nat.Prime 8961 = 1113 :=
  count_step 8861 100 1103 10 count8861
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9001 : Nat.count Nat.Prime 9001 = 1117 :=
  count_step 8961 40 1113 4 count8961
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9043 : Nat.count Nat.Prime 9043 = 1123 :=
  count_step 9001 42 1117 6 count9001
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9143 : Nat.count Nat.Prime 9143 = 1133 :=
  count_step 9043 100 1123 10 count9043
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9243 : Nat.count Nat.Prime 9243 = 1146 :=
  count_step 9143 100 1133 13 count9143
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9343 : Nat.count Nat.Prime 9343 = 1156 :=
  count_step 9243 100 1146 10 count9243
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9443 : Nat.count Nat.Prime 9443 = 1170 :=
  count_step 9343 100 1156 14 count9343
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9463 : Nat.count Nat.Prime 9463 = 1171 :=
  count_step 9443 20 1170 1 count9443
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9563 : Nat.count Nat.Prime 9563 = 1183 :=
  count_step 9463 100 1171 12 count9463
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9663 : Nat.count Nat.Prime 9663 = 1193 :=
  count_step 9563 100 1183 10 count9563
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9763 : Nat.count Nat.Prime 9763 = 1203 :=
  count_step 9663 100 1193 10 count9663
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9863 : Nat.count Nat.Prime 9863 = 1217 :=
  count_step 9763 100 1203 14 count9763
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count9963 : Nat.count Nat.Prime 9963 = 1227 :=
  count_step 9863 100 1217 10 count9863
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10063 : Nat.count Nat.Prime 10063 = 1234 :=
  count_step 9963 100 1227 7 count9963
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10163 : Nat.count Nat.Prime 10163 = 1247 :=
  count_step 10063 100 1234 13 count10063
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10263 : Nat.count Nat.Prime 10263 = 1258 :=
  count_step 10163 100 1247 11 count10163
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10271 : Nat.count Nat.Prime 10271 = 1259 :=
  count_step 10263 8 1258 1 count10263
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10371 : Nat.count Nat.Prime 10371 = 1272 :=
  count_step 10271 100 1259 13 count10271
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10471 : Nat.count Nat.Prime 10471 = 1281 :=
  count_step 10371 100 1272 9 count10371
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10567 : Nat.count Nat.Prime 10567 = 1289 :=
  count_step 10471 96 1281 8 count10471
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10639 : Nat.count Nat.Prime 10639 = 1297 :=
  count_step 10567 72 1289 8 count10567
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10729 : Nat.count Nat.Prime 10729 = 1307 :=
  count_step 10639 90 1297 10 count10639
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10829 : Nat.count Nat.Prime 10829 = 1315 :=
  count_step 10729 100 1307 8 count10729
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10859 : Nat.count Nat.Prime 10859 = 1319 :=
  count_step 10829 30 1315 4 count10829
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count10959 : Nat.count Nat.Prime 10959 = 1331 :=
  count_step 10859 100 1319 12 count10859
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11059 : Nat.count Nat.Prime 11059 = 1339 :=
  count_step 10959 100 1331 8 count10959
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11159 : Nat.count Nat.Prime 11159 = 1350 :=
  count_step 11059 100 1339 11 count11059
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11259 : Nat.count Nat.Prime 11259 = 1361 :=
  count_step 11159 100 1350 11 count11159
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11317 : Nat.count Nat.Prime 11317 = 1367 :=
  count_step 11259 58 1361 6 count11259
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11383 : Nat.count Nat.Prime 11383 = 1373 :=
  count_step 11317 66 1367 6 count11317
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11483 : Nat.count Nat.Prime 11483 = 1383 :=
  count_step 11383 100 1373 10 count11383
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11583 : Nat.count Nat.Prime 11583 = 1393 :=
  count_step 11483 100 1383 10 count11483
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11683 : Nat.count Nat.Prime 11683 = 1402 :=
  count_step 11583 100 1393 9 count11583
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11783 : Nat.count Nat.Prime 11783 = 1411 :=
  count_step 11683 100 1402 9 count11683
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11883 : Nat.count Nat.Prime 11883 = 1423 :=
  count_step 11783 100 1411 12 count11783
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11887 : Nat.count Nat.Prime 11887 = 1423 :=
  count_step 11883 4 1423 0 count11883
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count11987 : Nat.count Nat.Prime 11987 = 1437 :=
  count_step 11887 100 1423 14 count11887
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12087 : Nat.count Nat.Prime 12087 = 1446 :=
  count_step 11987 100 1437 9 count11987
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12119 : Nat.count Nat.Prime 12119 = 1451 :=
  count_step 12087 32 1446 5 count12087
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12219 : Nat.count Nat.Prime 12219 = 1460 :=
  count_step 12119 100 1451 9 count12119
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12319 : Nat.count Nat.Prime 12319 = 1471 :=
  count_step 12219 100 1460 11 count12219
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12419 : Nat.count Nat.Prime 12419 = 1482 :=
  count_step 12319 100 1471 11 count12319
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12433 : Nat.count Nat.Prime 12433 = 1483 :=
  count_step 12419 14 1482 1 count12419
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12533 : Nat.count Nat.Prime 12533 = 1496 :=
  count_step 12433 100 1483 13 count12433
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12633 : Nat.count Nat.Prime 12633 = 1508 :=
  count_step 12533 100 1496 12 count12533
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12733 : Nat.count Nat.Prime 12733 = 1519 :=
  count_step 12633 100 1508 11 count12633
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12781 : Nat.count Nat.Prime 12781 = 1523 :=
  count_step 12733 48 1519 4 count12733
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12853 : Nat.count Nat.Prime 12853 = 1531 :=
  count_step 12781 72 1523 8 count12781
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12953 : Nat.count Nat.Prime 12953 = 1541 :=
  count_step 12853 100 1531 10 count12853
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count12967 : Nat.count Nat.Prime 12967 = 1543 :=
  count_step 12953 14 1541 2 count12953
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13043 : Nat.count Nat.Prime 13043 = 1553 :=
  count_step 12967 76 1543 10 count12967
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13109 : Nat.count Nat.Prime 13109 = 1559 :=
  count_step 13043 66 1553 6 count13043
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13209 : Nat.count Nat.Prime 13209 = 1570 :=
  count_step 13109 100 1559 11 count13109
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13309 : Nat.count Nat.Prime 13309 = 1579 :=
  count_step 13209 100 1570 9 count13209
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13409 : Nat.count Nat.Prime 13409 = 1589 :=
  count_step 13309 100 1579 10 count13309
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13509 : Nat.count Nat.Prime 13509 = 1600 :=
  count_step 13409 100 1589 11 count13409
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13609 : Nat.count Nat.Prime 13609 = 1608 :=
  count_step 13509 100 1600 8 count13509
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13709 : Nat.count Nat.Prime 13709 = 1620 :=
  count_step 13609 100 1608 12 count13609
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13809 : Nat.count Nat.Prime 13809 = 1633 :=
  count_step 13709 100 1620 13 count13709
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count13909 : Nat.count Nat.Prime 13909 = 1644 :=
  count_step 13809 100 1633 11 count13809
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14009 : Nat.count Nat.Prime 14009 = 1652 :=
  count_step 13909 100 1644 8 count13909
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14109 : Nat.count Nat.Prime 14109 = 1663 :=
  count_step 14009 100 1652 11 count14009
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14143 : Nat.count Nat.Prime 14143 = 1663 :=
  count_step 14109 34 1663 0 count14109
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14197 : Nat.count Nat.Prime 14197 = 1669 :=
  count_step 14143 54 1663 6 count14143
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14297 : Nat.count Nat.Prime 14297 = 1677 :=
  count_step 14197 100 1669 8 count14197
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14397 : Nat.count Nat.Prime 14397 = 1686 :=
  count_step 14297 100 1677 9 count14297
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14489 : Nat.count Nat.Prime 14489 = 1697 :=
  count_step 14397 92 1686 11 count14397
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14589 : Nat.count Nat.Prime 14589 = 1708 :=
  count_step 14489 100 1697 11 count14489
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14689 : Nat.count Nat.Prime 14689 = 1719 :=
  count_step 14589 100 1708 11 count14589
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14731 : Nat.count Nat.Prime 14731 = 1723 :=
  count_step 14689 42 1719 4 count14689
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14797 : Nat.count Nat.Prime 14797 = 1733 :=
  count_step 14731 66 1723 10 count14731
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14869 : Nat.count Nat.Prime 14869 = 1741 :=
  count_step 14797 72 1733 8 count14797
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14969 : Nat.count Nat.Prime 14969 = 1752 :=
  count_step 14869 100 1741 11 count14869
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count14983 : Nat.count Nat.Prime 14983 = 1753 :=
  count_step 14969 14 1752 1 count14969
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15073 : Nat.count Nat.Prime 15073 = 1759 :=
  count_step 14983 90 1753 6 count14983
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15173 : Nat.count Nat.Prime 15173 = 1771 :=
  count_step 15073 100 1759 12 count15073
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15273 : Nat.count Nat.Prime 15273 = 1783 :=
  count_step 15173 100 1771 12 count15173
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15373 : Nat.count Nat.Prime 15373 = 1795 :=
  count_step 15273 100 1783 12 count15273
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15473 : Nat.count Nat.Prime 15473 = 1807 :=
  count_step 15373 100 1795 12 count15373
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15573 : Nat.count Nat.Prime 15573 = 1816 :=
  count_step 15473 100 1807 9 count15473
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15673 : Nat.count Nat.Prime 15673 = 1829 :=
  count_step 15573 100 1816 13 count15573
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15773 : Nat.count Nat.Prime 15773 = 1839 :=
  count_step 15673 100 1829 10 count15673
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15859 : Nat.count Nat.Prime 15859 = 1847 :=
  count_step 15773 86 1839 8 count15773
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count15959 : Nat.count Nat.Prime 15959 = 1858 :=
  count_step 15859 100 1847 11 count15859
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16059 : Nat.count Nat.Prime 16059 = 1866 :=
  count_step 15959 100 1858 8 count15959
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16159 : Nat.count Nat.Prime 16159 = 1879 :=
  count_step 16059 100 1866 13 count16059
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16183 : Nat.count Nat.Prime 16183 = 1879 :=
  count_step 16159 24 1879 0 count16159
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16283 : Nat.count Nat.Prime 16283 = 1891 :=
  count_step 16183 100 1879 12 count16183
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16383 : Nat.count Nat.Prime 16383 = 1900 :=
  count_step 16283 100 1891 9 count16283
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16483 : Nat.count Nat.Prime 16483 = 1910 :=
  count_step 16383 100 1900 10 count16383
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16583 : Nat.count Nat.Prime 16583 = 1919 :=
  count_step 16483 100 1910 9 count16483
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16683 : Nat.count Nat.Prime 16683 = 1929 :=
  count_step 16583 100 1919 10 count16583
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16699 : Nat.count Nat.Prime 16699 = 1931 :=
  count_step 16683 16 1929 2 count16683
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16799 : Nat.count Nat.Prime 16799 = 1939 :=
  count_step 16699 100 1931 8 count16699
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16899 : Nat.count Nat.Prime 16899 = 1948 :=
  count_step 16799 100 1939 9 count16799
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count16999 : Nat.count Nat.Prime 16999 = 1960 :=
  count_step 16899 100 1948 12 count16899
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17099 : Nat.count Nat.Prime 17099 = 1970 :=
  count_step 16999 100 1960 10 count16999
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17123 : Nat.count Nat.Prime 17123 = 1973 :=
  count_step 17099 24 1970 3 count17099
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17223 : Nat.count Nat.Prime 17223 = 1983 :=
  count_step 17123 100 1973 10 count17123
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17323 : Nat.count Nat.Prime 17323 = 1991 :=
  count_step 17223 100 1983 8 count17223
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17423 : Nat.count Nat.Prime 17423 = 2004 :=
  count_step 17323 100 1991 13 count17323
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17523 : Nat.count Nat.Prime 17523 = 2016 :=
  count_step 17423 100 2004 12 count17423
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17623 : Nat.count Nat.Prime 17623 = 2025 :=
  count_step 17523 100 2016 9 count17523
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17657 : Nat.count Nat.Prime 17657 = 2027 :=
  count_step 17623 34 2025 2 count17623
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17757 : Nat.count Nat.Prime 17757 = 2038 :=
  count_step 17657 100 2027 11 count17657
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17857 : Nat.count Nat.Prime 17857 = 2047 :=
  count_step 17757 100 2038 9 count17757
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count17957 : Nat.count Nat.Prime 17957 = 2057 :=
  count_step 17857 100 2047 10 count17857
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18057 : Nat.count Nat.Prime 18057 = 2069 :=
  count_step 17957 100 2057 12 count17957
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18157 : Nat.count Nat.Prime 18157 = 2081 :=
  count_step 18057 100 2069 12 count18057
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18169 : Nat.count Nat.Prime 18169 = 2081 :=
  count_step 18157 12 2081 0 count18157
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18269 : Nat.count Nat.Prime 18269 = 2093 :=
  count_step 18169 100 2081 12 count18169
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18369 : Nat.count Nat.Prime 18369 = 2104 :=
  count_step 18269 100 2093 11 count18269
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18469 : Nat.count Nat.Prime 18469 = 2116 :=
  count_step 18369 100 2104 12 count18369
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18569 : Nat.count Nat.Prime 18569 = 2125 :=
  count_step 18469 100 2116 9 count18469
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18669 : Nat.count Nat.Prime 18669 = 2131 :=
  count_step 18569 100 2125 6 count18569
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18769 : Nat.count Nat.Prime 18769 = 2141 :=
  count_step 18669 100 2131 10 count18669
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18773 : Nat.count Nat.Prime 18773 = 2141 :=
  count_step 18769 4 2141 0 count18769
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18793 : Nat.count Nat.Prime 18793 = 2143 :=
  count_step 18773 20 2141 2 count18773
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18893 : Nat.count Nat.Prime 18893 = 2149 :=
  count_step 18793 100 2143 6 count18793
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count18993 : Nat.count Nat.Prime 18993 = 2158 :=
  count_step 18893 100 2149 9 count18893
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19093 : Nat.count Nat.Prime 19093 = 2169 :=
  count_step 18993 100 2158 11 count18993
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19193 : Nat.count Nat.Prime 19193 = 2176 :=
  count_step 19093 100 2169 7 count19093
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19293 : Nat.count Nat.Prime 19293 = 2187 :=
  count_step 19193 100 2176 11 count19193
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19393 : Nat.count Nat.Prime 19393 = 2196 :=
  count_step 19293 100 2187 9 count19293
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19493 : Nat.count Nat.Prime 19493 = 2212 :=
  count_step 19393 100 2196 16 count19393
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19507 : Nat.count Nat.Prime 19507 = 2213 :=
  count_step 19493 14 2212 1 count19493
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19607 : Nat.count Nat.Prime 19607 = 2224 :=
  count_step 19507 100 2213 11 count19507
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19707 : Nat.count Nat.Prime 19707 = 2230 :=
  count_step 19607 100 2224 6 count19607
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19807 : Nat.count Nat.Prime 19807 = 2241 :=
  count_step 19707 100 2230 11 count19707
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19841 : Nat.count Nat.Prime 19841 = 2243 :=
  count_step 19807 34 2241 2 count19807
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count19941 : Nat.count Nat.Prime 19941 = 2254 :=
  count_step 19841 100 2243 11 count19841
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20041 : Nat.count Nat.Prime 20041 = 2266 :=
  count_step 19941 100 2254 12 count19941
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20051 : Nat.count Nat.Prime 20051 = 2267 :=
  count_step 20041 10 2266 1 count20041
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20113 : Nat.count Nat.Prime 20113 = 2273 :=
  count_step 20051 62 2267 6 count20051
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20173 : Nat.count Nat.Prime 20173 = 2281 :=
  count_step 20113 60 2273 8 count20113
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20273 : Nat.count Nat.Prime 20273 = 2291 :=
  count_step 20173 100 2281 10 count20173
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20347 : Nat.count Nat.Prime 20347 = 2297 :=
  count_step 20273 74 2291 6 count20273
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20443 : Nat.count Nat.Prime 20443 = 2309 :=
  count_step 20347 96 2297 12 count20347
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20543 : Nat.count Nat.Prime 20543 = 2317 :=
  count_step 20443 100 2309 8 count20443
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20643 : Nat.count Nat.Prime 20643 = 2327 :=
  count_step 20543 100 2317 10 count20543
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20731 : Nat.count Nat.Prime 20731 = 2333 :=
  count_step 20643 88 2327 6 count20643
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20831 : Nat.count Nat.Prime 20831 = 2344 :=
  count_step 20731 100 2333 11 count20731
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count20931 : Nat.count Nat.Prime 20931 = 2354 :=
  count_step 20831 100 2344 10 count20831
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21031 : Nat.count Nat.Prime 21031 = 2366 :=
  count_step 20931 100 2354 12 count20931
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21131 : Nat.count Nat.Prime 21131 = 2374 :=
  count_step 21031 100 2366 8 count21031
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21231 : Nat.count Nat.Prime 21231 = 2387 :=
  count_step 21131 100 2374 13 count21131
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21331 : Nat.count Nat.Prime 21331 = 2395 :=
  count_step 21231 100 2387 8 count21231
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21431 : Nat.count Nat.Prime 21431 = 2405 :=
  count_step 21331 100 2395 10 count21331
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21499 : Nat.count Nat.Prime 21499 = 2411 :=
  count_step 21431 68 2405 6 count21431
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21557 : Nat.count Nat.Prime 21557 = 2417 :=
  count_step 21499 58 2411 6 count21499
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21657 : Nat.count Nat.Prime 21657 = 2431 :=
  count_step 21557 100 2417 14 count21557
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21757 : Nat.count Nat.Prime 21757 = 2440 :=
  count_step 21657 100 2431 9 count21657
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21821 : Nat.count Nat.Prime 21821 = 2447 :=
  count_step 21757 64 2440 7 count21757
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21921 : Nat.count Nat.Prime 21921 = 2457 :=
  count_step 21821 100 2447 10 count21821
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count21943 : Nat.count Nat.Prime 21943 = 2459 :=
  count_step 21921 22 2457 2 count21921
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22043 : Nat.count Nat.Prime 22043 = 2470 :=
  count_step 21943 100 2459 11 count21943
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22143 : Nat.count Nat.Prime 22143 = 2482 :=
  count_step 22043 100 2470 12 count22043
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22243 : Nat.count Nat.Prime 22243 = 2490 :=
  count_step 22143 100 2482 8 count22143
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22343 : Nat.count Nat.Prime 22343 = 2500 :=
  count_step 22243 100 2490 10 count22243
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22443 : Nat.count Nat.Prime 22443 = 2510 :=
  count_step 22343 100 2500 10 count22343
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22543 : Nat.count Nat.Prime 22543 = 2519 :=
  count_step 22443 100 2510 9 count22443
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22643 : Nat.count Nat.Prime 22643 = 2529 :=
  count_step 22543 100 2519 10 count22543
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22743 : Nat.count Nat.Prime 22743 = 2542 :=
  count_step 22643 100 2529 13 count22643
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22843 : Nat.count Nat.Prime 22843 = 2550 :=
  count_step 22743 100 2542 8 count22743
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count22943 : Nat.count Nat.Prime 22943 = 2559 :=
  count_step 22843 100 2550 9 count22843
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23043 : Nat.count Nat.Prime 23043 = 2572 :=
  count_step 22943 100 2559 13 count22943
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23143 : Nat.count Nat.Prime 23143 = 2582 :=
  count_step 23043 100 2572 10 count23043
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23243 : Nat.count Nat.Prime 23243 = 2592 :=
  count_step 23143 100 2582 10 count23143
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23343 : Nat.count Nat.Prime 23343 = 2603 :=
  count_step 23243 100 2592 11 count23243
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23443 : Nat.count Nat.Prime 23443 = 2609 :=
  count_step 23343 100 2603 6 count23343
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23543 : Nat.count Nat.Prime 23543 = 2617 :=
  count_step 23443 100 2609 8 count23443
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23643 : Nat.count Nat.Prime 23643 = 2631 :=
  count_step 23543 100 2617 14 count23543
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23743 : Nat.count Nat.Prime 23743 = 2639 :=
  count_step 23643 100 2631 8 count23643
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23843 : Nat.count Nat.Prime 23843 = 2652 :=
  count_step 23743 100 2639 13 count23743
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count23943 : Nat.count Nat.Prime 23943 = 2663 :=
  count_step 23843 100 2652 11 count23843
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24043 : Nat.count Nat.Prime 24043 = 2673 :=
  count_step 23943 100 2663 10 count23943
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24143 : Nat.count Nat.Prime 24143 = 2688 :=
  count_step 24043 100 2673 15 count24043
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24243 : Nat.count Nat.Prime 24243 = 2697 :=
  count_step 24143 100 2688 9 count24143
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24343 : Nat.count Nat.Prime 24343 = 2703 :=
  count_step 24243 100 2697 6 count24243
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24391 : Nat.count Nat.Prime 24391 = 2707 :=
  count_step 24343 48 2703 4 count24343
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24491 : Nat.count Nat.Prime 24491 = 2717 :=
  count_step 24391 100 2707 10 count24391
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24591 : Nat.count Nat.Prime 24591 = 2725 :=
  count_step 24491 100 2717 8 count24491
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24659 : Nat.count Nat.Prime 24659 = 2729 :=
  count_step 24591 68 2725 4 count24591
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24759 : Nat.count Nat.Prime 24759 = 2738 :=
  count_step 24659 100 2729 9 count24659
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24793 : Nat.count Nat.Prime 24793 = 2741 :=
  count_step 24759 34 2738 3 count24759
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24893 : Nat.count Nat.Prime 24893 = 2751 :=
  count_step 24793 100 2741 10 count24793
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count24993 : Nat.count Nat.Prime 24993 = 2762 :=
  count_step 24893 100 2751 11 count24893
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25093 : Nat.count Nat.Prime 25093 = 2769 :=
  count_step 24993 100 2762 7 count24993
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25169 : Nat.count Nat.Prime 25169 = 2777 :=
  count_step 25093 76 2769 8 count25093
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25269 : Nat.count Nat.Prime 25269 = 2788 :=
  count_step 25169 100 2777 11 count25169
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25369 : Nat.count Nat.Prime 25369 = 2798 :=
  count_step 25269 100 2788 10 count25269
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25469 : Nat.count Nat.Prime 25469 = 2808 :=
  count_step 25369 100 2798 10 count25369
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25569 : Nat.count Nat.Prime 25569 = 2814 :=
  count_step 25469 100 2808 6 count25469
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25603 : Nat.count Nat.Prime 25603 = 2819 :=
  count_step 25569 34 2814 5 count25569
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25703 : Nat.count Nat.Prime 25703 = 2830 :=
  count_step 25603 100 2819 11 count25603
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25741 : Nat.count Nat.Prime 25741 = 2833 :=
  count_step 25703 38 2830 3 count25703
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25841 : Nat.count Nat.Prime 25841 = 2842 :=
  count_step 25741 100 2833 9 count25741
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25847 : Nat.count Nat.Prime 25847 = 2843 :=
  count_step 25841 6 2842 1 count25841
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count25947 : Nat.count Nat.Prime 25947 = 2855 :=
  count_step 25847 100 2843 12 count25847
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26047 : Nat.count Nat.Prime 26047 = 2865 :=
  count_step 25947 100 2855 10 count25947
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26147 : Nat.count Nat.Prime 26147 = 2873 :=
  count_step 26047 100 2865 8 count26047
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26247 : Nat.count Nat.Prime 26247 = 2883 :=
  count_step 26147 100 2873 10 count26147
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26347 : Nat.count Nat.Prime 26347 = 2894 :=
  count_step 26247 100 2883 11 count26247
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26447 : Nat.count Nat.Prime 26447 = 2905 :=
  count_step 26347 100 2894 11 count26347
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26547 : Nat.count Nat.Prime 26547 = 2913 :=
  count_step 26447 100 2905 8 count26447
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26647 : Nat.count Nat.Prime 26647 = 2921 :=
  count_step 26547 100 2913 8 count26547
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26747 : Nat.count Nat.Prime 26747 = 2936 :=
  count_step 26647 100 2921 15 count26647
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26847 : Nat.count Nat.Prime 26847 = 2944 :=
  count_step 26747 100 2936 8 count26747
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26947 : Nat.count Nat.Prime 26947 = 2954 :=
  count_step 26847 100 2944 10 count26847
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count26959 : Nat.count Nat.Prime 26959 = 2957 :=
  count_step 26947 12 2954 3 count26947
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27059 : Nat.count Nat.Prime 27059 = 2965 :=
  count_step 26959 100 2957 8 count26959
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27077 : Nat.count Nat.Prime 27077 = 2969 :=
  count_step 27059 18 2965 4 count27059
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27177 : Nat.count Nat.Prime 27177 = 2976 :=
  count_step 27077 100 2969 7 count27077
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27277 : Nat.count Nat.Prime 27277 = 2985 :=
  count_step 27177 100 2976 9 count27177
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27377 : Nat.count Nat.Prime 27377 = 2993 :=
  count_step 27277 100 2985 8 count27277
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27477 : Nat.count Nat.Prime 27477 = 3001 :=
  count_step 27377 100 2993 8 count27377
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27577 : Nat.count Nat.Prime 27577 = 3010 :=
  count_step 27477 100 3001 9 count27477
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27583 : Nat.count Nat.Prime 27583 = 3011 :=
  count_step 27577 6 3010 1 count27577
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27683 : Nat.count Nat.Prime 27683 = 3018 :=
  count_step 27583 100 3011 7 count27583
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27691 : Nat.count Nat.Prime 27691 = 3019 :=
  count_step 27683 8 3018 1 count27683
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27791 : Nat.count Nat.Prime 27791 = 3032 :=
  count_step 27691 100 3019 13 count27691
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27851 : Nat.count Nat.Prime 27851 = 3041 :=
  count_step 27791 60 3032 9 count27791
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count27951 : Nat.count Nat.Prime 27951 = 3050 :=
  count_step 27851 100 3041 9 count27851
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28051 : Nat.count Nat.Prime 28051 = 3059 :=
  count_step 27951 100 3050 9 count27951
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28151 : Nat.count Nat.Prime 28151 = 3069 :=
  count_step 28051 100 3059 10 count28051
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28251 : Nat.count Nat.Prime 28251 = 3077 :=
  count_step 28151 100 3069 8 count28151
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28351 : Nat.count Nat.Prime 28351 = 3086 :=
  count_step 28251 100 3077 9 count28251
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28451 : Nat.count Nat.Prime 28451 = 3096 :=
  count_step 28351 100 3086 10 count28351
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28551 : Nat.count Nat.Prime 28551 = 3106 :=
  count_step 28451 100 3096 10 count28451
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28579 : Nat.count Nat.Prime 28579 = 3109 :=
  count_step 28551 28 3106 3 count28551
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28679 : Nat.count Nat.Prime 28679 = 3124 :=
  count_step 28579 100 3109 15 count28579
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28779 : Nat.count Nat.Prime 28779 = 3134 :=
  count_step 28679 100 3124 10 count28679
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28879 : Nat.count Nat.Prime 28879 = 3144 :=
  count_step 28779 100 3134 10 count28779
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count28979 : Nat.count Nat.Prime 28979 = 3152 :=
  count_step 28879 100 3144 8 count28879
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29079 : Nat.count Nat.Prime 29079 = 3162 :=
  count_step 28979 100 3152 10 count28979
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29167 : Nat.count Nat.Prime 29167 = 3169 :=
  count_step 29079 88 3162 7 count29079
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29267 : Nat.count Nat.Prime 29267 = 3180 :=
  count_step 29167 100 3169 11 count29167
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29367 : Nat.count Nat.Prime 29367 = 3190 :=
  count_step 29267 100 3180 10 count29267
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29467 : Nat.count Nat.Prime 29467 = 3201 :=
  count_step 29367 100 3190 11 count29367
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29501 : Nat.count Nat.Prime 29501 = 3203 :=
  count_step 29467 34 3201 2 count29467
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29601 : Nat.count Nat.Prime 29601 = 3213 :=
  count_step 29501 100 3203 10 count29501
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29701 : Nat.count Nat.Prime 29701 = 3221 :=
  count_step 29601 100 3213 8 count29601
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29801 : Nat.count Nat.Prime 29801 = 3228 :=
  count_step 29701 100 3221 7 count29701
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count29901 : Nat.count Nat.Prime 29901 = 3238 :=
  count_step 29801 100 3228 10 count29801
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30001 : Nat.count Nat.Prime 30001 = 3245 :=
  count_step 29901 100 3238 7 count29901
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30101 : Nat.count Nat.Prime 30101 = 3254 :=
  count_step 30001 100 3245 9 count30001
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30119 : Nat.count Nat.Prime 30119 = 3257 :=
  count_step 30101 18 3254 3 count30101
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30219 : Nat.count Nat.Prime 30219 = 3268 :=
  count_step 30119 100 3257 11 count30119
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30259 : Nat.count Nat.Prime 30259 = 3271 :=
  count_step 30219 40 3268 3 count30219
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30359 : Nat.count Nat.Prime 30359 = 3281 :=
  count_step 30259 100 3271 10 count30259
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30459 : Nat.count Nat.Prime 30459 = 3288 :=
  count_step 30359 100 3281 7 count30359
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30559 : Nat.count Nat.Prime 30559 = 3299 :=
  count_step 30459 100 3288 11 count30459
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30659 : Nat.count Nat.Prime 30659 = 3306 :=
  count_step 30559 100 3299 7 count30559
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30759 : Nat.count Nat.Prime 30759 = 3316 :=
  count_step 30659 100 3306 10 count30659
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30859 : Nat.count Nat.Prime 30859 = 3327 :=
  count_step 30759 100 3316 11 count30759
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30871 : Nat.count Nat.Prime 30871 = 3329 :=
  count_step 30859 12 3327 2 count30859
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count30971 : Nat.count Nat.Prime 30971 = 3337 :=
  count_step 30871 100 3329 8 count30871
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31071 : Nat.count Nat.Prime 31071 = 3347 :=
  count_step 30971 100 3337 10 count30971
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31171 : Nat.count Nat.Prime 31171 = 3357 :=
  count_step 31071 100 3347 10 count31071
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31183 : Nat.count Nat.Prime 31183 = 3359 :=
  count_step 31171 12 3357 2 count31171
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31283 : Nat.count Nat.Prime 31283 = 3373 :=
  count_step 31183 100 3359 14 count31183
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31383 : Nat.count Nat.Prime 31383 = 3381 :=
  count_step 31283 100 3373 8 count31283
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31483 : Nat.count Nat.Prime 31483 = 3388 :=
  count_step 31383 100 3381 7 count31383
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31583 : Nat.count Nat.Prime 31583 = 3398 :=
  count_step 31483 100 3388 10 count31483
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31683 : Nat.count Nat.Prime 31683 = 3407 :=
  count_step 31583 100 3398 9 count31583
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31687 : Nat.count Nat.Prime 31687 = 3407 :=
  count_step 31683 4 3407 0 count31683
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31787 : Nat.count Nat.Prime 31787 = 3417 :=
  count_step 31687 100 3407 10 count31687
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31887 : Nat.count Nat.Prime 31887 = 3425 :=
  count_step 31787 100 3417 8 count31787
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count31987 : Nat.count Nat.Prime 31987 = 3431 :=
  count_step 31887 100 3425 6 count31887
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32087 : Nat.count Nat.Prime 32087 = 3443 :=
  count_step 31987 100 3431 12 count31987
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32187 : Nat.count Nat.Prime 32187 = 3452 :=
  count_step 32087 100 3443 9 count32087
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32287 : Nat.count Nat.Prime 32287 = 3461 :=
  count_step 32187 100 3452 9 count32187
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32327 : Nat.count Nat.Prime 32327 = 3467 :=
  count_step 32287 40 3461 6 count32287
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32427 : Nat.count Nat.Prime 32427 = 3480 :=
  count_step 32327 100 3467 13 count32327
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32527 : Nat.count Nat.Prime 32527 = 3489 :=
  count_step 32427 100 3480 9 count32427
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32627 : Nat.count Nat.Prime 32627 = 3502 :=
  count_step 32527 100 3489 13 count32527
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32727 : Nat.count Nat.Prime 32727 = 3511 :=
  count_step 32627 100 3502 9 count32627
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32827 : Nat.count Nat.Prime 32827 = 3519 :=
  count_step 32727 100 3511 8 count32727
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32917 : Nat.count Nat.Prime 32917 = 3527 :=
  count_step 32827 90 3519 8 count32827
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count32971 : Nat.count Nat.Prime 32971 = 3533 :=
  count_step 32917 54 3527 6 count32917
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33023 : Nat.count Nat.Prime 33023 = 3539 :=
  count_step 32971 52 3533 6 count32971
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33123 : Nat.count Nat.Prime 33123 = 3551 :=
  count_step 33023 100 3539 12 count33023
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33199 : Nat.count Nat.Prime 33199 = 3557 :=
  count_step 33123 76 3551 6 count33123
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33299 : Nat.count Nat.Prime 33299 = 3564 :=
  count_step 33199 100 3557 7 count33199
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33399 : Nat.count Nat.Prime 33399 = 3576 :=
  count_step 33299 100 3564 12 count33299
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33461 : Nat.count Nat.Prime 33461 = 3581 :=
  count_step 33399 62 3576 5 count33399
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33561 : Nat.count Nat.Prime 33561 = 3591 :=
  count_step 33461 100 3581 10 count33461
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33577 : Nat.count Nat.Prime 33577 = 3593 :=
  count_step 33561 16 3591 2 count33561
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33677 : Nat.count Nat.Prime 33677 = 3607 :=
  count_step 33577 100 3593 14 count33577
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33679 : Nat.count Nat.Prime 33679 = 3607 :=
  count_step 33677 2 3607 0 count33677
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33751 : Nat.count Nat.Prime 33751 = 3613 :=
  count_step 33679 72 3607 6 count33679
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33851 : Nat.count Nat.Prime 33851 = 3624 :=
  count_step 33751 100 3613 11 count33751
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count33951 : Nat.count Nat.Prime 33951 = 3635 :=
  count_step 33851 100 3624 11 count33851
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34051 : Nat.count Nat.Prime 34051 = 3642 :=
  count_step 33951 100 3635 7 count33951
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34151 : Nat.count Nat.Prime 34151 = 3649 :=
  count_step 34051 100 3642 7 count34051
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34251 : Nat.count Nat.Prime 34251 = 3657 :=
  count_step 34151 100 3649 8 count34151
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34351 : Nat.count Nat.Prime 34351 = 3670 :=
  count_step 34251 100 3657 13 count34251
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34361 : Nat.count Nat.Prime 34361 = 3671 :=
  count_step 34351 10 3670 1 count34351
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34461 : Nat.count Nat.Prime 34461 = 3680 :=
  count_step 34361 100 3671 9 count34361
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34561 : Nat.count Nat.Prime 34561 = 3692 :=
  count_step 34461 100 3680 12 count34461
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34661 : Nat.count Nat.Prime 34661 = 3701 :=
  count_step 34561 100 3692 9 count34561
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34761 : Nat.count Nat.Prime 34761 = 3713 :=
  count_step 34661 100 3701 12 count34661
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34861 : Nat.count Nat.Prime 34861 = 3721 :=
  count_step 34761 100 3713 8 count34761
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count34961 : Nat.count Nat.Prime 34961 = 3729 :=
  count_step 34861 100 3721 8 count34861
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35061 : Nat.count Nat.Prime 35061 = 3737 :=
  count_step 34961 100 3729 8 count34961
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35161 : Nat.count Nat.Prime 35161 = 3750 :=
  count_step 35061 100 3737 13 count35061
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35261 : Nat.count Nat.Prime 35261 = 3756 :=
  count_step 35161 100 3750 6 count35161
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35361 : Nat.count Nat.Prime 35361 = 3766 :=
  count_step 35261 100 3756 10 count35261
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35461 : Nat.count Nat.Prime 35461 = 3776 :=
  count_step 35361 100 3766 10 count35361
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35509 : Nat.count Nat.Prime 35509 = 3779 :=
  count_step 35461 48 3776 3 count35461
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35609 : Nat.count Nat.Prime 35609 = 3792 :=
  count_step 35509 100 3779 13 count35509
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35709 : Nat.count Nat.Prime 35709 = 3795 :=
  count_step 35609 100 3792 3 count35609
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35809 : Nat.count Nat.Prime 35809 = 3804 :=
  count_step 35709 100 3795 9 count35709
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count35909 : Nat.count Nat.Prime 35909 = 3814 :=
  count_step 35809 100 3804 10 count35809
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36009 : Nat.count Nat.Prime 36009 = 3825 :=
  count_step 35909 100 3814 11 count35909
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36109 : Nat.count Nat.Prime 36109 = 3835 :=
  count_step 36009 100 3825 10 count36009
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36209 : Nat.count Nat.Prime 36209 = 3842 :=
  count_step 36109 100 3835 7 count36109
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36309 : Nat.count Nat.Prime 36309 = 3853 :=
  count_step 36209 100 3842 11 count36209
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36409 : Nat.count Nat.Prime 36409 = 3861 :=
  count_step 36309 100 3853 8 count36309
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36509 : Nat.count Nat.Prime 36509 = 3870 :=
  count_step 36409 100 3861 9 count36409
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36571 : Nat.count Nat.Prime 36571 = 3877 :=
  count_step 36509 62 3870 7 count36509
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36671 : Nat.count Nat.Prime 36671 = 3886 :=
  count_step 36571 100 3877 9 count36571
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36691 : Nat.count Nat.Prime 36691 = 3889 :=
  count_step 36671 20 3886 3 count36671
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36791 : Nat.count Nat.Prime 36791 = 3901 :=
  count_step 36691 100 3889 12 count36691
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36891 : Nat.count Nat.Prime 36891 = 3911 :=
  count_step 36791 100 3901 10 count36791
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36899 : Nat.count Nat.Prime 36899 = 3911 :=
  count_step 36891 8 3911 0 count36891
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count36931 : Nat.count Nat.Prime 36931 = 3917 :=
  count_step 36899 32 3911 6 count36899
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37031 : Nat.count Nat.Prime 37031 = 3927 :=
  count_step 36931 100 3917 10 count36931
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37131 : Nat.count Nat.Prime 37131 = 3935 :=
  count_step 37031 100 3927 8 count37031
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37231 : Nat.count Nat.Prime 37231 = 3944 :=
  count_step 37131 100 3935 9 count37131
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37277 : Nat.count Nat.Prime 37277 = 3947 :=
  count_step 37231 46 3944 3 count37231
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37377 : Nat.count Nat.Prime 37377 = 3958 :=
  count_step 37277 100 3947 11 count37277
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37477 : Nat.count Nat.Prime 37477 = 3965 :=
  count_step 37377 100 3958 7 count37377
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37577 : Nat.count Nat.Prime 37577 = 3980 :=
  count_step 37477 100 3965 15 count37477
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37677 : Nat.count Nat.Prime 37677 = 3990 :=
  count_step 37577 100 3980 10 count37577
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37777 : Nat.count Nat.Prime 37777 = 3995 :=
  count_step 37677 100 3990 5 count37677
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37861 : Nat.count Nat.Prime 37861 = 4003 :=
  count_step 37777 84 3995 8 count37777
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37897 : Nat.count Nat.Prime 37897 = 4007 :=
  count_step 37861 36 4003 4 count37861
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count37997 : Nat.count Nat.Prime 37997 = 4016 :=
  count_step 37897 100 4007 9 count37897
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38097 : Nat.count Nat.Prime 38097 = 4023 :=
  count_step 37997 100 4016 7 count37997
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38197 : Nat.count Nat.Prime 38197 = 4031 :=
  count_step 38097 100 4023 8 count38097
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38297 : Nat.count Nat.Prime 38297 = 4041 :=
  count_step 38197 100 4031 10 count38197
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38397 : Nat.count Nat.Prime 38397 = 4052 :=
  count_step 38297 100 4041 11 count38297
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38461 : Nat.count Nat.Prime 38461 = 4057 :=
  count_step 38397 64 4052 5 count38397
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38561 : Nat.count Nat.Prime 38561 = 4061 :=
  count_step 38461 100 4057 4 count38461
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38661 : Nat.count Nat.Prime 38661 = 4072 :=
  count_step 38561 100 4061 11 count38561
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38761 : Nat.count Nat.Prime 38761 = 4085 :=
  count_step 38661 100 4072 13 count38661
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38839 : Nat.count Nat.Prime 38839 = 4091 :=
  count_step 38761 78 4085 6 count38761
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count38939 : Nat.count Nat.Prime 38939 = 4102 :=
  count_step 38839 100 4091 11 count38839
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39039 : Nat.count Nat.Prime 39039 = 4109 :=
  count_step 38939 100 4102 7 count38939
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39139 : Nat.count Nat.Prime 39139 = 4120 :=
  count_step 39039 100 4109 11 count39039
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39209 : Nat.count Nat.Prime 39209 = 4127 :=
  count_step 39139 70 4120 7 count39139
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39241 : Nat.count Nat.Prime 39241 = 4133 :=
  count_step 39209 32 4127 6 count39209
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39341 : Nat.count Nat.Prime 39341 = 4140 :=
  count_step 39241 100 4133 7 count39241
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39441 : Nat.count Nat.Prime 39441 = 4151 :=
  count_step 39341 100 4140 11 count39341
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39511 : Nat.count Nat.Prime 39511 = 4157 :=
  count_step 39441 70 4151 6 count39441
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39541 : Nat.count Nat.Prime 39541 = 4159 :=
  count_step 39511 30 4157 2 count39511
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39641 : Nat.count Nat.Prime 39641 = 4168 :=
  count_step 39541 100 4159 9 count39541
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39741 : Nat.count Nat.Prime 39741 = 4177 :=
  count_step 39641 100 4168 9 count39641
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39841 : Nat.count Nat.Prime 39841 = 4187 :=
  count_step 39741 100 4177 10 count39741
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count39941 : Nat.count Nat.Prime 39941 = 4198 :=
  count_step 39841 100 4187 11 count39841
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40041 : Nat.count Nat.Prime 40041 = 4208 :=
  count_step 39941 100 4198 10 count39941
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40141 : Nat.count Nat.Prime 40141 = 4216 :=
  count_step 40041 100 4208 8 count40041
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40241 : Nat.count Nat.Prime 40241 = 4226 :=
  count_step 40141 100 4216 10 count40141
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40341 : Nat.count Nat.Prime 40341 = 4231 :=
  count_step 40241 100 4226 5 count40241
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40441 : Nat.count Nat.Prime 40441 = 4240 :=
  count_step 40341 100 4231 9 count40341
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40471 : Nat.count Nat.Prime 40471 = 4241 :=
  count_step 40441 30 4240 1 count40441
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40571 : Nat.count Nat.Prime 40571 = 4252 :=
  count_step 40471 100 4241 11 count40471
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40671 : Nat.count Nat.Prime 40671 = 4260 :=
  count_step 40571 100 4252 8 count40571
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40771 : Nat.count Nat.Prime 40771 = 4268 :=
  count_step 40671 100 4260 8 count40671
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40813 : Nat.count Nat.Prime 40813 = 4271 :=
  count_step 40771 42 4268 3 count40771
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count40913 : Nat.count Nat.Prime 40913 = 4284 :=
  count_step 40813 100 4271 13 count40813
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41013 : Nat.count Nat.Prime 41013 = 4292 :=
  count_step 40913 100 4284 8 count40913
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41113 : Nat.count Nat.Prime 41113 = 4300 :=
  count_step 41013 100 4292 8 count41013
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41213 : Nat.count Nat.Prime 41213 = 4313 :=
  count_step 41113 100 4300 13 count41113
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41313 : Nat.count Nat.Prime 41313 = 4324 :=
  count_step 41213 100 4313 11 count41213
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41413 : Nat.count Nat.Prime 41413 = 4333 :=
  count_step 41313 100 4324 9 count41313
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41513 : Nat.count Nat.Prime 41513 = 4340 :=
  count_step 41413 100 4333 7 count41413
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41603 : Nat.count Nat.Prime 41603 = 4349 :=
  count_step 41513 90 4340 9 count41513
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41703 : Nat.count Nat.Prime 41703 = 4362 :=
  count_step 41603 100 4349 13 count41603
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41803 : Nat.count Nat.Prime 41803 = 4370 :=
  count_step 41703 100 4362 8 count41703
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41903 : Nat.count Nat.Prime 41903 = 4380 :=
  count_step 41803 100 4370 10 count41803
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count41999 : Nat.count Nat.Prime 41999 = 4391 :=
  count_step 41903 96 4380 11 count41903
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42061 : Nat.count Nat.Prime 42061 = 4397 :=
  count_step 41999 62 4391 6 count41999
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42161 : Nat.count Nat.Prime 42161 = 4406 :=
  count_step 42061 100 4397 9 count42061
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42261 : Nat.count Nat.Prime 42261 = 4418 :=
  count_step 42161 100 4406 12 count42161
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42361 : Nat.count Nat.Prime 42361 = 4428 :=
  count_step 42261 100 4418 10 count42261
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42461 : Nat.count Nat.Prime 42461 = 4440 :=
  count_step 42361 100 4428 12 count42361
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42561 : Nat.count Nat.Prime 42561 = 4450 :=
  count_step 42461 100 4440 10 count42461
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42571 : Nat.count Nat.Prime 42571 = 4451 :=
  count_step 42561 10 4450 1 count42561
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42671 : Nat.count Nat.Prime 42671 = 4459 :=
  count_step 42571 100 4451 8 count42571
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42701 : Nat.count Nat.Prime 42701 = 4463 :=
  count_step 42671 30 4459 4 count42671
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42801 : Nat.count Nat.Prime 42801 = 4476 :=
  count_step 42701 100 4463 13 count42701
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count42901 : Nat.count Nat.Prime 42901 = 4484 :=
  count_step 42801 100 4476 8 count42801
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43001 : Nat.count Nat.Prime 43001 = 4494 :=
  count_step 42901 100 4484 10 count42901
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43101 : Nat.count Nat.Prime 43101 = 4503 :=
  count_step 43001 100 4494 9 count43001
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43201 : Nat.count Nat.Prime 43201 = 4510 :=
  count_step 43101 100 4503 7 count43101
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43237 : Nat.count Nat.Prime 43237 = 4513 :=
  count_step 43201 36 4510 3 count43201
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43337 : Nat.count Nat.Prime 43337 = 4522 :=
  count_step 43237 100 4513 9 count43237
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43437 : Nat.count Nat.Prime 43437 = 4528 :=
  count_step 43337 100 4522 6 count43337
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43537 : Nat.count Nat.Prime 43537 = 4535 :=
  count_step 43437 100 4528 7 count43437
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43637 : Nat.count Nat.Prime 43637 = 4547 :=
  count_step 43537 100 4535 12 count43537
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43737 : Nat.count Nat.Prime 43737 = 4555 :=
  count_step 43637 100 4547 8 count43637
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43789 : Nat.count Nat.Prime 43789 = 4561 :=
  count_step 43737 52 4555 6 count43737
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43889 : Nat.count Nat.Prime 43889 = 4566 :=
  count_step 43789 100 4561 5 count43789
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count43989 : Nat.count Nat.Prime 43989 = 4577 :=
  count_step 43889 100 4566 11 count43889
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44089 : Nat.count Nat.Prime 44089 = 4588 :=
  count_step 43989 100 4577 11 count43989
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44189 : Nat.count Nat.Prime 44189 = 4598 :=
  count_step 44089 100 4588 10 count44089
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44289 : Nat.count Nat.Prime 44289 = 4611 :=
  count_step 44189 100 4598 13 count44189
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44389 : Nat.count Nat.Prime 44389 = 4617 :=
  count_step 44289 100 4611 6 count44289
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44489 : Nat.count Nat.Prime 44489 = 4622 :=
  count_step 44389 100 4617 5 count44389
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44589 : Nat.count Nat.Prime 44589 = 4635 :=
  count_step 44489 100 4622 13 count44489
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44689 : Nat.count Nat.Prime 44689 = 4645 :=
  count_step 44589 100 4635 10 count44589
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44789 : Nat.count Nat.Prime 44789 = 4654 :=
  count_step 44689 100 4645 9 count44689
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44889 : Nat.count Nat.Prime 44889 = 4664 :=
  count_step 44789 100 4654 10 count44789
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count44989 : Nat.count Nat.Prime 44989 = 4675 :=
  count_step 44889 100 4664 11 count44889
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45089 : Nat.count Nat.Prime 45089 = 4681 :=
  count_step 44989 100 4675 6 count44989
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45189 : Nat.count Nat.Prime 45189 = 4690 :=
  count_step 45089 100 4681 9 count45089
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45289 : Nat.count Nat.Prime 45289 = 4697 :=
  count_step 45189 100 4690 7 count45189
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45389 : Nat.count Nat.Prime 45389 = 4708 :=
  count_step 45289 100 4697 11 count45289
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45489 : Nat.count Nat.Prime 45489 = 4715 :=
  count_step 45389 100 4708 7 count45389
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45589 : Nat.count Nat.Prime 45589 = 4725 :=
  count_step 45489 100 4715 10 count45489
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45689 : Nat.count Nat.Prime 45689 = 4734 :=
  count_step 45589 100 4725 9 count45589
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45789 : Nat.count Nat.Prime 45789 = 4743 :=
  count_step 45689 100 4734 9 count45689
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45889 : Nat.count Nat.Prime 45889 = 4753 :=
  count_step 45789 100 4743 10 count45789
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count45989 : Nat.count Nat.Prime 45989 = 4760 :=
  count_step 45889 100 4753 7 count45889
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46089 : Nat.count Nat.Prime 46089 = 4767 :=
  count_step 45989 100 4760 7 count45989
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46189 : Nat.count Nat.Prime 46189 = 4779 :=
  count_step 46089 100 4767 12 count46089
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46289 : Nat.count Nat.Prime 46289 = 4787 :=
  count_step 46189 100 4779 8 count46189
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46389 : Nat.count Nat.Prime 46389 = 4795 :=
  count_step 46289 100 4787 8 count46289
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46489 : Nat.count Nat.Prime 46489 = 4804 :=
  count_step 46389 100 4795 9 count46389
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46589 : Nat.count Nat.Prime 46589 = 4813 :=
  count_step 46489 100 4804 9 count46489
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46689 : Nat.count Nat.Prime 46689 = 4825 :=
  count_step 46589 100 4813 12 count46589
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46789 : Nat.count Nat.Prime 46789 = 4834 :=
  count_step 46689 100 4825 9 count46689
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46889 : Nat.count Nat.Prime 46889 = 4844 :=
  count_step 46789 100 4834 10 count46789
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count46989 : Nat.count Nat.Prime 46989 = 4849 :=
  count_step 46889 100 4844 5 count46889
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count47089 : Nat.count Nat.Prime 47089 = 4857 :=
  count_step 46989 100 4849 8 count46989
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count47189 : Nat.count Nat.Prime 47189 = 4867 :=
  count_step 47089 100 4857 10 count47089
    (by norm_num [Nat.count, List.range_succ])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem count47251 : Nat.count Nat.Prime 47251 = 4871 :=
  count_step 47189 62 4867 4 count47189
    (by norm_num [Nat.count, List.range_succ])

private theorem nth_from_count (n i : ℕ) (hp : n.Prime)
    (hc : Nat.count Nat.Prime n = i) : Nat.nth Nat.Prime i = n := by
  rw [← hc]
  exact Nat.nth_count hp

private theorem nth0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_from_count 2 0 (by norm_num) count2

private theorem nth2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_from_count 5 2 (by norm_num) count5

private theorem nth3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_from_count 7 3 (by norm_num) count7

private theorem nth4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_from_count 11 4 (by norm_num) count11

private theorem nth5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_from_count 13 5 (by norm_num) count13

private theorem nth6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_from_count 17 6 (by norm_num) count17

private theorem nth7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_from_count 19 7 (by norm_num) count19

private theorem nth8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_from_count 23 8 (by norm_num) count23

private theorem nth9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_from_count 29 9 (by norm_num) count29

private theorem nth10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_from_count 31 10 (by norm_num) count31

private theorem nth11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_from_count 37 11 (by norm_num) count37

private theorem nth12 : Nat.nth Nat.Prime 12 = 41 :=
  nth_from_count 41 12 (by norm_num) count41

private theorem nth13 : Nat.nth Nat.Prime 13 = 43 :=
  nth_from_count 43 13 (by norm_num) count43

private theorem nth14 : Nat.nth Nat.Prime 14 = 47 :=
  nth_from_count 47 14 (by norm_num) count47

private theorem nth15 : Nat.nth Nat.Prime 15 = 53 :=
  nth_from_count 53 15 (by norm_num) count53

private theorem nth16 : Nat.nth Nat.Prime 16 = 59 :=
  nth_from_count 59 16 (by norm_num) count59

private theorem nth17 : Nat.nth Nat.Prime 17 = 61 :=
  nth_from_count 61 17 (by norm_num) count61

private theorem nth18 : Nat.nth Nat.Prime 18 = 67 :=
  nth_from_count 67 18 (by norm_num) count67

private theorem nth19 : Nat.nth Nat.Prime 19 = 71 :=
  nth_from_count 71 19 (by norm_num) count71

private theorem nth20 : Nat.nth Nat.Prime 20 = 73 :=
  nth_from_count 73 20 (by norm_num) count73

private theorem nth21 : Nat.nth Nat.Prime 21 = 79 :=
  nth_from_count 79 21 (by norm_num) count79

private theorem nth22 : Nat.nth Nat.Prime 22 = 83 :=
  nth_from_count 83 22 (by norm_num) count83

private theorem nth23 : Nat.nth Nat.Prime 23 = 89 :=
  nth_from_count 89 23 (by norm_num) count89

private theorem nth24 : Nat.nth Nat.Prime 24 = 97 :=
  nth_from_count 97 24 (by norm_num) count97

private theorem nth25 : Nat.nth Nat.Prime 25 = 101 :=
  nth_from_count 101 25 (by norm_num) count101

private theorem nth26 : Nat.nth Nat.Prime 26 = 103 :=
  nth_from_count 103 26 (by norm_num) count103

private theorem nth27 : Nat.nth Nat.Prime 27 = 107 :=
  nth_from_count 107 27 (by norm_num) count107

private theorem nth28 : Nat.nth Nat.Prime 28 = 109 :=
  nth_from_count 109 28 (by norm_num) count109

private theorem nth29 : Nat.nth Nat.Prime 29 = 113 :=
  nth_from_count 113 29 (by norm_num) count113

private theorem nth30 : Nat.nth Nat.Prime 30 = 127 :=
  nth_from_count 127 30 (by norm_num) count127

private theorem nth31 : Nat.nth Nat.Prime 31 = 131 :=
  nth_from_count 131 31 (by norm_num) count131

private theorem nth32 : Nat.nth Nat.Prime 32 = 137 :=
  nth_from_count 137 32 (by norm_num) count137

private theorem nth33 : Nat.nth Nat.Prime 33 = 139 :=
  nth_from_count 139 33 (by norm_num) count139

private theorem nth34 : Nat.nth Nat.Prime 34 = 149 :=
  nth_from_count 149 34 (by norm_num) count149

private theorem nth35 : Nat.nth Nat.Prime 35 = 151 :=
  nth_from_count 151 35 (by norm_num) count151

private theorem nth36 : Nat.nth Nat.Prime 36 = 157 :=
  nth_from_count 157 36 (by norm_num) count157

private theorem nth37 : Nat.nth Nat.Prime 37 = 163 :=
  nth_from_count 163 37 (by norm_num) count163

private theorem nth38 : Nat.nth Nat.Prime 38 = 167 :=
  nth_from_count 167 38 (by norm_num) count167

private theorem nth39 : Nat.nth Nat.Prime 39 = 173 :=
  nth_from_count 173 39 (by norm_num) count173

private theorem nth40 : Nat.nth Nat.Prime 40 = 179 :=
  nth_from_count 179 40 (by norm_num) count179

private theorem nth41 : Nat.nth Nat.Prime 41 = 181 :=
  nth_from_count 181 41 (by norm_num) count181

private theorem nth42 : Nat.nth Nat.Prime 42 = 191 :=
  nth_from_count 191 42 (by norm_num) count191

private theorem nth43 : Nat.nth Nat.Prime 43 = 193 :=
  nth_from_count 193 43 (by norm_num) count193

private theorem nth44 : Nat.nth Nat.Prime 44 = 197 :=
  nth_from_count 197 44 (by norm_num) count197

private theorem nth45 : Nat.nth Nat.Prime 45 = 199 :=
  nth_from_count 199 45 (by norm_num) count199

private theorem nth46 : Nat.nth Nat.Prime 46 = 211 :=
  nth_from_count 211 46 (by norm_num) count211

private theorem nth47 : Nat.nth Nat.Prime 47 = 223 :=
  nth_from_count 223 47 (by norm_num) count223

private theorem nth48 : Nat.nth Nat.Prime 48 = 227 :=
  nth_from_count 227 48 (by norm_num) count227

private theorem nth49 : Nat.nth Nat.Prime 49 = 229 :=
  nth_from_count 229 49 (by norm_num) count229

private theorem nth50 : Nat.nth Nat.Prime 50 = 233 :=
  nth_from_count 233 50 (by norm_num) count233

private theorem nth51 : Nat.nth Nat.Prime 51 = 239 :=
  nth_from_count 239 51 (by norm_num) count239

private theorem nth52 : Nat.nth Nat.Prime 52 = 241 :=
  nth_from_count 241 52 (by norm_num) count241

private theorem nth53 : Nat.nth Nat.Prime 53 = 251 :=
  nth_from_count 251 53 (by norm_num) count251

private theorem nth54 : Nat.nth Nat.Prime 54 = 257 :=
  nth_from_count 257 54 (by norm_num) count257

private theorem nth55 : Nat.nth Nat.Prime 55 = 263 :=
  nth_from_count 263 55 (by norm_num) count263

private theorem nth56 : Nat.nth Nat.Prime 56 = 269 :=
  nth_from_count 269 56 (by norm_num) count269

private theorem nth57 : Nat.nth Nat.Prime 57 = 271 :=
  nth_from_count 271 57 (by norm_num) count271

private theorem nth58 : Nat.nth Nat.Prime 58 = 277 :=
  nth_from_count 277 58 (by norm_num) count277

private theorem nth59 : Nat.nth Nat.Prime 59 = 281 :=
  nth_from_count 281 59 (by norm_num) count281

private theorem nth60 : Nat.nth Nat.Prime 60 = 283 :=
  nth_from_count 283 60 (by norm_num) count283

private theorem nth61 : Nat.nth Nat.Prime 61 = 293 :=
  nth_from_count 293 61 (by norm_num) count293

private theorem nth62 : Nat.nth Nat.Prime 62 = 307 :=
  nth_from_count 307 62 (by norm_num) count307

private theorem nth63 : Nat.nth Nat.Prime 63 = 311 :=
  nth_from_count 311 63 (by norm_num) count311

private theorem nth64 : Nat.nth Nat.Prime 64 = 313 :=
  nth_from_count 313 64 (by norm_num) count313

private theorem nth65 : Nat.nth Nat.Prime 65 = 317 :=
  nth_from_count 317 65 (by norm_num) count317

private theorem nth66 : Nat.nth Nat.Prime 66 = 331 :=
  nth_from_count 331 66 (by norm_num) count331

private theorem nth67 : Nat.nth Nat.Prime 67 = 337 :=
  nth_from_count 337 67 (by norm_num) count337

private theorem nth68 : Nat.nth Nat.Prime 68 = 347 :=
  nth_from_count 347 68 (by norm_num) count347

private theorem nth69 : Nat.nth Nat.Prime 69 = 349 :=
  nth_from_count 349 69 (by norm_num) count349

private theorem nth70 : Nat.nth Nat.Prime 70 = 353 :=
  nth_from_count 353 70 (by norm_num) count353

private theorem nth71 : Nat.nth Nat.Prime 71 = 359 :=
  nth_from_count 359 71 (by norm_num) count359

private theorem nth72 : Nat.nth Nat.Prime 72 = 367 :=
  nth_from_count 367 72 (by norm_num) count367

private theorem nth73 : Nat.nth Nat.Prime 73 = 373 :=
  nth_from_count 373 73 (by norm_num) count373

private theorem nth74 : Nat.nth Nat.Prime 74 = 379 :=
  nth_from_count 379 74 (by norm_num) count379

private theorem nth75 : Nat.nth Nat.Prime 75 = 383 :=
  nth_from_count 383 75 (by norm_num) count383

private theorem nth76 : Nat.nth Nat.Prime 76 = 389 :=
  nth_from_count 389 76 (by norm_num) count389

private theorem nth77 : Nat.nth Nat.Prime 77 = 397 :=
  nth_from_count 397 77 (by norm_num) count397

private theorem nth78 : Nat.nth Nat.Prime 78 = 401 :=
  nth_from_count 401 78 (by norm_num) count401

private theorem nth79 : Nat.nth Nat.Prime 79 = 409 :=
  nth_from_count 409 79 (by norm_num) count409

private theorem nth80 : Nat.nth Nat.Prime 80 = 419 :=
  nth_from_count 419 80 (by norm_num) count419

private theorem nth81 : Nat.nth Nat.Prime 81 = 421 :=
  nth_from_count 421 81 (by norm_num) count421

private theorem nth82 : Nat.nth Nat.Prime 82 = 431 :=
  nth_from_count 431 82 (by norm_num) count431

private theorem nth83 : Nat.nth Nat.Prime 83 = 433 :=
  nth_from_count 433 83 (by norm_num) count433

private theorem nth84 : Nat.nth Nat.Prime 84 = 439 :=
  nth_from_count 439 84 (by norm_num) count439

private theorem nth85 : Nat.nth Nat.Prime 85 = 443 :=
  nth_from_count 443 85 (by norm_num) count443

private theorem nth86 : Nat.nth Nat.Prime 86 = 449 :=
  nth_from_count 449 86 (by norm_num) count449

private theorem nth87 : Nat.nth Nat.Prime 87 = 457 :=
  nth_from_count 457 87 (by norm_num) count457

private theorem nth88 : Nat.nth Nat.Prime 88 = 461 :=
  nth_from_count 461 88 (by norm_num) count461

private theorem nth89 : Nat.nth Nat.Prime 89 = 463 :=
  nth_from_count 463 89 (by norm_num) count463

private theorem nth90 : Nat.nth Nat.Prime 90 = 467 :=
  nth_from_count 467 90 (by norm_num) count467

private theorem nth91 : Nat.nth Nat.Prime 91 = 479 :=
  nth_from_count 479 91 (by norm_num) count479

private theorem nth92 : Nat.nth Nat.Prime 92 = 487 :=
  nth_from_count 487 92 (by norm_num) count487

private theorem nth93 : Nat.nth Nat.Prime 93 = 491 :=
  nth_from_count 491 93 (by norm_num) count491

private theorem nth94 : Nat.nth Nat.Prime 94 = 499 :=
  nth_from_count 499 94 (by norm_num) count499

private theorem nth95 : Nat.nth Nat.Prime 95 = 503 :=
  nth_from_count 503 95 (by norm_num) count503

private theorem nth96 : Nat.nth Nat.Prime 96 = 509 :=
  nth_from_count 509 96 (by norm_num) count509

private theorem nth97 : Nat.nth Nat.Prime 97 = 521 :=
  nth_from_count 521 97 (by norm_num) count521

private theorem nth98 : Nat.nth Nat.Prime 98 = 523 :=
  nth_from_count 523 98 (by norm_num) count523

private theorem nth99 : Nat.nth Nat.Prime 99 = 541 :=
  nth_from_count 541 99 (by norm_num) count541

private theorem nth100 : Nat.nth Nat.Prime 100 = 547 :=
  nth_from_count 547 100 (by norm_num) count547

private theorem nth101 : Nat.nth Nat.Prime 101 = 557 :=
  nth_from_count 557 101 (by norm_num) count557

private theorem nth102 : Nat.nth Nat.Prime 102 = 563 :=
  nth_from_count 563 102 (by norm_num) count563

private theorem nth103 : Nat.nth Nat.Prime 103 = 569 :=
  nth_from_count 569 103 (by norm_num) count569

private theorem nth104 : Nat.nth Nat.Prime 104 = 571 :=
  nth_from_count 571 104 (by norm_num) count571

private theorem nth105 : Nat.nth Nat.Prime 105 = 577 :=
  nth_from_count 577 105 (by norm_num) count577

private theorem nth106 : Nat.nth Nat.Prime 106 = 587 :=
  nth_from_count 587 106 (by norm_num) count587

private theorem nth107 : Nat.nth Nat.Prime 107 = 593 :=
  nth_from_count 593 107 (by norm_num) count593

private theorem nth108 : Nat.nth Nat.Prime 108 = 599 :=
  nth_from_count 599 108 (by norm_num) count599

private theorem nth109 : Nat.nth Nat.Prime 109 = 601 :=
  nth_from_count 601 109 (by norm_num) count601

private theorem nth110 : Nat.nth Nat.Prime 110 = 607 :=
  nth_from_count 607 110 (by norm_num) count607

private theorem nth111 : Nat.nth Nat.Prime 111 = 613 :=
  nth_from_count 613 111 (by norm_num) count613

private theorem nth112 : Nat.nth Nat.Prime 112 = 617 :=
  nth_from_count 617 112 (by norm_num) count617

private theorem nth113 : Nat.nth Nat.Prime 113 = 619 :=
  nth_from_count 619 113 (by norm_num) count619

private theorem nth114 : Nat.nth Nat.Prime 114 = 631 :=
  nth_from_count 631 114 (by norm_num) count631

private theorem nth115 : Nat.nth Nat.Prime 115 = 641 :=
  nth_from_count 641 115 (by norm_num) count641

private theorem nth116 : Nat.nth Nat.Prime 116 = 643 :=
  nth_from_count 643 116 (by norm_num) count643

private theorem nth117 : Nat.nth Nat.Prime 117 = 647 :=
  nth_from_count 647 117 (by norm_num) count647

private theorem nth118 : Nat.nth Nat.Prime 118 = 653 :=
  nth_from_count 653 118 (by norm_num) count653

private theorem nth120 : Nat.nth Nat.Prime 120 = 661 :=
  nth_from_count 661 120 (by norm_num) count661

private theorem nth121 : Nat.nth Nat.Prime 121 = 673 :=
  nth_from_count 673 121 (by norm_num) count673

private theorem nth122 : Nat.nth Nat.Prime 122 = 677 :=
  nth_from_count 677 122 (by norm_num) count677

private theorem nth123 : Nat.nth Nat.Prime 123 = 683 :=
  nth_from_count 683 123 (by norm_num) count683

private theorem nth124 : Nat.nth Nat.Prime 124 = 691 :=
  nth_from_count 691 124 (by norm_num) count691

private theorem nth125 : Nat.nth Nat.Prime 125 = 701 :=
  nth_from_count 701 125 (by norm_num) count701

private theorem nth127 : Nat.nth Nat.Prime 127 = 719 :=
  nth_from_count 719 127 (by norm_num) count719

private theorem nth128 : Nat.nth Nat.Prime 128 = 727 :=
  nth_from_count 727 128 (by norm_num) count727

private theorem nth129 : Nat.nth Nat.Prime 129 = 733 :=
  nth_from_count 733 129 (by norm_num) count733

private theorem nth130 : Nat.nth Nat.Prime 130 = 739 :=
  nth_from_count 739 130 (by norm_num) count739

private theorem nth131 : Nat.nth Nat.Prime 131 = 743 :=
  nth_from_count 743 131 (by norm_num) count743

private theorem nth132 : Nat.nth Nat.Prime 132 = 751 :=
  nth_from_count 751 132 (by norm_num) count751

private theorem nth133 : Nat.nth Nat.Prime 133 = 757 :=
  nth_from_count 757 133 (by norm_num) count757

private theorem nth135 : Nat.nth Nat.Prime 135 = 769 :=
  nth_from_count 769 135 (by norm_num) count769

private theorem nth136 : Nat.nth Nat.Prime 136 = 773 :=
  nth_from_count 773 136 (by norm_num) count773

private theorem nth137 : Nat.nth Nat.Prime 137 = 787 :=
  nth_from_count 787 137 (by norm_num) count787

private theorem nth141 : Nat.nth Nat.Prime 141 = 821 :=
  nth_from_count 821 141 (by norm_num) count821

private theorem nth143 : Nat.nth Nat.Prime 143 = 827 :=
  nth_from_count 827 143 (by norm_num) count827

private theorem nth146 : Nat.nth Nat.Prime 146 = 853 :=
  nth_from_count 853 146 (by norm_num) count853

private theorem nth147 : Nat.nth Nat.Prime 147 = 857 :=
  nth_from_count 857 147 (by norm_num) count857

private theorem nth149 : Nat.nth Nat.Prime 149 = 863 :=
  nth_from_count 863 149 (by norm_num) count863

private theorem nth152 : Nat.nth Nat.Prime 152 = 883 :=
  nth_from_count 883 152 (by norm_num) count883

private theorem nth153 : Nat.nth Nat.Prime 153 = 887 :=
  nth_from_count 887 153 (by norm_num) count887

private theorem nth155 : Nat.nth Nat.Prime 155 = 911 :=
  nth_from_count 911 155 (by norm_num) count911

private theorem nth158 : Nat.nth Nat.Prime 158 = 937 :=
  nth_from_count 937 158 (by norm_num) count937

private theorem nth159 : Nat.nth Nat.Prime 159 = 941 :=
  nth_from_count 941 159 (by norm_num) count941

private theorem nth160 : Nat.nth Nat.Prime 160 = 947 :=
  nth_from_count 947 160 (by norm_num) count947

private theorem nth161 : Nat.nth Nat.Prime 161 = 953 :=
  nth_from_count 953 161 (by norm_num) count953

private theorem nth163 : Nat.nth Nat.Prime 163 = 971 :=
  nth_from_count 971 163 (by norm_num) count971

private theorem nth166 : Nat.nth Nat.Prime 166 = 991 :=
  nth_from_count 991 166 (by norm_num) count991

private theorem nth167 : Nat.nth Nat.Prime 167 = 997 :=
  nth_from_count 997 167 (by norm_num) count997

private theorem nth168 : Nat.nth Nat.Prime 168 = 1009 :=
  nth_from_count 1009 168 (by norm_num) count1009

private theorem nth172 : Nat.nth Nat.Prime 172 = 1031 :=
  nth_from_count 1031 172 (by norm_num) count1031

private theorem nth173 : Nat.nth Nat.Prime 173 = 1033 :=
  nth_from_count 1033 173 (by norm_num) count1033

private theorem nth176 : Nat.nth Nat.Prime 176 = 1051 :=
  nth_from_count 1051 176 (by norm_num) count1051

private theorem nth179 : Nat.nth Nat.Prime 179 = 1069 :=
  nth_from_count 1069 179 (by norm_num) count1069

private theorem nth187 : Nat.nth Nat.Prime 187 = 1123 :=
  nth_from_count 1123 187 (by norm_num) count1123

private theorem nth188 : Nat.nth Nat.Prime 188 = 1129 :=
  nth_from_count 1129 188 (by norm_num) count1129

private theorem nth191 : Nat.nth Nat.Prime 191 = 1163 :=
  nth_from_count 1163 191 (by norm_num) count1163

private theorem nth196 : Nat.nth Nat.Prime 196 = 1201 :=
  nth_from_count 1201 196 (by norm_num) count1201

private theorem nth197 : Nat.nth Nat.Prime 197 = 1213 :=
  nth_from_count 1213 197 (by norm_num) count1213

private theorem nth200 : Nat.nth Nat.Prime 200 = 1229 :=
  nth_from_count 1229 200 (by norm_num) count1229

private theorem nth203 : Nat.nth Nat.Prime 203 = 1249 :=
  nth_from_count 1249 203 (by norm_num) count1249

private theorem nth224 : Nat.nth Nat.Prime 224 = 1427 :=
  nth_from_count 1427 224 (by norm_num) count1427

private theorem nth227 : Nat.nth Nat.Prime 227 = 1439 :=
  nth_from_count 1439 227 (by norm_num) count1439

private theorem nth230 : Nat.nth Nat.Prime 230 = 1453 :=
  nth_from_count 1453 230 (by norm_num) count1453

private theorem nth241 : Nat.nth Nat.Prime 241 = 1531 :=
  nth_from_count 1531 241 (by norm_num) count1531

private theorem nth263 : Nat.nth Nat.Prime 263 = 1693 :=
  nth_from_count 1693 263 (by norm_num) count1693

private theorem nth277 : Nat.nth Nat.Prime 277 = 1789 :=
  nth_from_count 1789 277 (by norm_num) count1789

private theorem nth281 : Nat.nth Nat.Prime 281 = 1831 :=
  nth_from_count 1831 281 (by norm_num) count1831

private theorem nth293 : Nat.nth Nat.Prime 293 = 1931 :=
  nth_from_count 1931 293 (by norm_num) count1931

private theorem nth307 : Nat.nth Nat.Prime 307 = 2029 :=
  nth_from_count 2029 307 (by norm_num) count2029

private theorem nth347 : Nat.nth Nat.Prime 347 = 2347 :=
  nth_from_count 2347 347 (by norm_num) count2347

private theorem nth353 : Nat.nth Nat.Prime 353 = 2383 :=
  nth_from_count 2383 353 (by norm_num) count2383

private theorem nth359 : Nat.nth Nat.Prime 359 = 2423 :=
  nth_from_count 2423 359 (by norm_num) count2423

private theorem nth379 : Nat.nth Nat.Prime 379 = 2617 :=
  nth_from_count 2617 379 (by norm_num) count2617

private theorem nth383 : Nat.nth Nat.Prime 383 = 2657 :=
  nth_from_count 2657 383 (by norm_num) count2657

private theorem nth389 : Nat.nth Nat.Prime 389 = 2687 :=
  nth_from_count 2687 389 (by norm_num) count2687

private theorem nth401 : Nat.nth Nat.Prime 401 = 2753 :=
  nth_from_count 2753 401 (by norm_num) count2753

private theorem nth431 : Nat.nth Nat.Prime 431 = 3011 :=
  nth_from_count 3011 431 (by norm_num) count3011

private theorem nth449 : Nat.nth Nat.Prime 449 = 3181 :=
  nth_from_count 3181 449 (by norm_num) count3181

private theorem nth463 : Nat.nth Nat.Prime 463 = 3301 :=
  nth_from_count 3301 463 (by norm_num) count3301

private theorem nth521 : Nat.nth Nat.Prime 521 = 3739 :=
  nth_from_count 3739 521 (by norm_num) count3739

private theorem nth557 : Nat.nth Nat.Prime 557 = 4049 :=
  nth_from_count 4049 557 (by norm_num) count4049

private theorem nth563 : Nat.nth Nat.Prime 563 = 4093 :=
  nth_from_count 4093 563 (by norm_num) count4093

private theorem nth601 : Nat.nth Nat.Prime 601 = 4423 :=
  nth_from_count 4423 601 (by norm_num) count4423

private theorem nth617 : Nat.nth Nat.Prime 617 = 4561 :=
  nth_from_count 4561 617 (by norm_num) count4561

private theorem nth661 : Nat.nth Nat.Prime 661 = 4951 :=
  nth_from_count 4951 661 (by norm_num) count4951

private theorem nth673 : Nat.nth Nat.Prime 673 = 5023 :=
  nth_from_count 5023 673 (by norm_num) count5023

private theorem nth719 : Nat.nth Nat.Prime 719 = 5443 :=
  nth_from_count 5443 719 (by norm_num) count5443

private theorem nth743 : Nat.nth Nat.Prime 743 = 5653 :=
  nth_from_count 5653 743 (by norm_num) count5653

private theorem nth757 : Nat.nth Nat.Prime 757 = 5779 :=
  nth_from_count 5779 757 (by norm_num) count5779

private theorem nth769 : Nat.nth Nat.Prime 769 = 5857 :=
  nth_from_count 5857 769 (by norm_num) count5857

private theorem nth797 : Nat.nth Nat.Prime 797 = 6121 :=
  nth_from_count 6121 797 (by norm_num) count6121

private theorem nth827 : Nat.nth Nat.Prime 827 = 6359 :=
  nth_from_count 6359 827 (by norm_num) count6359

private theorem nth857 : Nat.nth Nat.Prime 857 = 6659 :=
  nth_from_count 6659 857 (by norm_num) count6659

private theorem nth859 : Nat.nth Nat.Prime 859 = 6673 :=
  nth_from_count 6673 859 (by norm_num) count6673

private theorem nth919 : Nat.nth Nat.Prime 919 = 7207 :=
  nth_from_count 7207 919 (by norm_num) count7207

private theorem nth929 : Nat.nth Nat.Prime 929 = 7297 :=
  nth_from_count 7297 929 (by norm_num) count7297

private theorem nth941 : Nat.nth Nat.Prime 941 = 7433 :=
  nth_from_count 7433 941 (by norm_num) count7433

private theorem nth967 : Nat.nth Nat.Prime 967 = 7621 :=
  nth_from_count 7621 967 (by norm_num) count7621

private theorem nth1061 : Nat.nth Nat.Prime 1061 = 8521 :=
  nth_from_count 8521 1061 (by norm_num) count8521

private theorem nth1087 : Nat.nth Nat.Prime 1087 = 8731 :=
  nth_from_count 8731 1087 (by norm_num) count8731

private theorem nth1103 : Nat.nth Nat.Prime 1103 = 8861 :=
  nth_from_count 8861 1103 (by norm_num) count8861

private theorem nth1117 : Nat.nth Nat.Prime 1117 = 9001 :=
  nth_from_count 9001 1117 (by norm_num) count9001

private theorem nth1123 : Nat.nth Nat.Prime 1123 = 9043 :=
  nth_from_count 9043 1123 (by norm_num) count9043

private theorem nth1171 : Nat.nth Nat.Prime 1171 = 9463 :=
  nth_from_count 9463 1171 (by norm_num) count9463

private theorem nth1259 : Nat.nth Nat.Prime 1259 = 10271 :=
  nth_from_count 10271 1259 (by norm_num) count10271

private theorem nth1289 : Nat.nth Nat.Prime 1289 = 10567 :=
  nth_from_count 10567 1289 (by norm_num) count10567

private theorem nth1297 : Nat.nth Nat.Prime 1297 = 10639 :=
  nth_from_count 10639 1297 (by norm_num) count10639

private theorem nth1307 : Nat.nth Nat.Prime 1307 = 10729 :=
  nth_from_count 10729 1307 (by norm_num) count10729

private theorem nth1319 : Nat.nth Nat.Prime 1319 = 10859 :=
  nth_from_count 10859 1319 (by norm_num) count10859

private theorem nth1367 : Nat.nth Nat.Prime 1367 = 11317 :=
  nth_from_count 11317 1367 (by norm_num) count11317

private theorem nth1373 : Nat.nth Nat.Prime 1373 = 11383 :=
  nth_from_count 11383 1373 (by norm_num) count11383

private theorem nth1423 : Nat.nth Nat.Prime 1423 = 11887 :=
  nth_from_count 11887 1423 (by norm_num) count11887

private theorem nth1451 : Nat.nth Nat.Prime 1451 = 12119 :=
  nth_from_count 12119 1451 (by norm_num) count12119

private theorem nth1483 : Nat.nth Nat.Prime 1483 = 12433 :=
  nth_from_count 12433 1483 (by norm_num) count12433

private theorem nth1523 : Nat.nth Nat.Prime 1523 = 12781 :=
  nth_from_count 12781 1523 (by norm_num) count12781

private theorem nth1531 : Nat.nth Nat.Prime 1531 = 12853 :=
  nth_from_count 12853 1531 (by norm_num) count12853

private theorem nth1543 : Nat.nth Nat.Prime 1543 = 12967 :=
  nth_from_count 12967 1543 (by norm_num) count12967

private theorem nth1553 : Nat.nth Nat.Prime 1553 = 13043 :=
  nth_from_count 13043 1553 (by norm_num) count13043

private theorem nth1559 : Nat.nth Nat.Prime 1559 = 13109 :=
  nth_from_count 13109 1559 (by norm_num) count13109

private theorem nth1663 : Nat.nth Nat.Prime 1663 = 14143 :=
  nth_from_count 14143 1663 (by norm_num) count14143

private theorem nth1669 : Nat.nth Nat.Prime 1669 = 14197 :=
  nth_from_count 14197 1669 (by norm_num) count14197

private theorem nth1697 : Nat.nth Nat.Prime 1697 = 14489 :=
  nth_from_count 14489 1697 (by norm_num) count14489

private theorem nth1723 : Nat.nth Nat.Prime 1723 = 14731 :=
  nth_from_count 14731 1723 (by norm_num) count14731

private theorem nth1733 : Nat.nth Nat.Prime 1733 = 14797 :=
  nth_from_count 14797 1733 (by norm_num) count14797

private theorem nth1741 : Nat.nth Nat.Prime 1741 = 14869 :=
  nth_from_count 14869 1741 (by norm_num) count14869

private theorem nth1753 : Nat.nth Nat.Prime 1753 = 14983 :=
  nth_from_count 14983 1753 (by norm_num) count14983

private theorem nth1759 : Nat.nth Nat.Prime 1759 = 15073 :=
  nth_from_count 15073 1759 (by norm_num) count15073

private theorem nth1847 : Nat.nth Nat.Prime 1847 = 15859 :=
  nth_from_count 15859 1847 (by norm_num) count15859

private theorem nth1879 : Nat.nth Nat.Prime 1879 = 16183 :=
  nth_from_count 16183 1879 (by norm_num) count16183

private theorem nth1931 : Nat.nth Nat.Prime 1931 = 16699 :=
  nth_from_count 16699 1931 (by norm_num) count16699

private theorem nth1973 : Nat.nth Nat.Prime 1973 = 17123 :=
  nth_from_count 17123 1973 (by norm_num) count17123

private theorem nth2027 : Nat.nth Nat.Prime 2027 = 17657 :=
  nth_from_count 17657 2027 (by norm_num) count17657

private theorem nth2081 : Nat.nth Nat.Prime 2081 = 18169 :=
  nth_from_count 18169 2081 (by norm_num) count18169

private theorem nth2141 : Nat.nth Nat.Prime 2141 = 18773 :=
  nth_from_count 18773 2141 (by norm_num) count18773

private theorem nth2143 : Nat.nth Nat.Prime 2143 = 18793 :=
  nth_from_count 18793 2143 (by norm_num) count18793

private theorem nth2213 : Nat.nth Nat.Prime 2213 = 19507 :=
  nth_from_count 19507 2213 (by norm_num) count19507

private theorem nth2243 : Nat.nth Nat.Prime 2243 = 19841 :=
  nth_from_count 19841 2243 (by norm_num) count19841

private theorem nth2267 : Nat.nth Nat.Prime 2267 = 20051 :=
  nth_from_count 20051 2267 (by norm_num) count20051

private theorem nth2273 : Nat.nth Nat.Prime 2273 = 20113 :=
  nth_from_count 20113 2273 (by norm_num) count20113

private theorem nth2281 : Nat.nth Nat.Prime 2281 = 20173 :=
  nth_from_count 20173 2281 (by norm_num) count20173

private theorem nth2297 : Nat.nth Nat.Prime 2297 = 20347 :=
  nth_from_count 20347 2297 (by norm_num) count20347

private theorem nth2309 : Nat.nth Nat.Prime 2309 = 20443 :=
  nth_from_count 20443 2309 (by norm_num) count20443

private theorem nth2333 : Nat.nth Nat.Prime 2333 = 20731 :=
  nth_from_count 20731 2333 (by norm_num) count20731

private theorem nth2411 : Nat.nth Nat.Prime 2411 = 21499 :=
  nth_from_count 21499 2411 (by norm_num) count21499

private theorem nth2417 : Nat.nth Nat.Prime 2417 = 21557 :=
  nth_from_count 21557 2417 (by norm_num) count21557

private theorem nth2447 : Nat.nth Nat.Prime 2447 = 21821 :=
  nth_from_count 21821 2447 (by norm_num) count21821

private theorem nth2459 : Nat.nth Nat.Prime 2459 = 21943 :=
  nth_from_count 21943 2459 (by norm_num) count21943

private theorem nth2707 : Nat.nth Nat.Prime 2707 = 24391 :=
  nth_from_count 24391 2707 (by norm_num) count24391

private theorem nth2729 : Nat.nth Nat.Prime 2729 = 24659 :=
  nth_from_count 24659 2729 (by norm_num) count24659

private theorem nth2741 : Nat.nth Nat.Prime 2741 = 24793 :=
  nth_from_count 24793 2741 (by norm_num) count24793

private theorem nth2777 : Nat.nth Nat.Prime 2777 = 25169 :=
  nth_from_count 25169 2777 (by norm_num) count25169

private theorem nth2819 : Nat.nth Nat.Prime 2819 = 25603 :=
  nth_from_count 25603 2819 (by norm_num) count25603

private theorem nth2833 : Nat.nth Nat.Prime 2833 = 25741 :=
  nth_from_count 25741 2833 (by norm_num) count25741

private theorem nth2843 : Nat.nth Nat.Prime 2843 = 25847 :=
  nth_from_count 25847 2843 (by norm_num) count25847

private theorem nth2957 : Nat.nth Nat.Prime 2957 = 26959 :=
  nth_from_count 26959 2957 (by norm_num) count26959

private theorem nth2969 : Nat.nth Nat.Prime 2969 = 27077 :=
  nth_from_count 27077 2969 (by norm_num) count27077

private theorem nth3011 : Nat.nth Nat.Prime 3011 = 27583 :=
  nth_from_count 27583 3011 (by norm_num) count27583

private theorem nth3019 : Nat.nth Nat.Prime 3019 = 27691 :=
  nth_from_count 27691 3019 (by norm_num) count27691

private theorem nth3041 : Nat.nth Nat.Prime 3041 = 27851 :=
  nth_from_count 27851 3041 (by norm_num) count27851

private theorem nth3109 : Nat.nth Nat.Prime 3109 = 28579 :=
  nth_from_count 28579 3109 (by norm_num) count28579

private theorem nth3169 : Nat.nth Nat.Prime 3169 = 29167 :=
  nth_from_count 29167 3169 (by norm_num) count29167

private theorem nth3203 : Nat.nth Nat.Prime 3203 = 29501 :=
  nth_from_count 29501 3203 (by norm_num) count29501

private theorem nth3257 : Nat.nth Nat.Prime 3257 = 30119 :=
  nth_from_count 30119 3257 (by norm_num) count30119

private theorem nth3271 : Nat.nth Nat.Prime 3271 = 30259 :=
  nth_from_count 30259 3271 (by norm_num) count30259

private theorem nth3299 : Nat.nth Nat.Prime 3299 = 30559 :=
  nth_from_count 30559 3299 (by norm_num) count30559

private theorem nth3329 : Nat.nth Nat.Prime 3329 = 30871 :=
  nth_from_count 30871 3329 (by norm_num) count30871

private theorem nth3359 : Nat.nth Nat.Prime 3359 = 31183 :=
  nth_from_count 31183 3359 (by norm_num) count31183

private theorem nth3407 : Nat.nth Nat.Prime 3407 = 31687 :=
  nth_from_count 31687 3407 (by norm_num) count31687

private theorem nth3467 : Nat.nth Nat.Prime 3467 = 32327 :=
  nth_from_count 32327 3467 (by norm_num) count32327

private theorem nth3527 : Nat.nth Nat.Prime 3527 = 32917 :=
  nth_from_count 32917 3527 (by norm_num) count32917

private theorem nth3533 : Nat.nth Nat.Prime 3533 = 32971 :=
  nth_from_count 32971 3533 (by norm_num) count32971

private theorem nth3539 : Nat.nth Nat.Prime 3539 = 33023 :=
  nth_from_count 33023 3539 (by norm_num) count33023

private theorem nth3557 : Nat.nth Nat.Prime 3557 = 33199 :=
  nth_from_count 33199 3557 (by norm_num) count33199

private theorem nth3581 : Nat.nth Nat.Prime 3581 = 33461 :=
  nth_from_count 33461 3581 (by norm_num) count33461

private theorem nth3593 : Nat.nth Nat.Prime 3593 = 33577 :=
  nth_from_count 33577 3593 (by norm_num) count33577

private theorem nth3607 : Nat.nth Nat.Prime 3607 = 33679 :=
  nth_from_count 33679 3607 (by norm_num) count33679

private theorem nth3613 : Nat.nth Nat.Prime 3613 = 33751 :=
  nth_from_count 33751 3613 (by norm_num) count33751

private theorem nth3671 : Nat.nth Nat.Prime 3671 = 34361 :=
  nth_from_count 34361 3671 (by norm_num) count34361

private theorem nth3779 : Nat.nth Nat.Prime 3779 = 35509 :=
  nth_from_count 35509 3779 (by norm_num) count35509

private theorem nth3877 : Nat.nth Nat.Prime 3877 = 36571 :=
  nth_from_count 36571 3877 (by norm_num) count36571

private theorem nth3889 : Nat.nth Nat.Prime 3889 = 36691 :=
  nth_from_count 36691 3889 (by norm_num) count36691

private theorem nth3911 : Nat.nth Nat.Prime 3911 = 36899 :=
  nth_from_count 36899 3911 (by norm_num) count36899

private theorem nth3917 : Nat.nth Nat.Prime 3917 = 36931 :=
  nth_from_count 36931 3917 (by norm_num) count36931

private theorem nth3947 : Nat.nth Nat.Prime 3947 = 37277 :=
  nth_from_count 37277 3947 (by norm_num) count37277

private theorem nth4003 : Nat.nth Nat.Prime 4003 = 37861 :=
  nth_from_count 37861 4003 (by norm_num) count37861

private theorem nth4007 : Nat.nth Nat.Prime 4007 = 37897 :=
  nth_from_count 37897 4007 (by norm_num) count37897

private theorem nth4057 : Nat.nth Nat.Prime 4057 = 38461 :=
  nth_from_count 38461 4057 (by norm_num) count38461

private theorem nth4091 : Nat.nth Nat.Prime 4091 = 38839 :=
  nth_from_count 38839 4091 (by norm_num) count38839

private theorem nth4127 : Nat.nth Nat.Prime 4127 = 39209 :=
  nth_from_count 39209 4127 (by norm_num) count39209

private theorem nth4133 : Nat.nth Nat.Prime 4133 = 39241 :=
  nth_from_count 39241 4133 (by norm_num) count39241

private theorem nth4157 : Nat.nth Nat.Prime 4157 = 39511 :=
  nth_from_count 39511 4157 (by norm_num) count39511

private theorem nth4159 : Nat.nth Nat.Prime 4159 = 39541 :=
  nth_from_count 39541 4159 (by norm_num) count39541

private theorem nth4241 : Nat.nth Nat.Prime 4241 = 40471 :=
  nth_from_count 40471 4241 (by norm_num) count40471

private theorem nth4271 : Nat.nth Nat.Prime 4271 = 40813 :=
  nth_from_count 40813 4271 (by norm_num) count40813

private theorem nth4349 : Nat.nth Nat.Prime 4349 = 41603 :=
  nth_from_count 41603 4349 (by norm_num) count41603

private theorem nth4391 : Nat.nth Nat.Prime 4391 = 41999 :=
  nth_from_count 41999 4391 (by norm_num) count41999

private theorem nth4397 : Nat.nth Nat.Prime 4397 = 42061 :=
  nth_from_count 42061 4397 (by norm_num) count42061

private theorem nth4451 : Nat.nth Nat.Prime 4451 = 42571 :=
  nth_from_count 42571 4451 (by norm_num) count42571

private theorem nth4463 : Nat.nth Nat.Prime 4463 = 42701 :=
  nth_from_count 42701 4463 (by norm_num) count42701

private theorem nth4513 : Nat.nth Nat.Prime 4513 = 43237 :=
  nth_from_count 43237 4513 (by norm_num) count43237

private theorem nth4561 : Nat.nth Nat.Prime 4561 = 43789 :=
  nth_from_count 43789 4561 (by norm_num) count43789

private theorem nth4871 : Nat.nth Nat.Prime 4871 = 47251 :=
  nth_from_count 47251 4871 (by norm_num) count47251

private theorem special30 :
    Nat.Prime (30 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (30 - 1) - 30) := by
  norm_num [nth29]

private theorem special42 :
    Nat.Prime (42 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (42 - 1) - 42) := by
  norm_num [nth41]

private theorem special44 :
    Nat.Prime (44 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (44 - 1) - 44) := by
  norm_num [nth43]

private theorem special54 :
    Nat.Prime (54 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (54 - 1) - 54) := by
  norm_num [nth53]

private theorem special68 :
    Nat.Prime (68 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (68 - 1) - 68) := by
  norm_num [nth67]

private theorem special84 :
    Nat.Prime (84 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (84 - 1) - 84) := by
  norm_num [nth83]

private theorem special90 :
    Nat.Prime (90 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (90 - 1) - 90) := by
  norm_num [nth89]

private theorem special110 :
    Nat.Prime (110 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (110 - 1) - 110) := by
  norm_num [nth109]

private theorem special168 :
    Nat.Prime (168 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (168 - 1) - 168) := by
  norm_num [nth167]

private theorem special174 :
    Nat.Prime (174 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (174 - 1) - 174) := by
  norm_num [nth173]

private theorem special192 :
    Nat.Prime (192 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (192 - 1) - 192) := by
  norm_num [nth191]

private theorem special242 :
    Nat.Prime (242 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (242 - 1) - 242) := by
  norm_num [nth241]

private theorem special264 :
    Nat.Prime (264 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (264 - 1) - 264) := by
  norm_num [nth263]

private theorem special278 :
    Nat.Prime (278 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (278 - 1) - 278) := by
  norm_num [nth277]

private theorem special282 :
    Nat.Prime (282 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (282 - 1) - 282) := by
  norm_num [nth281]

private theorem special294 :
    Nat.Prime (294 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (294 - 1) - 294) := by
  norm_num [nth293]

private theorem special308 :
    Nat.Prime (308 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (308 - 1) - 308) := by
  norm_num [nth307]

private theorem special348 :
    Nat.Prime (348 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (348 - 1) - 348) := by
  norm_num [nth347]

private theorem special354 :
    Nat.Prime (354 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (354 - 1) - 354) := by
  norm_num [nth353]

private theorem special360 :
    Nat.Prime (360 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (360 - 1) - 360) := by
  norm_num [nth359]

private theorem special380 :
    Nat.Prime (380 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (380 - 1) - 380) := by
  norm_num [nth379]

private theorem special384 :
    Nat.Prime (384 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (384 - 1) - 384) := by
  norm_num [nth383]

private theorem special390 :
    Nat.Prime (390 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (390 - 1) - 390) := by
  norm_num [nth389]

private theorem special402 :
    Nat.Prime (402 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (402 - 1) - 402) := by
  norm_num [nth401]

private theorem special432 :
    Nat.Prime (432 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (432 - 1) - 432) := by
  norm_num [nth431]

private theorem special450 :
    Nat.Prime (450 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (450 - 1) - 450) := by
  norm_num [nth449]

private theorem special464 :
    Nat.Prime (464 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (464 - 1) - 464) := by
  norm_num [nth463]

private theorem special522 :
    Nat.Prime (522 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (522 - 1) - 522) := by
  norm_num [nth521]

private theorem special558 :
    Nat.Prime (558 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (558 - 1) - 558) := by
  norm_num [nth557]

private theorem special564 :
    Nat.Prime (564 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (564 - 1) - 564) := by
  norm_num [nth563]

private theorem special602 :
    Nat.Prime (602 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (602 - 1) - 602) := by
  norm_num [nth601]

private theorem special618 :
    Nat.Prime (618 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (618 - 1) - 618) := by
  norm_num [nth617]

private theorem special662 :
    Nat.Prime (662 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (662 - 1) - 662) := by
  norm_num [nth661]

private theorem special674 :
    Nat.Prime (674 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (674 - 1) - 674) := by
  norm_num [nth673]

private theorem special720 :
    Nat.Prime (720 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (720 - 1) - 720) := by
  norm_num [nth719]

private theorem special744 :
    Nat.Prime (744 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (744 - 1) - 744) := by
  norm_num [nth743]

private theorem special758 :
    Nat.Prime (758 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (758 - 1) - 758) := by
  norm_num [nth757]

private theorem special770 :
    Nat.Prime (770 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (770 - 1) - 770) := by
  norm_num [nth769]

private theorem special798 :
    Nat.Prime (798 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (798 - 1) - 798) := by
  norm_num [nth797]

private theorem special828 :
    Nat.Prime (828 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (828 - 1) - 828) := by
  norm_num [nth827]

private theorem special858 :
    Nat.Prime (858 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (858 - 1) - 858) := by
  norm_num [nth857]

private theorem special860 :
    Nat.Prime (860 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (860 - 1) - 860) := by
  norm_num [nth859]

private theorem special920 :
    Nat.Prime (920 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (920 - 1) - 920) := by
  norm_num [nth919]

private theorem special930 :
    Nat.Prime (930 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (930 - 1) - 930) := by
  norm_num [nth929]

private theorem special942 :
    Nat.Prime (942 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (942 - 1) - 942) := by
  norm_num [nth941]

private theorem special968 :
    Nat.Prime (968 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (968 - 1) - 968) := by
  norm_num [nth967]

private theorem special1062 :
    Nat.Prime (1062 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1062 - 1) - 1062) := by
  norm_num [nth1061]

private theorem special1088 :
    Nat.Prime (1088 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1088 - 1) - 1088) := by
  norm_num [nth1087]

private theorem special1104 :
    Nat.Prime (1104 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1104 - 1) - 1104) := by
  norm_num [nth1103]

private theorem special1118 :
    Nat.Prime (1118 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1118 - 1) - 1118) := by
  norm_num [nth1117]

private theorem special1124 :
    Nat.Prime (1124 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1124 - 1) - 1124) := by
  norm_num [nth1123]

private theorem special1172 :
    Nat.Prime (1172 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1172 - 1) - 1172) := by
  norm_num [nth1171]

private theorem special1260 :
    Nat.Prime (1260 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1260 - 1) - 1260) := by
  norm_num [nth1259]

private theorem special1290 :
    Nat.Prime (1290 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1290 - 1) - 1290) := by
  norm_num [nth1289]

private theorem special1298 :
    Nat.Prime (1298 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1298 - 1) - 1298) := by
  norm_num [nth1297]

private theorem special1308 :
    Nat.Prime (1308 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1308 - 1) - 1308) := by
  norm_num [nth1307]

private theorem special1320 :
    Nat.Prime (1320 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1320 - 1) - 1320) := by
  norm_num [nth1319]

private theorem special1368 :
    Nat.Prime (1368 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1368 - 1) - 1368) := by
  norm_num [nth1367]

private theorem special1374 :
    Nat.Prime (1374 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1374 - 1) - 1374) := by
  norm_num [nth1373]

private theorem special1424 :
    Nat.Prime (1424 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1424 - 1) - 1424) := by
  norm_num [nth1423]

private theorem special1452 :
    Nat.Prime (1452 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1452 - 1) - 1452) := by
  norm_num [nth1451]

private theorem special1484 :
    Nat.Prime (1484 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1484 - 1) - 1484) := by
  norm_num [nth1483]

private theorem special1524 :
    Nat.Prime (1524 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1524 - 1) - 1524) := by
  norm_num [nth1523]

private theorem special1532 :
    Nat.Prime (1532 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1532 - 1) - 1532) := by
  norm_num [nth1531]

private theorem special1544 :
    Nat.Prime (1544 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1544 - 1) - 1544) := by
  norm_num [nth1543]

private theorem special1554 :
    Nat.Prime (1554 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1554 - 1) - 1554) := by
  norm_num [nth1553]

private theorem special1560 :
    Nat.Prime (1560 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1560 - 1) - 1560) := by
  norm_num [nth1559]

private theorem special1664 :
    Nat.Prime (1664 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1664 - 1) - 1664) := by
  norm_num [nth1663]

private theorem special1670 :
    Nat.Prime (1670 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1670 - 1) - 1670) := by
  norm_num [nth1669]

private theorem special1698 :
    Nat.Prime (1698 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1698 - 1) - 1698) := by
  norm_num [nth1697]

private theorem special1724 :
    Nat.Prime (1724 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1724 - 1) - 1724) := by
  norm_num [nth1723]

private theorem special1734 :
    Nat.Prime (1734 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1734 - 1) - 1734) := by
  norm_num [nth1733]

private theorem special1742 :
    Nat.Prime (1742 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1742 - 1) - 1742) := by
  norm_num [nth1741]

private theorem special1754 :
    Nat.Prime (1754 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1754 - 1) - 1754) := by
  norm_num [nth1753]

private theorem special1760 :
    Nat.Prime (1760 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1760 - 1) - 1760) := by
  norm_num [nth1759]

private theorem special1848 :
    Nat.Prime (1848 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1848 - 1) - 1848) := by
  norm_num [nth1847]

private theorem special1880 :
    Nat.Prime (1880 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1880 - 1) - 1880) := by
  norm_num [nth1879]

private theorem special1932 :
    Nat.Prime (1932 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1932 - 1) - 1932) := by
  norm_num [nth1931]

private theorem special1974 :
    Nat.Prime (1974 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (1974 - 1) - 1974) := by
  norm_num [nth1973]

private theorem special2028 :
    Nat.Prime (2028 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2028 - 1) - 2028) := by
  norm_num [nth2027]

private theorem special2082 :
    Nat.Prime (2082 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2082 - 1) - 2082) := by
  norm_num [nth2081]

private theorem special2142 :
    Nat.Prime (2142 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2142 - 1) - 2142) := by
  norm_num [nth2141]

private theorem special2144 :
    Nat.Prime (2144 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2144 - 1) - 2144) := by
  norm_num [nth2143]

private theorem special2214 :
    Nat.Prime (2214 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2214 - 1) - 2214) := by
  norm_num [nth2213]

private theorem special2244 :
    Nat.Prime (2244 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2244 - 1) - 2244) := by
  norm_num [nth2243]

private theorem special2268 :
    Nat.Prime (2268 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2268 - 1) - 2268) := by
  norm_num [nth2267]

private theorem special2274 :
    Nat.Prime (2274 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2274 - 1) - 2274) := by
  norm_num [nth2273]

private theorem special2282 :
    Nat.Prime (2282 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2282 - 1) - 2282) := by
  norm_num [nth2281]

private theorem special2298 :
    Nat.Prime (2298 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2298 - 1) - 2298) := by
  norm_num [nth2297]

private theorem special2310 :
    Nat.Prime (2310 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2310 - 1) - 2310) := by
  norm_num [nth2309]

private theorem special2334 :
    Nat.Prime (2334 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2334 - 1) - 2334) := by
  norm_num [nth2333]

private theorem special2412 :
    Nat.Prime (2412 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2412 - 1) - 2412) := by
  norm_num [nth2411]

private theorem special2418 :
    Nat.Prime (2418 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2418 - 1) - 2418) := by
  norm_num [nth2417]

private theorem special2448 :
    Nat.Prime (2448 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2448 - 1) - 2448) := by
  norm_num [nth2447]

private theorem special2460 :
    Nat.Prime (2460 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2460 - 1) - 2460) := by
  norm_num [nth2459]

private theorem special2708 :
    Nat.Prime (2708 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2708 - 1) - 2708) := by
  norm_num [nth2707]

private theorem special2730 :
    Nat.Prime (2730 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2730 - 1) - 2730) := by
  norm_num [nth2729]

private theorem special2742 :
    Nat.Prime (2742 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2742 - 1) - 2742) := by
  norm_num [nth2741]

private theorem special2778 :
    Nat.Prime (2778 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2778 - 1) - 2778) := by
  norm_num [nth2777]

private theorem special2820 :
    Nat.Prime (2820 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2820 - 1) - 2820) := by
  norm_num [nth2819]

private theorem special2834 :
    Nat.Prime (2834 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2834 - 1) - 2834) := by
  norm_num [nth2833]

private theorem special2844 :
    Nat.Prime (2844 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2844 - 1) - 2844) := by
  norm_num [nth2843]

private theorem special2958 :
    Nat.Prime (2958 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2958 - 1) - 2958) := by
  norm_num [nth2957]

private theorem special2970 :
    Nat.Prime (2970 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (2970 - 1) - 2970) := by
  norm_num [nth2969]

private theorem special3012 :
    Nat.Prime (3012 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3012 - 1) - 3012) := by
  norm_num [nth3011]

private theorem special3020 :
    Nat.Prime (3020 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3020 - 1) - 3020) := by
  norm_num [nth3019]

private theorem special3042 :
    Nat.Prime (3042 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3042 - 1) - 3042) := by
  norm_num [nth3041]

private theorem special3110 :
    Nat.Prime (3110 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3110 - 1) - 3110) := by
  norm_num [nth3109]

private theorem special3170 :
    Nat.Prime (3170 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3170 - 1) - 3170) := by
  norm_num [nth3169]

private theorem special3204 :
    Nat.Prime (3204 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3204 - 1) - 3204) := by
  norm_num [nth3203]

private theorem special3258 :
    Nat.Prime (3258 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3258 - 1) - 3258) := by
  norm_num [nth3257]

private theorem special3272 :
    Nat.Prime (3272 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3272 - 1) - 3272) := by
  norm_num [nth3271]

private theorem special3300 :
    Nat.Prime (3300 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3300 - 1) - 3300) := by
  norm_num [nth3299]

private theorem special3330 :
    Nat.Prime (3330 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3330 - 1) - 3330) := by
  norm_num [nth3329]

private theorem special3360 :
    Nat.Prime (3360 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3360 - 1) - 3360) := by
  norm_num [nth3359]

private theorem special3408 :
    Nat.Prime (3408 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3408 - 1) - 3408) := by
  norm_num [nth3407]

private theorem special3468 :
    Nat.Prime (3468 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3468 - 1) - 3468) := by
  norm_num [nth3467]

private theorem special3528 :
    Nat.Prime (3528 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3528 - 1) - 3528) := by
  norm_num [nth3527]

private theorem special3534 :
    Nat.Prime (3534 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3534 - 1) - 3534) := by
  norm_num [nth3533]

private theorem special3540 :
    Nat.Prime (3540 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3540 - 1) - 3540) := by
  norm_num [nth3539]

private theorem special3558 :
    Nat.Prime (3558 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3558 - 1) - 3558) := by
  norm_num [nth3557]

private theorem special3582 :
    Nat.Prime (3582 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3582 - 1) - 3582) := by
  norm_num [nth3581]

private theorem special3594 :
    Nat.Prime (3594 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3594 - 1) - 3594) := by
  norm_num [nth3593]

private theorem special3608 :
    Nat.Prime (3608 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3608 - 1) - 3608) := by
  norm_num [nth3607]

private theorem special3614 :
    Nat.Prime (3614 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3614 - 1) - 3614) := by
  norm_num [nth3613]

private theorem special3672 :
    Nat.Prime (3672 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3672 - 1) - 3672) := by
  norm_num [nth3671]

private theorem special3780 :
    Nat.Prime (3780 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3780 - 1) - 3780) := by
  norm_num [nth3779]

private theorem special3878 :
    Nat.Prime (3878 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3878 - 1) - 3878) := by
  norm_num [nth3877]

private theorem special3890 :
    Nat.Prime (3890 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3890 - 1) - 3890) := by
  norm_num [nth3889]

private theorem special3912 :
    Nat.Prime (3912 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3912 - 1) - 3912) := by
  norm_num [nth3911]

private theorem special3918 :
    Nat.Prime (3918 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3918 - 1) - 3918) := by
  norm_num [nth3917]

private theorem special3948 :
    Nat.Prime (3948 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (3948 - 1) - 3948) := by
  norm_num [nth3947]

private theorem special4004 :
    Nat.Prime (4004 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4004 - 1) - 4004) := by
  norm_num [nth4003]

private theorem special4008 :
    Nat.Prime (4008 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4008 - 1) - 4008) := by
  norm_num [nth4007]

private theorem special4058 :
    Nat.Prime (4058 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4058 - 1) - 4058) := by
  norm_num [nth4057]

private theorem special4092 :
    Nat.Prime (4092 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4092 - 1) - 4092) := by
  norm_num [nth4091]

private theorem special4128 :
    Nat.Prime (4128 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4128 - 1) - 4128) := by
  norm_num [nth4127]

private theorem special4134 :
    Nat.Prime (4134 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4134 - 1) - 4134) := by
  norm_num [nth4133]

private theorem special4158 :
    Nat.Prime (4158 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4158 - 1) - 4158) := by
  norm_num [nth4157]

private theorem special4160 :
    Nat.Prime (4160 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4160 - 1) - 4160) := by
  norm_num [nth4159]

private theorem special4242 :
    Nat.Prime (4242 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4242 - 1) - 4242) := by
  norm_num [nth4241]

private theorem special4272 :
    Nat.Prime (4272 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4272 - 1) - 4272) := by
  norm_num [nth4271]

private theorem special4350 :
    Nat.Prime (4350 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4350 - 1) - 4350) := by
  norm_num [nth4349]

private theorem special4392 :
    Nat.Prime (4392 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4392 - 1) - 4392) := by
  norm_num [nth4391]

private theorem special4398 :
    Nat.Prime (4398 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4398 - 1) - 4398) := by
  norm_num [nth4397]

private theorem special4452 :
    Nat.Prime (4452 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4452 - 1) - 4452) := by
  norm_num [nth4451]

private theorem special4464 :
    Nat.Prime (4464 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4464 - 1) - 4464) := by
  norm_num [nth4463]

private theorem special4514 :
    Nat.Prime (4514 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4514 - 1) - 4514) := by
  norm_num [nth4513]

private theorem special4562 :
    Nat.Prime (4562 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4562 - 1) - 4562) := by
  norm_num [nth4561]

private theorem special4872 :
    Nat.Prime (4872 - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (4872 - 1) - 4872) := by
  norm_num [nth4871]

private def Good (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < n ∧
    let m := k + Nat.nth Nat.Prime (n - k - 1)
    Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

private theorem witness (n k q : ℕ) (hk : 0 < k ∧ k < n)
    (hq : Nat.nth Nat.Prime (n - k - 1) = q)
    (hm : Nat.Prime (k + q - 1) ∧
      Nat.Prime (Nat.nth Nat.Prime (k + q - 1) - (k + q))) : Good n := by
  refine ⟨k, hk.1, hk.2, ?_⟩
  rw [hq]
  exact hm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block00 (n : ℕ) (hl : 22 ≤ n)
    (hu : n ≤ 71) : Good n := by
  interval_cases n
  · exact witness 22 11 31 (by decide) nth10 special42
  · exact witness 23 17 13 (by decide) nth5 special30
  · exact witness 24 19 11 (by decide) nth4 special30
  · exact witness 25 15 29 (by decide) nth9 special44
  · exact witness 26 13 41 (by decide) nth12 special54
  · exact witness 27 23 7 (by decide) nth3 special30
  · exact witness 28 25 5 (by decide) nth2 special30
  · exact witness 29 28 2 (by decide) nth0 special30
  · exact witness 30 21 23 (by decide) nth8 special44
  · exact witness 31 23 19 (by decide) nth7 special42
  · exact witness 32 25 17 (by decide) nth6 special42
  · exact witness 33 25 19 (by decide) nth7 special44
  · exact witness 34 27 17 (by decide) nth6 special44
  · exact witness 35 29 13 (by decide) nth5 special42
  · exact witness 36 31 11 (by decide) nth4 special42
  · exact witness 37 31 13 (by decide) nth5 special44
  · exact witness 38 33 11 (by decide) nth4 special44
  · exact witness 39 35 7 (by decide) nth3 special42
  · exact witness 40 37 5 (by decide) nth2 special42
  · exact witness 41 40 2 (by decide) nth0 special42
  · exact witness 42 39 5 (by decide) nth2 special44
  · exact witness 43 42 2 (by decide) nth0 special44
  · exact witness 44 37 17 (by decide) nth6 special54
  · exact witness 45 21 89 (by decide) nth23 special110
  · exact witness 46 7 167 (by decide) nth38 special174
  · exact witness 47 41 13 (by decide) nth5 special54
  · exact witness 48 43 11 (by decide) nth4 special54
  · exact witness 49 39 29 (by decide) nth9 special68
  · exact witness 50 27 83 (by decide) nth22 special110
  · exact witness 51 47 7 (by decide) nth3 special54
  · exact witness 52 49 5 (by decide) nth2 special54
  · exact witness 53 52 2 (by decide) nth0 special54
  · exact witness 54 45 23 (by decide) nth8 special68
  · exact witness 55 41 43 (by decide) nth13 special84
  · exact witness 56 43 41 (by decide) nth12 special84
  · exact witness 57 49 19 (by decide) nth7 special68
  · exact witness 58 51 17 (by decide) nth6 special68
  · exact witness 59 47 37 (by decide) nth11 special84
  · exact witness 60 25 149 (by decide) nth34 special174
  · exact witness 61 55 13 (by decide) nth5 special68
  · exact witness 62 57 11 (by decide) nth4 special68
  · exact witness 63 29 139 (by decide) nth33 special168
  · exact witness 64 53 31 (by decide) nth10 special84
  · exact witness 65 61 7 (by decide) nth3 special68
  · exact witness 66 63 5 (by decide) nth2 special68
  · exact witness 67 66 2 (by decide) nth0 special68
  · exact witness 68 51 59 (by decide) nth16 special110
  · exact witness 69 37 131 (by decide) nth31 special168
  · exact witness 70 61 23 (by decide) nth8 special84
  · exact witness 71 61 29 (by decide) nth9 special90

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block01 (n : ℕ) (hl : 72 ≤ n)
    (hu : n ≤ 121) : Good n := by
  interval_cases n
  · exact witness 72 41 127 (by decide) nth30 special168
  · exact witness 73 65 19 (by decide) nth7 special84
  · exact witness 74 67 17 (by decide) nth6 special84
  · exact witness 75 43 131 (by decide) nth31 special174
  · exact witness 76 67 23 (by decide) nth8 special90
  · exact witness 77 71 13 (by decide) nth5 special84
  · exact witness 78 73 11 (by decide) nth4 special84
  · exact witness 79 71 19 (by decide) nth7 special90
  · exact witness 80 73 17 (by decide) nth6 special90
  · exact witness 81 77 7 (by decide) nth3 special84
  · exact witness 82 79 5 (by decide) nth2 special84
  · exact witness 83 82 2 (by decide) nth0 special84
  · exact witness 84 79 11 (by decide) nth4 special90
  · exact witness 85 73 37 (by decide) nth11 special110
  · exact witness 86 37 227 (by decide) nth48 special264
  · exact witness 87 83 7 (by decide) nth3 special90
  · exact witness 88 85 5 (by decide) nth2 special90
  · exact witness 89 88 2 (by decide) nth0 special90
  · exact witness 90 79 31 (by decide) nth10 special110
  · exact witness 91 81 29 (by decide) nth9 special110
  · exact witness 92 65 103 (by decide) nth26 special168
  · exact witness 93 67 101 (by decide) nth25 special168
  · exact witness 94 65 109 (by decide) nth28 special174
  · exact witness 95 67 107 (by decide) nth27 special174
  · exact witness 96 87 23 (by decide) nth8 special110
  · exact witness 97 43 251 (by decide) nth53 special294
  · exact witness 98 71 103 (by decide) nth26 special174
  · exact witness 99 91 19 (by decide) nth7 special110
  · exact witness 100 93 17 (by decide) nth6 special110
  · exact witness 101 45 263 (by decide) nth55 special308
  · exact witness 102 77 97 (by decide) nth24 special174
  · exact witness 103 97 13 (by decide) nth5 special110
  · exact witness 104 99 11 (by decide) nth4 special110
  · exact witness 105 35 349 (by decide) nth69 special384
  · exact witness 106 53 241 (by decide) nth52 special294
  · exact witness 107 103 7 (by decide) nth3 special110
  · exact witness 108 105 5 (by decide) nth2 special110
  · exact witness 109 108 2 (by decide) nth0 special110
  · exact witness 110 47 307 (by decide) nth62 special354
  · exact witness 111 89 79 (by decide) nth21 special168
  · exact witness 112 83 109 (by decide) nth28 special192
  · exact witness 113 85 107 (by decide) nth27 special192
  · exact witness 114 91 83 (by decide) nth22 special174
  · exact witness 115 71 193 (by decide) nth43 special264
  · exact witness 116 95 73 (by decide) nth20 special168
  · exact witness 117 97 71 (by decide) nth19 special168
  · exact witness 118 71 211 (by decide) nth46 special282
  · exact witness 119 71 223 (by decide) nth47 special294
  · exact witness 120 101 67 (by decide) nth18 special168
  · exact witness 121 69 239 (by decide) nth51 special308

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block02 (n : ℕ) (hl : 122 ≤ n)
    (hu : n ≤ 171) : Good n := by
  interval_cases n
  · exact witness 122 101 73 (by decide) nth20 special174
  · exact witness 123 103 71 (by decide) nth19 special174
  · exact witness 124 55 347 (by decide) nth68 special402
  · exact witness 125 107 61 (by decide) nth17 special168
  · exact witness 126 109 59 (by decide) nth16 special168
  · exact witness 127 103 89 (by decide) nth23 special192
  · exact witness 128 93 149 (by decide) nth34 special242
  · exact witness 129 85 193 (by decide) nth43 special278
  · exact witness 130 87 191 (by decide) nth42 special278
  · exact witness 131 115 53 (by decide) nth15 special168
  · exact witness 132 115 59 (by decide) nth16 special174
  · exact witness 133 89 193 (by decide) nth43 special282
  · exact witness 134 91 191 (by decide) nth42 special282
  · exact witness 135 113 79 (by decide) nth21 special192
  · exact witness 136 121 47 (by decide) nth14 special168
  · exact witness 137 121 53 (by decide) nth15 special174
  · exact witness 138 105 137 (by decide) nth32 special242
  · exact witness 139 125 43 (by decide) nth13 special168
  · exact witness 140 127 41 (by decide) nth12 special168
  · exact witness 141 121 71 (by decide) nth19 special192
  · exact witness 142 127 47 (by decide) nth14 special174
  · exact witness 143 131 37 (by decide) nth11 special168
  · exact witness 144 125 67 (by decide) nth18 special192
  · exact witness 145 131 43 (by decide) nth13 special174
  · exact witness 146 133 41 (by decide) nth12 special174
  · exact witness 147 91 263 (by decide) nth55 special354
  · exact witness 148 137 31 (by decide) nth10 special168
  · exact witness 149 139 29 (by decide) nth9 special168
  · exact witness 150 133 59 (by decide) nth16 special192
  · exact witness 151 97 251 (by decide) nth53 special348
  · exact witness 152 97 257 (by decide) nth54 special354
  · exact witness 153 115 163 (by decide) nth37 special278
  · exact witness 154 145 23 (by decide) nth8 special168
  · exact witness 155 145 29 (by decide) nth9 special174
  · exact witness 156 115 179 (by decide) nth40 special294
  · exact witness 157 149 19 (by decide) nth7 special168
  · exact witness 158 151 17 (by decide) nth6 special168
  · exact witness 159 129 113 (by decide) nth29 special242
  · exact witness 160 151 23 (by decide) nth8 special174
  · exact witness 161 155 13 (by decide) nth5 special168
  · exact witness 162 157 11 (by decide) nth4 special168
  · exact witness 163 155 19 (by decide) nth7 special174
  · exact witness 164 157 17 (by decide) nth6 special174
  · exact witness 165 161 7 (by decide) nth3 special168
  · exact witness 166 163 5 (by decide) nth2 special168
  · exact witness 167 166 2 (by decide) nth0 special168
  · exact witness 168 163 11 (by decide) nth4 special174
  · exact witness 169 131 163 (by decide) nth37 special294
  · exact witness 170 145 97 (by decide) nth24 special242
  · exact witness 171 167 7 (by decide) nth3 special174

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block03 (n : ℕ) (hl : 172 ≤ n)
    (hu : n ≤ 221) : Good n := by
  interval_cases n
  · exact witness 172 169 5 (by decide) nth2 special174
  · exact witness 173 172 2 (by decide) nth0 special174
  · exact witness 174 141 137 (by decide) nth32 special278
  · exact witness 175 135 173 (by decide) nth39 special308
  · exact witness 176 127 227 (by decide) nth48 special354
  · exact witness 177 153 89 (by decide) nth23 special242
  · exact witness 178 169 23 (by decide) nth8 special192
  · exact witness 179 147 131 (by decide) nth31 special278
  · exact witness 180 145 149 (by decide) nth34 special294
  · exact witness 181 173 19 (by decide) nth7 special192
  · exact witness 182 175 17 (by decide) nth6 special192
  · exact witness 183 151 131 (by decide) nth31 special282
  · exact witness 184 155 109 (by decide) nth28 special264
  · exact witness 185 179 13 (by decide) nth5 special192
  · exact witness 186 181 11 (by decide) nth4 special192
  · exact witness 187 133 251 (by decide) nth53 special384
  · exact witness 188 161 103 (by decide) nth26 special264
  · exact witness 189 185 7 (by decide) nth3 special192
  · exact witness 190 187 5 (by decide) nth2 special192
  · exact witness 191 190 2 (by decide) nth0 special192
  · exact witness 192 167 97 (by decide) nth24 special264
  · exact witness 193 157 151 (by decide) nth35 special308
  · exact witness 194 175 67 (by decide) nth18 special242
  · exact witness 195 165 113 (by decide) nth29 special278
  · exact witness 196 151 197 (by decide) nth44 special348
  · exact witness 197 145 239 (by decide) nth51 special384
  · exact witness 198 169 109 (by decide) nth28 special278
  · exact witness 199 181 61 (by decide) nth17 special242
  · exact witness 200 183 59 (by decide) nth16 special242
  · exact witness 201 155 199 (by decide) nth45 special354
  · exact witness 202 175 103 (by decide) nth26 special278
  · exact witness 203 177 101 (by decide) nth25 special278
  · exact witness 204 181 83 (by decide) nth22 special264
  · exact witness 205 189 53 (by decide) nth15 special242
  · exact witness 206 181 97 (by decide) nth24 special278
  · exact witness 207 185 79 (by decide) nth21 special264
  · exact witness 208 163 197 (by decide) nth44 special360
  · exact witness 209 177 131 (by decide) nth31 special308
  · exact witness 210 195 47 (by decide) nth14 special242
  · exact witness 211 181 113 (by decide) nth29 special294
  · exact witness 212 191 73 (by decide) nth20 special264
  · exact witness 213 199 43 (by decide) nth13 special242
  · exact witness 214 201 41 (by decide) nth12 special242
  · exact witness 215 187 107 (by decide) nth27 special294
  · exact witness 216 197 67 (by decide) nth18 special264
  · exact witness 217 205 37 (by decide) nth11 special242
  · exact witness 218 195 83 (by decide) nth22 special278
  · exact witness 219 193 101 (by decide) nth25 special294
  · exact witness 220 181 167 (by decide) nth38 special348
  · exact witness 221 203 61 (by decide) nth17 special264

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block04 (n : ℕ) (hl : 222 ≤ n)
    (hu : n ≤ 271) : Good n := by
  interval_cases n
  · exact witness 222 211 31 (by decide) nth10 special242
  · exact witness 223 213 29 (by decide) nth9 special242
  · exact witness 224 175 227 (by decide) nth48 special402
  · exact witness 225 203 79 (by decide) nth21 special282
  · exact witness 226 205 73 (by decide) nth20 special278
  · exact witness 227 211 53 (by decide) nth15 special264
  · exact witness 228 219 23 (by decide) nth8 special242
  · exact witness 229 205 89 (by decide) nth23 special294
  · exact witness 230 211 67 (by decide) nth18 special278
  · exact witness 231 223 19 (by decide) nth7 special242
  · exact witness 232 225 17 (by decide) nth6 special242
  · exact witness 233 207 101 (by decide) nth25 special308
  · exact witness 234 215 67 (by decide) nth18 special282
  · exact witness 235 229 13 (by decide) nth5 special242
  · exact witness 236 231 11 (by decide) nth4 special242
  · exact witness 237 215 79 (by decide) nth21 special294
  · exact witness 238 193 197 (by decide) nth44 special390
  · exact witness 239 235 7 (by decide) nth3 special242
  · exact witness 240 237 5 (by decide) nth2 special242
  · exact witness 241 240 2 (by decide) nth0 special242
  · exact witness 242 221 73 (by decide) nth20 special294
  · exact witness 243 223 71 (by decide) nth19 special294
  · exact witness 244 233 31 (by decide) nth10 special264
  · exact witness 245 235 29 (by decide) nth9 special264
  · exact witness 246 231 47 (by decide) nth14 special278
  · exact witness 247 207 173 (by decide) nth39 special380
  · exact witness 248 225 83 (by decide) nth22 special308
  · exact witness 249 235 43 (by decide) nth13 special278
  · exact witness 250 241 23 (by decide) nth8 special264
  · exact witness 251 233 61 (by decide) nth17 special294
  · exact witness 252 235 59 (by decide) nth16 special294
  · exact witness 253 245 19 (by decide) nth7 special264
  · exact witness 254 247 17 (by decide) nth6 special264
  · exact witness 255 223 131 (by decide) nth31 special354
  · exact witness 256 235 73 (by decide) nth20 special308
  · exact witness 257 251 13 (by decide) nth5 special264
  · exact witness 258 253 11 (by decide) nth4 special264
  · exact witness 259 249 29 (by decide) nth9 special278
  · exact witness 260 241 67 (by decide) nth18 special308
  · exact witness 261 257 7 (by decide) nth3 special264
  · exact witness 262 259 5 (by decide) nth2 special264
  · exact witness 263 262 2 (by decide) nth0 special264
  · exact witness 264 255 23 (by decide) nth8 special278
  · exact witness 265 251 43 (by decide) nth13 special294
  · exact witness 266 253 41 (by decide) nth12 special294
  · exact witness 267 259 19 (by decide) nth7 special278
  · exact witness 268 261 17 (by decide) nth6 special278
  · exact witness 269 257 37 (by decide) nth11 special294
  · exact witness 270 235 149 (by decide) nth34 special384
  · exact witness 271 265 13 (by decide) nth5 special278

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block05 (n : ℕ) (hl : 272 ≤ n)
    (hu : n ≤ 321) : Good n := by
  interval_cases n
  · exact witness 272 267 11 (by decide) nth4 special278
  · exact witness 273 247 101 (by decide) nth25 special348
  · exact witness 274 263 31 (by decide) nth10 special294
  · exact witness 275 271 7 (by decide) nth3 special278
  · exact witness 276 273 5 (by decide) nth2 special278
  · exact witness 277 276 2 (by decide) nth0 special278
  · exact witness 278 251 103 (by decide) nth26 special354
  · exact witness 279 275 7 (by decide) nth3 special282
  · exact witness 280 277 5 (by decide) nth2 special282
  · exact witness 281 280 2 (by decide) nth0 special282
  · exact witness 282 257 97 (by decide) nth24 special354
  · exact witness 283 275 19 (by decide) nth7 special294
  · exact witness 284 277 17 (by decide) nth6 special294
  · exact witness 285 259 101 (by decide) nth25 special360
  · exact witness 286 253 137 (by decide) nth32 special390
  · exact witness 287 281 13 (by decide) nth5 special294
  · exact witness 288 283 11 (by decide) nth4 special294
  · exact witness 289 279 29 (by decide) nth9 special308
  · exact witness 290 213 389 (by decide) nth76 special602
  · exact witness 291 287 7 (by decide) nth3 special294
  · exact witness 292 289 5 (by decide) nth2 special294
  · exact witness 293 292 2 (by decide) nth0 special294
  · exact witness 294 285 23 (by decide) nth8 special308
  · exact witness 295 271 89 (by decide) nth23 special360
  · exact witness 296 275 73 (by decide) nth20 special348
  · exact witness 297 289 19 (by decide) nth7 special308
  · exact witness 298 291 17 (by decide) nth6 special308
  · exact witness 299 259 173 (by decide) nth39 special432
  · exact witness 300 281 67 (by decide) nth18 special348
  · exact witness 301 295 13 (by decide) nth5 special308
  · exact witness 302 297 11 (by decide) nth4 special308
  · exact witness 303 283 71 (by decide) nth19 special354
  · exact witness 304 277 103 (by decide) nth26 special380
  · exact witness 305 301 7 (by decide) nth3 special308
  · exact witness 306 303 5 (by decide) nth2 special308
  · exact witness 307 306 2 (by decide) nth0 special308
  · exact witness 308 287 73 (by decide) nth20 special360
  · exact witness 309 289 71 (by decide) nth19 special360
  · exact witness 310 281 109 (by decide) nth28 special390
  · exact witness 311 295 53 (by decide) nth15 special348
  · exact witness 312 295 59 (by decide) nth16 special354
  · exact witness 313 247 317 (by decide) nth65 special564
  · exact witness 314 287 103 (by decide) nth26 special390
  · exact witness 315 291 89 (by decide) nth23 special380
  · exact witness 316 301 47 (by decide) nth14 special348
  · exact witness 317 301 53 (by decide) nth15 special354
  · exact witness 318 301 59 (by decide) nth16 special360
  · exact witness 319 305 43 (by decide) nth13 special348
  · exact witness 320 307 41 (by decide) nth12 special348
  · exact witness 321 223 521 (by decide) nth97 special744

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block06 (n : ℕ) (hl : 322 ≤ n)
    (hu : n ≤ 371) : Good n := by
  interval_cases n
  · exact witness 322 307 47 (by decide) nth14 special354
  · exact witness 323 311 37 (by decide) nth11 special348
  · exact witness 324 301 83 (by decide) nth22 special384
  · exact witness 325 311 43 (by decide) nth13 special354
  · exact witness 326 313 41 (by decide) nth12 special354
  · exact witness 327 305 79 (by decide) nth21 special384
  · exact witness 328 317 31 (by decide) nth10 special348
  · exact witness 329 319 29 (by decide) nth9 special348
  · exact witness 330 307 83 (by decide) nth22 special390
  · exact witness 331 317 43 (by decide) nth13 special360
  · exact witness 332 319 41 (by decide) nth12 special360
  · exact witness 333 313 71 (by decide) nth19 special384
  · exact witness 334 325 23 (by decide) nth8 special348
  · exact witness 335 325 29 (by decide) nth9 special354
  · exact witness 336 317 67 (by decide) nth18 special384
  · exact witness 337 329 19 (by decide) nth7 special348
  · exact witness 338 331 17 (by decide) nth6 special348
  · exact witness 339 319 71 (by decide) nth19 special390
  · exact witness 340 331 23 (by decide) nth8 special354
  · exact witness 341 335 13 (by decide) nth5 special348
  · exact witness 342 337 11 (by decide) nth4 special348
  · exact witness 343 335 19 (by decide) nth7 special354
  · exact witness 344 337 17 (by decide) nth6 special354
  · exact witness 345 341 7 (by decide) nth3 special348
  · exact witness 346 343 5 (by decide) nth2 special348
  · exact witness 347 346 2 (by decide) nth0 special348
  · exact witness 348 343 11 (by decide) nth4 special354
  · exact witness 349 341 19 (by decide) nth7 special360
  · exact witness 350 343 17 (by decide) nth6 special360
  · exact witness 351 347 7 (by decide) nth3 special354
  · exact witness 352 349 5 (by decide) nth2 special354
  · exact witness 353 352 2 (by decide) nth0 special354
  · exact witness 354 349 11 (by decide) nth4 special360
  · exact witness 355 343 37 (by decide) nth11 special380
  · exact witness 356 343 41 (by decide) nth12 special384
  · exact witness 357 353 7 (by decide) nth3 special360
  · exact witness 358 355 5 (by decide) nth2 special360
  · exact witness 359 358 2 (by decide) nth0 special360
  · exact witness 360 349 31 (by decide) nth10 special380
  · exact witness 361 351 29 (by decide) nth9 special380
  · exact witness 362 349 41 (by decide) nth12 special390
  · exact witness 363 289 373 (by decide) nth73 special662
  · exact witness 364 353 31 (by decide) nth10 special384
  · exact witness 365 355 29 (by decide) nth9 special384
  · exact witness 366 357 23 (by decide) nth8 special380
  · exact witness 367 343 89 (by decide) nth23 special432
  · exact witness 368 337 127 (by decide) nth30 special464
  · exact witness 369 361 19 (by decide) nth7 special380
  · exact witness 370 363 17 (by decide) nth6 special380
  · exact witness 371 361 29 (by decide) nth9 special390

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block07 (n : ℕ) (hl : 372 ≤ n)
    (hu : n ≤ 421) : Good n := by
  interval_cases n
  · exact witness 372 349 83 (by decide) nth22 special432
  · exact witness 373 367 13 (by decide) nth5 special380
  · exact witness 374 369 11 (by decide) nth4 special380
  · exact witness 375 353 79 (by decide) nth21 special432
  · exact witness 376 367 23 (by decide) nth8 special390
  · exact witness 377 373 7 (by decide) nth3 special380
  · exact witness 378 375 5 (by decide) nth2 special380
  · exact witness 379 378 2 (by decide) nth0 special380
  · exact witness 380 373 17 (by decide) nth6 special390
  · exact witness 381 377 7 (by decide) nth3 special384
  · exact witness 382 379 5 (by decide) nth2 special384
  · exact witness 383 382 2 (by decide) nth0 special384
  · exact witness 384 379 11 (by decide) nth4 special390
  · exact witness 385 361 89 (by decide) nth23 special450
  · exact witness 386 337 227 (by decide) nth48 special564
  · exact witness 387 383 7 (by decide) nth3 special390
  · exact witness 388 385 5 (by decide) nth2 special390
  · exact witness 389 388 2 (by decide) nth0 special390
  · exact witness 390 373 59 (by decide) nth16 special432
  · exact witness 391 383 19 (by decide) nth7 special402
  · exact witness 392 385 17 (by decide) nth6 special402
  · exact witness 393 371 79 (by decide) nth21 special450
  · exact witness 394 355 167 (by decide) nth38 special522
  · exact witness 395 389 13 (by decide) nth5 special402
  · exact witness 396 391 11 (by decide) nth4 special402
  · exact witness 397 359 163 (by decide) nth37 special522
  · exact witness 398 377 73 (by decide) nth20 special450
  · exact witness 399 395 7 (by decide) nth3 special402
  · exact witness 400 397 5 (by decide) nth2 special402
  · exact witness 401 400 2 (by decide) nth0 special402
  · exact witness 402 383 67 (by decide) nth18 special450
  · exact witness 403 389 43 (by decide) nth13 special432
  · exact witness 404 391 41 (by decide) nth12 special432
  · exact witness 405 359 199 (by decide) nth45 special558
  · exact witness 406 361 197 (by decide) nth44 special558
  · exact witness 407 395 37 (by decide) nth11 special432
  · exact witness 408 391 59 (by decide) nth16 special450
  · exact witness 409 365 193 (by decide) nth43 special558
  · exact witness 410 367 191 (by decide) nth42 special558
  · exact witness 411 365 199 (by decide) nth45 special564
  · exact witness 412 401 31 (by decide) nth10 special432
  · exact witness 413 403 29 (by decide) nth9 special432
  · exact witness 414 361 241 (by decide) nth52 special602
  · exact witness 415 371 193 (by decide) nth43 special564
  · exact witness 416 397 67 (by decide) nth18 special464
  · exact witness 417 383 139 (by decide) nth33 special522
  · exact witness 418 409 23 (by decide) nth8 special432
  · exact witness 419 377 181 (by decide) nth41 special558
  · exact witness 420 379 179 (by decide) nth40 special558
  · exact witness 421 413 19 (by decide) nth7 special432

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block08 (n : ℕ) (hl : 422 ≤ n)
    (hu : n ≤ 471) : Good n := by
  interval_cases n
  · exact witness 422 415 17 (by decide) nth6 special432
  · exact witness 423 391 131 (by decide) nth31 special522
  · exact witness 424 375 227 (by decide) nth48 special602
  · exact witness 425 419 13 (by decide) nth5 special432
  · exact witness 426 421 11 (by decide) nth4 special432
  · exact witness 427 411 53 (by decide) nth15 special464
  · exact witness 428 307 661 (by decide) nth120 special968
  · exact witness 429 425 7 (by decide) nth3 special432
  · exact witness 430 427 5 (by decide) nth2 special432
  · exact witness 431 430 2 (by decide) nth0 special432
  · exact witness 432 417 47 (by decide) nth14 special464
  · exact witness 433 395 163 (by decide) nth37 special558
  · exact witness 434 341 487 (by decide) nth92 special828
  · exact witness 435 421 43 (by decide) nth13 special464
  · exact witness 436 427 23 (by decide) nth8 special450
  · exact witness 437 361 383 (by decide) nth75 special744
  · exact witness 438 401 157 (by decide) nth36 special558
  · exact witness 439 431 19 (by decide) nth7 special450
  · exact witness 440 433 17 (by decide) nth6 special450
  · exact witness 441 381 281 (by decide) nth59 special662
  · exact witness 442 413 109 (by decide) nth28 special522
  · exact witness 443 437 13 (by decide) nth5 special450
  · exact witness 444 439 11 (by decide) nth4 special450
  · exact witness 445 435 29 (by decide) nth9 special464
  · exact witness 446 419 103 (by decide) nth26 special522
  · exact witness 447 443 7 (by decide) nth3 special450
  · exact witness 448 445 5 (by decide) nth2 special450
  · exact witness 449 448 2 (by decide) nth0 special450
  · exact witness 450 441 23 (by decide) nth8 special464
  · exact witness 451 383 337 (by decide) nth67 special720
  · exact witness 452 391 283 (by decide) nth60 special674
  · exact witness 453 445 19 (by decide) nth7 special464
  · exact witness 454 447 17 (by decide) nth6 special464
  · exact witness 455 399 263 (by decide) nth55 special662
  · exact witness 456 397 277 (by decide) nth58 special674
  · exact witness 457 451 13 (by decide) nth5 special464
  · exact witness 458 453 11 (by decide) nth4 special464
  · exact witness 459 427 131 (by decide) nth31 special558
  · exact witness 460 427 137 (by decide) nth32 special564
  · exact witness 461 457 7 (by decide) nth3 special464
  · exact witness 462 459 5 (by decide) nth2 special464
  · exact witness 463 462 2 (by decide) nth0 special464
  · exact witness 464 423 179 (by decide) nth40 special602
  · exact witness 465 443 79 (by decide) nth21 special522
  · exact witness 466 421 197 (by decide) nth44 special618
  · exact witness 467 411 263 (by decide) nth55 special674
  · exact witness 468 437 127 (by decide) nth30 special564
  · exact witness 469 429 173 (by decide) nth39 special602
  · exact witness 470 449 73 (by decide) nth20 special522
  · exact witness 471 451 71 (by decide) nth19 special522

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block09 (n : ℕ) (hl : 472 ≤ n)
    (hu : n ≤ 521) : Good n := by
  interval_cases n
  · exact witness 472 417 257 (by decide) nth54 special674
  · exact witness 473 409 311 (by decide) nth63 special720
  · exact witness 474 455 67 (by decide) nth18 special522
  · exact witness 475 445 113 (by decide) nth29 special558
  · exact witness 476 413 307 (by decide) nth62 special720
  · exact witness 477 439 163 (by decide) nth37 special602
  · exact witness 478 449 109 (by decide) nth28 special558
  · exact witness 479 461 61 (by decide) nth17 special522
  · exact witness 480 463 59 (by decide) nth16 special522
  · exact witness 481 451 113 (by decide) nth29 special564
  · exact witness 482 455 103 (by decide) nth26 special558
  · exact witness 483 457 101 (by decide) nth25 special558
  · exact witness 484 455 109 (by decide) nth28 special564
  · exact witness 485 469 53 (by decide) nth15 special522
  · exact witness 486 461 97 (by decide) nth24 special558
  · exact witness 487 451 151 (by decide) nth35 special602
  · exact witness 488 461 103 (by decide) nth26 special564
  · exact witness 489 463 101 (by decide) nth25 special564
  · exact witness 490 475 47 (by decide) nth14 special522
  · exact witness 491 421 349 (by decide) nth69 special770
  · exact witness 492 467 97 (by decide) nth24 special564
  · exact witness 493 479 43 (by decide) nth13 special522
  · exact witness 494 481 41 (by decide) nth12 special522
  · exact witness 495 445 229 (by decide) nth49 special674
  · exact witness 496 447 227 (by decide) nth48 special674
  · exact witness 497 485 37 (by decide) nth11 special522
  · exact witness 498 475 83 (by decide) nth22 special558
  · exact witness 499 475 89 (by decide) nth23 special564
  · exact witness 500 437 307 (by decide) nth62 special744
  · exact witness 501 479 79 (by decide) nth21 special558
  · exact witness 502 491 31 (by decide) nth10 special522
  · exact witness 503 493 29 (by decide) nth9 special522
  · exact witness 504 481 83 (by decide) nth22 special564
  · exact witness 505 349 911 (by decide) nth155 special1260
  · exact witness 506 485 73 (by decide) nth20 special558
  · exact witness 507 487 71 (by decide) nth19 special558
  · exact witness 508 499 23 (by decide) nth8 special522
  · exact witness 509 463 199 (by decide) nth45 special662
  · exact witness 510 491 67 (by decide) nth18 special558
  · exact witness 511 503 19 (by decide) nth7 special522
  · exact witness 512 505 17 (by decide) nth6 special522
  · exact witness 513 493 71 (by decide) nth19 special564
  · exact witness 514 481 137 (by decide) nth32 special618
  · exact witness 515 509 13 (by decide) nth5 special522
  · exact witness 516 511 11 (by decide) nth4 special522
  · exact witness 517 357 941 (by decide) nth159 special1298
  · exact witness 518 463 257 (by decide) nth54 special720
  · exact witness 519 515 7 (by decide) nth3 special522
  · exact witness 520 517 5 (by decide) nth2 special522
  · exact witness 521 520 2 (by decide) nth0 special522

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block10 (n : ℕ) (hl : 522 ≤ n)
    (hu : n ≤ 571) : Good n := by
  interval_cases n
  · exact witness 522 505 59 (by decide) nth16 special564
  · exact witness 523 495 107 (by decide) nth27 special602
  · exact witness 524 483 179 (by decide) nth40 special662
  · exact witness 525 481 193 (by decide) nth43 special674
  · exact witness 526 511 47 (by decide) nth14 special558
  · exact witness 527 511 53 (by decide) nth15 special564
  · exact witness 528 409 653 (by decide) nth118 special1062
  · exact witness 529 515 43 (by decide) nth13 special558
  · exact witness 530 517 41 (by decide) nth12 special558
  · exact witness 531 473 271 (by decide) nth57 special744
  · exact witness 532 517 47 (by decide) nth14 special564
  · exact witness 533 521 37 (by decide) nth11 special558
  · exact witness 534 495 167 (by decide) nth38 special662
  · exact witness 535 521 43 (by decide) nth13 special564
  · exact witness 536 523 41 (by decide) nth12 special564
  · exact witness 537 513 89 (by decide) nth23 special602
  · exact witness 538 527 31 (by decide) nth10 special558
  · exact witness 539 529 29 (by decide) nth9 special558
  · exact witness 540 481 277 (by decide) nth58 special758
  · exact witness 541 501 173 (by decide) nth39 special674
  · exact witness 542 519 83 (by decide) nth22 special602
  · exact witness 543 517 101 (by decide) nth25 special618
  · exact witness 544 535 23 (by decide) nth8 special558
  · exact witness 545 535 29 (by decide) nth9 special564
  · exact witness 546 521 97 (by decide) nth24 special618
  · exact witness 547 539 19 (by decide) nth7 special558
  · exact witness 548 541 17 (by decide) nth6 special558
  · exact witness 549 511 163 (by decide) nth37 special674
  · exact witness 550 541 23 (by decide) nth8 special564
  · exact witness 551 545 13 (by decide) nth5 special558
  · exact witness 552 547 11 (by decide) nth4 special558
  · exact witness 553 545 19 (by decide) nth7 special564
  · exact witness 554 547 17 (by decide) nth6 special564
  · exact witness 555 551 7 (by decide) nth3 special558
  · exact witness 556 553 5 (by decide) nth2 special558
  · exact witness 557 556 2 (by decide) nth0 special558
  · exact witness 558 553 11 (by decide) nth4 special564
  · exact witness 559 541 61 (by decide) nth17 special602
  · exact witness 560 543 59 (by decide) nth16 special602
  · exact witness 561 557 7 (by decide) nth3 special564
  · exact witness 562 559 5 (by decide) nth2 special564
  · exact witness 563 562 2 (by decide) nth0 special564
  · exact witness 564 497 331 (by decide) nth66 special828
  · exact witness 565 549 53 (by decide) nth15 special602
  · exact witness 566 545 73 (by decide) nth20 special618
  · exact witness 567 547 71 (by decide) nth19 special618
  · exact witness 568 523 197 (by decide) nth44 special720
  · exact witness 569 535 139 (by decide) nth33 special674
  · exact witness 570 555 47 (by decide) nth14 special602
  · exact witness 571 527 193 (by decide) nth43 special720

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block11 (n : ℕ) (hl : 572 ≤ n)
    (hu : n ≤ 621) : Good n := by
  interval_cases n
  · exact witness 572 529 191 (by decide) nth42 special720
  · exact witness 573 559 43 (by decide) nth13 special602
  · exact witness 574 561 41 (by decide) nth12 special602
  · exact witness 575 557 61 (by decide) nth17 special618
  · exact witness 576 559 59 (by decide) nth16 special618
  · exact witness 577 565 37 (by decide) nth11 special602
  · exact witness 578 547 127 (by decide) nth30 special674
  · exact witness 579 549 113 (by decide) nth29 special662
  · exact witness 580 533 211 (by decide) nth46 special744
  · exact witness 581 565 53 (by decide) nth15 special618
  · exact witness 582 571 31 (by decide) nth10 special602
  · exact witness 583 573 29 (by decide) nth9 special602
  · exact witness 584 521 307 (by decide) nth62 special828
  · exact witness 585 527 271 (by decide) nth57 special798
  · exact witness 586 571 47 (by decide) nth14 special618
  · exact witness 587 561 101 (by decide) nth25 special662
  · exact witness 588 579 23 (by decide) nth8 special602
  · exact witness 589 575 43 (by decide) nth13 special618
  · exact witness 590 577 41 (by decide) nth12 special618
  · exact witness 591 583 19 (by decide) nth7 special602
  · exact witness 592 585 17 (by decide) nth6 special602
  · exact witness 593 581 37 (by decide) nth11 special618
  · exact witness 594 565 109 (by decide) nth28 special674
  · exact witness 595 589 13 (by decide) nth5 special602
  · exact witness 596 591 11 (by decide) nth4 special602
  · exact witness 597 573 89 (by decide) nth23 special662
  · exact witness 598 587 31 (by decide) nth10 special618
  · exact witness 599 595 7 (by decide) nth3 special602
  · exact witness 600 597 5 (by decide) nth2 special602
  · exact witness 601 600 2 (by decide) nth0 special602
  · exact witness 602 579 83 (by decide) nth22 special662
  · exact witness 603 521 421 (by decide) nth81 special942
  · exact witness 604 595 23 (by decide) nth8 special618
  · exact witness 605 583 79 (by decide) nth21 special662
  · exact witness 606 571 149 (by decide) nth34 special720
  · exact witness 607 599 19 (by decide) nth7 special618
  · exact witness 608 601 17 (by decide) nth6 special618
  · exact witness 609 585 89 (by decide) nth23 special674
  · exact witness 610 589 73 (by decide) nth20 special662
  · exact witness 611 605 13 (by decide) nth5 special618
  · exact witness 612 607 11 (by decide) nth4 special618
  · exact witness 613 549 311 (by decide) nth63 special860
  · exact witness 614 595 67 (by decide) nth18 special662
  · exact witness 615 611 7 (by decide) nth3 special618
  · exact witness 616 613 5 (by decide) nth2 special618
  · exact witness 617 616 2 (by decide) nth0 special618
  · exact witness 618 573 197 (by decide) nth44 special770
  · exact witness 619 601 61 (by decide) nth17 special662
  · exact witness 620 603 59 (by decide) nth16 special662
  · exact witness 621 589 131 (by decide) nth31 special720

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block12 (n : ℕ) (hl : 622 ≤ n)
    (hu : n ≤ 671) : Good n := by
  interval_cases n
  · exact witness 622 601 73 (by decide) nth20 special674
  · exact witness 623 603 71 (by decide) nth19 special674
  · exact witness 624 593 127 (by decide) nth30 special720
  · exact witness 625 609 53 (by decide) nth15 special662
  · exact witness 626 607 67 (by decide) nth18 special674
  · exact witness 627 565 293 (by decide) nth61 special858
  · exact witness 628 525 563 (by decide) nth102 special1088
  · exact witness 629 593 151 (by decide) nth35 special744
  · exact witness 630 615 47 (by decide) nth14 special662
  · exact witness 631 613 61 (by decide) nth17 special674
  · exact witness 632 615 59 (by decide) nth16 special674
  · exact witness 633 619 43 (by decide) nth13 special662
  · exact witness 634 621 41 (by decide) nth12 special662
  · exact witness 635 559 383 (by decide) nth75 special942
  · exact witness 636 575 283 (by decide) nth60 special858
  · exact witness 637 625 37 (by decide) nth11 special662
  · exact witness 638 601 157 (by decide) nth36 special758
  · exact witness 639 605 139 (by decide) nth33 special744
  · exact witness 640 611 109 (by decide) nth28 special720
  · exact witness 641 613 107 (by decide) nth27 special720
  · exact witness 642 631 31 (by decide) nth10 special662
  · exact witness 643 633 29 (by decide) nth9 special662
  · exact witness 644 617 103 (by decide) nth26 special720
  · exact witness 645 631 43 (by decide) nth13 special674
  · exact witness 646 633 41 (by decide) nth12 special674
  · exact witness 647 589 271 (by decide) nth57 special860
  · exact witness 648 639 23 (by decide) nth8 special662
  · exact witness 649 637 37 (by decide) nth11 special674
  · exact witness 650 613 157 (by decide) nth36 special770
  · exact witness 651 643 19 (by decide) nth7 special662
  · exact witness 652 645 17 (by decide) nth6 special662
  · exact witness 653 619 139 (by decide) nth33 special758
  · exact witness 654 643 31 (by decide) nth10 special674
  · exact witness 655 649 13 (by decide) nth5 special662
  · exact witness 656 651 11 (by decide) nth4 special662
  · exact witness 657 527 733 (by decide) nth129 special1260
  · exact witness 658 603 257 (by decide) nth54 special860
  · exact witness 659 655 7 (by decide) nth3 special662
  · exact witness 660 657 5 (by decide) nth2 special662
  · exact witness 661 660 2 (by decide) nth0 special662
  · exact witness 662 631 127 (by decide) nth30 special758
  · exact witness 663 655 19 (by decide) nth7 special674
  · exact witness 664 657 17 (by decide) nth6 special674
  · exact witness 665 637 107 (by decide) nth27 special744
  · exact witness 666 633 137 (by decide) nth32 special770
  · exact witness 667 661 13 (by decide) nth5 special674
  · exact witness 668 663 11 (by decide) nth4 special674
  · exact witness 669 649 71 (by decide) nth19 special720
  · exact witness 670 631 167 (by decide) nth38 special798
  · exact witness 671 667 7 (by decide) nth3 special674

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block13 (n : ℕ) (hl : 672 ≤ n)
    (hu : n ≤ 721) : Good n := by
  interval_cases n
  · exact witness 672 669 5 (by decide) nth2 special674
  · exact witness 673 672 2 (by decide) nth0 special674
  · exact witness 674 643 127 (by decide) nth30 special770
  · exact witness 675 645 113 (by decide) nth29 special758
  · exact witness 676 631 197 (by decide) nth44 special828
  · exact witness 677 659 61 (by decide) nth17 special720
  · exact witness 678 661 59 (by decide) nth16 special720
  · exact witness 679 655 89 (by decide) nth23 special744
  · exact witness 680 637 191 (by decide) nth42 special828
  · exact witness 681 631 229 (by decide) nth49 special860
  · exact witness 682 655 103 (by decide) nth26 special758
  · exact witness 683 667 53 (by decide) nth15 special720
  · exact witness 684 661 83 (by decide) nth22 special744
  · exact witness 685 637 223 (by decide) nth47 special860
  · exact witness 686 661 97 (by decide) nth24 special758
  · exact witness 687 665 79 (by decide) nth21 special744
  · exact witness 688 673 47 (by decide) nth14 special720
  · exact witness 689 647 181 (by decide) nth41 special828
  · exact witness 690 661 109 (by decide) nth28 special770
  · exact witness 691 677 43 (by decide) nth13 special720
  · exact witness 692 679 41 (by decide) nth12 special720
  · exact witness 693 673 71 (by decide) nth19 special744
  · exact witness 694 667 103 (by decide) nth26 special770
  · exact witness 695 683 37 (by decide) nth11 special720
  · exact witness 696 677 67 (by decide) nth18 special744
  · exact witness 697 601 503 (by decide) nth95 special1104
  · exact witness 698 675 83 (by decide) nth22 special758
  · exact witness 699 667 131 (by decide) nth31 special798
  · exact witness 700 689 31 (by decide) nth10 special720
  · exact witness 701 691 29 (by decide) nth9 special720
  · exact witness 702 685 59 (by decide) nth16 special744
  · exact witness 703 665 163 (by decide) nth37 special828
  · exact witness 704 637 331 (by decide) nth66 special968
  · exact witness 705 681 89 (by decide) nth23 special770
  · exact witness 706 697 23 (by decide) nth8 special720
  · exact witness 707 691 53 (by decide) nth15 special744
  · exact witness 708 671 157 (by decide) nth36 special828
  · exact witness 709 701 19 (by decide) nth7 special720
  · exact witness 710 703 17 (by decide) nth6 special720
  · exact witness 711 667 193 (by decide) nth43 special860
  · exact witness 712 697 47 (by decide) nth14 special744
  · exact witness 713 707 13 (by decide) nth5 special720
  · exact witness 714 709 11 (by decide) nth4 special720
  · exact witness 715 701 43 (by decide) nth13 special744
  · exact witness 716 703 41 (by decide) nth12 special744
  · exact witness 717 713 7 (by decide) nth3 special720
  · exact witness 718 715 5 (by decide) nth2 special720
  · exact witness 719 718 2 (by decide) nth0 special720
  · exact witness 720 679 179 (by decide) nth40 special858
  · exact witness 721 705 53 (by decide) nth15 special758

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block14 (n : ℕ) (hl : 722 ≤ n)
    (hu : n ≤ 771) : Good n := by
  interval_cases n
  · exact witness 722 703 67 (by decide) nth18 special770
  · exact witness 723 697 101 (by decide) nth25 special798
  · exact witness 724 713 31 (by decide) nth10 special744
  · exact witness 725 715 29 (by decide) nth9 special744
  · exact witness 726 711 47 (by decide) nth14 special758
  · exact witness 727 709 61 (by decide) nth17 special770
  · exact witness 728 711 59 (by decide) nth16 special770
  · exact witness 729 715 43 (by decide) nth13 special758
  · exact witness 730 721 23 (by decide) nth8 special744
  · exact witness 731 645 443 (by decide) nth85 special1088
  · exact witness 732 701 127 (by decide) nth30 special828
  · exact witness 733 725 19 (by decide) nth7 special744
  · exact witness 734 727 17 (by decide) nth6 special744
  · exact witness 735 697 163 (by decide) nth37 special860
  · exact witness 736 613 677 (by decide) nth122 special1290
  · exact witness 737 731 13 (by decide) nth5 special744
  · exact witness 738 733 11 (by decide) nth4 special744
  · exact witness 739 729 29 (by decide) nth9 special758
  · exact witness 740 703 157 (by decide) nth36 special860
  · exact witness 741 737 7 (by decide) nth3 special744
  · exact witness 742 739 5 (by decide) nth2 special744
  · exact witness 743 742 2 (by decide) nth0 special744
  · exact witness 744 735 23 (by decide) nth8 special758
  · exact witness 745 733 37 (by decide) nth11 special770
  · exact witness 746 725 73 (by decide) nth20 special798
  · exact witness 747 739 19 (by decide) nth7 special758
  · exact witness 748 741 17 (by decide) nth6 special758
  · exact witness 749 721 107 (by decide) nth27 special828
  · exact witness 750 739 31 (by decide) nth10 special770
  · exact witness 751 745 13 (by decide) nth5 special758
  · exact witness 752 747 11 (by decide) nth4 special758
  · exact witness 753 727 101 (by decide) nth25 special828
  · exact witness 754 721 137 (by decide) nth32 special858
  · exact witness 755 751 7 (by decide) nth3 special758
  · exact witness 756 753 5 (by decide) nth2 special758
  · exact witness 757 756 2 (by decide) nth0 special758
  · exact witness 758 683 379 (by decide) nth74 special1062
  · exact witness 759 751 19 (by decide) nth7 special770
  · exact witness 760 753 17 (by decide) nth6 special770
  · exact witness 761 745 53 (by decide) nth15 special798
  · exact witness 762 731 127 (by decide) nth30 special858
  · exact witness 763 757 13 (by decide) nth5 special770
  · exact witness 764 759 11 (by decide) nth4 special770
  · exact witness 765 683 421 (by decide) nth81 special1104
  · exact witness 766 751 47 (by decide) nth14 special798
  · exact witness 767 763 7 (by decide) nth3 special770
  · exact witness 768 765 5 (by decide) nth2 special770
  · exact witness 769 768 2 (by decide) nth0 special770
  · exact witness 770 757 41 (by decide) nth12 special798
  · exact witness 771 749 79 (by decide) nth21 special828

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block15 (n : ℕ) (hl : 772 ≤ n)
    (hu : n ≤ 821) : Good n := by
  interval_cases n
  · exact witness 772 729 191 (by decide) nth42 special920
  · exact witness 773 761 37 (by decide) nth11 special798
  · exact witness 774 659 631 (by decide) nth114 special1290
  · exact witness 775 745 113 (by decide) nth29 special858
  · exact witness 776 755 73 (by decide) nth20 special828
  · exact witness 777 757 71 (by decide) nth19 special828
  · exact witness 778 767 31 (by decide) nth10 special798
  · exact witness 779 769 29 (by decide) nth9 special798
  · exact witness 780 761 67 (by decide) nth18 special828
  · exact witness 781 753 107 (by decide) nth27 special860
  · exact witness 782 755 103 (by decide) nth26 special858
  · exact witness 783 757 101 (by decide) nth25 special858
  · exact witness 784 775 23 (by decide) nth8 special798
  · exact witness 785 767 61 (by decide) nth17 special828
  · exact witness 786 769 59 (by decide) nth16 special828
  · exact witness 787 779 19 (by decide) nth7 special798
  · exact witness 788 781 17 (by decide) nth6 special798
  · exact witness 789 743 199 (by decide) nth45 special942
  · exact witness 790 745 197 (by decide) nth44 special942
  · exact witness 791 785 13 (by decide) nth5 special798
  · exact witness 792 787 11 (by decide) nth4 special798
  · exact witness 793 769 89 (by decide) nth23 special858
  · exact witness 794 751 191 (by decide) nth42 special942
  · exact witness 795 791 7 (by decide) nth3 special798
  · exact witness 796 793 5 (by decide) nth2 special798
  · exact witness 797 796 2 (by decide) nth0 special798
  · exact witness 798 775 83 (by decide) nth22 special858
  · exact witness 799 785 43 (by decide) nth13 special828
  · exact witness 800 787 41 (by decide) nth12 special828
  · exact witness 801 779 79 (by decide) nth21 special858
  · exact witness 802 763 167 (by decide) nth38 special930
  · exact witness 803 791 37 (by decide) nth11 special828
  · exact witness 804 763 179 (by decide) nth40 special942
  · exact witness 805 769 151 (by decide) nth35 special920
  · exact witness 806 785 73 (by decide) nth20 special858
  · exact witness 807 787 71 (by decide) nth19 special858
  · exact witness 808 797 31 (by decide) nth10 special828
  · exact witness 809 799 29 (by decide) nth9 special828
  · exact witness 810 791 67 (by decide) nth18 special858
  · exact witness 811 745 317 (by decide) nth65 special1062
  · exact witness 812 793 67 (by decide) nth18 special860
  · exact witness 813 705 593 (by decide) nth107 special1298
  · exact witness 814 805 23 (by decide) nth8 special828
  · exact witness 815 797 61 (by decide) nth17 special858
  · exact witness 816 799 59 (by decide) nth16 special858
  · exact witness 817 809 19 (by decide) nth7 special828
  · exact witness 818 811 17 (by decide) nth6 special828
  · exact witness 819 775 193 (by decide) nth43 special968
  · exact witness 820 777 191 (by decide) nth42 special968
  · exact witness 821 815 13 (by decide) nth5 special828

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block16 (n : ℕ) (hl : 822 ≤ n)
    (hu : n ≤ 871) : Good n := by
  interval_cases n
  · exact witness 822 817 11 (by decide) nth4 special828
  · exact witness 823 807 53 (by decide) nth15 special860
  · exact witness 824 793 127 (by decide) nth30 special920
  · exact witness 825 821 7 (by decide) nth3 special828
  · exact witness 826 823 5 (by decide) nth2 special828
  · exact witness 827 826 2 (by decide) nth0 special828
  · exact witness 828 813 47 (by decide) nth14 special860
  · exact witness 829 815 43 (by decide) nth13 special858
  · exact witness 830 817 41 (by decide) nth12 special858
  · exact witness 831 817 43 (by decide) nth13 special860
  · exact witness 832 819 41 (by decide) nth12 special860
  · exact witness 833 821 37 (by decide) nth11 special858
  · exact witness 834 803 127 (by decide) nth30 special930
  · exact witness 835 823 37 (by decide) nth11 special860
  · exact witness 836 765 353 (by decide) nth70 special1118
  · exact witness 837 807 113 (by decide) nth29 special920
  · exact witness 838 827 31 (by decide) nth10 special858
  · exact witness 839 829 29 (by decide) nth9 special858
  · exact witness 840 829 31 (by decide) nth10 special860
  · exact witness 841 831 29 (by decide) nth9 special860
  · exact witness 842 771 353 (by decide) nth70 special1124
  · exact witness 843 811 131 (by decide) nth31 special942
  · exact witness 844 835 23 (by decide) nth8 special858
  · exact witness 845 819 101 (by decide) nth25 special920
  · exact witness 846 837 23 (by decide) nth8 special860
  · exact witness 847 839 19 (by decide) nth7 special858
  · exact witness 848 841 17 (by decide) nth6 special858
  · exact witness 849 841 19 (by decide) nth7 special860
  · exact witness 850 843 17 (by decide) nth6 special860
  · exact witness 851 845 13 (by decide) nth5 special858
  · exact witness 852 847 11 (by decide) nth4 special858
  · exact witness 853 847 13 (by decide) nth5 special860
  · exact witness 854 849 11 (by decide) nth4 special860
  · exact witness 855 851 7 (by decide) nth3 special858
  · exact witness 856 853 5 (by decide) nth2 special858
  · exact witness 857 856 2 (by decide) nth0 special858
  · exact witness 858 855 5 (by decide) nth2 special860
  · exact witness 859 858 2 (by decide) nth0 special860
  · exact witness 860 837 83 (by decide) nth22 special920
  · exact witness 861 733 719 (by decide) nth127 special1452
  · exact witness 862 833 109 (by decide) nth28 special942
  · exact witness 863 841 79 (by decide) nth21 special920
  · exact witness 864 831 137 (by decide) nth32 special968
  · exact witness 865 841 89 (by decide) nth23 special930
  · exact witness 866 839 103 (by decide) nth26 special942
  · exact witness 867 841 101 (by decide) nth25 special942
  · exact witness 868 847 73 (by decide) nth20 special920
  · exact witness 869 849 71 (by decide) nth19 special920
  · exact witness 870 847 83 (by decide) nth22 special930
  · exact witness 871 807 311 (by decide) nth63 special1118

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block17 (n : ℕ) (hl : 872 ≤ n)
    (hu : n ≤ 921) : Good n := by
  interval_cases n
  · exact witness 872 853 67 (by decide) nth18 special920
  · exact witness 873 851 79 (by decide) nth21 special930
  · exact witness 874 821 241 (by decide) nth52 special1062
  · exact witness 875 823 239 (by decide) nth51 special1062
  · exact witness 876 819 269 (by decide) nth56 special1088
  · exact witness 877 859 61 (by decide) nth17 special920
  · exact witness 878 861 59 (by decide) nth16 special920
  · exact witness 879 859 71 (by decide) nth19 special930
  · exact witness 880 829 233 (by decide) nth50 special1062
  · exact witness 881 825 263 (by decide) nth55 special1088
  · exact witness 882 863 67 (by decide) nth18 special930
  · exact witness 883 867 53 (by decide) nth15 special920
  · exact witness 884 835 227 (by decide) nth48 special1062
  · exact witness 885 863 79 (by decide) nth21 special942
  · exact witness 886 831 257 (by decide) nth54 special1088
  · exact witness 887 869 61 (by decide) nth17 special930
  · exact witness 888 873 47 (by decide) nth14 special920
  · exact witness 889 861 107 (by decide) nth27 special968
  · exact witness 890 869 73 (by decide) nth20 special942
  · exact witness 891 877 43 (by decide) nth13 special920
  · exact witness 892 879 41 (by decide) nth12 special920
  · exact witness 893 877 53 (by decide) nth15 special930
  · exact witness 894 875 67 (by decide) nth18 special942
  · exact witness 895 883 37 (by decide) nth11 special920
  · exact witness 896 871 97 (by decide) nth24 special968
  · exact witness 897 841 263 (by decide) nth55 special1104
  · exact witness 898 883 47 (by decide) nth14 special930
  · exact witness 899 881 61 (by decide) nth17 special942
  · exact witness 900 889 31 (by decide) nth10 special920
  · exact witness 901 891 29 (by decide) nth9 special920
  · exact witness 902 889 41 (by decide) nth12 special930
  · exact witness 903 879 89 (by decide) nth23 special968
  · exact witness 904 811 487 (by decide) nth92 special1298
  · exact witness 905 893 37 (by decide) nth11 special930
  · exact witness 906 897 23 (by decide) nth8 special920
  · exact witness 907 853 251 (by decide) nth53 special1104
  · exact witness 908 885 83 (by decide) nth22 special968
  · exact witness 909 901 19 (by decide) nth7 special920
  · exact witness 910 903 17 (by decide) nth6 special920
  · exact witness 911 901 29 (by decide) nth9 special930
  · exact witness 912 855 269 (by decide) nth56 special1124
  · exact witness 913 907 13 (by decide) nth5 special920
  · exact witness 914 909 11 (by decide) nth4 special920
  · exact witness 915 759 911 (by decide) nth155 special1670
  · exact witness 916 907 23 (by decide) nth8 special930
  · exact witness 917 913 7 (by decide) nth3 special920
  · exact witness 918 915 5 (by decide) nth2 special920
  · exact witness 919 918 2 (by decide) nth0 special920
  · exact witness 920 913 17 (by decide) nth6 special930
  · exact witness 921 867 251 (by decide) nth53 special1118

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block18 (n : ℕ) (hl : 922 ≤ n)
    (hu : n ≤ 971) : Good n := by
  interval_cases n
  · exact witness 922 911 31 (by decide) nth10 special942
  · exact witness 923 917 13 (by decide) nth5 special930
  · exact witness 924 919 11 (by decide) nth4 special930
  · exact witness 925 907 61 (by decide) nth17 special968
  · exact witness 926 909 59 (by decide) nth16 special968
  · exact witness 927 923 7 (by decide) nth3 special930
  · exact witness 928 925 5 (by decide) nth2 special930
  · exact witness 929 928 2 (by decide) nth0 special930
  · exact witness 930 877 241 (by decide) nth52 special1118
  · exact witness 931 923 19 (by decide) nth7 special942
  · exact witness 932 925 17 (by decide) nth6 special942
  · exact witness 933 847 443 (by decide) nth85 special1290
  · exact witness 934 895 167 (by decide) nth38 special1062
  · exact witness 935 929 13 (by decide) nth5 special942
  · exact witness 936 931 11 (by decide) nth4 special942
  · exact witness 937 899 163 (by decide) nth37 special1062
  · exact witness 938 859 401 (by decide) nth78 special1260
  · exact witness 939 935 7 (by decide) nth3 special942
  · exact witness 940 937 5 (by decide) nth2 special942
  · exact witness 941 940 2 (by decide) nth0 special942
  · exact witness 942 905 157 (by decide) nth36 special1062
  · exact witness 943 931 37 (by decide) nth11 special968
  · exact witness 944 859 439 (by decide) nth84 special1298
  · exact witness 945 895 229 (by decide) nth49 special1124
  · exact witness 946 897 227 (by decide) nth48 special1124
  · exact witness 947 911 151 (by decide) nth35 special1062
  · exact witness 948 937 31 (by decide) nth10 special968
  · exact witness 949 939 29 (by decide) nth9 special968
  · exact witness 950 909 179 (by decide) nth40 special1088
  · exact witness 951 905 199 (by decide) nth45 special1104
  · exact witness 952 907 197 (by decide) nth44 special1104
  · exact witness 953 877 383 (by decide) nth75 special1260
  · exact witness 954 945 23 (by decide) nth8 special968
  · exact witness 955 915 173 (by decide) nth39 special1088
  · exact witness 956 913 191 (by decide) nth42 special1104
  · exact witness 957 949 19 (by decide) nth7 special968
  · exact witness 958 951 17 (by decide) nth6 special968
  · exact witness 959 901 271 (by decide) nth57 special1172
  · exact witness 960 921 167 (by decide) nth38 special1088
  · exact witness 961 955 13 (by decide) nth5 special968
  · exact witness 962 957 11 (by decide) nth4 special968
  · exact witness 963 931 131 (by decide) nth31 special1062
  · exact witness 964 869 499 (by decide) nth94 special1368
  · exact witness 965 961 7 (by decide) nth3 special968
  · exact witness 966 963 5 (by decide) nth2 special968
  · exact witness 967 966 2 (by decide) nth0 special968
  · exact witness 968 931 157 (by decide) nth36 special1088
  · exact witness 969 925 193 (by decide) nth43 special1118
  · exact witness 970 927 191 (by decide) nth42 special1118
  · exact witness 971 931 173 (by decide) nth39 special1104

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block19 (n : ℕ) (hl : 972 ≤ n)
    (hu : n ≤ 1021) : Good n := by
  interval_cases n
  · exact witness 972 927 197 (by decide) nth44 special1124
  · exact witness 973 937 151 (by decide) nth35 special1088
  · exact witness 974 939 149 (by decide) nth34 special1088
  · exact witness 975 931 193 (by decide) nth43 special1124
  · exact witness 976 937 167 (by decide) nth38 special1104
  · exact witness 977 883 491 (by decide) nth93 special1374
  · exact witness 978 907 353 (by decide) nth70 special1260
  · exact witness 979 949 113 (by decide) nth29 special1062
  · exact witness 980 939 179 (by decide) nth40 special1118
  · exact witness 981 911 349 (by decide) nth69 special1260
  · exact witness 982 953 109 (by decide) nth28 special1062
  · exact witness 983 955 107 (by decide) nth27 special1062
  · exact witness 984 951 137 (by decide) nth32 special1088
  · exact witness 985 945 173 (by decide) nth39 special1118
  · exact witness 986 959 103 (by decide) nth26 special1062
  · exact witness 987 961 101 (by decide) nth25 special1062
  · exact witness 988 877 607 (by decide) nth110 special1484
  · exact witness 989 957 131 (by decide) nth31 special1088
  · exact witness 990 965 97 (by decide) nth24 special1062
  · exact witness 991 951 173 (by decide) nth39 special1124
  · exact witness 992 961 127 (by decide) nth30 special1088
  · exact witness 993 955 163 (by decide) nth37 special1118
  · exact witness 994 945 227 (by decide) nth48 special1172
  · exact witness 995 905 463 (by decide) nth89 special1368
  · exact witness 996 957 167 (by decide) nth38 special1124
  · exact witness 997 973 89 (by decide) nth23 special1062
  · exact witness 998 961 157 (by decide) nth36 special1118
  · exact witness 999 965 139 (by decide) nth33 special1104
  · exact witness 1000 967 137 (by decide) nth32 special1104
  · exact witness 1001 925 383 (by decide) nth75 special1308
  · exact witness 1002 979 83 (by decide) nth22 special1062
  · exact witness 1003 967 151 (by decide) nth35 special1118
  · exact witness 1004 969 149 (by decide) nth34 special1118
  · exact witness 1005 983 79 (by decide) nth21 special1062
  · exact witness 1006 919 449 (by decide) nth86 special1368
  · exact witness 1007 891 641 (by decide) nth115 special1532
  · exact witness 1008 979 109 (by decide) nth28 special1088
  · exact witness 1009 981 107 (by decide) nth27 special1088
  · exact witness 1010 989 73 (by decide) nth20 special1062
  · exact witness 1011 991 71 (by decide) nth19 special1062
  · exact witness 1012 985 103 (by decide) nth26 special1088
  · exact witness 1013 987 101 (by decide) nth25 special1088
  · exact witness 1014 995 67 (by decide) nth18 special1062
  · exact witness 1015 897 647 (by decide) nth117 special1544
  · exact witness 1016 991 97 (by decide) nth24 special1088
  · exact witness 1017 931 443 (by decide) nth85 special1374
  · exact witness 1018 913 571 (by decide) nth104 special1484
  · exact witness 1019 1001 61 (by decide) nth17 special1062
  · exact witness 1020 1003 59 (by decide) nth16 special1062
  · exact witness 1021 991 113 (by decide) nth29 special1104

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block20 (n : ℕ) (hl : 1022 ≤ n)
    (hu : n ≤ 1071) : Good n := by
  interval_cases n
  · exact witness 1022 991 127 (by decide) nth30 special1118
  · exact witness 1023 999 89 (by decide) nth23 special1088
  · exact witness 1024 995 109 (by decide) nth28 special1104
  · exact witness 1025 1009 53 (by decide) nth15 special1062
  · exact witness 1026 959 331 (by decide) nth66 special1290
  · exact witness 1027 933 491 (by decide) nth93 special1424
  · exact witness 1028 1005 83 (by decide) nth22 special1088
  · exact witness 1029 1003 101 (by decide) nth25 special1104
  · exact witness 1030 1015 47 (by decide) nth14 special1062
  · exact witness 1031 1009 79 (by decide) nth21 special1088
  · exact witness 1032 1007 97 (by decide) nth24 special1104
  · exact witness 1033 1019 43 (by decide) nth13 special1062
  · exact witness 1034 1021 41 (by decide) nth12 special1062
  · exact witness 1035 1005 113 (by decide) nth29 special1118
  · exact witness 1036 1015 73 (by decide) nth20 special1088
  · exact witness 1037 1025 37 (by decide) nth11 special1062
  · exact witness 1038 1009 109 (by decide) nth28 special1118
  · exact witness 1039 1015 89 (by decide) nth23 special1104
  · exact witness 1040 1021 67 (by decide) nth18 special1088
  · exact witness 1041 1011 113 (by decide) nth29 special1124
  · exact witness 1042 1031 31 (by decide) nth10 special1062
  · exact witness 1043 1033 29 (by decide) nth9 special1062
  · exact witness 1044 1021 83 (by decide) nth22 special1104
  · exact witness 1045 1027 61 (by decide) nth17 special1088
  · exact witness 1046 1029 59 (by decide) nth16 special1088
  · exact witness 1047 1025 79 (by decide) nth21 special1104
  · exact witness 1048 1039 23 (by decide) nth8 special1062
  · exact witness 1049 1023 101 (by decide) nth25 special1124
  · exact witness 1050 985 313 (by decide) nth64 special1298
  · exact witness 1051 1043 19 (by decide) nth7 special1062
  · exact witness 1052 1045 17 (by decide) nth6 special1062
  · exact witness 1053 1033 71 (by decide) nth19 special1104
  · exact witness 1054 991 307 (by decide) nth62 special1298
  · exact witness 1055 1049 13 (by decide) nth5 special1062
  · exact witness 1056 1051 11 (by decide) nth4 special1062
  · exact witness 1057 1021 151 (by decide) nth35 special1172
  · exact witness 1058 1035 83 (by decide) nth22 special1118
  · exact witness 1059 1055 7 (by decide) nth3 special1062
  · exact witness 1060 1057 5 (by decide) nth2 special1062
  · exact witness 1061 1060 2 (by decide) nth0 special1062
  · exact witness 1062 1045 59 (by decide) nth16 special1104
  · exact witness 1063 1051 37 (by decide) nth11 special1088
  · exact witness 1064 1041 83 (by decide) nth22 special1124
  · exact witness 1065 973 479 (by decide) nth91 special1452
  · exact witness 1066 1045 73 (by decide) nth20 special1118
  · exact witness 1067 1051 53 (by decide) nth15 special1104
  · exact witness 1068 1057 31 (by decide) nth10 special1088
  · exact witness 1069 1059 29 (by decide) nth9 special1088
  · exact witness 1070 1051 67 (by decide) nth18 special1118
  · exact witness 1071 927 827 (by decide) nth143 special1754

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block21 (n : ℕ) (hl : 1072 ≤ n)
    (hu : n ≤ 1121) : Good n := by
  interval_cases n
  · exact witness 1072 1057 47 (by decide) nth14 special1104
  · exact witness 1073 1053 71 (by decide) nth19 special1124
  · exact witness 1074 1065 23 (by decide) nth8 special1088
  · exact witness 1075 1061 43 (by decide) nth13 special1104
  · exact witness 1076 1063 41 (by decide) nth12 special1104
  · exact witness 1077 1069 19 (by decide) nth7 special1088
  · exact witness 1078 1071 17 (by decide) nth6 special1088
  · exact witness 1079 1067 37 (by decide) nth11 special1104
  · exact witness 1080 1021 277 (by decide) nth58 special1298
  · exact witness 1081 1075 13 (by decide) nth5 special1088
  · exact witness 1082 1077 11 (by decide) nth4 special1088
  · exact witness 1083 1027 263 (by decide) nth55 special1290
  · exact witness 1084 1073 31 (by decide) nth10 special1104
  · exact witness 1085 1081 7 (by decide) nth3 special1088
  · exact witness 1086 1083 5 (by decide) nth2 special1088
  · exact witness 1087 1086 2 (by decide) nth0 special1088
  · exact witness 1088 1033 257 (by decide) nth54 special1290
  · exact witness 1089 1075 43 (by decide) nth13 special1118
  · exact witness 1090 1081 23 (by decide) nth8 special1104
  · exact witness 1091 1035 263 (by decide) nth55 special1298
  · exact witness 1092 1077 47 (by decide) nth14 special1124
  · exact witness 1093 1085 19 (by decide) nth7 special1104
  · exact witness 1094 1087 17 (by decide) nth6 special1104
  · exact witness 1095 1081 43 (by decide) nth13 special1124
  · exact witness 1096 1083 41 (by decide) nth12 special1124
  · exact witness 1097 1091 13 (by decide) nth5 special1104
  · exact witness 1098 1093 11 (by decide) nth4 special1104
  · exact witness 1099 1089 29 (by decide) nth9 special1118
  · exact witness 1100 1075 97 (by decide) nth24 special1172
  · exact witness 1101 1097 7 (by decide) nth3 special1104
  · exact witness 1102 1099 5 (by decide) nth2 special1104
  · exact witness 1103 1102 2 (by decide) nth0 special1104
  · exact witness 1104 1095 23 (by decide) nth8 special1118
  · exact witness 1105 1095 29 (by decide) nth9 special1124
  · exact witness 1106 1051 257 (by decide) nth54 special1308
  · exact witness 1107 1099 19 (by decide) nth7 special1118
  · exact witness 1108 1101 17 (by decide) nth6 special1118
  · exact witness 1109 1011 521 (by decide) nth97 special1532
  · exact witness 1110 1101 23 (by decide) nth8 special1124
  · exact witness 1111 1105 13 (by decide) nth5 special1118
  · exact witness 1112 1107 11 (by decide) nth4 special1118
  · exact witness 1113 1105 19 (by decide) nth7 special1124
  · exact witness 1114 1107 17 (by decide) nth6 special1124
  · exact witness 1115 1111 7 (by decide) nth3 special1118
  · exact witness 1116 1113 5 (by decide) nth2 special1118
  · exact witness 1117 1116 2 (by decide) nth0 special1118
  · exact witness 1118 1113 11 (by decide) nth4 special1124
  · exact witness 1119 1069 229 (by decide) nth49 special1298
  · exact witness 1120 1099 73 (by decide) nth20 special1172
  · exact witness 1121 1117 7 (by decide) nth3 special1124

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block22 (n : ℕ) (hl : 1122 ≤ n)
    (hu : n ≤ 1171) : Good n := by
  interval_cases n
  · exact witness 1122 1119 5 (by decide) nth2 special1124
  · exact witness 1123 1122 2 (by decide) nth0 special1124
  · exact witness 1124 1105 67 (by decide) nth18 special1172
  · exact witness 1125 1051 373 (by decide) nth73 special1424
  · exact witness 1126 1079 211 (by decide) nth46 special1290
  · exact witness 1127 1087 173 (by decide) nth39 special1260
  · exact witness 1128 1033 499 (by decide) nth94 special1532
  · exact witness 1129 1111 61 (by decide) nth17 special1172
  · exact witness 1130 1113 59 (by decide) nth16 special1172
  · exact witness 1131 1033 521 (by decide) nth97 special1554
  · exact witness 1132 1093 167 (by decide) nth38 special1260
  · exact witness 1133 1085 223 (by decide) nth47 special1308
  · exact witness 1134 1087 211 (by decide) nth46 special1298
  · exact witness 1135 1119 53 (by decide) nth15 special1172
  · exact witness 1136 1053 431 (by decide) nth82 special1484
  · exact witness 1137 1091 199 (by decide) nth45 special1290
  · exact witness 1138 1093 197 (by decide) nth44 special1290
  · exact witness 1139 1023 641 (by decide) nth115 special1664
  · exact witness 1140 1125 47 (by decide) nth14 special1172
  · exact witness 1141 1097 193 (by decide) nth43 special1290
  · exact witness 1142 1099 191 (by decide) nth42 special1290
  · exact witness 1143 1129 43 (by decide) nth13 special1172
  · exact witness 1144 1131 41 (by decide) nth12 special1172
  · exact witness 1145 1109 151 (by decide) nth35 special1260
  · exact witness 1146 1111 149 (by decide) nth34 special1260
  · exact witness 1147 1135 37 (by decide) nth11 special1172
  · exact witness 1148 1073 379 (by decide) nth74 special1452
  · exact witness 1149 1105 193 (by decide) nth43 special1298
  · exact witness 1150 1107 191 (by decide) nth42 special1298
  · exact witness 1151 1109 181 (by decide) nth41 special1290
  · exact witness 1152 1141 31 (by decide) nth10 special1172
  · exact witness 1153 1143 29 (by decide) nth9 special1172
  · exact witness 1154 1039 631 (by decide) nth114 special1670
  · exact witness 1155 1121 139 (by decide) nth33 special1260
  · exact witness 1156 1123 137 (by decide) nth32 special1260
  · exact witness 1157 1117 173 (by decide) nth39 special1290
  · exact witness 1158 1149 23 (by decide) nth8 special1172
  · exact witness 1159 1117 181 (by decide) nth41 special1298
  · exact witness 1160 1119 179 (by decide) nth40 special1298
  · exact witness 1161 1153 19 (by decide) nth7 special1172
  · exact witness 1162 1155 17 (by decide) nth6 special1172
  · exact witness 1163 1075 457 (by decide) nth87 special1532
  · exact witness 1164 1133 127 (by decide) nth30 special1260
  · exact witness 1165 1159 13 (by decide) nth5 special1172
  · exact witness 1166 1161 11 (by decide) nth4 special1172
  · exact witness 1167 1121 199 (by decide) nth45 special1320
  · exact witness 1168 1123 197 (by decide) nth44 special1320
  · exact witness 1169 1165 7 (by decide) nth3 special1172
  · exact witness 1170 1167 5 (by decide) nth2 special1172
  · exact witness 1171 1170 2 (by decide) nth0 special1172

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block23 (n : ℕ) (hl : 1172 ≤ n)
    (hu : n ≤ 1221) : Good n := by
  interval_cases n
  · exact witness 1172 1129 191 (by decide) nth42 special1320
  · exact witness 1173 1135 163 (by decide) nth37 special1298
  · exact witness 1174 1105 347 (by decide) nth68 special1452
  · exact witness 1175 1139 151 (by decide) nth35 special1290
  · exact witness 1176 1141 149 (by decide) nth34 special1290
  · exact witness 1177 1147 113 (by decide) nth29 special1260
  · exact witness 1178 1141 157 (by decide) nth36 special1298
  · exact witness 1179 1071 593 (by decide) nth107 special1664
  · exact witness 1180 1151 109 (by decide) nth28 special1260
  · exact witness 1181 1153 107 (by decide) nth27 special1260
  · exact witness 1182 1141 179 (by decide) nth40 special1320
  · exact witness 1183 1147 151 (by decide) nth35 special1298
  · exact witness 1184 1157 103 (by decide) nth26 special1260
  · exact witness 1185 1159 101 (by decide) nth25 special1260
  · exact witness 1186 1153 137 (by decide) nth32 special1290
  · exact witness 1187 1147 173 (by decide) nth39 special1320
  · exact witness 1188 1163 97 (by decide) nth24 special1260
  · exact witness 1189 1139 229 (by decide) nth49 special1368
  · exact witness 1190 1141 227 (by decide) nth48 special1368
  · exact witness 1191 1159 131 (by decide) nth31 special1290
  · exact witness 1192 1153 167 (by decide) nth38 special1320
  · exact witness 1193 1159 139 (by decide) nth33 special1298
  · exact witness 1194 1163 127 (by decide) nth30 special1290
  · exact witness 1195 1171 89 (by decide) nth23 special1260
  · exact witness 1196 1147 227 (by decide) nth48 special1374
  · exact witness 1197 1125 359 (by decide) nth71 special1484
  · exact witness 1198 1111 449 (by decide) nth86 special1560
  · exact witness 1199 1167 131 (by decide) nth31 special1298
  · exact witness 1200 1177 83 (by decide) nth22 special1260
  · exact witness 1201 1135 317 (by decide) nth65 special1452
  · exact witness 1202 1171 127 (by decide) nth30 special1298
  · exact witness 1203 1181 79 (by decide) nth21 special1260
  · exact witness 1204 1171 137 (by decide) nth32 special1308
  · exact witness 1205 1169 151 (by decide) nth35 special1320
  · exact witness 1206 1171 149 (by decide) nth34 special1320
  · exact witness 1207 1177 113 (by decide) nth29 special1290
  · exact witness 1208 1187 73 (by decide) nth20 special1260
  · exact witness 1209 1189 71 (by decide) nth19 special1260
  · exact witness 1210 1181 109 (by decide) nth28 special1290
  · exact witness 1211 1183 107 (by decide) nth27 special1290
  · exact witness 1212 1193 67 (by decide) nth18 special1260
  · exact witness 1213 1135 397 (by decide) nth77 special1532
  · exact witness 1214 1187 103 (by decide) nth26 special1290
  · exact witness 1215 1189 101 (by decide) nth25 special1290
  · exact witness 1216 1183 137 (by decide) nth32 special1320
  · exact witness 1217 1199 61 (by decide) nth17 special1260
  · exact witness 1218 1201 59 (by decide) nth16 special1260
  · exact witness 1219 1191 107 (by decide) nth27 special1298
  · exact witness 1220 1177 191 (by decide) nth42 special1368
  · exact witness 1221 1189 131 (by decide) nth31 special1320

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block24 (n : ℕ) (hl : 1222 ≤ n)
    (hu : n ≤ 1271) : Good n := by
  interval_cases n
  · exact witness 1222 1195 103 (by decide) nth26 special1298
  · exact witness 1223 1207 53 (by decide) nth15 special1260
  · exact witness 1224 1193 127 (by decide) nth30 special1320
  · exact witness 1225 1201 89 (by decide) nth23 special1290
  · exact witness 1226 1201 97 (by decide) nth24 special1298
  · exact witness 1227 1173 251 (by decide) nth53 special1424
  · exact witness 1228 1213 47 (by decide) nth14 special1260
  · exact witness 1229 1201 107 (by decide) nth27 special1308
  · exact witness 1230 1207 83 (by decide) nth22 special1290
  · exact witness 1231 1217 43 (by decide) nth13 special1260
  · exact witness 1232 1219 41 (by decide) nth12 special1260
  · exact witness 1233 1211 79 (by decide) nth21 special1290
  · exact witness 1234 1175 277 (by decide) nth58 special1452
  · exact witness 1235 1223 37 (by decide) nth11 special1260
  · exact witness 1236 1211 97 (by decide) nth24 special1308
  · exact witness 1237 1207 113 (by decide) nth29 special1320
  · exact witness 1238 1217 73 (by decide) nth20 special1290
  · exact witness 1239 1219 71 (by decide) nth19 special1290
  · exact witness 1240 1229 31 (by decide) nth10 special1260
  · exact witness 1241 1231 29 (by decide) nth9 special1260
  · exact witness 1242 1223 67 (by decide) nth18 special1290
  · exact witness 1243 1219 89 (by decide) nth23 special1308
  · exact witness 1244 1217 103 (by decide) nth26 special1320
  · exact witness 1245 1219 101 (by decide) nth25 special1320
  · exact witness 1246 1237 23 (by decide) nth8 special1260
  · exact witness 1247 1229 61 (by decide) nth17 special1290
  · exact witness 1248 1231 59 (by decide) nth16 special1290
  · exact witness 1249 1241 19 (by decide) nth7 special1260
  · exact witness 1250 1243 17 (by decide) nth6 special1260
  · exact witness 1251 1229 79 (by decide) nth21 special1308
  · exact witness 1252 1155 509 (by decide) nth96 special1664
  · exact witness 1253 1247 13 (by decide) nth5 special1260
  · exact witness 1254 1249 11 (by decide) nth4 special1260
  · exact witness 1255 1237 61 (by decide) nth17 special1298
  · exact witness 1256 1239 59 (by decide) nth16 special1298
  · exact witness 1257 1253 7 (by decide) nth3 special1260
  · exact witness 1258 1255 5 (by decide) nth2 special1260
  · exact witness 1259 1258 2 (by decide) nth0 special1260
  · exact witness 1260 1241 67 (by decide) nth18 special1308
  · exact witness 1261 1247 43 (by decide) nth13 special1290
  · exact witness 1262 1249 41 (by decide) nth12 special1290
  · exact witness 1263 1241 79 (by decide) nth21 special1320
  · exact witness 1264 1231 137 (by decide) nth32 special1368
  · exact witness 1265 1253 37 (by decide) nth11 special1290
  · exact witness 1266 1251 47 (by decide) nth14 special1298
  · exact witness 1267 1195 359 (by decide) nth71 special1554
  · exact witness 1268 1247 73 (by decide) nth20 special1320
  · exact witness 1269 1255 43 (by decide) nth13 special1298
  · exact witness 1270 1259 31 (by decide) nth10 special1290
  · exact witness 1271 1261 29 (by decide) nth9 special1290

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block25 (n : ℕ) (hl : 1272 ≤ n)
    (hu : n ≤ 1321) : Good n := by
  interval_cases n
  · exact witness 1272 1253 67 (by decide) nth18 special1320
  · exact witness 1273 1261 37 (by decide) nth11 special1298
  · exact witness 1274 1225 227 (by decide) nth48 special1452
  · exact witness 1275 1243 131 (by decide) nth31 special1374
  · exact witness 1276 1267 23 (by decide) nth8 special1290
  · exact witness 1277 1259 61 (by decide) nth17 special1320
  · exact witness 1278 1267 31 (by decide) nth10 special1298
  · exact witness 1279 1271 19 (by decide) nth7 special1290
  · exact witness 1280 1273 17 (by decide) nth6 special1290
  · exact witness 1281 1215 317 (by decide) nth65 special1532
  · exact witness 1282 1227 257 (by decide) nth54 special1484
  · exact witness 1283 1277 13 (by decide) nth5 special1290
  · exact witness 1284 1279 11 (by decide) nth4 special1290
  · exact witness 1285 1255 113 (by decide) nth29 special1368
  · exact witness 1286 1245 179 (by decide) nth40 special1424
  · exact witness 1287 1283 7 (by decide) nth3 special1290
  · exact witness 1288 1285 5 (by decide) nth2 special1290
  · exact witness 1289 1288 2 (by decide) nth0 special1290
  · exact witness 1290 1223 331 (by decide) nth66 special1554
  · exact witness 1291 1285 13 (by decide) nth5 special1298
  · exact witness 1292 1287 11 (by decide) nth4 special1298
  · exact witness 1293 1267 101 (by decide) nth25 special1368
  · exact witness 1294 1285 23 (by decide) nth8 special1308
  · exact witness 1295 1291 7 (by decide) nth3 special1298
  · exact witness 1296 1293 5 (by decide) nth2 special1298
  · exact witness 1297 1296 2 (by decide) nth0 special1298
  · exact witness 1298 1291 17 (by decide) nth6 special1308
  · exact witness 1299 1273 101 (by decide) nth25 special1374
  · exact witness 1300 1289 31 (by decide) nth10 special1320
  · exact witness 1301 1295 13 (by decide) nth5 special1308
  · exact witness 1302 1297 11 (by decide) nth4 special1308
  · exact witness 1303 1279 89 (by decide) nth23 special1368
  · exact witness 1304 1267 157 (by decide) nth36 special1424
  · exact witness 1305 1301 7 (by decide) nth3 special1308
  · exact witness 1306 1303 5 (by decide) nth2 special1308
  · exact witness 1307 1306 2 (by decide) nth0 special1308
  · exact witness 1308 1285 83 (by decide) nth22 special1368
  · exact witness 1309 1301 19 (by decide) nth7 special1320
  · exact witness 1310 1303 17 (by decide) nth6 special1320
  · exact witness 1311 1289 79 (by decide) nth21 special1368
  · exact witness 1312 1255 269 (by decide) nth56 special1524
  · exact witness 1313 1307 13 (by decide) nth5 special1320
  · exact witness 1314 1309 11 (by decide) nth4 special1320
  · exact witness 1315 1231 433 (by decide) nth83 special1664
  · exact witness 1316 1295 73 (by decide) nth20 special1368
  · exact witness 1317 1313 7 (by decide) nth3 special1320
  · exact witness 1318 1315 5 (by decide) nth2 special1320
  · exact witness 1319 1318 2 (by decide) nth0 special1320
  · exact witness 1320 1301 67 (by decide) nth18 special1368
  · exact witness 1321 1237 433 (by decide) nth83 special1670

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block26 (n : ℕ) (hl : 1322 ≤ n)
    (hu : n ≤ 1371) : Good n := by
  interval_cases n
  · exact witness 1322 1301 73 (by decide) nth20 special1374
  · exact witness 1323 1303 71 (by decide) nth19 special1374
  · exact witness 1324 1285 167 (by decide) nth38 special1452
  · exact witness 1325 1307 61 (by decide) nth17 special1368
  · exact witness 1326 1309 59 (by decide) nth16 special1368
  · exact witness 1327 1289 163 (by decide) nth37 special1452
  · exact witness 1328 1297 127 (by decide) nth30 special1424
  · exact witness 1329 1267 293 (by decide) nth61 special1560
  · exact witness 1330 1275 257 (by decide) nth54 special1532
  · exact witness 1331 1315 53 (by decide) nth15 special1368
  · exact witness 1332 1315 59 (by decide) nth16 special1374
  · exact witness 1333 1273 281 (by decide) nth59 special1554
  · exact witness 1334 1205 727 (by decide) nth128 special1932
  · exact witness 1335 1291 193 (by decide) nth43 special1484
  · exact witness 1336 1321 47 (by decide) nth14 special1368
  · exact witness 1337 1321 53 (by decide) nth15 special1374
  · exact witness 1338 1303 149 (by decide) nth34 special1452
  · exact witness 1339 1325 43 (by decide) nth13 special1368
  · exact witness 1340 1327 41 (by decide) nth12 special1368
  · exact witness 1341 1311 113 (by decide) nth29 special1424
  · exact witness 1342 1327 47 (by decide) nth14 special1374
  · exact witness 1343 1331 37 (by decide) nth11 special1368
  · exact witness 1344 1315 109 (by decide) nth28 special1424
  · exact witness 1345 1331 43 (by decide) nth13 special1374
  · exact witness 1346 1333 41 (by decide) nth12 special1374
  · exact witness 1347 1313 139 (by decide) nth33 special1452
  · exact witness 1348 1337 31 (by decide) nth10 special1368
  · exact witness 1349 1339 29 (by decide) nth9 special1368
  · exact witness 1350 1299 233 (by decide) nth50 special1532
  · exact witness 1351 1311 173 (by decide) nth39 special1484
  · exact witness 1352 1327 97 (by decide) nth24 special1424
  · exact witness 1353 1321 131 (by decide) nth31 special1452
  · exact witness 1354 1345 23 (by decide) nth8 special1368
  · exact witness 1355 1345 29 (by decide) nth9 special1374
  · exact witness 1356 1325 127 (by decide) nth30 special1452
  · exact witness 1357 1349 19 (by decide) nth7 special1368
  · exact witness 1358 1351 17 (by decide) nth6 special1368
  · exact witness 1359 1335 89 (by decide) nth23 special1424
  · exact witness 1360 1351 23 (by decide) nth8 special1374
  · exact witness 1361 1355 13 (by decide) nth5 special1368
  · exact witness 1362 1357 11 (by decide) nth4 special1368
  · exact witness 1363 1355 19 (by decide) nth7 special1374
  · exact witness 1364 1357 17 (by decide) nth6 special1374
  · exact witness 1365 1361 7 (by decide) nth3 special1368
  · exact witness 1366 1363 5 (by decide) nth2 special1368
  · exact witness 1367 1366 2 (by decide) nth0 special1368
  · exact witness 1368 1363 11 (by decide) nth4 special1374
  · exact witness 1369 1339 113 (by decide) nth29 special1452
  · exact witness 1370 1335 149 (by decide) nth34 special1484
  · exact witness 1371 1367 7 (by decide) nth3 special1374

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block27 (n : ℕ) (hl : 1372 ≤ n)
    (hu : n ≤ 1421) : Good n := by
  interval_cases n
  · exact witness 1372 1369 5 (by decide) nth2 special1374
  · exact witness 1373 1372 2 (by decide) nth0 special1374
  · exact witness 1374 1205 1009 (by decide) nth168 special2214
  · exact witness 1375 1331 193 (by decide) nth43 special1524
  · exact witness 1376 1357 67 (by decide) nth18 special1424
  · exact witness 1377 1351 101 (by decide) nth25 special1452
  · exact witness 1378 1327 233 (by decide) nth50 special1560
  · exact witness 1379 1345 139 (by decide) nth33 special1484
  · exact witness 1380 1355 97 (by decide) nth24 special1452
  · exact witness 1381 1363 61 (by decide) nth17 special1424
  · exact witness 1382 1365 59 (by decide) nth16 special1424
  · exact witness 1383 1339 193 (by decide) nth43 special1532
  · exact witness 1384 1341 191 (by decide) nth42 special1532
  · exact witness 1385 1353 131 (by decide) nth31 special1484
  · exact witness 1386 1345 179 (by decide) nth40 special1524
  · exact witness 1387 1371 53 (by decide) nth15 special1424
  · exact witness 1388 1357 127 (by decide) nth30 special1484
  · exact witness 1389 1279 601 (by decide) nth109 special1880
  · exact witness 1390 1343 211 (by decide) nth46 special1554
  · exact witness 1391 1351 173 (by decide) nth39 special1524
  · exact witness 1392 1377 47 (by decide) nth14 special1424
  · exact witness 1393 1351 181 (by decide) nth41 special1532
  · exact witness 1394 1353 179 (by decide) nth40 special1532
  · exact witness 1395 1381 43 (by decide) nth13 special1424
  · exact witness 1396 1383 41 (by decide) nth12 special1424
  · exact witness 1397 1311 443 (by decide) nth85 special1754
  · exact witness 1398 1311 449 (by decide) nth86 special1760
  · exact witness 1399 1387 37 (by decide) nth11 special1424
  · exact witness 1400 1379 73 (by decide) nth20 special1452
  · exact witness 1401 1381 71 (by decide) nth19 special1452
  · exact witness 1402 1357 197 (by decide) nth44 special1554
  · exact witness 1403 1321 421 (by decide) nth81 special1742
  · exact witness 1404 1393 31 (by decide) nth10 special1424
  · exact witness 1405 1395 29 (by decide) nth9 special1424
  · exact witness 1406 1365 179 (by decide) nth40 special1544
  · exact witness 1407 1369 163 (by decide) nth37 special1532
  · exact witness 1408 1381 103 (by decide) nth26 special1484
  · exact witness 1409 1391 61 (by decide) nth17 special1452
  · exact witness 1410 1401 23 (by decide) nth8 special1424
  · exact witness 1411 1371 173 (by decide) nth39 special1544
  · exact witness 1412 1387 97 (by decide) nth24 special1484
  · exact witness 1413 1405 19 (by decide) nth7 special1424
  · exact witness 1414 1407 17 (by decide) nth6 special1424
  · exact witness 1415 1399 53 (by decide) nth15 special1452
  · exact witness 1416 1377 167 (by decide) nth38 special1544
  · exact witness 1417 1411 13 (by decide) nth5 special1424
  · exact witness 1418 1413 11 (by decide) nth4 special1424
  · exact witness 1419 1395 89 (by decide) nth23 special1484
  · exact witness 1420 1405 47 (by decide) nth14 special1452
  · exact witness 1421 1417 7 (by decide) nth3 special1424

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block28 (n : ℕ) (hl : 1422 ≤ n)
    (hu : n ≤ 1471) : Good n := by
  interval_cases n
  · exact witness 1422 1419 5 (by decide) nth2 special1424
  · exact witness 1423 1422 2 (by decide) nth0 special1424
  · exact witness 1424 1411 41 (by decide) nth12 special1452
  · exact witness 1425 1393 131 (by decide) nth31 special1524
  · exact witness 1426 1387 167 (by decide) nth38 special1554
  · exact witness 1427 1415 37 (by decide) nth11 special1452
  · exact witness 1428 1397 127 (by decide) nth30 special1524
  · exact witness 1429 1393 151 (by decide) nth35 special1544
  · exact witness 1430 1395 149 (by decide) nth34 special1544
  · exact witness 1431 1351 409 (by decide) nth79 special1760
  · exact witness 1432 1421 31 (by decide) nth10 special1452
  · exact witness 1433 1423 29 (by decide) nth9 special1452
  · exact witness 1434 1397 157 (by decide) nth36 special1554
  · exact witness 1435 1397 163 (by decide) nth37 special1560
  · exact witness 1436 1417 67 (by decide) nth18 special1484
  · exact witness 1437 1365 359 (by decide) nth71 special1724
  · exact witness 1438 1429 23 (by decide) nth8 special1452
  · exact witness 1439 1405 139 (by decide) nth33 special1544
  · exact witness 1440 1407 137 (by decide) nth32 special1544
  · exact witness 1441 1433 19 (by decide) nth7 special1452
  · exact witness 1442 1435 17 (by decide) nth6 special1452
  · exact witness 1443 1383 281 (by decide) nth59 special1664
  · exact witness 1444 1415 109 (by decide) nth28 special1524
  · exact witness 1445 1439 13 (by decide) nth5 special1452
  · exact witness 1446 1441 11 (by decide) nth4 special1452
  · exact witness 1447 1431 53 (by decide) nth15 special1484
  · exact witness 1448 1421 103 (by decide) nth26 special1524
  · exact witness 1449 1445 7 (by decide) nth3 special1452
  · exact witness 1450 1447 5 (by decide) nth2 special1452
  · exact witness 1451 1450 2 (by decide) nth0 special1452
  · exact witness 1452 1437 47 (by decide) nth14 special1484
  · exact witness 1453 1425 107 (by decide) nth27 special1532
  · exact witness 1454 1391 307 (by decide) nth62 special1698
  · exact witness 1455 1441 43 (by decide) nth13 special1484
  · exact witness 1456 1443 41 (by decide) nth12 special1484
  · exact witness 1457 1431 101 (by decide) nth25 special1532
  · exact witness 1458 1427 127 (by decide) nth30 special1554
  · exact witness 1459 1447 37 (by decide) nth11 special1484
  · exact witness 1460 1435 97 (by decide) nth24 special1532
  · exact witness 1461 1431 113 (by decide) nth29 special1544
  · exact witness 1462 1407 257 (by decide) nth54 special1664
  · exact witness 1463 1407 263 (by decide) nth55 special1670
  · exact witness 1464 1453 31 (by decide) nth10 special1484
  · exact witness 1465 1455 29 (by decide) nth9 special1484
  · exact witness 1466 1393 367 (by decide) nth72 special1760
  · exact witness 1467 1445 79 (by decide) nth21 special1524
  · exact witness 1468 1441 103 (by decide) nth26 special1544
  · exact witness 1469 1443 101 (by decide) nth25 special1544
  · exact witness 1470 1461 23 (by decide) nth8 special1484
  · exact witness 1471 1441 113 (by decide) nth29 special1554

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block29 (n : ℕ) (hl : 1472 ≤ n)
    (hu : n ≤ 1521) : Good n := by
  interval_cases n
  · exact witness 1472 1451 73 (by decide) nth20 special1524
  · exact witness 1473 1465 19 (by decide) nth7 special1484
  · exact witness 1474 1467 17 (by decide) nth6 special1484
  · exact witness 1475 1453 79 (by decide) nth21 special1532
  · exact witness 1476 1457 67 (by decide) nth18 special1524
  · exact witness 1477 1471 13 (by decide) nth5 special1484
  · exact witness 1478 1473 11 (by decide) nth4 special1484
  · exact witness 1479 1455 89 (by decide) nth23 special1544
  · exact witness 1480 1459 73 (by decide) nth20 special1532
  · exact witness 1481 1477 7 (by decide) nth3 special1484
  · exact witness 1482 1479 5 (by decide) nth2 special1484
  · exact witness 1483 1482 2 (by decide) nth0 special1484
  · exact witness 1484 1465 67 (by decide) nth18 special1532
  · exact witness 1485 1459 101 (by decide) nth25 special1560
  · exact witness 1486 1437 227 (by decide) nth48 special1664
  · exact witness 1487 1471 53 (by decide) nth15 special1524
  · exact witness 1488 1463 97 (by decide) nth24 special1560
  · exact witness 1489 1471 61 (by decide) nth17 special1532
  · exact witness 1490 1473 59 (by decide) nth16 special1532
  · exact witness 1491 1441 229 (by decide) nth49 special1670
  · exact witness 1492 1477 47 (by decide) nth14 special1524
  · exact witness 1493 1473 71 (by decide) nth19 special1544
  · exact witness 1494 1471 83 (by decide) nth22 special1554
  · exact witness 1495 1481 43 (by decide) nth13 special1524
  · exact witness 1496 1483 41 (by decide) nth12 special1524
  · exact witness 1497 1475 79 (by decide) nth21 special1554
  · exact witness 1498 1435 307 (by decide) nth62 special1742
  · exact witness 1499 1487 37 (by decide) nth11 special1524
  · exact witness 1500 1485 47 (by decide) nth14 special1532
  · exact witness 1501 1483 61 (by decide) nth17 special1544
  · exact witness 1502 1485 59 (by decide) nth16 special1544
  · exact witness 1503 1489 43 (by decide) nth13 special1532
  · exact witness 1504 1493 31 (by decide) nth10 special1524
  · exact witness 1505 1495 29 (by decide) nth9 special1524
  · exact witness 1506 1487 67 (by decide) nth18 special1554
  · exact witness 1507 1495 37 (by decide) nth11 special1532
  · exact witness 1508 1487 73 (by decide) nth20 special1560
  · exact witness 1509 1489 71 (by decide) nth19 special1560
  · exact witness 1510 1501 23 (by decide) nth8 special1524
  · exact witness 1511 1493 61 (by decide) nth17 special1554
  · exact witness 1512 1501 31 (by decide) nth10 special1532
  · exact witness 1513 1505 19 (by decide) nth7 special1524
  · exact witness 1514 1507 17 (by decide) nth6 special1524
  · exact witness 1515 1501 43 (by decide) nth13 special1544
  · exact witness 1516 1503 41 (by decide) nth12 special1544
  · exact witness 1517 1511 13 (by decide) nth5 special1524
  · exact witness 1518 1513 11 (by decide) nth4 special1524
  · exact witness 1519 1507 37 (by decide) nth11 special1544
  · exact witness 1520 1471 227 (by decide) nth48 special1698
  · exact witness 1521 1517 7 (by decide) nth3 special1524

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block30 (n : ℕ) (hl : 1522 ≤ n)
    (hu : n ≤ 1571) : Good n := by
  interval_cases n
  · exact witness 1522 1519 5 (by decide) nth2 special1524
  · exact witness 1523 1522 2 (by decide) nth0 special1524
  · exact witness 1524 1513 31 (by decide) nth10 special1544
  · exact witness 1525 1519 13 (by decide) nth5 special1532
  · exact witness 1526 1521 11 (by decide) nth4 special1532
  · exact witness 1527 1473 251 (by decide) nth53 special1724
  · exact witness 1528 1513 47 (by decide) nth14 special1560
  · exact witness 1529 1525 7 (by decide) nth3 special1532
  · exact witness 1530 1527 5 (by decide) nth2 special1532
  · exact witness 1531 1530 2 (by decide) nth0 special1532
  · exact witness 1532 1519 41 (by decide) nth12 special1560
  · exact witness 1533 1525 19 (by decide) nth7 special1544
  · exact witness 1534 1527 17 (by decide) nth6 special1544
  · exact witness 1535 1525 29 (by decide) nth9 special1554
  · exact witness 1536 1497 167 (by decide) nth38 special1664
  · exact witness 1537 1531 13 (by decide) nth5 special1544
  · exact witness 1538 1533 11 (by decide) nth4 special1544
  · exact witness 1539 1501 163 (by decide) nth37 special1664
  · exact witness 1540 1531 23 (by decide) nth8 special1554
  · exact witness 1541 1537 7 (by decide) nth3 special1544
  · exact witness 1542 1539 5 (by decide) nth2 special1544
  · exact witness 1543 1542 2 (by decide) nth0 special1544
  · exact witness 1544 1537 17 (by decide) nth6 special1554
  · exact witness 1545 1507 163 (by decide) nth37 special1670
  · exact witness 1546 1537 23 (by decide) nth8 special1560
  · exact witness 1547 1541 13 (by decide) nth5 special1554
  · exact witness 1548 1543 11 (by decide) nth4 special1554
  · exact witness 1549 1541 19 (by decide) nth7 special1560
  · exact witness 1550 1543 17 (by decide) nth6 special1560
  · exact witness 1551 1547 7 (by decide) nth3 special1554
  · exact witness 1552 1549 5 (by decide) nth2 special1554
  · exact witness 1553 1552 2 (by decide) nth0 special1554
  · exact witness 1554 1549 11 (by decide) nth4 special1560
  · exact witness 1555 1519 151 (by decide) nth35 special1670
  · exact witness 1556 1521 149 (by decide) nth34 special1670
  · exact witness 1557 1553 7 (by decide) nth3 special1560
  · exact witness 1558 1555 5 (by decide) nth2 special1560
  · exact witness 1559 1558 2 (by decide) nth0 special1560
  · exact witness 1560 1527 137 (by decide) nth32 special1664
  · exact witness 1561 1489 359 (by decide) nth71 special1848
  · exact witness 1562 1465 509 (by decide) nth96 special1974
  · exact witness 1563 1513 229 (by decide) nth49 special1742
  · exact witness 1564 1515 227 (by decide) nth48 special1742
  · exact witness 1565 1533 131 (by decide) nth31 special1664
  · exact witness 1566 1533 137 (by decide) nth32 special1670
  · exact witness 1567 1519 223 (by decide) nth47 special1742
  · exact witness 1568 1537 127 (by decide) nth30 special1664
  · exact witness 1569 1499 349 (by decide) nth69 special1848
  · exact witness 1570 1531 167 (by decide) nth38 special1698
  · exact witness 1571 1539 131 (by decide) nth31 special1670

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block31 (n : ℕ) (hl : 1572 ≤ n)
    (hu : n ≤ 1621) : Good n := by
  interval_cases n
  · exact witness 1572 1527 197 (by decide) nth44 special1724
  · exact witness 1573 1535 163 (by decide) nth37 special1698
  · exact witness 1574 1543 127 (by decide) nth30 special1670
  · exact witness 1575 1531 193 (by decide) nth43 special1724
  · exact witness 1576 1533 191 (by decide) nth42 special1724
  · exact witness 1577 1483 491 (by decide) nth93 special1974
  · exact witness 1578 1541 157 (by decide) nth36 special1698
  · exact witness 1579 1531 223 (by decide) nth47 special1754
  · exact witness 1580 1487 487 (by decide) nth92 special1974
  · exact witness 1581 1551 113 (by decide) nth29 special1664
  · exact witness 1582 1537 197 (by decide) nth44 special1734
  · exact witness 1583 1547 151 (by decide) nth35 special1698
  · exact witness 1584 1555 109 (by decide) nth28 special1664
  · exact witness 1585 1557 107 (by decide) nth27 special1664
  · exact witness 1586 1545 179 (by decide) nth40 special1724
  · exact witness 1587 1557 113 (by decide) nth29 special1670
  · exact witness 1588 1561 103 (by decide) nth26 special1664
  · exact witness 1589 1563 101 (by decide) nth25 special1664
  · exact witness 1590 1561 109 (by decide) nth28 special1670
  · exact witness 1591 1563 107 (by decide) nth27 special1670
  · exact witness 1592 1567 97 (by decide) nth24 special1664
  · exact witness 1593 1559 139 (by decide) nth33 special1698
  · exact witness 1594 1567 103 (by decide) nth26 special1670
  · exact witness 1595 1569 101 (by decide) nth25 special1670
  · exact witness 1596 1557 167 (by decide) nth38 special1724
  · exact witness 1597 1531 317 (by decide) nth65 special1848
  · exact witness 1598 1573 97 (by decide) nth24 special1670
  · exact witness 1599 1575 89 (by decide) nth23 special1664
  · exact witness 1600 1535 313 (by decide) nth64 special1848
  · exact witness 1601 1561 173 (by decide) nth39 special1734
  · exact witness 1602 1571 127 (by decide) nth30 special1698
  · exact witness 1603 1561 181 (by decide) nth41 special1742
  · exact witness 1604 1581 83 (by decide) nth22 special1664
  · exact witness 1605 1581 89 (by decide) nth23 special1670
  · exact witness 1606 1567 167 (by decide) nth38 special1734
  · exact witness 1607 1585 79 (by decide) nth21 special1664
  · exact witness 1608 1563 197 (by decide) nth44 special1760
  · exact witness 1609 1573 151 (by decide) nth35 special1724
  · exact witness 1610 1587 83 (by decide) nth22 special1670
  · exact witness 1611 1567 193 (by decide) nth43 special1760
  · exact witness 1612 1591 73 (by decide) nth20 special1664
  · exact witness 1613 1593 71 (by decide) nth19 special1664
  · exact witness 1614 1577 157 (by decide) nth36 special1734
  · exact witness 1615 1585 113 (by decide) nth29 special1698
  · exact witness 1616 1597 67 (by decide) nth18 special1664
  · exact witness 1617 1579 163 (by decide) nth37 special1742
  · exact witness 1618 1597 73 (by decide) nth20 special1670
  · exact witness 1619 1599 71 (by decide) nth19 special1670
  · exact witness 1620 1587 137 (by decide) nth32 special1724
  · exact witness 1621 1603 61 (by decide) nth17 special1664

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block32 (n : ℕ) (hl : 1622 ≤ n)
    (hu : n ≤ 1671) : Good n := by
  interval_cases n
  · exact witness 1622 1605 59 (by decide) nth16 special1664
  · exact witness 1623 1597 101 (by decide) nth25 special1698
  · exact witness 1624 1529 499 (by decide) nth94 special2028
  · exact witness 1625 1593 131 (by decide) nth31 special1724
  · exact witness 1626 1601 97 (by decide) nth24 special1698
  · exact witness 1627 1611 53 (by decide) nth15 special1664
  · exact witness 1628 1611 59 (by decide) nth16 special1670
  · exact witness 1629 1595 139 (by decide) nth33 special1734
  · exact witness 1630 1597 137 (by decide) nth32 special1734
  · exact witness 1631 1537 491 (by decide) nth93 special2028
  · exact witness 1632 1617 47 (by decide) nth14 special1664
  · exact witness 1633 1617 53 (by decide) nth15 special1670
  · exact witness 1634 1597 157 (by decide) nth36 special1754
  · exact witness 1635 1621 43 (by decide) nth13 special1664
  · exact witness 1636 1623 41 (by decide) nth12 special1664
  · exact witness 1637 1603 139 (by decide) nth33 special1742
  · exact witness 1638 1623 47 (by decide) nth14 special1670
  · exact witness 1639 1627 37 (by decide) nth11 special1664
  · exact witness 1640 1605 149 (by decide) nth34 special1754
  · exact witness 1641 1627 43 (by decide) nth13 special1670
  · exact witness 1642 1629 41 (by decide) nth12 special1670
  · exact witness 1643 1611 131 (by decide) nth31 special1742
  · exact witness 1644 1633 31 (by decide) nth10 special1664
  · exact witness 1645 1635 29 (by decide) nth9 special1664
  · exact witness 1646 1625 73 (by decide) nth20 special1698
  · exact witness 1647 1627 71 (by decide) nth19 special1698
  · exact witness 1648 1621 103 (by decide) nth26 special1724
  · exact witness 1649 1623 101 (by decide) nth25 special1724
  · exact witness 1650 1641 23 (by decide) nth8 special1664
  · exact witness 1651 1641 29 (by decide) nth9 special1670
  · exact witness 1652 1627 97 (by decide) nth24 special1724
  · exact witness 1653 1645 19 (by decide) nth7 special1664
  · exact witness 1654 1647 17 (by decide) nth6 special1664
  · exact witness 1655 1637 61 (by decide) nth17 special1698
  · exact witness 1656 1647 23 (by decide) nth8 special1670
  · exact witness 1657 1651 13 (by decide) nth5 special1664
  · exact witness 1658 1653 11 (by decide) nth4 special1664
  · exact witness 1659 1651 19 (by decide) nth7 special1670
  · exact witness 1660 1653 17 (by decide) nth6 special1670
  · exact witness 1661 1657 7 (by decide) nth3 special1664
  · exact witness 1662 1659 5 (by decide) nth2 special1664
  · exact witness 1663 1662 2 (by decide) nth0 special1664
  · exact witness 1664 1659 11 (by decide) nth4 special1670
  · exact witness 1665 1535 733 (by decide) nth129 special2268
  · exact witness 1666 1651 47 (by decide) nth14 special1698
  · exact witness 1667 1663 7 (by decide) nth3 special1670
  · exact witness 1668 1665 5 (by decide) nth2 special1670
  · exact witness 1669 1668 2 (by decide) nth0 special1670
  · exact witness 1670 1657 41 (by decide) nth12 special1698
  · exact witness 1671 1641 113 (by decide) nth29 special1754

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block33 (n : ℕ) (hl : 1672 ≤ n)
    (hu : n ≤ 1721) : Good n := by
  interval_cases n
  · exact witness 1672 1651 73 (by decide) nth20 special1724
  · exact witness 1673 1661 37 (by decide) nth11 special1698
  · exact witness 1674 1651 83 (by decide) nth22 special1734
  · exact witness 1675 1647 107 (by decide) nth27 special1754
  · exact witness 1676 1657 67 (by decide) nth18 special1724
  · exact witness 1677 1655 79 (by decide) nth21 special1734
  · exact witness 1678 1667 31 (by decide) nth10 special1698
  · exact witness 1679 1669 29 (by decide) nth9 special1698
  · exact witness 1680 1651 109 (by decide) nth28 special1760
  · exact witness 1681 1663 61 (by decide) nth17 special1724
  · exact witness 1682 1665 59 (by decide) nth16 special1724
  · exact witness 1683 1663 71 (by decide) nth19 special1734
  · exact witness 1684 1675 23 (by decide) nth8 special1698
  · exact witness 1685 1663 79 (by decide) nth21 special1742
  · exact witness 1686 1667 67 (by decide) nth18 special1734
  · exact witness 1687 1679 19 (by decide) nth7 special1698
  · exact witness 1688 1681 17 (by decide) nth6 special1698
  · exact witness 1689 1665 89 (by decide) nth23 special1754
  · exact witness 1690 1669 73 (by decide) nth20 special1742
  · exact witness 1691 1685 13 (by decide) nth5 special1698
  · exact witness 1692 1687 11 (by decide) nth4 special1698
  · exact witness 1693 1641 239 (by decide) nth51 special1880
  · exact witness 1694 1675 67 (by decide) nth18 special1742
  · exact witness 1695 1691 7 (by decide) nth3 special1698
  · exact witness 1696 1693 5 (by decide) nth2 special1698
  · exact witness 1697 1696 2 (by decide) nth0 special1698
  · exact witness 1698 1647 233 (by decide) nth50 special1880
  · exact witness 1699 1687 37 (by decide) nth11 special1724
  · exact witness 1700 1683 59 (by decide) nth16 special1742
  · exact witness 1701 1651 229 (by decide) nth49 special1880
  · exact witness 1702 1687 47 (by decide) nth14 special1734
  · exact witness 1703 1683 71 (by decide) nth19 special1754
  · exact witness 1704 1693 31 (by decide) nth10 special1724
  · exact witness 1705 1695 29 (by decide) nth9 special1724
  · exact witness 1706 1693 41 (by decide) nth12 special1734
  · exact witness 1707 1581 701 (by decide) nth125 special2282
  · exact witness 1708 1687 73 (by decide) nth20 special1760
  · exact witness 1709 1697 37 (by decide) nth11 special1734
  · exact witness 1710 1701 23 (by decide) nth8 special1724
  · exact witness 1711 1693 61 (by decide) nth17 special1754
  · exact witness 1712 1695 59 (by decide) nth16 special1754
  · exact witness 1713 1705 19 (by decide) nth7 special1724
  · exact witness 1714 1707 17 (by decide) nth6 special1724
  · exact witness 1715 1705 29 (by decide) nth9 special1734
  · exact witness 1716 1669 211 (by decide) nth46 special1880
  · exact witness 1717 1711 13 (by decide) nth5 special1724
  · exact witness 1718 1713 11 (by decide) nth4 special1724
  · exact witness 1719 1661 271 (by decide) nth57 special1932
  · exact witness 1720 1711 23 (by decide) nth8 special1734
  · exact witness 1721 1717 7 (by decide) nth3 special1724

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block34 (n : ℕ) (hl : 1722 ≤ n)
    (hu : n ≤ 1771) : Good n := by
  interval_cases n
  · exact witness 1722 1719 5 (by decide) nth2 special1724
  · exact witness 1723 1722 2 (by decide) nth0 special1724
  · exact witness 1724 1717 17 (by decide) nth6 special1734
  · exact witness 1725 1711 43 (by decide) nth13 special1754
  · exact witness 1726 1713 41 (by decide) nth12 special1754
  · exact witness 1727 1721 13 (by decide) nth5 special1734
  · exact witness 1728 1723 11 (by decide) nth4 special1734
  · exact witness 1729 1717 37 (by decide) nth11 special1754
  · exact witness 1730 1675 257 (by decide) nth54 special1932
  · exact witness 1731 1727 7 (by decide) nth3 special1734
  · exact witness 1732 1729 5 (by decide) nth2 special1734
  · exact witness 1733 1732 2 (by decide) nth0 special1734
  · exact witness 1734 1723 31 (by decide) nth10 special1754
  · exact witness 1735 1729 13 (by decide) nth5 special1742
  · exact witness 1736 1731 11 (by decide) nth4 special1742
  · exact witness 1737 1641 503 (by decide) nth95 special2144
  · exact witness 1738 1643 499 (by decide) nth94 special2142
  · exact witness 1739 1735 7 (by decide) nth3 special1742
  · exact witness 1740 1737 5 (by decide) nth2 special1742
  · exact witness 1741 1740 2 (by decide) nth0 special1742
  · exact witness 1742 1701 179 (by decide) nth40 special1880
  · exact witness 1743 1735 19 (by decide) nth7 special1754
  · exact witness 1744 1737 17 (by decide) nth6 special1754
  · exact witness 1745 1693 239 (by decide) nth51 special1932
  · exact witness 1746 1737 23 (by decide) nth8 special1760
  · exact witness 1747 1741 13 (by decide) nth5 special1754
  · exact witness 1748 1743 11 (by decide) nth4 special1754
  · exact witness 1749 1741 19 (by decide) nth7 special1760
  · exact witness 1750 1743 17 (by decide) nth6 special1760
  · exact witness 1751 1747 7 (by decide) nth3 special1754
  · exact witness 1752 1749 5 (by decide) nth2 special1754
  · exact witness 1753 1752 2 (by decide) nth0 special1754
  · exact witness 1754 1749 11 (by decide) nth4 special1760
  · exact witness 1755 1717 163 (by decide) nth37 special1880
  · exact witness 1756 1697 277 (by decide) nth58 special1974
  · exact witness 1757 1753 7 (by decide) nth3 special1760
  · exact witness 1758 1755 5 (by decide) nth2 special1760
  · exact witness 1759 1758 2 (by decide) nth0 special1760
  · exact witness 1760 1723 157 (by decide) nth36 special1880
  · exact witness 1761 1703 271 (by decide) nth57 special1974
  · exact witness 1762 1705 269 (by decide) nth56 special1974
  · exact witness 1763 1685 397 (by decide) nth77 special2082
  · exact witness 1764 1697 331 (by decide) nth66 special2028
  · exact witness 1765 1735 113 (by decide) nth29 special1848
  · exact witness 1766 1731 149 (by decide) nth34 special1880
  · exact witness 1767 1711 263 (by decide) nth55 special1974
  · exact witness 1768 1739 109 (by decide) nth28 special1848
  · exact witness 1769 1741 107 (by decide) nth27 special1848
  · exact witness 1770 1693 389 (by decide) nth76 special2082
  · exact witness 1771 1681 463 (by decide) nth89 special2144

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block35 (n : ℕ) (hl : 1772 ≤ n)
    (hu : n ≤ 1821) : Good n := by
  interval_cases n
  · exact witness 1772 1745 103 (by decide) nth26 special1848
  · exact witness 1773 1747 101 (by decide) nth25 special1848
  · exact witness 1774 1577 1201 (by decide) nth196 special2778
  · exact witness 1775 1741 139 (by decide) nth33 special1880
  · exact witness 1776 1751 97 (by decide) nth24 special1848
  · exact witness 1777 1723 251 (by decide) nth53 special1974
  · exact witness 1778 1703 379 (by decide) nth74 special2082
  · exact witness 1779 1733 199 (by decide) nth45 special1932
  · exact witness 1780 1735 197 (by decide) nth44 special1932
  · exact witness 1781 1749 131 (by decide) nth31 special1880
  · exact witness 1782 1695 449 (by decide) nth86 special2144
  · exact witness 1783 1759 89 (by decide) nth23 special1848
  · exact witness 1784 1753 127 (by decide) nth30 special1880
  · exact witness 1785 1699 443 (by decide) nth85 special2142
  · exact witness 1786 1733 241 (by decide) nth52 special1974
  · exact witness 1787 1735 239 (by decide) nth51 special1974
  · exact witness 1788 1765 83 (by decide) nth22 special1848
  · exact witness 1789 1687 557 (by decide) nth101 special2244
  · exact witness 1790 1705 439 (by decide) nth84 special2144
  · exact witness 1791 1769 79 (by decide) nth21 special1848
  · exact witness 1792 1741 233 (by decide) nth50 special1974
  · exact witness 1793 1751 181 (by decide) nth41 special1932
  · exact witness 1794 1753 179 (by decide) nth40 special1932
  · exact witness 1795 1745 229 (by decide) nth49 special1974
  · exact witness 1796 1775 73 (by decide) nth20 special1848
  · exact witness 1797 1777 71 (by decide) nth19 special1848
  · exact witness 1798 1697 547 (by decide) nth100 special2244
  · exact witness 1799 1759 173 (by decide) nth39 special1932
  · exact witness 1800 1781 67 (by decide) nth18 special1848
  · exact witness 1801 1773 107 (by decide) nth27 special1880
  · exact witness 1802 1705 509 (by decide) nth96 special2214
  · exact witness 1803 1733 349 (by decide) nth69 special2082
  · exact witness 1804 1777 103 (by decide) nth26 special1880
  · exact witness 1805 1787 61 (by decide) nth17 special1848
  · exact witness 1806 1789 59 (by decide) nth16 special1848
  · exact witness 1807 1769 163 (by decide) nth37 special1932
  · exact witness 1808 1783 97 (by decide) nth24 special1880
  · exact witness 1809 1705 569 (by decide) nth103 special2274
  · exact witness 1810 1763 211 (by decide) nth46 special1974
  · exact witness 1811 1795 53 (by decide) nth15 special1848
  · exact witness 1812 1775 157 (by decide) nth36 special1932
  · exact witness 1813 1745 337 (by decide) nth67 special2082
  · exact witness 1814 1711 563 (by decide) nth102 special2274
  · exact witness 1815 1791 89 (by decide) nth23 special1880
  · exact witness 1816 1801 47 (by decide) nth14 special1848
  · exact witness 1817 1781 151 (by decide) nth35 special1932
  · exact witness 1818 1783 149 (by decide) nth34 special1932
  · exact witness 1819 1805 43 (by decide) nth13 special1848
  · exact witness 1820 1807 41 (by decide) nth12 special1848
  · exact witness 1821 1775 199 (by decide) nth45 special1974

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block36 (n : ℕ) (hl : 1822 ≤ n)
    (hu : n ≤ 1871) : Good n := by
  interval_cases n
  · exact witness 1822 1777 197 (by decide) nth44 special1974
  · exact witness 1823 1811 37 (by decide) nth11 special1848
  · exact witness 1824 1687 773 (by decide) nth136 special2460
  · exact witness 1825 1781 193 (by decide) nth43 special1974
  · exact witness 1826 1783 191 (by decide) nth42 special1974
  · exact witness 1827 1793 139 (by decide) nth33 special1932
  · exact witness 1828 1817 31 (by decide) nth10 special1848
  · exact witness 1829 1819 29 (by decide) nth9 special1848
  · exact witness 1830 1753 389 (by decide) nth76 special2142
  · exact witness 1831 1777 251 (by decide) nth53 special2028
  · exact witness 1832 1813 67 (by decide) nth18 special1880
  · exact witness 1833 1801 131 (by decide) nth31 special1932
  · exact witness 1834 1825 23 (by decide) nth8 special1848
  · exact witness 1835 1793 181 (by decide) nth41 special1974
  · exact witness 1836 1805 127 (by decide) nth30 special1932
  · exact witness 1837 1829 19 (by decide) nth7 special1848
  · exact witness 1838 1831 17 (by decide) nth6 special1848
  · exact witness 1839 1733 577 (by decide) nth105 special2310
  · exact witness 1840 1787 241 (by decide) nth52 special2028
  · exact witness 1841 1835 13 (by decide) nth5 special1848
  · exact witness 1842 1837 11 (by decide) nth4 special1848
  · exact witness 1843 1827 53 (by decide) nth15 special1880
  · exact witness 1844 1745 523 (by decide) nth98 special2268
  · exact witness 1845 1841 7 (by decide) nth3 special1848
  · exact witness 1846 1843 5 (by decide) nth2 special1848
  · exact witness 1847 1846 2 (by decide) nth0 special1848
  · exact witness 1848 1833 47 (by decide) nth14 special1880
  · exact witness 1849 1819 113 (by decide) nth29 special1932
  · exact witness 1850 1801 227 (by decide) nth48 special2028
  · exact witness 1851 1837 43 (by decide) nth13 special1880
  · exact witness 1852 1839 41 (by decide) nth12 special1880
  · exact witness 1853 1825 107 (by decide) nth27 special1932
  · exact witness 1854 1817 157 (by decide) nth36 special1974
  · exact witness 1855 1843 37 (by decide) nth11 special1880
  · exact witness 1856 1829 103 (by decide) nth26 special1932
  · exact witness 1857 1831 101 (by decide) nth25 special1932
  · exact witness 1858 1759 523 (by decide) nth98 special2282
  · exact witness 1859 1823 151 (by decide) nth35 special1974
  · exact witness 1860 1849 31 (by decide) nth10 special1880
  · exact witness 1861 1851 29 (by decide) nth9 special1880
  · exact witness 1862 1791 353 (by decide) nth70 special2144
  · exact witness 1863 1793 349 (by decide) nth69 special2142
  · exact witness 1864 1817 211 (by decide) nth46 special2028
  · exact witness 1865 1795 349 (by decide) nth69 special2144
  · exact witness 1866 1857 23 (by decide) nth8 special1880
  · exact witness 1867 1843 89 (by decide) nth23 special1932
  · exact witness 1868 1777 467 (by decide) nth90 special2244
  · exact witness 1869 1861 19 (by decide) nth7 special1880
  · exact witness 1870 1863 17 (by decide) nth6 special1880
  · exact witness 1871 1781 463 (by decide) nth89 special2244

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block37 (n : ℕ) (hl : 1872 ≤ n)
    (hu : n ≤ 1921) : Good n := by
  interval_cases n
  · exact witness 1872 1849 83 (by decide) nth22 special1932
  · exact witness 1873 1867 13 (by decide) nth5 special1880
  · exact witness 1874 1869 11 (by decide) nth4 special1880
  · exact witness 1875 1853 79 (by decide) nth21 special1932
  · exact witness 1876 1831 197 (by decide) nth44 special2028
  · exact witness 1877 1873 7 (by decide) nth3 special1880
  · exact witness 1878 1875 5 (by decide) nth2 special1880
  · exact witness 1879 1878 2 (by decide) nth0 special1880
  · exact witness 1880 1859 73 (by decide) nth20 special1932
  · exact witness 1881 1861 71 (by decide) nth19 special1932
  · exact witness 1882 1795 449 (by decide) nth86 special2244
  · exact witness 1883 1765 647 (by decide) nth117 special2412
  · exact witness 1884 1865 67 (by decide) nth18 special1932
  · exact witness 1885 1831 251 (by decide) nth53 special2082
  · exact witness 1886 1789 509 (by decide) nth96 special2298
  · exact witness 1887 1801 443 (by decide) nth85 special2244
  · exact witness 1888 1795 487 (by decide) nth92 special2282
  · exact witness 1889 1871 61 (by decide) nth17 special1932
  · exact witness 1890 1873 59 (by decide) nth16 special1932
  · exact witness 1891 1861 113 (by decide) nth29 special1974
  · exact witness 1892 1813 401 (by decide) nth78 special2214
  · exact witness 1893 1827 317 (by decide) nth65 special2144
  · exact witness 1894 1865 109 (by decide) nth28 special1974
  · exact witness 1895 1879 53 (by decide) nth15 special1932
  · exact witness 1896 1831 313 (by decide) nth64 special2144
  · exact witness 1897 1833 311 (by decide) nth63 special2144
  · exact witness 1898 1871 103 (by decide) nth26 special1974
  · exact witness 1899 1873 101 (by decide) nth25 special1974
  · exact witness 1900 1885 47 (by decide) nth14 special1932
  · exact witness 1901 1811 463 (by decide) nth89 special2274
  · exact witness 1902 1877 97 (by decide) nth24 special1974
  · exact witness 1903 1889 43 (by decide) nth13 special1932
  · exact witness 1904 1891 41 (by decide) nth12 special1932
  · exact witness 1905 1823 421 (by decide) nth81 special2244
  · exact witness 1906 1825 419 (by decide) nth80 special2244
  · exact witness 1907 1895 37 (by decide) nth11 special1932
  · exact witness 1908 1871 157 (by decide) nth36 special2028
  · exact witness 1909 1885 89 (by decide) nth23 special1974
  · exact witness 1910 1835 379 (by decide) nth74 special2214
  · exact witness 1911 1849 293 (by decide) nth61 special2142
  · exact witness 1912 1901 31 (by decide) nth10 special1932
  · exact witness 1913 1903 29 (by decide) nth9 special1932
  · exact witness 1914 1891 83 (by decide) nth22 special1974
  · exact witness 1915 1841 373 (by decide) nth73 special2214
  · exact witness 1916 1823 487 (by decide) nth92 special2310
  · exact witness 1917 1895 79 (by decide) nth21 special1974
  · exact witness 1918 1909 23 (by decide) nth8 special1932
  · exact witness 1919 1835 433 (by decide) nth83 special2268
  · exact witness 1920 1859 283 (by decide) nth60 special2142
  · exact witness 1921 1913 19 (by decide) nth7 special1932

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block38 (n : ℕ) (hl : 1922 ≤ n)
    (hu : n ≤ 1971) : Good n := by
  interval_cases n
  · exact witness 1922 1915 17 (by decide) nth6 special1932
  · exact witness 1923 1903 71 (by decide) nth19 special1974
  · exact witness 1924 1891 137 (by decide) nth32 special2028
  · exact witness 1925 1919 13 (by decide) nth5 special1932
  · exact witness 1926 1921 11 (by decide) nth4 special1932
  · exact witness 1927 1855 359 (by decide) nth71 special2214
  · exact witness 1928 1843 439 (by decide) nth84 special2282
  · exact witness 1929 1925 7 (by decide) nth3 special1932
  · exact witness 1930 1927 5 (by decide) nth2 special1932
  · exact witness 1931 1930 2 (by decide) nth0 special1932
  · exact witness 1932 1915 59 (by decide) nth16 special1974
  · exact witness 1933 1889 193 (by decide) nth43 special2082
  · exact witness 1934 1891 191 (by decide) nth42 special2082
  · exact witness 1935 1879 263 (by decide) nth55 special2142
  · exact witness 1936 1867 347 (by decide) nth68 special2214
  · exact witness 1937 1921 53 (by decide) nth15 special1974
  · exact witness 1938 1849 461 (by decide) nth88 special2310
  · exact witness 1939 1859 409 (by decide) nth79 special2268
  · exact witness 1940 1885 257 (by decide) nth54 special2142
  · exact witness 1941 1855 443 (by decide) nth85 special2298
  · exact witness 1942 1927 47 (by decide) nth14 special1974
  · exact witness 1943 1901 181 (by decide) nth41 special2082
  · exact witness 1944 1903 179 (by decide) nth40 special2082
  · exact witness 1945 1931 43 (by decide) nth13 special1974
  · exact witness 1946 1933 41 (by decide) nth12 special1974
  · exact witness 1947 1893 251 (by decide) nth53 special2144
  · exact witness 1948 1919 109 (by decide) nth28 special2028
  · exact witness 1949 1937 37 (by decide) nth11 special1974
  · exact witness 1950 1883 331 (by decide) nth66 special2214
  · exact witness 1951 1789 953 (by decide) nth161 special2742
  · exact witness 1952 1925 103 (by decide) nth26 special2028
  · exact witness 1953 1927 101 (by decide) nth25 special2028
  · exact witness 1954 1943 31 (by decide) nth10 special1974
  · exact witness 1955 1945 29 (by decide) nth9 special1974
  · exact witness 1956 1931 97 (by decide) nth24 special2028
  · exact witness 1957 1919 163 (by decide) nth37 special2082
  · exact witness 1958 1867 467 (by decide) nth90 special2334
  · exact witness 1959 1877 421 (by decide) nth81 special2298
  · exact witness 1960 1951 23 (by decide) nth8 special1974
  · exact witness 1961 1885 383 (by decide) nth75 special2268
  · exact witness 1962 1925 157 (by decide) nth36 special2082
  · exact witness 1963 1955 19 (by decide) nth7 special1974
  · exact witness 1964 1957 17 (by decide) nth6 special1974
  · exact witness 1965 1915 229 (by decide) nth49 special2144
  · exact witness 1966 1917 227 (by decide) nth48 special2144
  · exact witness 1967 1961 13 (by decide) nth5 special1974
  · exact witness 1968 1963 11 (by decide) nth4 special1974
  · exact witness 1969 1921 223 (by decide) nth47 special2144
  · exact witness 1970 1907 307 (by decide) nth62 special2214
  · exact witness 1971 1967 7 (by decide) nth3 special1974

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block39 (n : ℕ) (hl : 1972 ≤ n)
    (hu : n ≤ 2021) : Good n := by
  interval_cases n
  · exact witness 1972 1969 5 (by decide) nth2 special1974
  · exact witness 1973 1972 2 (by decide) nth0 special1974
  · exact witness 1974 1901 367 (by decide) nth72 special2268
  · exact witness 1975 1907 337 (by decide) nth67 special2244
  · exact witness 1976 1955 73 (by decide) nth20 special2028
  · exact witness 1977 1957 71 (by decide) nth19 special2028
  · exact witness 1978 1945 137 (by decide) nth32 special2082
  · exact witness 1979 1901 397 (by decide) nth77 special2298
  · exact witness 1980 1961 67 (by decide) nth18 special2028
  · exact witness 1981 1909 359 (by decide) nth71 special2268
  · exact witness 1982 1877 571 (by decide) nth104 special2448
  · exact witness 1983 1951 131 (by decide) nth31 special2082
  · exact witness 1984 1783 1229 (by decide) nth200 special3012
  · exact witness 1985 1967 61 (by decide) nth17 special2028
  · exact witness 1986 1969 59 (by decide) nth16 special2028
  · exact witness 1987 1915 359 (by decide) nth71 special2274
  · exact witness 1988 1915 367 (by decide) nth72 special2282
  · exact witness 1989 1943 199 (by decide) nth45 special2142
  · exact witness 1990 1945 197 (by decide) nth44 special2142
  · exact witness 1991 1975 53 (by decide) nth15 special2028
  · exact witness 1992 1947 197 (by decide) nth44 special2144
  · exact witness 1993 1949 193 (by decide) nth43 special2142
  · exact witness 1994 1951 191 (by decide) nth42 special2142
  · exact witness 1995 1951 193 (by decide) nth43 special2144
  · exact witness 1996 1981 47 (by decide) nth14 special2028
  · exact witness 1997 1933 311 (by decide) nth63 special2244
  · exact witness 1998 1921 389 (by decide) nth76 special2310
  · exact witness 1999 1985 43 (by decide) nth13 special2028
  · exact witness 2000 1987 41 (by decide) nth12 special2028
  · exact witness 2001 1943 271 (by decide) nth57 special2214
  · exact witness 2002 1973 109 (by decide) nth28 special2082
  · exact witness 2003 1991 37 (by decide) nth11 special2028
  · exact witness 2004 1963 179 (by decide) nth40 special2142
  · exact witness 2005 1963 181 (by decide) nth41 special2144
  · exact witness 2006 1979 103 (by decide) nth26 special2082
  · exact witness 2007 1981 101 (by decide) nth25 special2082
  · exact witness 2008 1997 31 (by decide) nth10 special2028
  · exact witness 2009 1999 29 (by decide) nth9 special2028
  · exact witness 2010 1985 97 (by decide) nth24 special2082
  · exact witness 2011 1971 173 (by decide) nth39 special2144
  · exact witness 2012 1957 257 (by decide) nth54 special2214
  · exact witness 2013 1951 293 (by decide) nth61 special2244
  · exact witness 2014 2005 23 (by decide) nth8 special2028
  · exact witness 2015 1937 397 (by decide) nth77 special2334
  · exact witness 2016 1977 167 (by decide) nth38 special2144
  · exact witness 2017 2009 19 (by decide) nth7 special2028
  · exact witness 2018 2011 17 (by decide) nth6 special2028
  · exact witness 2019 1981 163 (by decide) nth37 special2144
  · exact witness 2020 1955 313 (by decide) nth64 special2268
  · exact witness 2021 2015 13 (by decide) nth5 special2028

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block40 (n : ℕ) (hl : 2022 ≤ n)
    (hu : n ≤ 2071) : Good n := by
  interval_cases n
  · exact witness 2022 2017 11 (by decide) nth4 special2028
  · exact witness 2023 1963 281 (by decide) nth59 special2244
  · exact witness 2024 1987 157 (by decide) nth36 special2144
  · exact witness 2025 2021 7 (by decide) nth3 special2028
  · exact witness 2026 2023 5 (by decide) nth2 special2028
  · exact witness 2027 2026 2 (by decide) nth0 special2028
  · exact witness 2028 1993 149 (by decide) nth34 special2142
  · exact witness 2029 1993 151 (by decide) nth35 special2144
  · exact witness 2030 2009 73 (by decide) nth20 special2082
  · exact witness 2031 2011 71 (by decide) nth19 special2082
  · exact witness 2032 1981 233 (by decide) nth50 special2214
  · exact witness 2033 1885 857 (by decide) nth147 special2742
  · exact witness 2034 2015 67 (by decide) nth18 special2082
  · exact witness 2035 1985 229 (by decide) nth49 special2214
  · exact witness 2036 1987 227 (by decide) nth48 special2214
  · exact witness 2037 2003 139 (by decide) nth33 special2142
  · exact witness 2038 2005 137 (by decide) nth32 special2142
  · exact witness 2039 2021 61 (by decide) nth17 special2082
  · exact witness 2040 2023 59 (by decide) nth16 special2082
  · exact witness 2041 1973 337 (by decide) nth67 special2310
  · exact witness 2042 1987 257 (by decide) nth54 special2244
  · exact witness 2043 2011 131 (by decide) nth31 special2142
  · exact witness 2044 1949 499 (by decide) nth94 special2448
  · exact witness 2045 2029 53 (by decide) nth15 special2082
  · exact witness 2046 2015 127 (by decide) nth30 special2142
  · exact witness 2047 1993 251 (by decide) nth53 special2244
  · exact witness 2048 2017 127 (by decide) nth30 special2144
  · exact witness 2049 1961 457 (by decide) nth87 special2418
  · exact witness 2050 2035 47 (by decide) nth14 special2082
  · exact witness 2051 1989 293 (by decide) nth61 special2282
  · exact witness 2052 1991 283 (by decide) nth60 special2274
  · exact witness 2053 2039 43 (by decide) nth13 special2082
  · exact witness 2054 2041 41 (by decide) nth12 special2082
  · exact witness 2055 1997 271 (by decide) nth57 special2268
  · exact witness 2056 2003 241 (by decide) nth52 special2244
  · exact witness 2057 2045 37 (by decide) nth11 special2082
  · exact witness 2058 1973 439 (by decide) nth84 special2412
  · exact witness 2059 2029 113 (by decide) nth29 special2142
  · exact witness 2060 1999 283 (by decide) nth60 special2282
  · exact witness 2061 2031 113 (by decide) nth29 special2144
  · exact witness 2062 2051 31 (by decide) nth10 special2082
  · exact witness 2063 2053 29 (by decide) nth9 special2082
  · exact witness 2064 2035 109 (by decide) nth28 special2144
  · exact witness 2065 2037 107 (by decide) nth27 special2144
  · exact witness 2066 2039 103 (by decide) nth26 special2142
  · exact witness 2067 2041 101 (by decide) nth25 special2142
  · exact witness 2068 2059 23 (by decide) nth8 special2082
  · exact witness 2069 2043 101 (by decide) nth25 special2144
  · exact witness 2070 2045 97 (by decide) nth24 special2142
  · exact witness 2071 2063 19 (by decide) nth7 special2082

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block41 (n : ℕ) (hl : 2072 ≤ n)
    (hu : n ≤ 2121) : Good n := by
  interval_cases n
  · exact witness 2072 2065 17 (by decide) nth6 special2082
  · exact witness 2073 1991 421 (by decide) nth81 special2412
  · exact witness 2074 1993 419 (by decide) nth80 special2412
  · exact witness 2075 2069 13 (by decide) nth5 special2082
  · exact witness 2076 2071 11 (by decide) nth4 special2082
  · exact witness 2077 2053 89 (by decide) nth23 special2142
  · exact witness 2078 1847 1453 (by decide) nth230 special3300
  · exact witness 2079 2075 7 (by decide) nth3 special2082
  · exact witness 2080 2077 5 (by decide) nth2 special2082
  · exact witness 2081 2080 2 (by decide) nth0 special2082
  · exact witness 2082 2059 83 (by decide) nth22 special2142
  · exact witness 2083 2017 317 (by decide) nth65 special2334
  · exact witness 2084 2061 83 (by decide) nth22 special2144
  · exact witness 2085 2063 79 (by decide) nth21 special2142
  · exact witness 2086 2047 167 (by decide) nth38 special2214
  · exact witness 2087 2065 79 (by decide) nth21 special2144
  · exact witness 2088 2027 283 (by decide) nth60 special2310
  · exact witness 2089 2051 163 (by decide) nth37 special2214
  · exact witness 2090 2069 73 (by decide) nth20 special2142
  · exact witness 2091 2071 71 (by decide) nth19 special2142
  · exact witness 2092 2071 73 (by decide) nth20 special2144
  · exact witness 2093 2073 71 (by decide) nth19 special2144
  · exact witness 2094 2075 67 (by decide) nth18 special2142
  · exact witness 2095 2051 193 (by decide) nth43 special2244
  · exact witness 2096 2077 67 (by decide) nth18 special2144
  · exact witness 2097 2039 271 (by decide) nth57 special2310
  · exact witness 2098 2041 269 (by decide) nth56 special2310
  · exact witness 2099 2081 61 (by decide) nth17 special2142
  · exact witness 2100 2083 59 (by decide) nth16 special2142
  · exact witness 2101 2083 61 (by decide) nth17 special2144
  · exact witness 2102 2085 59 (by decide) nth16 special2144
  · exact witness 2103 2053 229 (by decide) nth49 special2282
  · exact witness 2104 2057 211 (by decide) nth46 special2268
  · exact witness 2105 2089 53 (by decide) nth15 special2142
  · exact witness 2106 2065 179 (by decide) nth40 special2244
  · exact witness 2107 2091 53 (by decide) nth15 special2144
  · exact witness 2108 2053 257 (by decide) nth54 special2310
  · exact witness 2109 2075 139 (by decide) nth33 special2214
  · exact witness 2110 2095 47 (by decide) nth14 special2142
  · exact witness 2111 2071 173 (by decide) nth39 special2244
  · exact witness 2112 2097 47 (by decide) nth14 special2144
  · exact witness 2113 2099 43 (by decide) nth13 special2142
  · exact witness 2114 2101 41 (by decide) nth12 special2142
  · exact witness 2115 2101 43 (by decide) nth13 special2144
  · exact witness 2116 2103 41 (by decide) nth12 special2144
  · exact witness 2117 2105 37 (by decide) nth11 special2142
  · exact witness 2118 2087 127 (by decide) nth30 special2214
  · exact witness 2119 2107 37 (by decide) nth11 special2144
  · exact witness 2120 2077 191 (by decide) nth42 special2268
  · exact witness 2121 2075 199 (by decide) nth45 special2274

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block42 (n : ℕ) (hl : 2122 ≤ n)
    (hu : n ≤ 2171) : Good n := by
  interval_cases n
  · exact witness 2122 2111 31 (by decide) nth10 special2142
  · exact witness 2123 2113 29 (by decide) nth9 special2142
  · exact witness 2124 2113 31 (by decide) nth10 special2144
  · exact witness 2125 2115 29 (by decide) nth9 special2144
  · exact witness 2126 2083 191 (by decide) nth42 special2274
  · exact witness 2127 2071 263 (by decide) nth55 special2334
  · exact witness 2128 2119 23 (by decide) nth8 special2142
  · exact witness 2129 2093 151 (by decide) nth35 special2244
  · exact witness 2130 2121 23 (by decide) nth8 special2144
  · exact witness 2131 2123 19 (by decide) nth7 special2142
  · exact witness 2132 2125 17 (by decide) nth6 special2142
  · exact witness 2133 2125 19 (by decide) nth7 special2144
  · exact witness 2134 2127 17 (by decide) nth6 special2144
  · exact witness 2135 2129 13 (by decide) nth5 special2142
  · exact witness 2136 2131 11 (by decide) nth4 special2142
  · exact witness 2137 2131 13 (by decide) nth5 special2144
  · exact witness 2138 2133 11 (by decide) nth4 special2144
  · exact witness 2139 2135 7 (by decide) nth3 special2142
  · exact witness 2140 2137 5 (by decide) nth2 special2142
  · exact witness 2141 2140 2 (by decide) nth0 special2142
  · exact witness 2142 2139 5 (by decide) nth2 special2144
  · exact witness 2143 2142 2 (by decide) nth0 special2144
  · exact witness 2144 2103 179 (by decide) nth40 special2282
  · exact witness 2145 2113 131 (by decide) nth31 special2244
  · exact witness 2146 2107 167 (by decide) nth38 special2274
  · exact witness 2147 2095 239 (by decide) nth51 special2334
  · exact witness 2148 2117 127 (by decide) nth30 special2244
  · exact witness 2149 2125 89 (by decide) nth23 special2214
  · exact witness 2150 2107 191 (by decide) nth42 special2298
  · exact witness 2151 2023 719 (by decide) nth127 special2742
  · exact witness 2152 2101 233 (by decide) nth50 special2334
  · exact witness 2153 2117 151 (by decide) nth35 special2268
  · exact witness 2154 2131 83 (by decide) nth22 special2214
  · exact witness 2155 2105 229 (by decide) nth49 special2334
  · exact witness 2156 2107 227 (by decide) nth48 special2334
  · exact witness 2157 2135 79 (by decide) nth21 special2214
  · exact witness 2158 2113 197 (by decide) nth44 special2310
  · exact witness 2159 2123 151 (by decide) nth35 special2274
  · exact witness 2160 2125 149 (by decide) nth34 special2274
  · exact witness 2161 2131 113 (by decide) nth29 special2244
  · exact witness 2162 2141 73 (by decide) nth20 special2214
  · exact witness 2163 2143 71 (by decide) nth19 special2214
  · exact witness 2164 2135 109 (by decide) nth28 special2244
  · exact witness 2165 2137 107 (by decide) nth27 special2244
  · exact witness 2166 2147 67 (by decide) nth18 special2214
  · exact witness 2167 2131 151 (by decide) nth35 special2282
  · exact witness 2168 2141 103 (by decide) nth26 special2244
  · exact witness 2169 2143 101 (by decide) nth25 special2244
  · exact witness 2170 2137 137 (by decide) nth32 special2274
  · exact witness 2171 2153 61 (by decide) nth17 special2214

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block43 (n : ℕ) (hl : 2172 ≤ n)
    (hu : n ≤ 2221) : Good n := by
  interval_cases n
  · exact witness 2172 2155 59 (by decide) nth16 special2214
  · exact witness 2173 2135 163 (by decide) nth37 special2298
  · exact witness 2174 2111 307 (by decide) nth62 special2418
  · exact witness 2175 2143 131 (by decide) nth31 special2274
  · exact witness 2176 2053 677 (by decide) nth122 special2730
  · exact witness 2177 2161 53 (by decide) nth15 special2214
  · exact witness 2178 2147 127 (by decide) nth30 special2274
  · exact witness 2179 2155 89 (by decide) nth23 special2244
  · exact witness 2180 2051 727 (by decide) nth128 special2778
  · exact witness 2181 2135 199 (by decide) nth45 special2334
  · exact witness 2182 2167 47 (by decide) nth14 special2214
  · exact witness 2183 2151 131 (by decide) nth31 special2282
  · exact witness 2184 2161 83 (by decide) nth22 special2244
  · exact witness 2185 2171 43 (by decide) nth13 special2214
  · exact witness 2186 2173 41 (by decide) nth12 special2214
  · exact witness 2187 2165 79 (by decide) nth21 special2244
  · exact witness 2188 2159 109 (by decide) nth28 special2268
  · exact witness 2189 2177 37 (by decide) nth11 special2214
  · exact witness 2190 2153 157 (by decide) nth36 special2310
  · exact witness 2191 2161 113 (by decide) nth29 special2274
  · exact witness 2192 2171 73 (by decide) nth20 special2244
  · exact witness 2193 2173 71 (by decide) nth19 special2244
  · exact witness 2194 2183 31 (by decide) nth10 special2214
  · exact witness 2195 2185 29 (by decide) nth9 special2214
  · exact witness 2196 2177 67 (by decide) nth18 special2244
  · exact witness 2197 2137 281 (by decide) nth59 special2418
  · exact witness 2198 2171 103 (by decide) nth26 special2274
  · exact witness 2199 2173 101 (by decide) nth25 special2274
  · exact witness 2200 2191 23 (by decide) nth8 special2214
  · exact witness 2201 2183 61 (by decide) nth17 special2244
  · exact witness 2202 2185 59 (by decide) nth16 special2244
  · exact witness 2203 2195 19 (by decide) nth7 special2214
  · exact witness 2204 2197 17 (by decide) nth6 special2214
  · exact witness 2205 2171 139 (by decide) nth33 special2310
  · exact witness 2206 2179 103 (by decide) nth26 special2282
  · exact witness 2207 2201 13 (by decide) nth5 special2214
  · exact witness 2208 2203 11 (by decide) nth4 special2214
  · exact witness 2209 2185 89 (by decide) nth23 special2274
  · exact witness 2210 2185 97 (by decide) nth24 special2282
  · exact witness 2211 2207 7 (by decide) nth3 special2214
  · exact witness 2212 2209 5 (by decide) nth2 special2214
  · exact witness 2213 2212 2 (by decide) nth0 special2214
  · exact witness 2214 2191 83 (by decide) nth22 special2274
  · exact witness 2215 2201 43 (by decide) nth13 special2244
  · exact witness 2216 2203 41 (by decide) nth12 special2244
  · exact witness 2217 2197 71 (by decide) nth19 special2268
  · exact witness 2218 2189 109 (by decide) nth28 special2298
  · exact witness 2219 2207 37 (by decide) nth11 special2244
  · exact witness 2220 2201 67 (by decide) nth18 special2268
  · exact witness 2221 2167 251 (by decide) nth53 special2418

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block44 (n : ℕ) (hl : 2222 ≤ n)
    (hu : n ≤ 2271) : Good n := by
  interval_cases n
  · exact witness 2222 2201 73 (by decide) nth20 special2274
  · exact witness 2223 2203 71 (by decide) nth19 special2274
  · exact witness 2224 2213 31 (by decide) nth10 special2244
  · exact witness 2225 2215 29 (by decide) nth9 special2244
  · exact witness 2226 2209 59 (by decide) nth16 special2268
  · exact witness 2227 2197 113 (by decide) nth29 special2310
  · exact witness 2228 2121 587 (by decide) nth106 special2708
  · exact witness 2229 2195 139 (by decide) nth33 special2334
  · exact witness 2230 2221 23 (by decide) nth8 special2244
  · exact witness 2231 2215 53 (by decide) nth15 special2268
  · exact witness 2232 2215 59 (by decide) nth16 special2274
  · exact witness 2233 2225 19 (by decide) nth7 special2244
  · exact witness 2234 2227 17 (by decide) nth6 special2244
  · exact witness 2235 2209 101 (by decide) nth25 special2310
  · exact witness 2236 2221 47 (by decide) nth14 special2268
  · exact witness 2237 2231 13 (by decide) nth5 special2244
  · exact witness 2238 2233 11 (by decide) nth4 special2244
  · exact witness 2239 2225 43 (by decide) nth13 special2268
  · exact witness 2240 2227 41 (by decide) nth12 special2268
  · exact witness 2241 2237 7 (by decide) nth3 special2244
  · exact witness 2242 2239 5 (by decide) nth2 special2244
  · exact witness 2243 2242 2 (by decide) nth0 special2244
  · exact witness 2244 2125 653 (by decide) nth118 special2778
  · exact witness 2245 2231 43 (by decide) nth13 special2274
  · exact witness 2246 2233 41 (by decide) nth12 special2274
  · exact witness 2247 2227 71 (by decide) nth19 special2298
  · exact witness 2248 2237 31 (by decide) nth10 special2268
  · exact witness 2249 2239 29 (by decide) nth9 special2268
  · exact witness 2250 2235 47 (by decide) nth14 special2282
  · exact witness 2251 2221 113 (by decide) nth29 special2334
  · exact witness 2252 2143 599 (by decide) nth108 special2742
  · exact witness 2253 2239 43 (by decide) nth13 special2282
  · exact witness 2254 2245 23 (by decide) nth8 special2268
  · exact witness 2255 2245 29 (by decide) nth9 special2274
  · exact witness 2256 2239 59 (by decide) nth16 special2298
  · exact witness 2257 2249 19 (by decide) nth7 special2268
  · exact witness 2258 2251 17 (by decide) nth6 special2268
  · exact witness 2259 2239 71 (by decide) nth19 special2310
  · exact witness 2260 2251 23 (by decide) nth8 special2274
  · exact witness 2261 2255 13 (by decide) nth5 special2268
  · exact witness 2262 2257 11 (by decide) nth4 special2268
  · exact witness 2263 2255 19 (by decide) nth7 special2274
  · exact witness 2264 2257 17 (by decide) nth6 special2274
  · exact witness 2265 2261 7 (by decide) nth3 special2268
  · exact witness 2266 2263 5 (by decide) nth2 special2268
  · exact witness 2267 2266 2 (by decide) nth0 special2268
  · exact witness 2268 2263 11 (by decide) nth4 special2274
  · exact witness 2269 2255 43 (by decide) nth13 special2298
  · exact witness 2270 2257 41 (by decide) nth12 special2298
  · exact witness 2271 2267 7 (by decide) nth3 special2274

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block45 (n : ℕ) (hl : 2272 ≤ n)
    (hu : n ≤ 2321) : Good n := by
  interval_cases n
  · exact witness 2272 2269 5 (by decide) nth2 special2274
  · exact witness 2273 2272 2 (by decide) nth0 special2274
  · exact witness 2274 2251 83 (by decide) nth22 special2334
  · exact witness 2275 2269 13 (by decide) nth5 special2282
  · exact witness 2276 2271 11 (by decide) nth4 special2282
  · exact witness 2277 2255 79 (by decide) nth21 special2334
  · exact witness 2278 2267 31 (by decide) nth10 special2298
  · exact witness 2279 2275 7 (by decide) nth3 special2282
  · exact witness 2280 2277 5 (by decide) nth2 special2282
  · exact witness 2281 2280 2 (by decide) nth0 special2282
  · exact witness 2282 2269 41 (by decide) nth12 special2310
  · exact witness 2283 2263 71 (by decide) nth19 special2334
  · exact witness 2284 2275 23 (by decide) nth8 special2298
  · exact witness 2285 2273 37 (by decide) nth11 special2310
  · exact witness 2286 2267 67 (by decide) nth18 special2334
  · exact witness 2287 2279 19 (by decide) nth7 special2298
  · exact witness 2288 2281 17 (by decide) nth6 special2298
  · exact witness 2289 2189 541 (by decide) nth99 special2730
  · exact witness 2290 2279 31 (by decide) nth10 special2310
  · exact witness 2291 2285 13 (by decide) nth5 special2298
  · exact witness 2292 2287 11 (by decide) nth4 special2298
  · exact witness 2293 2255 163 (by decide) nth37 special2418
  · exact witness 2294 2177 643 (by decide) nth116 special2820
  · exact witness 2295 2291 7 (by decide) nth3 special2298
  · exact witness 2296 2293 5 (by decide) nth2 special2298
  · exact witness 2297 2296 2 (by decide) nth0 special2298
  · exact witness 2298 2263 149 (by decide) nth34 special2412
  · exact witness 2299 2291 19 (by decide) nth7 special2310
  · exact witness 2300 2293 17 (by decide) nth6 special2310
  · exact witness 2301 2205 503 (by decide) nth95 special2708
  · exact witness 2302 2287 47 (by decide) nth14 special2334
  · exact witness 2303 2297 13 (by decide) nth5 special2310
  · exact witness 2304 2299 11 (by decide) nth4 special2310
  · exact witness 2305 2291 43 (by decide) nth13 special2334
  · exact witness 2306 2293 41 (by decide) nth12 special2334
  · exact witness 2307 2303 7 (by decide) nth3 special2310
  · exact witness 2308 2305 5 (by decide) nth2 special2310
  · exact witness 2309 2308 2 (by decide) nth0 special2310
  · exact witness 2310 2269 179 (by decide) nth40 special2448
  · exact witness 2311 2267 193 (by decide) nth43 special2460
  · exact witness 2312 2269 191 (by decide) nth42 special2460
  · exact witness 2313 2281 131 (by decide) nth31 special2412
  · exact witness 2314 2303 31 (by decide) nth10 special2334
  · exact witness 2315 2305 29 (by decide) nth9 special2334
  · exact witness 2316 2285 127 (by decide) nth30 special2412
  · exact witness 2317 2089 1439 (by decide) nth227 special3528
  · exact witness 2318 2221 509 (by decide) nth96 special2730
  · exact witness 2319 2287 131 (by decide) nth31 special2418
  · exact witness 2320 2311 23 (by decide) nth8 special2334
  · exact witness 2321 2279 181 (by decide) nth41 special2460

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block46 (n : ℕ) (hl : 2322 ≤ n)
    (hu : n ≤ 2371) : Good n := by
  interval_cases n
  · exact witness 2322 2291 127 (by decide) nth30 special2418
  · exact witness 2323 2315 19 (by decide) nth7 special2334
  · exact witness 2324 2317 17 (by decide) nth6 special2334
  · exact witness 2325 2189 769 (by decide) nth135 special2958
  · exact witness 2326 2231 499 (by decide) nth94 special2730
  · exact witness 2327 2321 13 (by decide) nth5 special2334
  · exact witness 2328 2323 11 (by decide) nth4 special2334
  · exact witness 2329 2299 113 (by decide) nth29 special2412
  · exact witness 2330 2233 509 (by decide) nth96 special2742
  · exact witness 2331 2327 7 (by decide) nth3 special2334
  · exact witness 2332 2329 5 (by decide) nth2 special2334
  · exact witness 2333 2332 2 (by decide) nth0 special2334
  · exact witness 2334 2299 149 (by decide) nth34 special2448
  · exact witness 2335 2305 113 (by decide) nth29 special2418
  · exact witness 2336 2309 103 (by decide) nth26 special2412
  · exact witness 2337 2311 101 (by decide) nth25 special2412
  · exact witness 2338 2309 109 (by decide) nth28 special2418
  · exact witness 2339 2311 107 (by decide) nth27 special2418
  · exact witness 2340 2315 97 (by decide) nth24 special2412
  · exact witness 2341 2199 821 (by decide) nth141 special3020
  · exact witness 2342 2315 103 (by decide) nth26 special2418
  · exact witness 2343 2317 101 (by decide) nth25 special2418
  · exact witness 2344 2311 137 (by decide) nth32 special2448
  · exact witness 2345 2309 151 (by decide) nth35 special2460
  · exact witness 2346 2321 97 (by decide) nth24 special2418
  · exact witness 2347 2323 89 (by decide) nth23 special2412
  · exact witness 2348 2255 487 (by decide) nth92 special2742
  · exact witness 2349 2317 131 (by decide) nth31 special2448
  · exact witness 2350 2219 739 (by decide) nth130 special2958
  · exact witness 2351 2265 443 (by decide) nth85 special2708
  · exact witness 2352 2329 83 (by decide) nth22 special2412
  · exact witness 2353 2329 89 (by decide) nth23 special2418
  · exact witness 2354 2269 439 (by decide) nth84 special2708
  · exact witness 2355 2333 79 (by decide) nth21 special2412
  · exact witness 2356 2323 137 (by decide) nth32 special2460
  · exact witness 2357 2267 463 (by decide) nth89 special2730
  · exact witness 2358 2335 83 (by decide) nth22 special2418
  · exact witness 2359 2275 433 (by decide) nth83 special2708
  · exact witness 2360 2339 73 (by decide) nth20 special2412
  · exact witness 2361 2341 71 (by decide) nth19 special2412
  · exact witness 2362 2231 739 (by decide) nth130 special2970
  · exact witness 2363 2257 577 (by decide) nth105 special2834
  · exact witness 2364 2345 67 (by decide) nth18 special2412
  · exact witness 2365 2335 113 (by decide) nth29 special2448
  · exact witness 2366 2345 73 (by decide) nth20 special2418
  · exact witness 2367 2347 71 (by decide) nth19 special2418
  · exact witness 2368 2339 109 (by decide) nth28 special2448
  · exact witness 2369 2351 61 (by decide) nth17 special2412
  · exact witness 2370 2353 59 (by decide) nth16 special2412
  · exact witness 2371 2275 503 (by decide) nth95 special2778

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block47 (n : ℕ) (hl : 2372 ≤ n)
    (hu : n ≤ 2421) : Good n := by
  interval_cases n
  · exact witness 2372 2345 103 (by decide) nth26 special2448
  · exact witness 2373 2347 101 (by decide) nth25 special2448
  · exact witness 2374 2279 499 (by decide) nth94 special2778
  · exact witness 2375 2359 53 (by decide) nth15 special2412
  · exact witness 2376 2359 59 (by decide) nth16 special2418
  · exact witness 2377 2347 113 (by decide) nth29 special2460
  · exact witness 2378 2273 571 (by decide) nth104 special2844
  · exact witness 2379 2299 409 (by decide) nth79 special2708
  · exact witness 2380 2365 47 (by decide) nth14 special2412
  · exact witness 2381 2365 53 (by decide) nth15 special2418
  · exact witness 2382 2299 431 (by decide) nth82 special2730
  · exact witness 2383 2369 43 (by decide) nth13 special2412
  · exact witness 2384 2371 41 (by decide) nth12 special2412
  · exact witness 2385 2359 101 (by decide) nth25 special2460
  · exact witness 2386 2371 47 (by decide) nth14 special2418
  · exact witness 2387 2375 37 (by decide) nth11 special2412
  · exact witness 2388 2365 83 (by decide) nth22 special2448
  · exact witness 2389 2375 43 (by decide) nth13 special2418
  · exact witness 2390 2377 41 (by decide) nth12 special2418
  · exact witness 2391 2369 79 (by decide) nth21 special2448
  · exact witness 2392 2381 31 (by decide) nth10 special2412
  · exact witness 2393 2383 29 (by decide) nth9 special2412
  · exact witness 2394 2311 431 (by decide) nth82 special2742
  · exact witness 2395 2371 89 (by decide) nth23 special2460
  · exact witness 2396 2375 73 (by decide) nth20 special2448
  · exact witness 2397 2377 71 (by decide) nth19 special2448
  · exact witness 2398 2389 23 (by decide) nth8 special2412
  · exact witness 2399 2389 29 (by decide) nth9 special2418
  · exact witness 2400 2381 67 (by decide) nth18 special2448
  · exact witness 2401 2393 19 (by decide) nth7 special2412
  · exact witness 2402 2395 17 (by decide) nth6 special2412
  · exact witness 2403 2381 79 (by decide) nth21 special2460
  · exact witness 2404 2395 23 (by decide) nth8 special2418
  · exact witness 2405 2399 13 (by decide) nth5 special2412
  · exact witness 2406 2401 11 (by decide) nth4 special2412
  · exact witness 2407 2399 19 (by decide) nth7 special2418
  · exact witness 2408 2401 17 (by decide) nth6 special2418
  · exact witness 2409 2405 7 (by decide) nth3 special2412
  · exact witness 2410 2407 5 (by decide) nth2 special2412
  · exact witness 2411 2410 2 (by decide) nth0 special2412
  · exact witness 2412 2407 11 (by decide) nth4 special2418
  · exact witness 2413 2333 409 (by decide) nth79 special2742
  · exact witness 2414 2341 367 (by decide) nth72 special2708
  · exact witness 2415 2411 7 (by decide) nth3 special2418
  · exact witness 2416 2413 5 (by decide) nth2 special2418
  · exact witness 2417 2416 2 (by decide) nth0 special2418
  · exact witness 2418 2401 59 (by decide) nth16 special2460
  · exact witness 2419 2405 43 (by decide) nth13 special2448
  · exact witness 2420 2407 41 (by decide) nth12 special2448
  · exact witness 2421 2349 359 (by decide) nth71 special2708

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block48 (n : ℕ) (hl : 2422 ≤ n)
    (hu : n ≤ 2471) : Good n := by
  interval_cases n
  · exact witness 2422 2325 509 (by decide) nth96 special2834
  · exact witness 2423 2411 37 (by decide) nth11 special2448
  · exact witness 2424 2339 439 (by decide) nth84 special2778
  · exact witness 2425 2237 1123 (by decide) nth187 special3360
  · exact witness 2426 2355 353 (by decide) nth70 special2708
  · exact witness 2427 2331 503 (by decide) nth95 special2834
  · exact witness 2428 2417 31 (by decide) nth10 special2448
  · exact witness 2429 2419 29 (by decide) nth9 special2448
  · exact witness 2430 2361 347 (by decide) nth68 special2708
  · exact witness 2431 2417 43 (by decide) nth13 special2460
  · exact witness 2432 2419 41 (by decide) nth12 special2460
  · exact witness 2433 2341 479 (by decide) nth91 special2820
  · exact witness 2434 2425 23 (by decide) nth8 special2448
  · exact witness 2435 2423 37 (by decide) nth11 special2460
  · exact witness 2436 2363 367 (by decide) nth72 special2730
  · exact witness 2437 2429 19 (by decide) nth7 special2448
  · exact witness 2438 2431 17 (by decide) nth6 special2448
  · exact witness 2439 2371 337 (by decide) nth67 special2708
  · exact witness 2440 2429 31 (by decide) nth10 special2460
  · exact witness 2441 2435 13 (by decide) nth5 special2448
  · exact witness 2442 2437 11 (by decide) nth4 special2448
  · exact witness 2443 2371 359 (by decide) nth71 special2730
  · exact witness 2444 2377 331 (by decide) nth66 special2708
  · exact witness 2445 2441 7 (by decide) nth3 special2448
  · exact witness 2446 2443 5 (by decide) nth2 special2448
  · exact witness 2447 2446 2 (by decide) nth0 special2448
  · exact witness 2448 2377 353 (by decide) nth70 special2730
  · exact witness 2449 2441 19 (by decide) nth7 special2460
  · exact witness 2450 2443 17 (by decide) nth6 special2460
  · exact witness 2451 2381 349 (by decide) nth69 special2730
  · exact witness 2452 2383 347 (by decide) nth68 special2730
  · exact witness 2453 2447 13 (by decide) nth5 special2460
  · exact witness 2454 2449 11 (by decide) nth4 special2460
  · exact witness 2455 2383 359 (by decide) nth71 special2742
  · exact witness 2456 2377 401 (by decide) nth78 special2778
  · exact witness 2457 2453 7 (by decide) nth3 special2460
  · exact witness 2458 2455 5 (by decide) nth2 special2460
  · exact witness 2459 2458 2 (by decide) nth0 special2460
  · exact witness 2460 2395 313 (by decide) nth64 special2708
  · exact witness 2461 2397 311 (by decide) nth63 special2708
  · exact witness 2462 2373 461 (by decide) nth88 special2834
  · exact witness 2463 2393 349 (by decide) nth69 special2742
  · exact witness 2464 2401 307 (by decide) nth62 special2708
  · exact witness 2465 2377 457 (by decide) nth87 special2834
  · exact witness 2466 2399 331 (by decide) nth66 special2730
  · exact witness 2467 2357 601 (by decide) nth109 special2958
  · exact witness 2468 2377 467 (by decide) nth90 special2844
  · exact witness 2469 2357 613 (by decide) nth111 special2970
  · exact witness 2470 2245 1427 (by decide) nth224 special3672
  · exact witness 2471 2395 383 (by decide) nth75 special2778

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block49 (n : ℕ) (hl : 2472 ≤ n)
    (hu : n ≤ 2521) : Good n := by
  interval_cases n
  · exact witness 2472 2389 431 (by decide) nth82 special2820
  · exact witness 2473 2405 337 (by decide) nth67 special2742
  · exact witness 2474 2399 379 (by decide) nth74 special2778
  · exact witness 2475 2387 457 (by decide) nth87 special2844
  · exact witness 2476 2351 691 (by decide) nth124 special3042
  · exact witness 2477 2415 293 (by decide) nth61 special2708
  · exact witness 2478 2411 331 (by decide) nth66 special2742
  · exact witness 2479 2413 317 (by decide) nth65 special2730
  · exact witness 2480 2395 439 (by decide) nth84 special2834
  · exact witness 2481 2399 421 (by decide) nth81 special2820
  · exact witness 2482 2417 313 (by decide) nth64 special2730
  · exact witness 2483 2419 311 (by decide) nth63 special2730
  · exact witness 2484 2411 367 (by decide) nth72 special2778
  · exact witness 2485 2401 433 (by decide) nth83 special2834
  · exact witness 2486 2425 283 (by decide) nth60 special2708
  · exact witness 2487 2427 281 (by decide) nth59 special2708
  · exact witness 2488 2365 677 (by decide) nth122 special3042
  · exact witness 2489 2285 1249 (by decide) nth203 special3534
  · exact witness 2490 2431 277 (by decide) nth58 special2708
  · exact witness 2491 2425 317 (by decide) nth65 special2742
  · exact witness 2492 2387 571 (by decide) nth104 special2958
  · exact witness 2493 2389 569 (by decide) nth103 special2958
  · exact witness 2494 2429 313 (by decide) nth64 special2742
  · exact witness 2495 2437 271 (by decide) nth57 special2708
  · exact witness 2496 2439 269 (by decide) nth56 special2708
  · exact witness 2497 2305 1163 (by decide) nth191 special3468
  · exact witness 2498 2435 307 (by decide) nth62 special2742
  · exact witness 2499 2437 293 (by decide) nth61 special2730
  · exact witness 2500 2431 347 (by decide) nth68 special2778
  · exact witness 2501 2445 263 (by decide) nth55 special2708
  · exact witness 2502 2381 661 (by decide) nth120 special3042
  · exact witness 2503 2401 557 (by decide) nth101 special2958
  · exact witness 2504 2399 571 (by decide) nth104 special2970
  · exact witness 2505 2425 409 (by decide) nth79 special2834
  · exact witness 2506 2451 257 (by decide) nth54 special2708
  · exact witness 2507 2393 619 (by decide) nth113 special3012
  · exact witness 2508 2447 283 (by decide) nth60 special2730
  · exact witness 2509 2449 281 (by decide) nth59 special2730
  · exact witness 2510 2407 563 (by decide) nth102 special2970
  · exact witness 2511 2457 251 (by decide) nth53 special2708
  · exact witness 2512 2453 277 (by decide) nth58 special2730
  · exact witness 2513 2437 383 (by decide) nth75 special2820
  · exact witness 2514 2447 331 (by decide) nth66 special2778
  · exact witness 2515 2437 397 (by decide) nth77 special2834
  · exact witness 2516 2441 379 (by decide) nth74 special2820
  · exact witness 2517 2459 271 (by decide) nth57 special2730
  · exact witness 2518 2461 269 (by decide) nth56 special2730
  · exact witness 2519 2407 613 (by decide) nth111 special3020
  · exact witness 2520 2467 241 (by decide) nth52 special2708
  · exact witness 2521 2469 239 (by decide) nth51 special2708

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block50 (n : ℕ) (hl : 2522 ≤ n)
    (hu : n ≤ 2571) : Good n := by
  interval_cases n
  · exact witness 2522 2445 389 (by decide) nth76 special2834
  · exact witness 2523 2467 263 (by decide) nth55 special2730
  · exact witness 2524 2465 277 (by decide) nth58 special2742
  · exact witness 2525 2447 397 (by decide) nth77 special2844
  · exact witness 2526 2475 233 (by decide) nth50 special2708
  · exact witness 2527 2461 317 (by decide) nth65 special2778
  · exact witness 2528 2473 257 (by decide) nth54 special2730
  · exact witness 2529 2479 229 (by decide) nth49 special2708
  · exact witness 2530 2481 227 (by decide) nth48 special2708
  · exact witness 2531 2467 311 (by decide) nth63 special2778
  · exact witness 2532 2455 389 (by decide) nth76 special2844
  · exact witness 2533 2485 223 (by decide) nth47 special2708
  · exact witness 2534 2471 307 (by decide) nth62 special2778
  · exact witness 2535 2479 263 (by decide) nth55 special2742
  · exact witness 2536 2369 991 (by decide) nth166 special3360
  · exact witness 2537 2461 383 (by decide) nth75 special2844
  · exact witness 2538 2467 353 (by decide) nth70 special2820
  · exact witness 2539 2385 887 (by decide) nth153 special3272
  · exact witness 2540 2485 257 (by decide) nth54 special2742
  · exact witness 2541 2471 349 (by decide) nth69 special2820
  · exact witness 2542 2489 241 (by decide) nth52 special2730
  · exact witness 2543 2491 239 (by decide) nth51 special2730
  · exact witness 2544 2497 211 (by decide) nth46 special2708
  · exact witness 2545 2491 251 (by decide) nth53 special2742
  · exact witness 2546 2449 509 (by decide) nth96 special2958
  · exact witness 2547 2485 293 (by decide) nth61 special2778
  · exact witness 2548 2497 233 (by decide) nth50 special2730
  · exact witness 2549 2443 577 (by decide) nth105 special3020
  · exact witness 2550 2477 367 (by decide) nth72 special2844
  · exact witness 2551 2501 229 (by decide) nth49 special2730
  · exact witness 2552 2503 227 (by decide) nth48 special2730
  · exact witness 2553 2389 971 (by decide) nth163 special3360
  · exact witness 2554 2501 241 (by decide) nth52 special2742
  · exact witness 2555 2509 199 (by decide) nth45 special2708
  · exact witness 2556 2511 197 (by decide) nth44 special2708
  · exact witness 2557 2497 281 (by decide) nth59 special2778
  · exact witness 2558 2461 509 (by decide) nth96 special2970
  · exact witness 2559 2515 193 (by decide) nth43 special2708
  · exact witness 2560 2517 191 (by decide) nth42 special2708
  · exact witness 2561 2467 491 (by decide) nth93 special2958
  · exact witness 2562 2491 353 (by decide) nth70 special2844
  · exact witness 2563 2513 229 (by decide) nth49 special2742
  · exact witness 2564 2515 227 (by decide) nth48 special2742
  · exact witness 2565 2507 271 (by decide) nth57 special2778
  · exact witness 2566 2519 211 (by decide) nth46 special2730
  · exact witness 2567 2519 223 (by decide) nth47 special2742
  · exact witness 2568 2431 773 (by decide) nth136 special3204
  · exact witness 2569 2527 181 (by decide) nth41 special2708
  · exact witness 2570 2529 179 (by decide) nth40 special2708
  · exact witness 2571 2515 263 (by decide) nth55 special2778

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block51 (n : ℕ) (hl : 2572 ≤ n)
    (hu : n ≤ 2621) : Good n := by
  interval_cases n
  · exact witness 2572 2507 313 (by decide) nth64 special2820
  · exact witness 2573 2509 311 (by decide) nth63 special2820
  · exact witness 2574 2473 547 (by decide) nth100 special3020
  · exact witness 2575 2535 173 (by decide) nth39 special2708
  · exact witness 2576 2521 257 (by decide) nth54 special2778
  · exact witness 2577 2531 199 (by decide) nth45 special2730
  · exact witness 2578 2533 197 (by decide) nth44 special2730
  · exact witness 2579 2479 541 (by decide) nth99 special3020
  · exact witness 2580 2541 167 (by decide) nth38 special2708
  · exact witness 2581 2537 193 (by decide) nth43 special2730
  · exact witness 2582 2539 191 (by decide) nth42 special2730
  · exact witness 2583 2545 163 (by decide) nth37 special2708
  · exact witness 2584 2467 643 (by decide) nth116 special3110
  · exact witness 2585 2495 463 (by decide) nth89 special2958
  · exact witness 2586 2521 313 (by decide) nth64 special2834
  · exact witness 2587 2523 311 (by decide) nth63 special2834
  · exact witness 2588 2551 157 (by decide) nth36 special2708
  · exact witness 2589 2543 199 (by decide) nth45 special2742
  · exact witness 2590 2545 197 (by decide) nth44 special2742
  · exact witness 2591 2549 181 (by decide) nth41 special2730
  · exact witness 2592 2551 179 (by decide) nth40 special2730
  · exact witness 2593 2557 151 (by decide) nth35 special2708
  · exact witness 2594 2559 149 (by decide) nth34 special2708
  · exact witness 2595 2469 701 (by decide) nth125 special3170
  · exact witness 2596 2545 233 (by decide) nth50 special2778
  · exact witness 2597 2557 173 (by decide) nth39 special2730
  · exact witness 2598 2537 283 (by decide) nth60 special2820
  · exact witness 2599 2549 229 (by decide) nth49 special2778
  · exact witness 2600 2551 227 (by decide) nth48 special2778
  · exact witness 2601 2515 443 (by decide) nth85 special2958
  · exact witness 2602 2563 167 (by decide) nth38 special2730
  · exact witness 2603 2569 139 (by decide) nth33 special2708
  · exact witness 2604 2571 137 (by decide) nth32 special2708
  · exact witness 2605 2567 163 (by decide) nth37 special2730
  · exact witness 2606 2493 617 (by decide) nth112 special3110
  · exact witness 2607 2549 271 (by decide) nth57 special2820
  · exact witness 2608 2551 269 (by decide) nth56 special2820
  · exact witness 2609 2577 131 (by decide) nth31 special2708
  · exact witness 2610 2573 157 (by decide) nth36 special2730
  · exact witness 2611 2487 683 (by decide) nth123 special3170
  · exact witness 2612 2581 127 (by decide) nth30 special2708
  · exact witness 2613 2557 263 (by decide) nth55 special2820
  · exact witness 2614 2575 167 (by decide) nth38 special2742
  · exact witness 2615 2579 151 (by decide) nth35 special2730
  · exact witness 2616 2581 149 (by decide) nth34 special2730
  · exact witness 2617 2579 163 (by decide) nth37 special2742
  · exact witness 2618 2563 257 (by decide) nth54 special2820
  · exact witness 2619 2537 421 (by decide) nth81 special2958
  · exact witness 2620 2539 419 (by decide) nth80 special2958
  · exact witness 2621 2563 271 (by decide) nth57 special2834

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block52 (n : ℕ) (hl : 2622 ≤ n)
    (hu : n ≤ 2671) : Good n := by
  interval_cases n
  · exact witness 2622 2585 157 (by decide) nth36 special2742
  · exact witness 2623 2569 251 (by decide) nth53 special2820
  · exact witness 2624 2477 853 (by decide) nth146 special3330
  · exact witness 2625 2595 113 (by decide) nth29 special2708
  · exact witness 2626 2593 137 (by decide) nth32 special2730
  · exact witness 2627 2591 151 (by decide) nth35 special2742
  · exact witness 2628 2599 109 (by decide) nth28 special2708
  · exact witness 2629 2601 107 (by decide) nth27 special2708
  · exact witness 2630 2587 191 (by decide) nth42 special2778
  · exact witness 2631 2599 131 (by decide) nth31 special2730
  · exact witness 2632 2605 103 (by decide) nth26 special2708
  · exact witness 2633 2607 101 (by decide) nth25 special2708
  · exact witness 2634 2603 127 (by decide) nth30 special2730
  · exact witness 2635 2539 503 (by decide) nth95 special3042
  · exact witness 2636 2611 97 (by decide) nth24 special2708
  · exact witness 2637 2603 139 (by decide) nth33 special2742
  · exact witness 2638 2605 137 (by decide) nth32 special2742
  · exact witness 2639 2597 181 (by decide) nth41 special2778
  · exact witness 2640 2599 179 (by decide) nth40 special2778
  · exact witness 2641 2591 229 (by decide) nth49 special2820
  · exact witness 2642 2593 227 (by decide) nth48 special2820
  · exact witness 2643 2619 89 (by decide) nth23 special2708
  · exact witness 2644 2553 467 (by decide) nth90 special3020
  · exact witness 2645 2605 173 (by decide) nth39 special2778
  · exact witness 2646 2615 127 (by decide) nth30 special2742
  · exact witness 2647 2617 113 (by decide) nth29 special2730
  · exact witness 2648 2625 83 (by decide) nth22 special2708
  · exact witness 2649 2515 757 (by decide) nth133 special3272
  · exact witness 2650 2621 109 (by decide) nth28 special2730
  · exact witness 2651 2629 79 (by decide) nth21 special2708
  · exact witness 2652 2601 233 (by decide) nth50 special2834
  · exact witness 2653 2615 163 (by decide) nth37 special2778
  · exact witness 2654 2627 103 (by decide) nth26 special2730
  · exact witness 2655 2629 101 (by decide) nth25 special2730
  · exact witness 2656 2635 73 (by decide) nth20 special2708
  · exact witness 2657 2637 71 (by decide) nth19 special2708
  · exact witness 2658 2633 97 (by decide) nth24 special2730
  · exact witness 2659 2629 113 (by decide) nth29 special2742
  · exact witness 2660 2641 67 (by decide) nth18 special2708
  · exact witness 2661 2529 743 (by decide) nth131 special3272
  · exact witness 2662 2633 109 (by decide) nth28 special2742
  · exact witness 2663 2635 107 (by decide) nth27 special2742
  · exact witness 2664 2629 149 (by decide) nth34 special2778
  · exact witness 2665 2647 61 (by decide) nth17 special2708
  · exact witness 2666 2649 59 (by decide) nth16 special2708
  · exact witness 2667 2641 101 (by decide) nth25 special2742
  · exact witness 2668 2623 197 (by decide) nth44 special2820
  · exact witness 2669 2621 223 (by decide) nth47 special2844
  · exact witness 2670 2647 83 (by decide) nth22 special2730
  · exact witness 2671 2655 53 (by decide) nth15 special2708

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block53 (n : ℕ) (hl : 2672 ≤ n)
    (hu : n ≤ 2721) : Good n := by
  interval_cases n
  · exact witness 2672 2629 191 (by decide) nth42 special2820
  · exact witness 2673 2651 79 (by decide) nth21 special2730
  · exact witness 2674 2641 137 (by decide) nth32 special2778
  · exact witness 2675 2557 647 (by decide) nth117 special3204
  · exact witness 2676 2661 47 (by decide) nth14 special2708
  · exact witness 2677 2653 89 (by decide) nth23 special2742
  · exact witness 2678 2657 73 (by decide) nth20 special2730
  · exact witness 2679 2665 43 (by decide) nth13 special2708
  · exact witness 2680 2667 41 (by decide) nth12 special2708
  · exact witness 2681 2639 181 (by decide) nth41 special2820
  · exact witness 2682 2663 67 (by decide) nth18 special2730
  · exact witness 2683 2671 37 (by decide) nth11 special2708
  · exact witness 2684 2507 1051 (by decide) nth176 special3558
  · exact witness 2685 2663 79 (by decide) nth21 special2742
  · exact witness 2686 2643 191 (by decide) nth42 special2834
  · exact witness 2687 2669 61 (by decide) nth17 special2730
  · exact witness 2688 2677 31 (by decide) nth10 special2708
  · exact witness 2689 2679 29 (by decide) nth9 special2708
  · exact witness 2690 2669 73 (by decide) nth20 special2742
  · exact witness 2691 2671 71 (by decide) nth19 special2742
  · exact witness 2692 2653 167 (by decide) nth38 special2820
  · exact witness 2693 2677 53 (by decide) nth15 special2730
  · exact witness 2694 2685 23 (by decide) nth8 special2708
  · exact witness 2695 2665 113 (by decide) nth29 special2778
  · exact witness 2696 2655 179 (by decide) nth40 special2834
  · exact witness 2697 2689 19 (by decide) nth7 special2708
  · exact witness 2698 2691 17 (by decide) nth6 special2708
  · exact witness 2699 2681 61 (by decide) nth17 special2742
  · exact witness 2700 2683 59 (by decide) nth16 special2742
  · exact witness 2701 2695 13 (by decide) nth5 special2708
  · exact witness 2702 2697 11 (by decide) nth4 special2708
  · exact witness 2703 2677 101 (by decide) nth25 special2778
  · exact witness 2704 2623 419 (by decide) nth80 special3042
  · exact witness 2705 2701 7 (by decide) nth3 special2708
  · exact witness 2706 2703 5 (by decide) nth2 special2708
  · exact witness 2707 2706 2 (by decide) nth0 special2708
  · exact witness 2708 2633 379 (by decide) nth74 special3012
  · exact witness 2709 2671 163 (by decide) nth37 special2834
  · exact witness 2710 2699 31 (by decide) nth10 special2730
  · exact witness 2711 2701 29 (by decide) nth9 special2730
  · exact witness 2712 2579 751 (by decide) nth132 special3330
  · exact witness 2713 2699 43 (by decide) nth13 special2742
  · exact witness 2714 2701 41 (by decide) nth12 special2742
  · exact witness 2715 2681 139 (by decide) nth33 special2820
  · exact witness 2716 2707 23 (by decide) nth8 special2730
  · exact witness 2717 2705 37 (by decide) nth11 special2742
  · exact witness 2718 2695 83 (by decide) nth22 special2778
  · exact witness 2719 2711 19 (by decide) nth7 special2730
  · exact witness 2720 2713 17 (by decide) nth6 special2730
  · exact witness 2721 2699 79 (by decide) nth21 special2778

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block54 (n : ℕ) (hl : 2722 ≤ n)
    (hu : n ≤ 2771) : Good n := by
  interval_cases n
  · exact witness 2722 2711 31 (by decide) nth10 special2742
  · exact witness 2723 2717 13 (by decide) nth5 special2730
  · exact witness 2724 2719 11 (by decide) nth4 special2730
  · exact witness 2725 2653 359 (by decide) nth71 special3012
  · exact witness 2726 2705 73 (by decide) nth20 special2778
  · exact witness 2727 2723 7 (by decide) nth3 special2730
  · exact witness 2728 2725 5 (by decide) nth2 special2730
  · exact witness 2729 2728 2 (by decide) nth0 special2730
  · exact witness 2730 2711 67 (by decide) nth18 special2778
  · exact witness 2731 2723 19 (by decide) nth7 special2742
  · exact witness 2732 2725 17 (by decide) nth6 special2742
  · exact witness 2733 2663 349 (by decide) nth69 special3012
  · exact witness 2734 2665 347 (by decide) nth68 special3012
  · exact witness 2735 2729 13 (by decide) nth5 special2742
  · exact witness 2736 2731 11 (by decide) nth4 special2742
  · exact witness 2737 2707 113 (by decide) nth29 special2820
  · exact witness 2738 2707 127 (by decide) nth30 special2834
  · exact witness 2739 2735 7 (by decide) nth3 special2742
  · exact witness 2740 2737 5 (by decide) nth2 special2742
  · exact witness 2741 2740 2 (by decide) nth0 special2742
  · exact witness 2742 2673 347 (by decide) nth68 special3020
  · exact witness 2743 2675 337 (by decide) nth67 special3012
  · exact witness 2744 2717 103 (by decide) nth26 special2820
  · exact witness 2745 2719 101 (by decide) nth25 special2820
  · exact witness 2746 2731 47 (by decide) nth14 special2778
  · exact witness 2747 2649 521 (by decide) nth97 special3170
  · exact witness 2748 2723 97 (by decide) nth24 special2820
  · exact witness 2749 2735 43 (by decide) nth13 special2778
  · exact witness 2750 2737 41 (by decide) nth12 special2778
  · exact witness 2751 2721 113 (by decide) nth29 special2834
  · exact witness 2752 2693 277 (by decide) nth58 special2970
  · exact witness 2753 2741 37 (by decide) nth11 special2778
  · exact witness 2754 2725 109 (by decide) nth28 special2834
  · exact witness 2755 2731 89 (by decide) nth23 special2820
  · exact witness 2756 2701 257 (by decide) nth54 special2958
  · exact witness 2757 2699 271 (by decide) nth57 special2970
  · exact witness 2758 2747 31 (by decide) nth10 special2778
  · exact witness 2759 2749 29 (by decide) nth9 special2778
  · exact witness 2760 2737 83 (by decide) nth22 special2820
  · exact witness 2761 2731 113 (by decide) nth29 special2844
  · exact witness 2762 2737 97 (by decide) nth24 special2834
  · exact witness 2763 2741 79 (by decide) nth21 special2820
  · exact witness 2764 2755 23 (by decide) nth8 special2778
  · exact witness 2765 2737 107 (by decide) nth27 special2844
  · exact witness 2766 2671 499 (by decide) nth94 special3170
  · exact witness 2767 2759 19 (by decide) nth7 special2778
  · exact witness 2768 2761 17 (by decide) nth6 special2778
  · exact witness 2769 2749 71 (by decide) nth19 special2820
  · exact witness 2770 2717 241 (by decide) nth52 special2958
  · exact witness 2771 2765 13 (by decide) nth5 special2778

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block55 (n : ℕ) (hl : 2772 ≤ n)
    (hu : n ≤ 2821) : Good n := by
  interval_cases n
  · exact witness 2772 2767 11 (by decide) nth4 special2778
  · exact witness 2773 2719 251 (by decide) nth53 special2970
  · exact witness 2774 2751 83 (by decide) nth22 special2834
  · exact witness 2775 2771 7 (by decide) nth3 special2778
  · exact witness 2776 2773 5 (by decide) nth2 special2778
  · exact witness 2777 2776 2 (by decide) nth0 special2778
  · exact witness 2778 2761 59 (by decide) nth16 special2820
  · exact witness 2779 2755 89 (by decide) nth23 special2844
  · exact witness 2780 2731 227 (by decide) nth48 special2958
  · exact witness 2781 2719 293 (by decide) nth61 special3012
  · exact witness 2782 2761 73 (by decide) nth20 special2834
  · exact witness 2783 2767 53 (by decide) nth15 special2820
  · exact witness 2784 2761 83 (by decide) nth22 special2844
  · exact witness 2785 2659 701 (by decide) nth125 special3360
  · exact witness 2786 2767 67 (by decide) nth18 special2834
  · exact witness 2787 2765 79 (by decide) nth21 special2844
  · exact witness 2788 2773 47 (by decide) nth14 special2820
  · exact witness 2789 2727 293 (by decide) nth61 special3020
  · exact witness 2790 2729 283 (by decide) nth60 special3012
  · exact witness 2791 2777 43 (by decide) nth13 special2820
  · exact witness 2792 2779 41 (by decide) nth12 special2820
  · exact witness 2793 2773 71 (by decide) nth19 special2844
  · exact witness 2794 2747 211 (by decide) nth46 special2958
  · exact witness 2795 2783 37 (by decide) nth11 special2820
  · exact witness 2796 2777 67 (by decide) nth18 special2844
  · exact witness 2797 2781 53 (by decide) nth15 special2834
  · exact witness 2798 2737 283 (by decide) nth60 special3020
  · exact witness 2799 2741 271 (by decide) nth57 special3012
  · exact witness 2800 2789 31 (by decide) nth10 special2820
  · exact witness 2801 2791 29 (by decide) nth9 special2820
  · exact witness 2802 2787 47 (by decide) nth14 special2834
  · exact witness 2803 2727 383 (by decide) nth75 special3110
  · exact witness 2804 2693 607 (by decide) nth110 special3300
  · exact witness 2805 2791 43 (by decide) nth13 special2834
  · exact witness 2806 2797 23 (by decide) nth8 special2820
  · exact witness 2807 2791 53 (by decide) nth15 special2844
  · exact witness 2808 2751 269 (by decide) nth56 special3020
  · exact witness 2809 2801 19 (by decide) nth7 special2820
  · exact witness 2810 2803 17 (by decide) nth6 special2820
  · exact witness 2811 2749 293 (by decide) nth61 special3042
  · exact witness 2812 2797 47 (by decide) nth14 special2844
  · exact witness 2813 2807 13 (by decide) nth5 special2820
  · exact witness 2814 2809 11 (by decide) nth4 special2820
  · exact witness 2815 2805 29 (by decide) nth9 special2834
  · exact witness 2816 2803 41 (by decide) nth12 special2844
  · exact witness 2817 2813 7 (by decide) nth3 special2820
  · exact witness 2818 2815 5 (by decide) nth2 special2820
  · exact witness 2819 2818 2 (by decide) nth0 special2820
  · exact witness 2820 2811 23 (by decide) nth8 special2834
  · exact witness 2821 2777 193 (by decide) nth43 special2970

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block56 (n : ℕ) (hl : 2822 ≤ n)
    (hu : n ≤ 2871) : Good n := by
  interval_cases n
  · exact witness 2822 2779 191 (by decide) nth42 special2970
  · exact witness 2823 2815 19 (by decide) nth7 special2834
  · exact witness 2824 2817 17 (by decide) nth6 special2834
  · exact witness 2825 2815 29 (by decide) nth9 special2844
  · exact witness 2826 2725 547 (by decide) nth100 special3272
  · exact witness 2827 2821 13 (by decide) nth5 special2834
  · exact witness 2828 2823 11 (by decide) nth4 special2834
  · exact witness 2829 2771 271 (by decide) nth57 special3042
  · exact witness 2830 2821 23 (by decide) nth8 special2844
  · exact witness 2831 2827 7 (by decide) nth3 special2834
  · exact witness 2832 2829 5 (by decide) nth2 special2834
  · exact witness 2833 2832 2 (by decide) nth0 special2834
  · exact witness 2834 2827 17 (by decide) nth6 special2844
  · exact witness 2835 2779 263 (by decide) nth55 special3042
  · exact witness 2836 2677 937 (by decide) nth158 special3614
  · exact witness 2837 2831 13 (by decide) nth5 special2844
  · exact witness 2838 2833 11 (by decide) nth4 special2844
  · exact witness 2839 2729 601 (by decide) nth109 special3330
  · exact witness 2840 2785 257 (by decide) nth54 special3042
  · exact witness 2841 2837 7 (by decide) nth3 special2844
  · exact witness 2842 2839 5 (by decide) nth2 special2844
  · exact witness 2843 2842 2 (by decide) nth0 special2844
  · exact witness 2844 2809 149 (by decide) nth34 special2958
  · exact witness 2845 2807 163 (by decide) nth37 special2970
  · exact witness 2846 2779 331 (by decide) nth66 special3110
  · exact witness 2847 2761 443 (by decide) nth85 special3204
  · exact witness 2848 2801 211 (by decide) nth46 special3012
  · exact witness 2849 2751 521 (by decide) nth97 special3272
  · exact witness 2850 2813 157 (by decide) nth36 special2970
  · exact witness 2851 2773 397 (by decide) nth77 special3170
  · exact witness 2852 2705 853 (by decide) nth146 special3558
  · exact witness 2853 2819 139 (by decide) nth33 special2958
  · exact witness 2854 2821 137 (by decide) nth32 special2958
  · exact witness 2855 2819 151 (by decide) nth35 special2970
  · exact witness 2856 2821 149 (by decide) nth34 special2970
  · exact witness 2857 2735 673 (by decide) nth121 special3408
  · exact witness 2858 2781 389 (by decide) nth76 special3170
  · exact witness 2859 2827 131 (by decide) nth31 special2958
  · exact witness 2860 2815 197 (by decide) nth44 special3012
  · exact witness 2861 2767 491 (by decide) nth93 special3258
  · exact witness 2862 2831 127 (by decide) nth30 special2958
  · exact witness 2863 2819 193 (by decide) nth43 special3012
  · exact witness 2864 2821 191 (by decide) nth42 special3012
  · exact witness 2865 2831 139 (by decide) nth33 special2970
  · exact witness 2866 2833 137 (by decide) nth32 special2970
  · exact witness 2867 2821 199 (by decide) nth45 special3020
  · exact witness 2868 2823 197 (by decide) nth44 special3020
  · exact witness 2869 2759 601 (by decide) nth109 special3360
  · exact witness 2870 2767 563 (by decide) nth102 special3330
  · exact witness 2871 2839 131 (by decide) nth31 special2970

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block57 (n : ℕ) (hl : 2872 ≤ n)
    (hu : n ≤ 2921) : Good n := by
  interval_cases n
  · exact witness 2872 2829 191 (by decide) nth42 special3020
  · exact witness 2873 2831 181 (by decide) nth41 special3012
  · exact witness 2874 2843 127 (by decide) nth30 special2970
  · exact witness 2875 2845 113 (by decide) nth29 special2958
  · exact witness 2876 2803 367 (by decide) nth72 special3170
  · exact witness 2877 2779 521 (by decide) nth97 special3300
  · exact witness 2878 2849 109 (by decide) nth28 special2958
  · exact witness 2879 2851 107 (by decide) nth27 special2958
  · exact witness 2880 2773 587 (by decide) nth106 special3360
  · exact witness 2881 2839 181 (by decide) nth41 special3020
  · exact witness 2882 2855 103 (by decide) nth26 special2958
  · exact witness 2883 2857 101 (by decide) nth25 special2958
  · exact witness 2884 2845 167 (by decide) nth38 special3012
  · exact witness 2885 2807 397 (by decide) nth77 special3204
  · exact witness 2886 2861 97 (by decide) nth24 special2958
  · exact witness 2887 2857 113 (by decide) nth29 special2970
  · exact witness 2888 2827 283 (by decide) nth60 special3110
  · exact witness 2889 2843 199 (by decide) nth45 special3042
  · exact witness 2890 2861 109 (by decide) nth28 special2970
  · exact witness 2891 2863 107 (by decide) nth27 special2970
  · exact witness 2892 2855 157 (by decide) nth36 special3012
  · exact witness 2893 2869 89 (by decide) nth23 special2958
  · exact witness 2894 2867 103 (by decide) nth26 special2970
  · exact witness 2895 2869 101 (by decide) nth25 special2970
  · exact witness 2896 2809 449 (by decide) nth86 special3258
  · exact witness 2897 2861 151 (by decide) nth35 special3012
  · exact witness 2898 2875 83 (by decide) nth22 special2958
  · exact witness 2899 2809 463 (by decide) nth89 special3272
  · exact witness 2900 2863 157 (by decide) nth36 special3020
  · exact witness 2901 2879 79 (by decide) nth21 special2958
  · exact witness 2902 2777 691 (by decide) nth124 special3468
  · exact witness 2903 2861 181 (by decide) nth41 special3042
  · exact witness 2904 2863 179 (by decide) nth40 special3042
  · exact witness 2905 2881 89 (by decide) nth23 special2970
  · exact witness 2906 2885 73 (by decide) nth20 special2958
  · exact witness 2907 2887 71 (by decide) nth19 special2958
  · exact witness 2908 2875 137 (by decide) nth32 special3012
  · exact witness 2909 2869 173 (by decide) nth39 special3042
  · exact witness 2910 2891 67 (by decide) nth18 special2958
  · exact witness 2911 2777 757 (by decide) nth133 special3534
  · exact witness 2912 2801 607 (by decide) nth110 special3408
  · exact witness 2913 2891 79 (by decide) nth21 special2970
  · exact witness 2914 2875 167 (by decide) nth38 special3042
  · exact witness 2915 2897 61 (by decide) nth17 special2958
  · exact witness 2916 2899 59 (by decide) nth16 special2958
  · exact witness 2917 2879 163 (by decide) nth37 special3042
  · exact witness 2918 2897 73 (by decide) nth20 special2970
  · exact witness 2919 2899 71 (by decide) nth19 special2970
  · exact witness 2920 2839 419 (by decide) nth80 special3258
  · exact witness 2921 2905 53 (by decide) nth15 special2958

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block58 (n : ℕ) (hl : 2922 ≤ n)
    (hu : n ≤ 2971) : Good n := by
  interval_cases n
  · exact witness 2922 2903 67 (by decide) nth18 special2970
  · exact witness 2923 2871 239 (by decide) nth51 special3110
  · exact witness 2924 2893 127 (by decide) nth30 special3020
  · exact witness 2925 2855 349 (by decide) nth69 special3204
  · exact witness 2926 2911 47 (by decide) nth14 special2958
  · exact witness 2927 2909 61 (by decide) nth17 special2970
  · exact witness 2928 2911 59 (by decide) nth16 special2970
  · exact witness 2929 2915 43 (by decide) nth13 special2958
  · exact witness 2930 2917 41 (by decide) nth12 special2958
  · exact witness 2931 2881 229 (by decide) nth49 special3110
  · exact witness 2932 2903 109 (by decide) nth28 special3012
  · exact witness 2933 2921 37 (by decide) nth11 special2958
  · exact witness 2934 2853 419 (by decide) nth80 special3272
  · exact witness 2935 2887 223 (by decide) nth47 special3110
  · exact witness 2936 2909 103 (by decide) nth26 special3012
  · exact witness 2937 2911 101 (by decide) nth25 special3012
  · exact witness 2938 2927 31 (by decide) nth10 special2958
  · exact witness 2939 2929 29 (by decide) nth9 special2958
  · exact witness 2940 2915 97 (by decide) nth24 special3012
  · exact witness 2941 2927 43 (by decide) nth13 special2970
  · exact witness 2942 2929 41 (by decide) nth12 special2970
  · exact witness 2943 2911 131 (by decide) nth31 special3042
  · exact witness 2944 2935 23 (by decide) nth8 special2958
  · exact witness 2945 2933 37 (by decide) nth11 special2970
  · exact witness 2946 2915 127 (by decide) nth30 special3042
  · exact witness 2947 2939 19 (by decide) nth7 special2958
  · exact witness 2948 2941 17 (by decide) nth6 special2958
  · exact witness 2949 2889 281 (by decide) nth59 special3170
  · exact witness 2950 2939 31 (by decide) nth10 special2970
  · exact witness 2951 2945 13 (by decide) nth5 special2958
  · exact witness 2952 2947 11 (by decide) nth4 special2958
  · exact witness 2953 2887 317 (by decide) nth65 special3204
  · exact witness 2954 2879 379 (by decide) nth74 special3258
  · exact witness 2955 2951 7 (by decide) nth3 special2958
  · exact witness 2956 2953 5 (by decide) nth2 special2958
  · exact witness 2957 2956 2 (by decide) nth0 special2958
  · exact witness 2958 2913 197 (by decide) nth44 special3110
  · exact witness 2959 2951 19 (by decide) nth7 special2970
  · exact witness 2960 2953 17 (by decide) nth6 special2970
  · exact witness 2961 2941 71 (by decide) nth19 special3012
  · exact witness 2962 2933 109 (by decide) nth28 special3042
  · exact witness 2963 2957 13 (by decide) nth5 special2970
  · exact witness 2964 2959 11 (by decide) nth4 special2970
  · exact witness 2965 2889 383 (by decide) nth75 special3272
  · exact witness 2966 2939 103 (by decide) nth26 special3042
  · exact witness 2967 2963 7 (by decide) nth3 special2970
  · exact witness 2968 2965 5 (by decide) nth2 special2970
  · exact witness 2969 2968 2 (by decide) nth0 special2970
  · exact witness 2970 2953 59 (by decide) nth16 special3012
  · exact witness 2971 2929 181 (by decide) nth41 special3110

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block59 (n : ℕ) (hl : 2972 ≤ n)
    (hu : n ≤ 3021) : Good n := by
  interval_cases n
  · exact witness 2972 2953 67 (by decide) nth18 special3020
  · exact witness 2973 2919 251 (by decide) nth53 special3170
  · exact witness 2974 2851 677 (by decide) nth122 special3528
  · exact witness 2975 2959 53 (by decide) nth15 special3012
  · exact witness 2976 2905 353 (by decide) nth70 special3258
  · exact witness 2977 2959 61 (by decide) nth17 special3020
  · exact witness 2978 2961 59 (by decide) nth16 special3020
  · exact witness 2979 2909 349 (by decide) nth69 special3258
  · exact witness 2980 2965 47 (by decide) nth14 special3012
  · exact witness 2981 2903 397 (by decide) nth77 special3300
  · exact witness 2982 2959 83 (by decide) nth22 special3042
  · exact witness 2983 2969 43 (by decide) nth13 special3012
  · exact witness 2984 2971 41 (by decide) nth12 special3012
  · exact witness 2985 2963 79 (by decide) nth21 special3042
  · exact witness 2986 2927 277 (by decide) nth58 special3204
  · exact witness 2987 2975 37 (by decide) nth11 special3012
  · exact witness 2988 2973 47 (by decide) nth14 special3020
  · exact witness 2989 2921 337 (by decide) nth67 special3258
  · exact witness 2990 2969 73 (by decide) nth20 special3042
  · exact witness 2991 2977 43 (by decide) nth13 special3020
  · exact witness 2992 2981 31 (by decide) nth10 special3012
  · exact witness 2993 2983 29 (by decide) nth9 special3012
  · exact witness 2994 2975 67 (by decide) nth18 special3042
  · exact witness 2995 2983 37 (by decide) nth11 special3020
  · exact witness 2996 2961 149 (by decide) nth34 special3110
  · exact witness 2997 2941 263 (by decide) nth55 special3204
  · exact witness 2998 2989 23 (by decide) nth8 special3012
  · exact witness 2999 2981 61 (by decide) nth17 special3042
  · exact witness 3000 2989 31 (by decide) nth10 special3020
  · exact witness 3001 2993 19 (by decide) nth7 special3012
  · exact witness 3002 2995 17 (by decide) nth6 special3012
  · exact witness 3003 2935 337 (by decide) nth67 special3272
  · exact witness 3004 2909 499 (by decide) nth94 special3408
  · exact witness 3005 2999 13 (by decide) nth5 special3012
  · exact witness 3006 3001 11 (by decide) nth4 special3012
  · exact witness 3007 2953 251 (by decide) nth53 special3204
  · exact witness 3008 2941 331 (by decide) nth66 special3272
  · exact witness 3009 3005 7 (by decide) nth3 special3012
  · exact witness 3010 3007 5 (by decide) nth2 special3012
  · exact witness 3011 3010 2 (by decide) nth0 special3012
  · exact witness 3012 2929 431 (by decide) nth82 special3360
  · exact witness 3013 3007 13 (by decide) nth5 special3020
  · exact witness 3014 3009 11 (by decide) nth4 special3020
  · exact witness 3015 2899 641 (by decide) nth115 special3540
  · exact witness 3016 2963 241 (by decide) nth52 special3204
  · exact witness 3017 3013 7 (by decide) nth3 special3020
  · exact witness 3018 3015 5 (by decide) nth2 special3020
  · exact witness 3019 3018 2 (by decide) nth0 special3020
  · exact witness 3020 2847 1031 (by decide) nth172 special3878
  · exact witness 3021 2977 193 (by decide) nth43 special3170

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block60 (n : ℕ) (hl : 3022 ≤ n)
    (hu : n ≤ 3071) : Good n := by
  interval_cases n
  · exact witness 3022 3011 31 (by decide) nth10 special3042
  · exact witness 3023 3013 29 (by decide) nth9 special3042
  · exact witness 3024 2959 313 (by decide) nth64 special3272
  · exact witness 3025 2975 229 (by decide) nth49 special3204
  · exact witness 3026 2977 227 (by decide) nth48 special3204
  · exact witness 3027 2997 113 (by decide) nth29 special3110
  · exact witness 3028 3019 23 (by decide) nth8 special3042
  · exact witness 3029 2981 223 (by decide) nth47 special3204
  · exact witness 3030 3001 109 (by decide) nth28 special3110
  · exact witness 3031 3023 19 (by decide) nth7 special3042
  · exact witness 3032 3025 17 (by decide) nth6 special3042
  · exact witness 3033 2921 613 (by decide) nth111 special3534
  · exact witness 3034 3007 103 (by decide) nth26 special3110
  · exact witness 3035 3029 13 (by decide) nth5 special3042
  · exact witness 3036 3031 11 (by decide) nth4 special3042
  · exact witness 3037 2997 173 (by decide) nth39 special3170
  · exact witness 3038 3013 97 (by decide) nth24 special3110
  · exact witness 3039 3035 7 (by decide) nth3 special3042
  · exact witness 3040 3037 5 (by decide) nth2 special3042
  · exact witness 3041 3040 2 (by decide) nth0 special3042
  · exact witness 3042 3003 167 (by decide) nth38 special3170
  · exact witness 3043 2971 359 (by decide) nth71 special3330
  · exact witness 3044 2945 523 (by decide) nth98 special3468
  · exact witness 3045 3021 89 (by decide) nth23 special3110
  · exact witness 3046 2989 269 (by decide) nth56 special3258
  · exact witness 3047 2893 887 (by decide) nth153 special3780
  · exact witness 3048 2977 353 (by decide) nth70 special3330
  · exact witness 3049 2983 317 (by decide) nth65 special3300
  · exact witness 3050 3027 83 (by decide) nth22 special3110
  · exact witness 3051 3005 199 (by decide) nth45 special3204
  · exact witness 3052 3007 197 (by decide) nth44 special3204
  · exact witness 3053 3031 79 (by decide) nth21 special3110
  · exact witness 3054 2995 277 (by decide) nth58 special3272
  · exact witness 3055 3019 151 (by decide) nth35 special3170
  · exact witness 3056 3021 149 (by decide) nth34 special3170
  · exact witness 3057 2951 577 (by decide) nth105 special3528
  · exact witness 3058 3037 73 (by decide) nth20 special3110
  · exact witness 3059 3039 71 (by decide) nth19 special3110
  · exact witness 3060 3003 269 (by decide) nth56 special3272
  · exact witness 3061 3007 251 (by decide) nth53 special3258
  · exact witness 3062 3043 67 (by decide) nth18 special3110
  · exact witness 3063 2959 569 (by decide) nth103 special3528
  · exact witness 3064 2969 499 (by decide) nth94 special3468
  · exact witness 3065 3031 139 (by decide) nth33 special3170
  · exact witness 3066 3033 137 (by decide) nth32 special3170
  · exact witness 3067 3049 61 (by decide) nth17 special3110
  · exact witness 3068 3051 59 (by decide) nth16 special3110
  · exact witness 3069 3007 293 (by decide) nth61 special3300
  · exact witness 3070 3017 241 (by decide) nth52 special3258
  · exact witness 3071 3039 131 (by decide) nth31 special3170

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block61 (n : ℕ) (hl : 3072 ≤ n)
    (hu : n ≤ 3121) : Good n := by
  interval_cases n
  · exact witness 3072 2903 1009 (by decide) nth168 special3912
  · exact witness 3073 3057 53 (by decide) nth15 special3110
  · exact witness 3074 3043 127 (by decide) nth30 special3170
  · exact witness 3075 3021 251 (by decide) nth53 special3272
  · exact witness 3076 3037 167 (by decide) nth38 special3204
  · exact witness 3077 2963 619 (by decide) nth113 special3582
  · exact witness 3078 3063 47 (by decide) nth14 special3110
  · exact witness 3079 3041 163 (by decide) nth37 special3204
  · exact witness 3080 3031 227 (by decide) nth48 special3258
  · exact witness 3081 3067 43 (by decide) nth13 special3110
  · exact witness 3082 3069 41 (by decide) nth12 special3110
  · exact witness 3083 3035 223 (by decide) nth47 special3258
  · exact witness 3084 3047 157 (by decide) nth36 special3204
  · exact witness 3085 3073 37 (by decide) nth11 special3110
  · exact witness 3086 3023 307 (by decide) nth62 special3330
  · exact witness 3087 3057 113 (by decide) nth29 special3170
  · exact witness 3088 3031 269 (by decide) nth56 special3300
  · exact witness 3089 3053 151 (by decide) nth35 special3204
  · exact witness 3090 3079 31 (by decide) nth10 special3110
  · exact witness 3091 3081 29 (by decide) nth9 special3110
  · exact witness 3092 3001 467 (by decide) nth90 special3468
  · exact witness 3093 3043 229 (by decide) nth49 special3272
  · exact witness 3094 3067 103 (by decide) nth26 special3170
  · exact witness 3095 3069 101 (by decide) nth25 special3170
  · exact witness 3096 3087 23 (by decide) nth8 special3110
  · exact witness 3097 3049 223 (by decide) nth47 special3272
  · exact witness 3098 3073 97 (by decide) nth24 special3170
  · exact witness 3099 3091 19 (by decide) nth7 special3110
  · exact witness 3100 3093 17 (by decide) nth6 special3110
  · exact witness 3101 3025 383 (by decide) nth75 special3408
  · exact witness 3102 2995 587 (by decide) nth106 special3582
  · exact witness 3103 3097 13 (by decide) nth5 special3110
  · exact witness 3104 3099 11 (by decide) nth4 special3110
  · exact witness 3105 3081 89 (by decide) nth23 special3170
  · exact witness 3106 3061 197 (by decide) nth44 special3258
  · exact witness 3107 3103 7 (by decide) nth3 special3110
  · exact witness 3108 3105 5 (by decide) nth2 special3110
  · exact witness 3109 3108 2 (by decide) nth0 special3110
  · exact witness 3110 3087 83 (by decide) nth22 special3170
  · exact witness 3111 3025 443 (by decide) nth85 special3468
  · exact witness 3112 3059 241 (by decide) nth52 special3300
  · exact witness 3113 3091 79 (by decide) nth21 special3170
  · exact witness 3114 3041 367 (by decide) nth72 special3408
  · exact witness 3115 2935 1069 (by decide) nth179 special4004
  · exact witness 3116 3053 307 (by decide) nth62 special3360
  · exact witness 3117 3059 271 (by decide) nth57 special3330
  · exact witness 3118 3097 73 (by decide) nth20 special3170
  · exact witness 3119 3099 71 (by decide) nth19 special3170
  · exact witness 3120 3079 179 (by decide) nth40 special3258
  · exact witness 3121 3091 113 (by decide) nth29 special3204

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block62 (n : ℕ) (hl : 3122 ≤ n)
    (hu : n ≤ 3171) : Good n := by
  interval_cases n
  · exact witness 3122 3103 67 (by decide) nth18 special3170
  · exact witness 3123 3079 193 (by decide) nth43 special3272
  · exact witness 3124 3095 109 (by decide) nth28 special3204
  · exact witness 3125 3097 107 (by decide) nth27 special3204
  · exact witness 3126 3055 353 (by decide) nth70 special3408
  · exact witness 3127 3109 61 (by decide) nth17 special3170
  · exact witness 3128 3111 59 (by decide) nth16 special3170
  · exact witness 3129 3103 101 (by decide) nth25 special3204
  · exact witness 3130 3091 167 (by decide) nth38 special3258
  · exact witness 3131 3037 491 (by decide) nth93 special3528
  · exact witness 3132 3107 97 (by decide) nth24 special3204
  · exact witness 3133 3117 53 (by decide) nth15 special3170
  · exact witness 3134 3093 179 (by decide) nth40 special3272
  · exact witness 3135 3037 521 (by decide) nth97 special3558
  · exact witness 3136 3089 211 (by decide) nth46 special3300
  · exact witness 3137 3043 491 (by decide) nth93 special3534
  · exact witness 3138 3123 47 (by decide) nth14 special3170
  · exact witness 3139 3115 89 (by decide) nth23 special3204
  · exact witness 3140 3047 487 (by decide) nth92 special3534
  · exact witness 3141 3127 43 (by decide) nth13 special3170
  · exact witness 3142 3129 41 (by decide) nth12 special3170
  · exact witness 3143 3107 151 (by decide) nth35 special3258
  · exact witness 3144 3121 83 (by decide) nth22 special3204
  · exact witness 3145 3133 37 (by decide) nth11 special3170
  · exact witness 3146 3067 401 (by decide) nth78 special3468
  · exact witness 3147 3125 79 (by decide) nth21 special3204
  · exact witness 3148 3103 197 (by decide) nth44 special3300
  · exact witness 3149 3071 397 (by decide) nth77 special3468
  · exact witness 3150 3139 31 (by decide) nth10 special3170
  · exact witness 3151 3141 29 (by decide) nth9 special3170
  · exact witness 3152 3131 73 (by decide) nth20 special3204
  · exact witness 3153 3133 71 (by decide) nth19 special3204
  · exact witness 3154 3121 137 (by decide) nth32 special3258
  · exact witness 3155 3107 223 (by decide) nth47 special3330
  · exact witness 3156 3147 23 (by decide) nth8 special3170
  · exact witness 3157 3121 151 (by decide) nth35 special3272
  · exact witness 3158 3123 149 (by decide) nth34 special3272
  · exact witness 3159 3151 19 (by decide) nth7 special3170
  · exact witness 3160 3153 17 (by decide) nth6 special3170
  · exact witness 3161 3143 61 (by decide) nth17 special3204
  · exact witness 3162 3145 59 (by decide) nth16 special3204
  · exact witness 3163 3157 13 (by decide) nth5 special3170
  · exact witness 3164 3159 11 (by decide) nth4 special3170
  · exact witness 3165 3077 457 (by decide) nth87 special3534
  · exact witness 3166 3119 211 (by decide) nth46 special3330
  · exact witness 3167 3163 7 (by decide) nth3 special3170
  · exact witness 3168 3165 5 (by decide) nth2 special3170
  · exact witness 3169 3168 2 (by decide) nth0 special3170
  · exact witness 3170 3073 509 (by decide) nth96 special3582
  · exact witness 3171 3085 443 (by decide) nth85 special3528

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block63 (n : ℕ) (hl : 3172 ≤ n)
    (hu : n ≤ 3221) : Good n := by
  interval_cases n
  · exact witness 3172 3157 47 (by decide) nth14 special3204
  · exact witness 3173 3141 131 (by decide) nth31 special3272
  · exact witness 3174 3101 367 (by decide) nth72 special3468
  · exact witness 3175 3161 43 (by decide) nth13 special3204
  · exact witness 3176 3163 41 (by decide) nth12 special3204
  · exact witness 3177 3131 199 (by decide) nth45 special3330
  · exact witness 3178 3149 109 (by decide) nth28 special3258
  · exact witness 3179 3167 37 (by decide) nth11 special3204
  · exact witness 3180 3143 157 (by decide) nth36 special3300
  · exact witness 3181 3137 193 (by decide) nth43 special3330
  · exact witness 3182 3155 103 (by decide) nth26 special3258
  · exact witness 3183 3157 101 (by decide) nth25 special3258
  · exact witness 3184 3173 31 (by decide) nth10 special3204
  · exact witness 3185 3175 29 (by decide) nth9 special3204
  · exact witness 3186 3161 97 (by decide) nth24 special3258
  · exact witness 3187 3127 281 (by decide) nth59 special3408
  · exact witness 3188 3095 487 (by decide) nth92 special3582
  · exact witness 3189 3159 113 (by decide) nth29 special3272
  · exact witness 3190 3181 23 (by decide) nth8 special3204
  · exact witness 3191 3149 181 (by decide) nth41 special3330
  · exact witness 3192 3163 109 (by decide) nth28 special3272
  · exact witness 3193 3185 19 (by decide) nth7 special3204
  · exact witness 3194 3187 17 (by decide) nth6 special3204
  · exact witness 3195 3161 139 (by decide) nth33 special3300
  · exact witness 3196 3169 103 (by decide) nth26 special3272
  · exact witness 3197 3191 13 (by decide) nth5 special3204
  · exact witness 3198 3193 11 (by decide) nth4 special3204
  · exact witness 3199 3131 337 (by decide) nth67 special3468
  · exact witness 3200 3175 97 (by decide) nth24 special3272
  · exact witness 3201 3197 7 (by decide) nth3 special3204
  · exact witness 3202 3199 5 (by decide) nth2 special3204
  · exact witness 3203 3202 2 (by decide) nth0 special3204
  · exact witness 3204 3173 127 (by decide) nth30 special3300
  · exact witness 3205 3167 163 (by decide) nth37 special3330
  · exact witness 3206 3185 73 (by decide) nth20 special3258
  · exact witness 3207 3187 71 (by decide) nth19 special3258
  · exact witness 3208 3163 197 (by decide) nth44 special3360
  · exact witness 3209 3131 397 (by decide) nth77 special3528
  · exact witness 3210 3191 67 (by decide) nth18 special3258
  · exact witness 3211 3167 193 (by decide) nth43 special3360
  · exact witness 3212 3189 83 (by decide) nth22 special3272
  · exact witness 3213 3125 457 (by decide) nth87 special3582
  · exact witness 3214 3121 487 (by decide) nth92 special3608
  · exact witness 3215 3197 61 (by decide) nth17 special3258
  · exact witness 3216 3199 59 (by decide) nth16 special3258
  · exact witness 3217 3187 113 (by decide) nth29 special3300
  · exact witness 3218 3139 401 (by decide) nth78 special3540
  · exact witness 3219 3137 421 (by decide) nth81 special3558
  · exact witness 3220 3199 73 (by decide) nth20 special3272
  · exact witness 3221 3205 53 (by decide) nth15 special3258

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block64 (n : ℕ) (hl : 3222 ≤ n)
    (hu : n ≤ 3271) : Good n := by
  interval_cases n
  · exact witness 3222 3181 179 (by decide) nth40 special3360
  · exact witness 3223 3063 941 (by decide) nth159 special4004
  · exact witness 3224 3205 67 (by decide) nth18 special3272
  · exact witness 3225 3199 101 (by decide) nth25 special3300
  · exact witness 3226 3211 47 (by decide) nth14 special3258
  · exact witness 3227 3187 173 (by decide) nth39 special3360
  · exact witness 3228 3203 97 (by decide) nth24 special3300
  · exact witness 3229 3215 43 (by decide) nth13 special3258
  · exact witness 3230 3217 41 (by decide) nth12 special3258
  · exact witness 3231 3199 131 (by decide) nth31 special3330
  · exact witness 3232 3193 167 (by decide) nth38 special3360
  · exact witness 3233 3221 37 (by decide) nth11 special3258
  · exact witness 3234 3203 127 (by decide) nth30 special3330
  · exact witness 3235 3219 53 (by decide) nth15 special3272
  · exact witness 3236 3161 379 (by decide) nth74 special3540
  · exact witness 3237 3175 293 (by decide) nth61 special3468
  · exact witness 3238 3227 31 (by decide) nth10 special3258
  · exact witness 3239 3229 29 (by decide) nth9 special3258
  · exact witness 3240 3225 47 (by decide) nth14 special3272
  · exact witness 3241 3169 359 (by decide) nth71 special3528
  · exact witness 3242 3153 461 (by decide) nth88 special3614
  · exact witness 3243 3229 43 (by decide) nth13 special3272
  · exact witness 3244 3235 23 (by decide) nth8 special3258
  · exact witness 3245 3209 151 (by decide) nth35 special3360
  · exact witness 3246 3211 149 (by decide) nth34 special3360
  · exact witness 3247 3239 19 (by decide) nth7 special3258
  · exact witness 3248 3241 17 (by decide) nth6 special3258
  · exact witness 3249 3229 71 (by decide) nth19 special3300
  · exact witness 3250 3221 109 (by decide) nth28 special3330
  · exact witness 3251 3245 13 (by decide) nth5 special3258
  · exact witness 3252 3247 11 (by decide) nth4 special3258
  · exact witness 3253 3243 29 (by decide) nth9 special3272
  · exact witness 3254 3227 103 (by decide) nth26 special3330
  · exact witness 3255 3251 7 (by decide) nth3 special3258
  · exact witness 3256 3253 5 (by decide) nth2 special3258
  · exact witness 3257 3256 2 (by decide) nth0 special3258
  · exact witness 3258 3249 23 (by decide) nth8 special3272
  · exact witness 3259 3215 193 (by decide) nth43 special3408
  · exact witness 3260 3217 191 (by decide) nth42 special3408
  · exact witness 3261 3253 19 (by decide) nth7 special3272
  · exact witness 3262 3255 17 (by decide) nth6 special3272
  · exact witness 3263 3247 53 (by decide) nth15 special3300
  · exact witness 3264 3233 127 (by decide) nth30 special3360
  · exact witness 3265 3259 13 (by decide) nth5 special3272
  · exact witness 3266 3261 11 (by decide) nth4 special3272
  · exact witness 3267 3135 743 (by decide) nth131 special3878
  · exact witness 3268 3253 47 (by decide) nth14 special3300
  · exact witness 3269 3265 7 (by decide) nth3 special3272
  · exact witness 3270 3267 5 (by decide) nth2 special3272
  · exact witness 3271 3270 2 (by decide) nth0 special3272

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block65 (n : ℕ) (hl : 3272 ≤ n)
    (hu : n ≤ 3321) : Good n := by
  interval_cases n
  · exact witness 3272 3259 41 (by decide) nth12 special3300
  · exact witness 3273 3251 79 (by decide) nth21 special3330
  · exact witness 3274 3121 883 (by decide) nth152 special4004
  · exact witness 3275 3263 37 (by decide) nth11 special3300
  · exact witness 3276 3209 331 (by decide) nth66 special3540
  · exact witness 3277 3247 113 (by decide) nth29 special3360
  · exact witness 3278 3257 73 (by decide) nth20 special3330
  · exact witness 3279 3259 71 (by decide) nth19 special3330
  · exact witness 3280 3269 31 (by decide) nth10 special3300
  · exact witness 3281 3271 29 (by decide) nth9 special3300
  · exact witness 3282 3263 67 (by decide) nth18 special3330
  · exact witness 3283 3245 163 (by decide) nth37 special3408
  · exact witness 3284 3257 103 (by decide) nth26 special3360
  · exact witness 3285 3259 101 (by decide) nth25 special3360
  · exact witness 3286 3277 23 (by decide) nth8 special3300
  · exact witness 3287 3269 61 (by decide) nth17 special3330
  · exact witness 3288 3271 59 (by decide) nth16 special3330
  · exact witness 3289 3281 19 (by decide) nth7 special3300
  · exact witness 3290 3283 17 (by decide) nth6 special3300
  · exact witness 3291 3141 863 (by decide) nth149 special4004
  · exact witness 3292 3227 313 (by decide) nth64 special3540
  · exact witness 3293 3287 13 (by decide) nth5 special3300
  · exact witness 3294 3289 11 (by decide) nth4 special3300
  · exact witness 3295 3271 89 (by decide) nth23 special3360
  · exact witness 3296 3233 307 (by decide) nth62 special3540
  · exact witness 3297 3293 7 (by decide) nth3 special3300
  · exact witness 3298 3295 5 (by decide) nth2 special3300
  · exact witness 3299 3298 2 (by decide) nth0 special3300
  · exact witness 3300 3277 83 (by decide) nth22 special3360
  · exact witness 3301 3287 43 (by decide) nth13 special3330
  · exact witness 3302 3289 41 (by decide) nth12 special3330
  · exact witness 3303 3281 79 (by decide) nth21 special3360
  · exact witness 3304 3271 137 (by decide) nth32 special3408
  · exact witness 3305 3293 37 (by decide) nth11 special3330
  · exact witness 3306 3245 283 (by decide) nth60 special3528
  · exact witness 3307 3247 281 (by decide) nth59 special3528
  · exact witness 3308 3287 73 (by decide) nth20 special3360
  · exact witness 3309 3289 71 (by decide) nth19 special3360
  · exact witness 3310 3299 31 (by decide) nth10 special3330
  · exact witness 3311 3301 29 (by decide) nth9 special3330
  · exact witness 3312 3293 67 (by decide) nth18 special3360
  · exact witness 3313 3253 281 (by decide) nth59 special3534
  · exact witness 3314 3251 307 (by decide) nth62 special3558
  · exact witness 3315 3269 199 (by decide) nth45 special3468
  · exact witness 3316 3307 23 (by decide) nth8 special3330
  · exact witness 3317 3299 61 (by decide) nth17 special3360
  · exact witness 3318 3301 59 (by decide) nth16 special3360
  · exact witness 3319 3311 19 (by decide) nth7 special3330
  · exact witness 3320 3313 17 (by decide) nth6 special3330
  · exact witness 3321 3265 263 (by decide) nth55 special3528

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block66 (n : ℕ) (hl : 3322 ≤ n)
    (hu : n ≤ 3371) : Good n := by
  interval_cases n
  · exact witness 3322 3265 269 (by decide) nth56 special3534
  · exact witness 3323 3317 13 (by decide) nth5 special3330
  · exact witness 3324 3319 11 (by decide) nth4 special3330
  · exact witness 3325 3295 113 (by decide) nth29 special3408
  · exact witness 3326 3271 257 (by decide) nth54 special3528
  · exact witness 3327 3323 7 (by decide) nth3 special3330
  · exact witness 3328 3325 5 (by decide) nth2 special3330
  · exact witness 3329 3328 2 (by decide) nth0 special3330
  · exact witness 3330 3289 179 (by decide) nth40 special3468
  · exact witness 3331 3317 43 (by decide) nth13 special3360
  · exact witness 3332 3319 41 (by decide) nth12 special3360
  · exact witness 3333 3307 101 (by decide) nth25 special3408
  · exact witness 3334 3269 313 (by decide) nth64 special3582
  · exact witness 3335 3323 37 (by decide) nth11 special3360
  · exact witness 3336 3311 97 (by decide) nth24 special3408
  · exact witness 3337 3283 251 (by decide) nth53 special3534
  · exact witness 3338 3283 257 (by decide) nth54 special3540
  · exact witness 3339 3271 337 (by decide) nth67 special3608
  · exact witness 3340 3329 31 (by decide) nth10 special3360
  · exact witness 3341 3331 29 (by decide) nth9 special3360
  · exact witness 3342 3181 947 (by decide) nth160 special4128
  · exact witness 3343 3319 89 (by decide) nth23 special3408
  · exact witness 3344 3277 331 (by decide) nth66 special3608
  · exact witness 3345 3287 271 (by decide) nth57 special3558
  · exact witness 3346 3337 23 (by decide) nth8 special3360
  · exact witness 3347 3295 239 (by decide) nth51 special3534
  · exact witness 3348 3325 83 (by decide) nth22 special3408
  · exact witness 3349 3341 19 (by decide) nth7 special3360
  · exact witness 3350 3343 17 (by decide) nth6 special3360
  · exact witness 3351 3329 79 (by decide) nth21 special3408
  · exact witness 3352 3301 233 (by decide) nth50 special3534
  · exact witness 3353 3347 13 (by decide) nth5 special3360
  · exact witness 3354 3349 11 (by decide) nth4 special3360
  · exact witness 3355 3305 229 (by decide) nth49 special3534
  · exact witness 3356 3335 73 (by decide) nth20 special3408
  · exact witness 3357 3353 7 (by decide) nth3 special3360
  · exact witness 3358 3355 5 (by decide) nth2 special3360
  · exact witness 3359 3358 2 (by decide) nth0 special3360
  · exact witness 3360 3341 67 (by decide) nth18 special3408
  · exact witness 3361 3311 229 (by decide) nth49 special3540
  · exact witness 3362 3313 227 (by decide) nth48 special3540
  · exact witness 3363 3329 139 (by decide) nth33 special3468
  · exact witness 3364 3331 137 (by decide) nth32 special3468
  · exact witness 3365 3347 61 (by decide) nth17 special3408
  · exact witness 3366 3349 59 (by decide) nth16 special3408
  · exact witness 3367 3303 311 (by decide) nth63 special3614
  · exact witness 3368 3293 379 (by decide) nth74 special3672
  · exact witness 3369 3337 131 (by decide) nth31 special3468
  · exact witness 3370 3323 211 (by decide) nth46 special3534
  · exact witness 3371 3355 53 (by decide) nth15 special3408

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block67 (n : ℕ) (hl : 3372 ≤ n)
    (hu : n ≤ 3421) : Good n := by
  interval_cases n
  · exact witness 3372 3341 127 (by decide) nth30 special3468
  · exact witness 3373 3313 281 (by decide) nth59 special3594
  · exact witness 3374 3261 617 (by decide) nth112 special3878
  · exact witness 3375 3329 199 (by decide) nth45 special3528
  · exact witness 3376 3361 47 (by decide) nth14 special3408
  · exact witness 3377 3315 293 (by decide) nth61 special3608
  · exact witness 3378 3305 367 (by decide) nth72 special3672
  · exact witness 3379 3365 43 (by decide) nth13 special3408
  · exact witness 3380 3367 41 (by decide) nth12 special3408
  · exact witness 3381 3335 199 (by decide) nth45 special3534
  · exact witness 3382 3337 197 (by decide) nth44 special3534
  · exact witness 3383 3371 37 (by decide) nth11 special3408
  · exact witness 3384 3265 653 (by decide) nth118 special3918
  · exact witness 3385 3355 113 (by decide) nth29 special3468
  · exact witness 3386 3343 191 (by decide) nth42 special3534
  · exact witness 3387 3341 199 (by decide) nth45 special3540
  · exact witness 3388 3377 31 (by decide) nth10 special3408
  · exact witness 3389 3379 29 (by decide) nth9 special3408
  · exact witness 3390 3349 179 (by decide) nth40 special3528
  · exact witness 3391 3347 193 (by decide) nth43 special3540
  · exact witness 3392 3365 103 (by decide) nth26 special3468
  · exact witness 3393 3367 101 (by decide) nth25 special3468
  · exact witness 3394 3385 23 (by decide) nth8 special3408
  · exact witness 3395 3355 173 (by decide) nth39 special3528
  · exact witness 3396 3371 97 (by decide) nth24 special3468
  · exact witness 3397 3389 19 (by decide) nth7 special3408
  · exact witness 3398 3391 17 (by decide) nth6 special3408
  · exact witness 3399 3289 601 (by decide) nth109 special3890
  · exact witness 3400 3361 167 (by decide) nth38 special3528
  · exact witness 3401 3395 13 (by decide) nth5 special3408
  · exact witness 3402 3397 11 (by decide) nth4 special3408
  · exact witness 3403 3379 89 (by decide) nth23 special3468
  · exact witness 3404 3355 227 (by decide) nth48 special3582
  · exact witness 3405 3401 7 (by decide) nth3 special3408
  · exact witness 3406 3403 5 (by decide) nth2 special3408
  · exact witness 3407 3406 2 (by decide) nth0 special3408
  · exact witness 3408 3385 83 (by decide) nth22 special3468
  · exact witness 3409 3371 163 (by decide) nth37 special3534
  · exact witness 3410 3367 191 (by decide) nth42 special3558
  · exact witness 3411 3389 79 (by decide) nth21 special3468
  · exact witness 3412 3373 167 (by decide) nth38 special3540
  · exact witness 3413 3377 151 (by decide) nth35 special3528
  · exact witness 3414 3379 149 (by decide) nth34 special3528
  · exact witness 3415 3377 163 (by decide) nth37 special3540
  · exact witness 3416 3395 73 (by decide) nth20 special3468
  · exact witness 3417 3397 71 (by decide) nth19 special3468
  · exact witness 3418 3371 211 (by decide) nth46 special3582
  · exact witness 3419 3383 151 (by decide) nth35 special3534
  · exact witness 3420 3401 67 (by decide) nth18 special3468
  · exact witness 3421 3369 239 (by decide) nth51 special3608

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block68 (n : ℕ) (hl : 3422 ≤ n)
    (hu : n ≤ 3471) : Good n := by
  interval_cases n
  · exact witness 3422 3313 599 (by decide) nth108 special3912
  · exact witness 3423 3389 139 (by decide) nth33 special3528
  · exact witness 3424 3391 137 (by decide) nth32 special3528
  · exact witness 3425 3407 61 (by decide) nth17 special3468
  · exact witness 3426 3409 59 (by decide) nth16 special3468
  · exact witness 3427 3375 239 (by decide) nth51 special3614
  · exact witness 3428 3365 307 (by decide) nth62 special3672
  · exact witness 3429 3397 131 (by decide) nth31 special3528
  · exact witness 3430 3397 137 (by decide) nth32 special3534
  · exact witness 3431 3415 53 (by decide) nth15 special3468
  · exact witness 3432 3401 127 (by decide) nth30 special3528
  · exact witness 3433 3395 163 (by decide) nth37 special3558
  · exact witness 3434 3391 191 (by decide) nth42 special3582
  · exact witness 3435 3403 131 (by decide) nth31 special3534
  · exact witness 3436 3421 47 (by decide) nth14 special3468
  · exact witness 3437 3337 541 (by decide) nth99 special3878
  · exact witness 3438 3407 127 (by decide) nth30 special3534
  · exact witness 3439 3425 43 (by decide) nth13 special3468
  · exact witness 3440 3427 41 (by decide) nth12 special3468
  · exact witness 3441 3409 131 (by decide) nth31 special3540
  · exact witness 3442 3397 197 (by decide) nth44 special3594
  · exact witness 3443 3431 37 (by decide) nth11 special3468
  · exact witness 3444 3413 127 (by decide) nth30 special3540
  · exact witness 3445 3415 113 (by decide) nth29 special3528
  · exact witness 3446 3403 191 (by decide) nth42 special3594
  · exact witness 3447 3343 569 (by decide) nth103 special3912
  · exact witness 3448 3437 31 (by decide) nth10 special3468
  · exact witness 3449 3439 29 (by decide) nth9 special3468
  · exact witness 3450 3403 211 (by decide) nth46 special3614
  · exact witness 3451 3421 113 (by decide) nth29 special3534
  · exact witness 3452 3425 103 (by decide) nth26 special3528
  · exact witness 3453 3427 101 (by decide) nth25 special3528
  · exact witness 3454 3445 23 (by decide) nth8 special3468
  · exact witness 3455 3427 107 (by decide) nth27 special3534
  · exact witness 3456 3431 97 (by decide) nth24 special3528
  · exact witness 3457 3449 19 (by decide) nth7 special3468
  · exact witness 3458 3451 17 (by decide) nth6 special3468
  · exact witness 3459 3433 101 (by decide) nth25 special3534
  · exact witness 3460 3431 109 (by decide) nth28 special3540
  · exact witness 3461 3455 13 (by decide) nth5 special3468
  · exact witness 3462 3457 11 (by decide) nth4 special3468
  · exact witness 3463 3439 89 (by decide) nth23 special3528
  · exact witness 3464 3437 103 (by decide) nth26 special3540
  · exact witness 3465 3461 7 (by decide) nth3 special3468
  · exact witness 3466 3463 5 (by decide) nth2 special3468
  · exact witness 3467 3466 2 (by decide) nth0 special3468
  · exact witness 3468 3445 83 (by decide) nth22 special3528
  · exact witness 3469 3445 89 (by decide) nth23 special3534
  · exact witness 3470 3429 179 (by decide) nth40 special3608
  · exact witness 3471 3449 79 (by decide) nth21 special3528

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block69 (n : ℕ) (hl : 3472 ≤ n)
    (hu : n ≤ 3521) : Good n := by
  interval_cases n
  · exact witness 3472 3371 547 (by decide) nth100 special3918
  · exact witness 3473 3397 383 (by decide) nth75 special3780
  · exact witness 3474 3451 83 (by decide) nth22 special3534
  · exact witness 3475 3451 89 (by decide) nth23 special3540
  · exact witness 3476 3455 73 (by decide) nth20 special3528
  · exact witness 3477 3457 71 (by decide) nth19 special3528
  · exact witness 3478 3449 109 (by decide) nth28 special3558
  · exact witness 3479 3451 107 (by decide) nth27 special3558
  · exact witness 3480 3461 67 (by decide) nth18 special3528
  · exact witness 3481 3441 173 (by decide) nth39 special3614
  · exact witness 3482 3461 73 (by decide) nth20 special3534
  · exact witness 3483 3463 71 (by decide) nth19 special3534
  · exact witness 3484 3431 241 (by decide) nth52 special3672
  · exact witness 3485 3467 61 (by decide) nth17 special3528
  · exact witness 3486 3469 59 (by decide) nth16 special3528
  · exact witness 3487 3331 911 (by decide) nth155 special4242
  · exact witness 3488 3467 73 (by decide) nth20 special3540
  · exact witness 3489 3469 71 (by decide) nth19 special3540
  · exact witness 3490 3457 137 (by decide) nth32 special3594
  · exact witness 3491 3475 53 (by decide) nth15 special3528
  · exact witness 3492 3475 59 (by decide) nth16 special3534
  · exact witness 3493 3469 89 (by decide) nth23 special3558
  · exact witness 3494 3459 149 (by decide) nth34 special3608
  · exact witness 3495 3463 131 (by decide) nth31 special3594
  · exact witness 3496 3481 47 (by decide) nth14 special3528
  · exact witness 3497 3481 53 (by decide) nth15 special3534
  · exact witness 3498 3481 59 (by decide) nth16 special3540
  · exact witness 3499 3485 43 (by decide) nth13 special3528
  · exact witness 3500 3487 41 (by decide) nth12 special3528
  · exact witness 3501 3479 79 (by decide) nth21 special3558
  · exact witness 3502 3487 47 (by decide) nth14 special3534
  · exact witness 3503 3491 37 (by decide) nth11 special3528
  · exact witness 3504 3471 137 (by decide) nth32 special3608
  · exact witness 3505 3491 43 (by decide) nth13 special3534
  · exact witness 3506 3493 41 (by decide) nth12 special3534
  · exact witness 3507 3487 71 (by decide) nth19 special3558
  · exact witness 3508 3497 31 (by decide) nth10 special3528
  · exact witness 3509 3499 29 (by decide) nth9 special3528
  · exact witness 3510 3491 67 (by decide) nth18 special3558
  · exact witness 3511 3497 43 (by decide) nth13 special3540
  · exact witness 3512 3499 41 (by decide) nth12 special3540
  · exact witness 3513 3403 601 (by decide) nth109 special4004
  · exact witness 3514 3505 23 (by decide) nth8 special3528
  · exact witness 3515 3505 29 (by decide) nth9 special3534
  · exact witness 3516 3499 59 (by decide) nth16 special3558
  · exact witness 3517 3509 19 (by decide) nth7 special3528
  · exact witness 3518 3511 17 (by decide) nth6 special3528
  · exact witness 3519 3493 101 (by decide) nth25 special3594
  · exact witness 3520 3511 23 (by decide) nth8 special3534
  · exact witness 3521 3515 13 (by decide) nth5 special3528

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block70 (n : ℕ) (hl : 3522 ≤ n)
    (hu : n ≤ 3571) : Good n := by
  interval_cases n
  · exact witness 3522 3517 11 (by decide) nth4 special3528
  · exact witness 3523 3515 19 (by decide) nth7 special3534
  · exact witness 3524 3517 17 (by decide) nth6 special3534
  · exact witness 3525 3521 7 (by decide) nth3 special3528
  · exact witness 3526 3523 5 (by decide) nth2 special3528
  · exact witness 3527 3526 2 (by decide) nth0 special3528
  · exact witness 3528 3523 11 (by decide) nth4 special3534
  · exact witness 3529 3521 19 (by decide) nth7 special3540
  · exact witness 3530 3523 17 (by decide) nth6 special3540
  · exact witness 3531 3527 7 (by decide) nth3 special3534
  · exact witness 3532 3529 5 (by decide) nth2 special3534
  · exact witness 3533 3532 2 (by decide) nth0 special3534
  · exact witness 3534 3529 11 (by decide) nth4 special3540
  · exact witness 3535 3507 107 (by decide) nth27 special3614
  · exact witness 3536 3511 97 (by decide) nth24 special3608
  · exact witness 3537 3533 7 (by decide) nth3 special3540
  · exact witness 3538 3535 5 (by decide) nth2 special3540
  · exact witness 3539 3538 2 (by decide) nth0 special3540
  · exact witness 3540 3523 59 (by decide) nth16 special3582
  · exact witness 3541 3457 433 (by decide) nth83 special3890
  · exact witness 3542 3521 73 (by decide) nth20 special3594
  · exact witness 3543 3523 71 (by decide) nth19 special3594
  · exact witness 3544 3535 23 (by decide) nth8 special3558
  · exact witness 3545 3529 53 (by decide) nth15 special3582
  · exact witness 3546 3527 67 (by decide) nth18 special3594
  · exact witness 3547 3539 19 (by decide) nth7 special3558
  · exact witness 3548 3541 17 (by decide) nth6 special3558
  · exact witness 3549 3525 89 (by decide) nth23 special3614
  · exact witness 3550 3535 47 (by decide) nth14 special3582
  · exact witness 3551 3545 13 (by decide) nth5 special3558
  · exact witness 3552 3547 11 (by decide) nth4 special3558
  · exact witness 3553 3539 43 (by decide) nth13 special3582
  · exact witness 3554 3541 41 (by decide) nth12 special3582
  · exact witness 3555 3551 7 (by decide) nth3 special3558
  · exact witness 3556 3553 5 (by decide) nth2 special3558
  · exact witness 3557 3556 2 (by decide) nth0 special3558
  · exact witness 3558 3523 149 (by decide) nth34 special3672
  · exact witness 3559 3499 281 (by decide) nth59 special3780
  · exact witness 3560 3541 67 (by decide) nth18 special3608
  · exact witness 3561 3481 409 (by decide) nth79 special3890
  · exact witness 3562 3551 31 (by decide) nth10 special3582
  · exact witness 3563 3553 29 (by decide) nth9 special3582
  · exact witness 3564 3481 431 (by decide) nth82 special3912
  · exact witness 3565 3551 43 (by decide) nth13 special3594
  · exact witness 3566 3553 41 (by decide) nth12 special3594
  · exact witness 3567 3533 139 (by decide) nth33 special3672
  · exact witness 3568 3559 23 (by decide) nth8 special3582
  · exact witness 3569 3557 37 (by decide) nth11 special3594
  · exact witness 3570 3487 431 (by decide) nth82 special3918
  · exact witness 3571 3563 19 (by decide) nth7 special3582

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block71 (n : ℕ) (hl : 3572 ≤ n)
    (hu : n ≤ 3621) : Good n := by
  interval_cases n
  · exact witness 3572 3565 17 (by decide) nth6 special3582
  · exact witness 3573 3541 131 (by decide) nth31 special3672
  · exact witness 3574 3563 31 (by decide) nth10 special3594
  · exact witness 3575 3569 13 (by decide) nth5 special3582
  · exact witness 3576 3571 11 (by decide) nth4 special3582
  · exact witness 3577 3561 53 (by decide) nth15 special3614
  · exact witness 3578 3523 257 (by decide) nth54 special3780
  · exact witness 3579 3575 7 (by decide) nth3 special3582
  · exact witness 3580 3577 5 (by decide) nth2 special3582
  · exact witness 3581 3580 2 (by decide) nth0 special3582
  · exact witness 3582 3567 47 (by decide) nth14 special3614
  · exact witness 3583 3575 19 (by decide) nth7 special3594
  · exact witness 3584 3577 17 (by decide) nth6 special3594
  · exact witness 3585 3571 43 (by decide) nth13 special3614
  · exact witness 3586 3573 41 (by decide) nth12 special3614
  · exact witness 3587 3581 13 (by decide) nth5 special3594
  · exact witness 3588 3583 11 (by decide) nth4 special3594
  · exact witness 3589 3579 29 (by decide) nth9 special3608
  · exact witness 3590 3511 401 (by decide) nth78 special3912
  · exact witness 3591 3587 7 (by decide) nth3 special3594
  · exact witness 3592 3589 5 (by decide) nth2 special3594
  · exact witness 3593 3592 2 (by decide) nth0 special3594
  · exact witness 3594 3585 23 (by decide) nth8 special3608
  · exact witness 3595 3585 29 (by decide) nth9 special3614
  · exact witness 3596 3569 103 (by decide) nth26 special3672
  · exact witness 3597 3589 19 (by decide) nth7 special3608
  · exact witness 3598 3591 17 (by decide) nth6 special3608
  · exact witness 3599 3529 349 (by decide) nth69 special3878
  · exact witness 3600 3591 23 (by decide) nth8 special3614
  · exact witness 3601 3595 13 (by decide) nth5 special3608
  · exact witness 3602 3597 11 (by decide) nth4 special3608
  · exact witness 3603 3595 19 (by decide) nth7 special3614
  · exact witness 3604 3597 17 (by decide) nth6 special3614
  · exact witness 3605 3601 7 (by decide) nth3 special3608
  · exact witness 3606 3603 5 (by decide) nth2 special3608
  · exact witness 3607 3606 2 (by decide) nth0 special3608
  · exact witness 3608 3603 11 (by decide) nth4 special3614
  · exact witness 3609 3541 337 (by decide) nth67 special3878
  · exact witness 3610 3529 419 (by decide) nth80 special3948
  · exact witness 3611 3607 7 (by decide) nth3 special3614
  · exact witness 3612 3609 5 (by decide) nth2 special3614
  · exact witness 3613 3612 2 (by decide) nth0 special3614
  · exact witness 3614 3547 331 (by decide) nth66 special3878
  · exact witness 3615 3593 79 (by decide) nth21 special3672
  · exact witness 3616 3569 211 (by decide) nth46 special3780
  · exact witness 3617 3525 479 (by decide) nth91 special4004
  · exact witness 3618 3545 367 (by decide) nth72 special3912
  · exact witness 3619 3545 373 (by decide) nth73 special3918
  · exact witness 3620 3599 73 (by decide) nth20 special3672
  · exact witness 3621 3601 71 (by decide) nth19 special3672

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block72 (n : ℕ) (hl : 3622 ≤ n)
    (hu : n ≤ 3671) : Good n := by
  interval_cases n
  · exact witness 3622 3433 1129 (by decide) nth188 special4562
  · exact witness 3623 3509 619 (by decide) nth113 special4128
  · exact witness 3624 3605 67 (by decide) nth18 special3672
  · exact witness 3625 3553 359 (by decide) nth71 special3912
  · exact witness 3626 3559 331 (by decide) nth66 special3890
  · exact witness 3627 3581 199 (by decide) nth45 special3780
  · exact witness 3628 3583 197 (by decide) nth44 special3780
  · exact witness 3629 3611 61 (by decide) nth17 special3672
  · exact witness 3630 3613 59 (by decide) nth16 special3672
  · exact witness 3631 3587 193 (by decide) nth43 special3780
  · exact witness 3632 3589 191 (by decide) nth42 special3780
  · exact witness 3633 3563 349 (by decide) nth69 special3912
  · exact witness 3634 3571 307 (by decide) nth62 special3878
  · exact witness 3635 3619 53 (by decide) nth15 special3672
  · exact witness 3636 3565 353 (by decide) nth70 special3918
  · exact witness 3637 3535 557 (by decide) nth101 special4092
  · exact witness 3638 3529 599 (by decide) nth108 special4128
  · exact witness 3639 3573 317 (by decide) nth65 special3890
  · exact witness 3640 3625 47 (by decide) nth14 special3672
  · exact witness 3641 3599 181 (by decide) nth41 special3780
  · exact witness 3642 3601 179 (by decide) nth40 special3780
  · exact witness 3643 3629 43 (by decide) nth13 special3672
  · exact witness 3644 3631 41 (by decide) nth12 special3672
  · exact witness 3645 3481 971 (by decide) nth163 special4452
  · exact witness 3646 3583 307 (by decide) nth62 special3890
  · exact witness 3647 3635 37 (by decide) nth11 special3672
  · exact witness 3648 3581 331 (by decide) nth66 special3912
  · exact witness 3649 3581 337 (by decide) nth67 special3918
  · exact witness 3650 3565 439 (by decide) nth84 special4004
  · exact witness 3651 3565 443 (by decide) nth85 special4008
  · exact witness 3652 3641 31 (by decide) nth10 special3672
  · exact witness 3653 3643 29 (by decide) nth9 special3672
  · exact witness 3654 3587 331 (by decide) nth66 special3918
  · exact witness 3655 3617 163 (by decide) nth37 special3780
  · exact witness 3656 3595 283 (by decide) nth60 special3878
  · exact witness 3657 3597 281 (by decide) nth59 special3878
  · exact witness 3658 3649 23 (by decide) nth8 special3672
  · exact witness 3659 3597 293 (by decide) nth61 special3890
  · exact witness 3660 3623 157 (by decide) nth36 special3780
  · exact witness 3661 3653 19 (by decide) nth7 special3672
  · exact witness 3662 3655 17 (by decide) nth6 special3672
  · exact witness 3663 3559 569 (by decide) nth103 special4128
  · exact witness 3664 3599 313 (by decide) nth64 special3912
  · exact witness 3665 3659 13 (by decide) nth5 special3672
  · exact witness 3666 3661 11 (by decide) nth4 special3672
  · exact witness 3667 3601 317 (by decide) nth65 special3918
  · exact witness 3668 3607 283 (by decide) nth60 special3890
  · exact witness 3669 3665 7 (by decide) nth3 special3672
  · exact witness 3670 3667 5 (by decide) nth2 special3672
  · exact witness 3671 3670 2 (by decide) nth0 special3672

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block73 (n : ℕ) (hl : 3672 ≤ n)
    (hu : n ≤ 3721) : Good n := by
  interval_cases n
  · exact witness 3672 3613 277 (by decide) nth58 special3890
  · exact witness 3673 3571 557 (by decide) nth101 special4128
  · exact witness 3674 3611 307 (by decide) nth62 special3918
  · exact witness 3675 3641 139 (by decide) nth33 special3780
  · exact witness 3676 3643 137 (by decide) nth32 special3780
  · exact witness 3677 3619 271 (by decide) nth57 special3890
  · exact witness 3678 3621 269 (by decide) nth56 special3890
  · exact witness 3679 3611 337 (by decide) nth67 special3948
  · exact witness 3680 3583 509 (by decide) nth96 special4092
  · exact witness 3681 3649 131 (by decide) nth31 special3780
  · exact witness 3682 3603 401 (by decide) nth78 special4004
  · exact witness 3683 3627 263 (by decide) nth55 special3890
  · exact witness 3684 3653 127 (by decide) nth30 special3780
  · exact witness 3685 3607 397 (by decide) nth77 special4004
  · exact witness 3686 3607 401 (by decide) nth78 special4008
  · exact witness 3687 3625 293 (by decide) nth61 special3918
  · exact witness 3688 3633 257 (by decide) nth54 special3890
  · exact witness 3689 3611 397 (by decide) nth77 special4008
  · exact witness 3690 3637 241 (by decide) nth52 special3878
  · exact witness 3691 3639 239 (by decide) nth51 special3878
  · exact witness 3692 3615 389 (by decide) nth76 special4004
  · exact witness 3693 3639 251 (by decide) nth53 special3890
  · exact witness 3694 3635 277 (by decide) nth58 special3912
  · exact witness 3695 3601 491 (by decide) nth93 special4092
  · exact witness 3696 3645 233 (by decide) nth50 special3878
  · exact witness 3697 3667 113 (by decide) nth29 special3780
  · exact witness 3698 3605 487 (by decide) nth92 special4092
  · exact witness 3699 3649 229 (by decide) nth49 special3878
  · exact witness 3700 3671 109 (by decide) nth28 special3780
  · exact witness 3701 3673 107 (by decide) nth27 special3780
  · exact witness 3702 3649 241 (by decide) nth52 special3890
  · exact witness 3703 3655 223 (by decide) nth47 special3878
  · exact witness 3704 3677 103 (by decide) nth26 special3780
  · exact witness 3705 3679 101 (by decide) nth25 special3780
  · exact witness 3706 3649 269 (by decide) nth56 special3918
  · exact witness 3707 3543 971 (by decide) nth163 special4514
  · exact witness 3708 3683 97 (by decide) nth24 special3780
  · exact witness 3709 3635 373 (by decide) nth73 special4008
  · exact witness 3710 3655 257 (by decide) nth54 special3912
  · exact witness 3711 3661 229 (by decide) nth49 special3890
  · exact witness 3712 3663 227 (by decide) nth48 special3890
  · exact witness 3713 3595 647 (by decide) nth117 special4242
  · exact witness 3714 3667 211 (by decide) nth46 special3878
  · exact witness 3715 3691 89 (by decide) nth23 special3780
  · exact witness 3716 3661 257 (by decide) nth54 special3918
  · exact witness 3717 3655 293 (by decide) nth61 special3948
  · exact witness 3718 3595 677 (by decide) nth122 special4272
  · exact witness 3719 3637 421 (by decide) nth81 special4058
  · exact witness 3720 3697 83 (by decide) nth22 special3780
  · exact witness 3721 3667 251 (by decide) nth53 special3918

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block74 (n : ℕ) (hl : 3722 ≤ n)
    (hu : n ≤ 3771) : Good n := by
  interval_cases n
  · exact witness 3722 3651 353 (by decide) nth70 special4004
  · exact witness 3723 3701 79 (by decide) nth21 special3780
  · exact witness 3724 3671 241 (by decide) nth52 special3912
  · exact witness 3725 3679 199 (by decide) nth45 special3878
  · exact witness 3726 3681 197 (by decide) nth44 special3878
  · exact witness 3727 3667 281 (by decide) nth59 special3948
  · exact witness 3728 3707 73 (by decide) nth20 special3780
  · exact witness 3729 3709 71 (by decide) nth19 special3780
  · exact witness 3730 3687 191 (by decide) nth42 special3878
  · exact witness 3731 3679 239 (by decide) nth51 special3918
  · exact witness 3732 3713 67 (by decide) nth18 special3780
  · exact witness 3733 3683 229 (by decide) nth49 special3912
  · exact witness 3734 3685 227 (by decide) nth48 special3912
  · exact witness 3735 3677 271 (by decide) nth57 special3948
  · exact witness 3736 3685 233 (by decide) nth50 special3918
  · exact witness 3737 3719 61 (by decide) nth17 special3780
  · exact witness 3738 3721 59 (by decide) nth16 special3780
  · exact witness 3739 3697 181 (by decide) nth41 special3878
  · exact witness 3740 3699 179 (by decide) nth40 special3878
  · exact witness 3741 3697 193 (by decide) nth43 special3890
  · exact witness 3742 3699 191 (by decide) nth42 special3890
  · exact witness 3743 3727 53 (by decide) nth15 special3780
  · exact witness 3744 3677 331 (by decide) nth66 special4008
  · exact witness 3745 3705 173 (by decide) nth39 special3878
  · exact witness 3746 3691 257 (by decide) nth54 special3948
  · exact witness 3747 3655 479 (by decide) nth91 special4134
  · exact witness 3748 3733 47 (by decide) nth14 special3780
  · exact witness 3749 3611 787 (by decide) nth137 special4398
  · exact witness 3750 3711 167 (by decide) nth38 special3878
  · exact witness 3751 3737 43 (by decide) nth13 special3780
  · exact witness 3752 3739 41 (by decide) nth12 special3780
  · exact witness 3753 3715 163 (by decide) nth37 special3878
  · exact witness 3754 3707 211 (by decide) nth46 special3918
  · exact witness 3755 3743 37 (by decide) nth11 special3780
  · exact witness 3756 3691 313 (by decide) nth64 special4004
  · exact witness 3757 3717 173 (by decide) nth39 special3890
  · exact witness 3758 3721 157 (by decide) nth36 special3878
  · exact witness 3759 3713 199 (by decide) nth45 special3912
  · exact witness 3760 3749 31 (by decide) nth10 special3780
  · exact witness 3761 3751 29 (by decide) nth9 special3780
  · exact witness 3762 3723 167 (by decide) nth38 special3890
  · exact witness 3763 3727 151 (by decide) nth35 special3878
  · exact witness 3764 3729 149 (by decide) nth34 special3878
  · exact witness 3765 3727 163 (by decide) nth37 special3890
  · exact witness 3766 3757 23 (by decide) nth8 special3780
  · exact witness 3767 3653 619 (by decide) nth113 special4272
  · exact witness 3768 3655 617 (by decide) nth112 special4272
  · exact witness 3769 3761 19 (by decide) nth7 special3780
  · exact witness 3770 3763 17 (by decide) nth6 special3780
  · exact witness 3771 3699 359 (by decide) nth71 special4058

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block75 (n : ℕ) (hl : 3772 ≤ n)
    (hu : n ≤ 3821) : Good n := by
  interval_cases n
  · exact witness 3772 3685 449 (by decide) nth86 special4134
  · exact witness 3773 3767 13 (by decide) nth5 special3780
  · exact witness 3774 3769 11 (by decide) nth4 special3780
  · exact witness 3775 3739 151 (by decide) nth35 special3890
  · exact witness 3776 3741 149 (by decide) nth34 special3890
  · exact witness 3777 3773 7 (by decide) nth3 special3780
  · exact witness 3778 3775 5 (by decide) nth2 special3780
  · exact witness 3779 3778 2 (by decide) nth0 special3780
  · exact witness 3780 3739 179 (by decide) nth40 special3918
  · exact witness 3781 3671 601 (by decide) nth109 special4272
  · exact witness 3782 3751 127 (by decide) nth30 special3878
  · exact witness 3783 3723 281 (by decide) nth59 special4004
  · exact witness 3784 3745 167 (by decide) nth38 special3912
  · exact witness 3785 3751 139 (by decide) nth33 special3890
  · exact witness 3786 3753 137 (by decide) nth32 special3890
  · exact witness 3787 3749 163 (by decide) nth37 special3912
  · exact witness 3788 3713 379 (by decide) nth74 special4092
  · exact witness 3789 3721 337 (by decide) nth67 special4058
  · exact witness 3790 3751 167 (by decide) nth38 special3918
  · exact witness 3791 3759 131 (by decide) nth31 special3890
  · exact witness 3792 3755 157 (by decide) nth36 special3912
  · exact witness 3793 3755 163 (by decide) nth37 special3918
  · exact witness 3794 3763 127 (by decide) nth30 special3890
  · exact witness 3795 3765 113 (by decide) nth29 special3878
  · exact witness 3796 3751 197 (by decide) nth44 special3948
  · exact witness 3797 3761 151 (by decide) nth35 special3912
  · exact witness 3798 3769 109 (by decide) nth28 special3878
  · exact witness 3799 3771 107 (by decide) nth27 special3878
  · exact witness 3800 3757 191 (by decide) nth42 special3948
  · exact witness 3801 3745 263 (by decide) nth55 special4008
  · exact witness 3802 3775 103 (by decide) nth26 special3878
  · exact witness 3803 3777 101 (by decide) nth25 special3878
  · exact witness 3804 3769 149 (by decide) nth34 special3918
  · exact witness 3805 3733 359 (by decide) nth71 special4092
  · exact witness 3806 3781 97 (by decide) nth24 special3878
  · exact witness 3807 3777 113 (by decide) nth29 special3890
  · exact witness 3808 3775 137 (by decide) nth32 special3912
  · exact witness 3809 3767 181 (by decide) nth41 special3948
  · exact witness 3810 3781 109 (by decide) nth28 special3890
  · exact witness 3811 3783 107 (by decide) nth27 special3890
  · exact witness 3812 3733 401 (by decide) nth78 special4134
  · exact witness 3813 3789 89 (by decide) nth23 special3878
  · exact witness 3814 3787 103 (by decide) nth26 special3890
  · exact witness 3815 3789 101 (by decide) nth25 special3890
  · exact witness 3816 3785 127 (by decide) nth30 special3912
  · exact witness 3817 3765 239 (by decide) nth51 special4004
  · exact witness 3818 3795 83 (by decide) nth22 special3878
  · exact witness 3819 3787 131 (by decide) nth31 special3918
  · exact witness 3820 3781 167 (by decide) nth38 special3948
  · exact witness 3821 3799 79 (by decide) nth21 special3878

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block76 (n : ℕ) (hl : 3822 ≤ n)
    (hu : n ≤ 3871) : Good n := by
  interval_cases n
  · exact witness 3822 3791 127 (by decide) nth30 special3918
  · exact witness 3823 3785 163 (by decide) nth37 special3948
  · exact witness 3824 3749 379 (by decide) nth74 special4128
  · exact witness 3825 3801 89 (by decide) nth23 special3890
  · exact witness 3826 3805 73 (by decide) nth20 special3878
  · exact witness 3827 3807 71 (by decide) nth19 special3878
  · exact witness 3828 3791 157 (by decide) nth36 special3948
  · exact witness 3829 3799 113 (by decide) nth29 special3912
  · exact witness 3830 3811 67 (by decide) nth18 special3878
  · exact witness 3831 3751 409 (by decide) nth79 special4160
  · exact witness 3832 3803 109 (by decide) nth28 special3912
  · exact witness 3833 3811 79 (by decide) nth21 special3890
  · exact witness 3834 3799 149 (by decide) nth34 special3948
  · exact witness 3835 3817 61 (by decide) nth17 special3878
  · exact witness 3836 3819 59 (by decide) nth16 special3878
  · exact witness 3837 3811 101 (by decide) nth25 special3912
  · exact witness 3838 3817 73 (by decide) nth20 special3890
  · exact witness 3839 3819 71 (by decide) nth19 special3890
  · exact witness 3840 3815 97 (by decide) nth24 special3912
  · exact witness 3841 3825 53 (by decide) nth15 special3878
  · exact witness 3842 3823 67 (by decide) nth18 special3890
  · exact witness 3843 3817 101 (by decide) nth25 special3918
  · exact witness 3844 3811 137 (by decide) nth32 special3948
  · exact witness 3845 3787 271 (by decide) nth57 special4058
  · exact witness 3846 3831 47 (by decide) nth14 special3878
  · exact witness 3847 3829 61 (by decide) nth17 special3890
  · exact witness 3848 3831 59 (by decide) nth16 special3890
  · exact witness 3849 3835 43 (by decide) nth13 special3878
  · exact witness 3850 3837 41 (by decide) nth12 special3878
  · exact witness 3851 3805 199 (by decide) nth45 special4004
  · exact witness 3852 3829 83 (by decide) nth22 special3912
  · exact witness 3853 3841 37 (by decide) nth11 special3878
  · exact witness 3854 3779 379 (by decide) nth74 special4158
  · exact witness 3855 3833 79 (by decide) nth21 special3912
  · exact witness 3856 3813 191 (by decide) nth42 special4004
  · exact witness 3857 3659 1213 (by decide) nth197 special4872
  · exact witness 3858 3847 31 (by decide) nth10 special3878
  · exact witness 3859 3849 29 (by decide) nth9 special3878
  · exact witness 3860 3839 73 (by decide) nth20 special3912
  · exact witness 3861 3847 43 (by decide) nth13 special3890
  · exact witness 3862 3849 41 (by decide) nth12 special3890
  · exact witness 3863 3745 647 (by decide) nth117 special4392
  · exact witness 3864 3855 23 (by decide) nth8 special3878
  · exact witness 3865 3853 37 (by decide) nth11 special3890
  · exact witness 3866 3845 73 (by decide) nth20 special3918
  · exact witness 3867 3859 19 (by decide) nth7 special3878
  · exact witness 3868 3861 17 (by decide) nth6 special3878
  · exact witness 3869 3851 61 (by decide) nth17 special3912
  · exact witness 3870 3859 31 (by decide) nth10 special3890
  · exact witness 3871 3865 13 (by decide) nth5 special3878

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block77 (n : ℕ) (hl : 3872 ≤ n)
    (hu : n ≤ 3921) : Good n := by
  interval_cases n
  · exact witness 3872 3867 11 (by decide) nth4 special3878
  · exact witness 3873 3847 101 (by decide) nth25 special3948
  · exact witness 3874 3815 277 (by decide) nth58 special4092
  · exact witness 3875 3871 7 (by decide) nth3 special3878
  · exact witness 3876 3873 5 (by decide) nth2 special3878
  · exact witness 3877 3876 2 (by decide) nth0 special3878
  · exact witness 3878 3807 353 (by decide) nth70 special4160
  · exact witness 3879 3871 19 (by decide) nth7 special3890
  · exact witness 3880 3873 17 (by decide) nth6 special3890
  · exact witness 3881 3865 53 (by decide) nth15 special3918
  · exact witness 3882 3813 347 (by decide) nth68 special4160
  · exact witness 3883 3877 13 (by decide) nth5 special3890
  · exact witness 3884 3879 11 (by decide) nth4 special3890
  · exact witness 3885 3829 263 (by decide) nth55 special4092
  · exact witness 3886 3871 47 (by decide) nth14 special3918
  · exact witness 3887 3883 7 (by decide) nth3 special3890
  · exact witness 3888 3885 5 (by decide) nth2 special3890
  · exact witness 3889 3888 2 (by decide) nth0 special3890
  · exact witness 3890 3877 41 (by decide) nth12 special3918
  · exact witness 3891 3869 79 (by decide) nth21 special3948
  · exact witness 3892 3881 31 (by decide) nth10 special3912
  · exact witness 3893 3883 29 (by decide) nth9 special3912
  · exact witness 3894 3859 149 (by decide) nth34 special4008
  · exact witness 3895 3841 251 (by decide) nth53 special4092
  · exact witness 3896 3875 73 (by decide) nth20 special3948
  · exact witness 3897 3877 71 (by decide) nth19 special3948
  · exact witness 3898 3889 23 (by decide) nth8 special3912
  · exact witness 3899 3889 29 (by decide) nth9 special3918
  · exact witness 3900 3881 67 (by decide) nth18 special3948
  · exact witness 3901 3893 19 (by decide) nth7 special3912
  · exact witness 3902 3895 17 (by decide) nth6 special3912
  · exact witness 3903 3869 139 (by decide) nth33 special4008
  · exact witness 3904 3895 23 (by decide) nth8 special3918
  · exact witness 3905 3899 13 (by decide) nth5 special3912
  · exact witness 3906 3901 11 (by decide) nth4 special3912
  · exact witness 3907 3899 19 (by decide) nth7 special3918
  · exact witness 3908 3901 17 (by decide) nth6 special3918
  · exact witness 3909 3905 7 (by decide) nth3 special3912
  · exact witness 3910 3907 5 (by decide) nth2 special3912
  · exact witness 3911 3910 2 (by decide) nth0 special3912
  · exact witness 3912 3907 11 (by decide) nth4 special3918
  · exact witness 3913 3863 229 (by decide) nth49 special4092
  · exact witness 3914 3865 227 (by decide) nth48 special4092
  · exact witness 3915 3911 7 (by decide) nth3 special3918
  · exact witness 3916 3913 5 (by decide) nth2 special3918
  · exact witness 3917 3916 2 (by decide) nth0 special3918
  · exact witness 3918 3833 439 (by decide) nth84 special4272
  · exact witness 3919 3905 43 (by decide) nth13 special3948
  · exact witness 3920 3907 41 (by decide) nth12 special3948
  · exact witness 3921 3891 113 (by decide) nth29 special4004

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block78 (n : ℕ) (hl : 3922 ≤ n)
    (hu : n ≤ 3971) : Good n := by
  interval_cases n
  · exact witness 3922 3865 269 (by decide) nth56 special4134
  · exact witness 3923 3911 37 (by decide) nth11 special3948
  · exact witness 3924 3895 109 (by decide) nth28 special4004
  · exact witness 3925 3897 107 (by decide) nth27 special4004
  · exact witness 3926 3871 257 (by decide) nth54 special4128
  · exact witness 3927 3871 263 (by decide) nth55 special4134
  · exact witness 3928 3917 31 (by decide) nth10 special3948
  · exact witness 3929 3919 29 (by decide) nth9 special3948
  · exact witness 3930 3891 167 (by decide) nth38 special4058
  · exact witness 3931 3877 251 (by decide) nth53 special4128
  · exact witness 3932 3907 97 (by decide) nth24 special4004
  · exact witness 3933 3907 101 (by decide) nth25 special4008
  · exact witness 3934 3925 23 (by decide) nth8 special3948
  · exact witness 3935 3859 383 (by decide) nth75 special4242
  · exact witness 3936 3911 97 (by decide) nth24 special4008
  · exact witness 3937 3929 19 (by decide) nth7 special3948
  · exact witness 3938 3931 17 (by decide) nth6 special3948
  · exact witness 3939 3915 89 (by decide) nth23 special4004
  · exact witness 3940 3895 197 (by decide) nth44 special4092
  · exact witness 3941 3935 13 (by decide) nth5 special3948
  · exact witness 3942 3937 11 (by decide) nth4 special3948
  · exact witness 3943 3919 89 (by decide) nth23 special4008
  · exact witness 3944 3921 83 (by decide) nth22 special4004
  · exact witness 3945 3941 7 (by decide) nth3 special3948
  · exact witness 3946 3943 5 (by decide) nth2 special3948
  · exact witness 3947 3946 2 (by decide) nth0 special3948
  · exact witness 3948 3925 83 (by decide) nth22 special4008
  · exact witness 3949 3899 229 (by decide) nth49 special4128
  · exact witness 3950 3901 227 (by decide) nth48 special4128
  · exact witness 3951 3929 79 (by decide) nth21 special4008
  · exact witness 3952 3931 73 (by decide) nth20 special4004
  · exact witness 3953 3933 71 (by decide) nth19 special4004
  · exact witness 3954 3921 137 (by decide) nth32 special4058
  · exact witness 3955 3905 229 (by decide) nth49 special4134
  · exact witness 3956 3937 67 (by decide) nth18 special4004
  · exact witness 3957 3937 71 (by decide) nth19 special4008
  · exact witness 3958 3903 257 (by decide) nth54 special4160
  · exact witness 3959 3927 131 (by decide) nth31 special4058
  · exact witness 3960 3941 67 (by decide) nth18 special4008
  · exact witness 3961 3943 61 (by decide) nth17 special4004
  · exact witness 3962 3945 59 (by decide) nth16 special4004
  · exact witness 3963 3909 251 (by decide) nth53 special4160
  · exact witness 3964 3925 167 (by decide) nth38 special4092
  · exact witness 3965 3947 61 (by decide) nth17 special4008
  · exact witness 3966 3949 59 (by decide) nth16 special4008
  · exact witness 3967 3951 53 (by decide) nth15 special4004
  · exact witness 3968 3893 379 (by decide) nth74 special4272
  · exact witness 3969 3871 521 (by decide) nth97 special4392
  · exact witness 3970 3923 211 (by decide) nth46 special4134
  · exact witness 3971 3955 53 (by decide) nth15 special4008

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block79 (n : ℕ) (hl : 3972 ≤ n)
    (hu : n ≤ 4000) : Good n := by
  interval_cases n
  · exact witness 3972 3957 47 (by decide) nth14 special4004
  · exact witness 3973 3921 239 (by decide) nth51 special4160
  · exact witness 3974 3883 467 (by decide) nth90 special4350
  · exact witness 3975 3961 43 (by decide) nth13 special4004
  · exact witness 3976 3963 41 (by decide) nth12 special4004
  · exact witness 3977 3941 151 (by decide) nth35 special4092
  · exact witness 3978 3949 109 (by decide) nth28 special4058
  · exact witness 3979 3967 37 (by decide) nth11 special4004
  · exact witness 3980 3967 41 (by decide) nth12 special4008
  · exact witness 3981 3935 199 (by decide) nth45 special4134
  · exact witness 3982 3955 103 (by decide) nth26 special4058
  · exact witness 3983 3971 37 (by decide) nth11 special4008
  · exact witness 3984 3973 31 (by decide) nth10 special4004
  · exact witness 3985 3975 29 (by decide) nth9 special4004
  · exact witness 3986 3961 97 (by decide) nth24 special4058
  · exact witness 3987 3953 139 (by decide) nth33 special4092
  · exact witness 3988 3977 31 (by decide) nth10 special4008
  · exact witness 3989 3979 29 (by decide) nth9 special4008
  · exact witness 3990 3981 23 (by decide) nth8 special4004
  · exact witness 3991 3925 317 (by decide) nth65 special4242
  · exact witness 3992 3889 563 (by decide) nth102 special4452
  · exact witness 3993 3985 19 (by decide) nth7 special4004
  · exact witness 3994 3987 17 (by decide) nth6 special4004
  · exact witness 3995 3955 173 (by decide) nth39 special4128
  · exact witness 3996 3965 127 (by decide) nth30 special4092
  · exact witness 3997 3991 13 (by decide) nth5 special4004
  · exact witness 3998 3993 11 (by decide) nth4 special4004
  · exact witness 3999 3895 569 (by decide) nth103 special4464
  · exact witness 4000 3961 167 (by decide) nth38 special4128

end A234694FourCertificate

set_option maxHeartbeats 2000000 in
open A234694FourCertificate in
theorem OMA.solution : OMA.R_OeisA234694_conjecture_4_R1.H1 := by
  intro n hn hN
  by_cases h : n ≤ 71
  · exact block00 n (by omega) h
  by_cases h : n ≤ 121
  · exact block01 n (by omega) h
  by_cases h : n ≤ 171
  · exact block02 n (by omega) h
  by_cases h : n ≤ 221
  · exact block03 n (by omega) h
  by_cases h : n ≤ 271
  · exact block04 n (by omega) h
  by_cases h : n ≤ 321
  · exact block05 n (by omega) h
  by_cases h : n ≤ 371
  · exact block06 n (by omega) h
  by_cases h : n ≤ 421
  · exact block07 n (by omega) h
  by_cases h : n ≤ 471
  · exact block08 n (by omega) h
  by_cases h : n ≤ 521
  · exact block09 n (by omega) h
  by_cases h : n ≤ 571
  · exact block10 n (by omega) h
  by_cases h : n ≤ 621
  · exact block11 n (by omega) h
  by_cases h : n ≤ 671
  · exact block12 n (by omega) h
  by_cases h : n ≤ 721
  · exact block13 n (by omega) h
  by_cases h : n ≤ 771
  · exact block14 n (by omega) h
  by_cases h : n ≤ 821
  · exact block15 n (by omega) h
  by_cases h : n ≤ 871
  · exact block16 n (by omega) h
  by_cases h : n ≤ 921
  · exact block17 n (by omega) h
  by_cases h : n ≤ 971
  · exact block18 n (by omega) h
  by_cases h : n ≤ 1021
  · exact block19 n (by omega) h
  by_cases h : n ≤ 1071
  · exact block20 n (by omega) h
  by_cases h : n ≤ 1121
  · exact block21 n (by omega) h
  by_cases h : n ≤ 1171
  · exact block22 n (by omega) h
  by_cases h : n ≤ 1221
  · exact block23 n (by omega) h
  by_cases h : n ≤ 1271
  · exact block24 n (by omega) h
  by_cases h : n ≤ 1321
  · exact block25 n (by omega) h
  by_cases h : n ≤ 1371
  · exact block26 n (by omega) h
  by_cases h : n ≤ 1421
  · exact block27 n (by omega) h
  by_cases h : n ≤ 1471
  · exact block28 n (by omega) h
  by_cases h : n ≤ 1521
  · exact block29 n (by omega) h
  by_cases h : n ≤ 1571
  · exact block30 n (by omega) h
  by_cases h : n ≤ 1621
  · exact block31 n (by omega) h
  by_cases h : n ≤ 1671
  · exact block32 n (by omega) h
  by_cases h : n ≤ 1721
  · exact block33 n (by omega) h
  by_cases h : n ≤ 1771
  · exact block34 n (by omega) h
  by_cases h : n ≤ 1821
  · exact block35 n (by omega) h
  by_cases h : n ≤ 1871
  · exact block36 n (by omega) h
  by_cases h : n ≤ 1921
  · exact block37 n (by omega) h
  by_cases h : n ≤ 1971
  · exact block38 n (by omega) h
  by_cases h : n ≤ 2021
  · exact block39 n (by omega) h
  by_cases h : n ≤ 2071
  · exact block40 n (by omega) h
  by_cases h : n ≤ 2121
  · exact block41 n (by omega) h
  by_cases h : n ≤ 2171
  · exact block42 n (by omega) h
  by_cases h : n ≤ 2221
  · exact block43 n (by omega) h
  by_cases h : n ≤ 2271
  · exact block44 n (by omega) h
  by_cases h : n ≤ 2321
  · exact block45 n (by omega) h
  by_cases h : n ≤ 2371
  · exact block46 n (by omega) h
  by_cases h : n ≤ 2421
  · exact block47 n (by omega) h
  by_cases h : n ≤ 2471
  · exact block48 n (by omega) h
  by_cases h : n ≤ 2521
  · exact block49 n (by omega) h
  by_cases h : n ≤ 2571
  · exact block50 n (by omega) h
  by_cases h : n ≤ 2621
  · exact block51 n (by omega) h
  by_cases h : n ≤ 2671
  · exact block52 n (by omega) h
  by_cases h : n ≤ 2721
  · exact block53 n (by omega) h
  by_cases h : n ≤ 2771
  · exact block54 n (by omega) h
  by_cases h : n ≤ 2821
  · exact block55 n (by omega) h
  by_cases h : n ≤ 2871
  · exact block56 n (by omega) h
  by_cases h : n ≤ 2921
  · exact block57 n (by omega) h
  by_cases h : n ≤ 2971
  · exact block58 n (by omega) h
  by_cases h : n ≤ 3021
  · exact block59 n (by omega) h
  by_cases h : n ≤ 3071
  · exact block60 n (by omega) h
  by_cases h : n ≤ 3121
  · exact block61 n (by omega) h
  by_cases h : n ≤ 3171
  · exact block62 n (by omega) h
  by_cases h : n ≤ 3221
  · exact block63 n (by omega) h
  by_cases h : n ≤ 3271
  · exact block64 n (by omega) h
  by_cases h : n ≤ 3321
  · exact block65 n (by omega) h
  by_cases h : n ≤ 3371
  · exact block66 n (by omega) h
  by_cases h : n ≤ 3421
  · exact block67 n (by omega) h
  by_cases h : n ≤ 3471
  · exact block68 n (by omega) h
  by_cases h : n ≤ 3521
  · exact block69 n (by omega) h
  by_cases h : n ≤ 3571
  · exact block70 n (by omega) h
  by_cases h : n ≤ 3621
  · exact block71 n (by omega) h
  by_cases h : n ≤ 3671
  · exact block72 n (by omega) h
  by_cases h : n ≤ 3721
  · exact block73 n (by omega) h
  by_cases h : n ≤ 3771
  · exact block74 n (by omega) h
  by_cases h : n ≤ 3821
  · exact block75 n (by omega) h
  by_cases h : n ≤ 3871
  · exact block76 n (by omega) h
  by_cases h : n ≤ 3921
  · exact block77 n (by omega) h
  by_cases h : n ≤ 3971
  · exact block78 n (by omega) h
  exact block79 n (by omega) hN
