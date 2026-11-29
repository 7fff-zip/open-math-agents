import FormalConjectures.Wikipedia.Mills
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

-- Reduction Mills.mem_Ioo.R1 of Mills.mem_Ioo
-- Credit: @Narden91

/-!
# Caldwell–Cheng / Schoenfeld reduction of Mills' constant bounds (`Mills.mem_Ioo`)

Reduces `Mills.mem_Ioo` (`A ∈ Set.Ioo 1.3063778838 1.3063778839` for the least Mills number `A`)
to two classical proved theorems:
1. `H1`: The Riemann Hypothesis (`RiemannHypothesis`, Alpöge 2026).
2. `H2`: Explicit conditional Chebyshev `θ(x)` error bound (`|θ(x) - x| ≤ √x (log x)^2` for
   all `x ≥ 2521008887^3`, weaker by a factor of `8π` than Schoenfeld 1976 Theorem 10).

In `main`, we unconditionally prove:
- The **full lower bound** `1.3063778838 < A` for EVERY Mills number `A > 1` (zero hypotheses!),
  via exact prime-free gap certificates `[8, 11)`, `[1331, 1361)`, `[2521008881, 2521008887)`
  forcing `2 ≤ ⌊A^3⌋`, `11 ≤ ⌊A^9⌋`, `1361 ≤ ⌊A^27⌋`, `2521008887 ≤ ⌊A^81⌋`, and
  `1.3063778838^81 < 2521008887`.
- Pratt/Lucas primality of `p_4 = 2521008887` via the chain `45293 → 4982231 → 2521008887`.
- Elementary `u = (n + 1)^(1/12)` analytic-to-cube-gap bridge proving `2 √y (log y)^2 < 3 n^2`
  and hence existence of a prime in `(n^3, (n+1)^3 - 1)` for every `n ≥ 2521008887`.
- Mills's nested-interval `sSup` construction starting from `(2, 11, 1361, 2521008887)` yielding
  a Mills number `B < 2521008888^(1/81) < 1.3063778839`, hence `A ≤ B < 1.3063778839`.
-/

namespace OMA.R_Mills_mem_Ioo_R1

private lemma not_prime_of_mul (a b : ℕ) {n : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a * b = n) :
    ¬ Nat.Prime n := by
  rw [← hab]
  exact Nat.not_prime_mul ha hb

private lemma no_prime_8_11 (p : ℕ) (hlo : 8 ≤ p) (hhi : p < 11) : ¬ Nat.Prime p := by
  intro hp
  interval_cases p
  · exact not_prime_of_mul 2 4 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 3 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 5 (by norm_num) (by norm_num) (by norm_num) hp

private lemma no_prime_1331_1361 (p : ℕ) (hlo : 1331 ≤ p) (hhi : p < 1361) : ¬ Nat.Prime p := by
  intro hp
  interval_cases p
  · exact not_prime_of_mul 11 121 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 666 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 31 43 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 667 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 445 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 668 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 7 191 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 669 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 13 103 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 670 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 447 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 671 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 17 79 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 672 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 5 269 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 673 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 449 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 674 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 19 71 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 675 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 7 193 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 676 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 451 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 677 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 5 271 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 678 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 23 59 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 679 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 453 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 680 (by norm_num) (by norm_num) (by norm_num) hp

private lemma no_prime_2521008881_2521008887 (p : ℕ) (hlo : 2521008881 ≤ p) (hhi : p < 2521008887) : ¬ Nat.Prime p := by
  intro hp
  interval_cases p
  · exact not_prime_of_mul 1361 1852321 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 1260504441 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 83 30373601 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 1260504442 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 3 840336295 (by norm_num) (by norm_num) (by norm_num) hp
  · exact not_prime_of_mul 2 1260504443 (by norm_num) (by norm_num) (by norm_num) hp

private lemma zmod_pow_mul_step {p : ℕ} (a : ZMod p) {e₁ e₂ e₃ r₁ r₂ r₃ : ℕ}
    (h1 : a ^ e₁ = (r₁ : ZMod p)) (h2 : a ^ e₂ = (r₂ : ZMod p))
    (he : e₁ + e₂ = e₃) (hm : (r₁ * r₂) % p = r₃ % p) :
    a ^ e₃ = (r₃ : ZMod p) := by
  rw [← he, pow_add, h1, h2, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact hm

private lemma zmod_pow_sq_step {p : ℕ} (a : ZMod p) {e e' r₁ r₂ : ℕ}
    (h1 : a ^ e = (r₁ : ZMod p)) (he : 2 * e = e') (hm : (r₁ * r₁) % p = r₂ % p) :
    a ^ e' = (r₂ : ZMod p) := by
  rw [← he, two_mul]
  exact zmod_pow_mul_step a h1 h1 rfl hm

private lemma zmod_natCast_ne_one (p r : ℕ) (h : r % p ≠ 1 % p) :
    (r : ZMod p) ≠ 1 := by
  intro heq
  apply h
  have : (r : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  exact (ZMod.natCast_eq_natCast_iff r 1 p).mp this

private lemma prime_45293 : Nat.Prime 45293 := by
  apply lucas_primality 45293 (2 : ZMod 45293)
  · have h0 : (2 : ZMod 45293) ^ 1 = (2 : ZMod 45293) := pow_one _
    have h1 : (2 : ZMod 45293) ^ 2 = (4 : ZMod 45293) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (2 : ZMod 45293) ^ 4 = (16 : ZMod 45293) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (2 : ZMod 45293) ^ 5 = (32 : ZMod 45293) := zmod_pow_mul_step _ h2 h0 (by norm_num) (by norm_num)
    have h4 : (2 : ZMod 45293) ^ 10 = (1024 : ZMod 45293) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (2 : ZMod 45293) ^ 11 = (2048 : ZMod 45293) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (2 : ZMod 45293) ^ 22 = (27348 : ZMod 45293) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (2 : ZMod 45293) ^ 44 = (35088 : ZMod 45293) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (2 : ZMod 45293) ^ 88 = (13418 : ZMod 45293) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (2 : ZMod 45293) ^ 176 = (3049 : ZMod 45293) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (2 : ZMod 45293) ^ 352 = (11336 : ZMod 45293) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (2 : ZMod 45293) ^ 353 = (22672 : ZMod 45293) := zmod_pow_mul_step _ h10 h0 (by norm_num) (by norm_num)
    have h12 : (2 : ZMod 45293) ^ 706 = (34620 : ZMod 45293) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (2 : ZMod 45293) ^ 707 = (23947 : ZMod 45293) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (2 : ZMod 45293) ^ 1414 = (4136 : ZMod 45293) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (2 : ZMod 45293) ^ 1415 = (8272 : ZMod 45293) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (2 : ZMod 45293) ^ 2830 = (33554 : ZMod 45293) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (2 : ZMod 45293) ^ 5660 = (22815 : ZMod 45293) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (2 : ZMod 45293) ^ 5661 = (337 : ZMod 45293) := zmod_pow_mul_step _ h17 h0 (by norm_num) (by norm_num)
    have h19 : (2 : ZMod 45293) ^ 11322 = (22983 : ZMod 45293) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (2 : ZMod 45293) ^ 11323 = (673 : ZMod 45293) := zmod_pow_mul_step _ h19 h0 (by norm_num) (by norm_num)
    have h21 : (2 : ZMod 45293) ^ 22646 = (45292 : ZMod 45293) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (2 : ZMod 45293) ^ 45292 = (1 : ZMod 45293) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    simpa using h22
  intro q hq hd
  have hd' : q ∣ 2 ^ 2 * (13 ^ 2 * (67 ^ 1 * (1))) := by simpa only [show 45293 - 1 = 2 ^ 2 * (13 ^ 2 * (67 ^ 1 * (1))) by norm_num] using hd
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (2 : ZMod 45293) ^ 1 = (2 : ZMod 45293) := pow_one _
    have h1 : (2 : ZMod 45293) ^ 2 = (4 : ZMod 45293) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (2 : ZMod 45293) ^ 4 = (16 : ZMod 45293) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (2 : ZMod 45293) ^ 5 = (32 : ZMod 45293) := zmod_pow_mul_step _ h2 h0 (by norm_num) (by norm_num)
    have h4 : (2 : ZMod 45293) ^ 10 = (1024 : ZMod 45293) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (2 : ZMod 45293) ^ 11 = (2048 : ZMod 45293) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (2 : ZMod 45293) ^ 22 = (27348 : ZMod 45293) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (2 : ZMod 45293) ^ 44 = (35088 : ZMod 45293) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (2 : ZMod 45293) ^ 88 = (13418 : ZMod 45293) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (2 : ZMod 45293) ^ 176 = (3049 : ZMod 45293) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (2 : ZMod 45293) ^ 352 = (11336 : ZMod 45293) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (2 : ZMod 45293) ^ 353 = (22672 : ZMod 45293) := zmod_pow_mul_step _ h10 h0 (by norm_num) (by norm_num)
    have h12 : (2 : ZMod 45293) ^ 706 = (34620 : ZMod 45293) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (2 : ZMod 45293) ^ 707 = (23947 : ZMod 45293) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (2 : ZMod 45293) ^ 1414 = (4136 : ZMod 45293) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (2 : ZMod 45293) ^ 1415 = (8272 : ZMod 45293) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (2 : ZMod 45293) ^ 2830 = (33554 : ZMod 45293) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (2 : ZMod 45293) ^ 5660 = (22815 : ZMod 45293) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (2 : ZMod 45293) ^ 5661 = (337 : ZMod 45293) := zmod_pow_mul_step _ h17 h0 (by norm_num) (by norm_num)
    have h19 : (2 : ZMod 45293) ^ 11322 = (22983 : ZMod 45293) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (2 : ZMod 45293) ^ 11323 = (673 : ZMod 45293) := zmod_pow_mul_step _ h19 h0 (by norm_num) (by norm_num)
    have h21 : (2 : ZMod 45293) ^ 22646 = (45292 : ZMod 45293) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have hdiv : (45293 - 1) / 2 = 22646 := by norm_num
    rw [hdiv, h21]
    exact zmod_natCast_ne_one 45293 45292 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 13 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (2 : ZMod 45293) ^ 1 = (2 : ZMod 45293) := pow_one _
    have h1 : (2 : ZMod 45293) ^ 2 = (4 : ZMod 45293) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (2 : ZMod 45293) ^ 3 = (8 : ZMod 45293) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (2 : ZMod 45293) ^ 6 = (64 : ZMod 45293) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (2 : ZMod 45293) ^ 12 = (4096 : ZMod 45293) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (2 : ZMod 45293) ^ 13 = (8192 : ZMod 45293) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (2 : ZMod 45293) ^ 26 = (29931 : ZMod 45293) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (2 : ZMod 45293) ^ 27 = (14569 : ZMod 45293) := zmod_pow_mul_step _ h6 h0 (by norm_num) (by norm_num)
    have h8 : (2 : ZMod 45293) ^ 54 = (12763 : ZMod 45293) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (2 : ZMod 45293) ^ 108 = (20541 : ZMod 45293) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (2 : ZMod 45293) ^ 216 = (28386 : ZMod 45293) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (2 : ZMod 45293) ^ 217 = (11479 : ZMod 45293) := zmod_pow_mul_step _ h10 h0 (by norm_num) (by norm_num)
    have h12 : (2 : ZMod 45293) ^ 434 = (10104 : ZMod 45293) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (2 : ZMod 45293) ^ 435 = (20208 : ZMod 45293) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (2 : ZMod 45293) ^ 870 = (1576 : ZMod 45293) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (2 : ZMod 45293) ^ 871 = (3152 : ZMod 45293) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (2 : ZMod 45293) ^ 1742 = (15937 : ZMod 45293) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (2 : ZMod 45293) ^ 3484 = (30118 : ZMod 45293) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have hdiv : (45293 - 1) / 13 = 3484 := by norm_num
    rw [hdiv, h17]
    exact zmod_natCast_ne_one 45293 30118 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 67 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (2 : ZMod 45293) ^ 1 = (2 : ZMod 45293) := pow_one _
    have h1 : (2 : ZMod 45293) ^ 2 = (4 : ZMod 45293) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (2 : ZMod 45293) ^ 4 = (16 : ZMod 45293) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (2 : ZMod 45293) ^ 5 = (32 : ZMod 45293) := zmod_pow_mul_step _ h2 h0 (by norm_num) (by norm_num)
    have h4 : (2 : ZMod 45293) ^ 10 = (1024 : ZMod 45293) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (2 : ZMod 45293) ^ 20 = (6837 : ZMod 45293) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (2 : ZMod 45293) ^ 21 = (13674 : ZMod 45293) := zmod_pow_mul_step _ h5 h0 (by norm_num) (by norm_num)
    have h7 : (2 : ZMod 45293) ^ 42 = (8772 : ZMod 45293) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (2 : ZMod 45293) ^ 84 = (40470 : ZMod 45293) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (2 : ZMod 45293) ^ 168 = (26020 : ZMod 45293) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (2 : ZMod 45293) ^ 169 = (6747 : ZMod 45293) := zmod_pow_mul_step _ h9 h0 (by norm_num) (by norm_num)
    have h11 : (2 : ZMod 45293) ^ 338 = (2544 : ZMod 45293) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (2 : ZMod 45293) ^ 676 = (40330 : ZMod 45293) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have hdiv : (45293 - 1) / 67 = 676 := by norm_num
    rw [hdiv, h12]
    exact zmod_natCast_ne_one 45293 40330 (by norm_num)
  exact (hq.not_dvd_one hd').elim

private lemma prime_4982231 : Nat.Prime 4982231 := by
  apply lucas_primality 4982231 (7 : ZMod 4982231)
  · have h0 : (7 : ZMod 4982231) ^ 1 = (7 : ZMod 4982231) := pow_one _
    have h1 : (7 : ZMod 4982231) ^ 2 = (49 : ZMod 4982231) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (7 : ZMod 4982231) ^ 4 = (2401 : ZMod 4982231) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (7 : ZMod 4982231) ^ 8 = (782570 : ZMod 4982231) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (7 : ZMod 4982231) ^ 9 = (495759 : ZMod 4982231) := zmod_pow_mul_step _ h3 h0 (by norm_num) (by norm_num)
    have h5 : (7 : ZMod 4982231) ^ 18 = (3530851 : ZMod 4982231) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (7 : ZMod 4982231) ^ 19 = (4787033 : ZMod 4982231) := zmod_pow_mul_step _ h5 h0 (by norm_num) (by norm_num)
    have h7 : (7 : ZMod 4982231) ^ 38 = (3138747 : ZMod 4982231) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (7 : ZMod 4982231) ^ 76 = (3670846 : ZMod 4982231) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (7 : ZMod 4982231) ^ 152 = (3979493 : ZMod 4982231) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (7 : ZMod 4982231) ^ 304 = (4511841 : ZMod 4982231) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (7 : ZMod 4982231) ^ 608 = (891159 : ZMod 4982231) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (7 : ZMod 4982231) ^ 1216 = (1724112 : ZMod 4982231) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (7 : ZMod 4982231) ^ 2432 = (3742552 : ZMod 4982231) := zmod_pow_sq_step _ h12 (by norm_num) (by norm_num)
    have h14 : (7 : ZMod 4982231) ^ 4864 = (4977705 : ZMod 4982231) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (7 : ZMod 4982231) ^ 4865 = (4950549 : ZMod 4982231) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (7 : ZMod 4982231) ^ 9730 = (2320693 : ZMod 4982231) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (7 : ZMod 4982231) ^ 19460 = (3649565 : ZMod 4982231) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (7 : ZMod 4982231) ^ 19461 = (635800 : ZMod 4982231) := zmod_pow_mul_step _ h17 h0 (by norm_num) (by norm_num)
    have h19 : (7 : ZMod 4982231) ^ 38922 = (3345584 : ZMod 4982231) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (7 : ZMod 4982231) ^ 38923 = (3490164 : ZMod 4982231) := zmod_pow_mul_step _ h19 h0 (by norm_num) (by norm_num)
    have h21 : (7 : ZMod 4982231) ^ 77846 = (3832449 : ZMod 4982231) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (7 : ZMod 4982231) ^ 77847 = (1915988 : ZMod 4982231) := zmod_pow_mul_step _ h21 h0 (by norm_num) (by norm_num)
    have h23 : (7 : ZMod 4982231) ^ 155694 = (2570724 : ZMod 4982231) := zmod_pow_sq_step _ h22 (by norm_num) (by norm_num)
    have h24 : (7 : ZMod 4982231) ^ 311388 = (1360998 : ZMod 4982231) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (7 : ZMod 4982231) ^ 311389 = (4544755 : ZMod 4982231) := zmod_pow_mul_step _ h24 h0 (by norm_num) (by norm_num)
    have h26 : (7 : ZMod 4982231) ^ 622778 = (2811173 : ZMod 4982231) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (7 : ZMod 4982231) ^ 1245556 = (3379504 : ZMod 4982231) := zmod_pow_sq_step _ h26 (by norm_num) (by norm_num)
    have h28 : (7 : ZMod 4982231) ^ 1245557 = (3727604 : ZMod 4982231) := zmod_pow_mul_step _ h27 h0 (by norm_num) (by norm_num)
    have h29 : (7 : ZMod 4982231) ^ 2491114 = (2846989 : ZMod 4982231) := zmod_pow_sq_step _ h28 (by norm_num) (by norm_num)
    have h30 : (7 : ZMod 4982231) ^ 2491115 = (4982230 : ZMod 4982231) := zmod_pow_mul_step _ h29 h0 (by norm_num) (by norm_num)
    have h31 : (7 : ZMod 4982231) ^ 4982230 = (1 : ZMod 4982231) := zmod_pow_sq_step _ h30 (by norm_num) (by norm_num)
    simpa using h31
  intro q hq hd
  have hd' : q ∣ 2 ^ 1 * (5 ^ 1 * (11 ^ 1 * (45293 ^ 1 * (1)))) := by simpa only [show 4982231 - 1 = 2 ^ 1 * (5 ^ 1 * (11 ^ 1 * (45293 ^ 1 * (1)))) by norm_num] using hd
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (7 : ZMod 4982231) ^ 1 = (7 : ZMod 4982231) := pow_one _
    have h1 : (7 : ZMod 4982231) ^ 2 = (49 : ZMod 4982231) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (7 : ZMod 4982231) ^ 4 = (2401 : ZMod 4982231) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (7 : ZMod 4982231) ^ 8 = (782570 : ZMod 4982231) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (7 : ZMod 4982231) ^ 9 = (495759 : ZMod 4982231) := zmod_pow_mul_step _ h3 h0 (by norm_num) (by norm_num)
    have h5 : (7 : ZMod 4982231) ^ 18 = (3530851 : ZMod 4982231) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (7 : ZMod 4982231) ^ 19 = (4787033 : ZMod 4982231) := zmod_pow_mul_step _ h5 h0 (by norm_num) (by norm_num)
    have h7 : (7 : ZMod 4982231) ^ 38 = (3138747 : ZMod 4982231) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (7 : ZMod 4982231) ^ 76 = (3670846 : ZMod 4982231) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (7 : ZMod 4982231) ^ 152 = (3979493 : ZMod 4982231) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (7 : ZMod 4982231) ^ 304 = (4511841 : ZMod 4982231) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (7 : ZMod 4982231) ^ 608 = (891159 : ZMod 4982231) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (7 : ZMod 4982231) ^ 1216 = (1724112 : ZMod 4982231) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (7 : ZMod 4982231) ^ 2432 = (3742552 : ZMod 4982231) := zmod_pow_sq_step _ h12 (by norm_num) (by norm_num)
    have h14 : (7 : ZMod 4982231) ^ 4864 = (4977705 : ZMod 4982231) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (7 : ZMod 4982231) ^ 4865 = (4950549 : ZMod 4982231) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (7 : ZMod 4982231) ^ 9730 = (2320693 : ZMod 4982231) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (7 : ZMod 4982231) ^ 19460 = (3649565 : ZMod 4982231) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (7 : ZMod 4982231) ^ 19461 = (635800 : ZMod 4982231) := zmod_pow_mul_step _ h17 h0 (by norm_num) (by norm_num)
    have h19 : (7 : ZMod 4982231) ^ 38922 = (3345584 : ZMod 4982231) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (7 : ZMod 4982231) ^ 38923 = (3490164 : ZMod 4982231) := zmod_pow_mul_step _ h19 h0 (by norm_num) (by norm_num)
    have h21 : (7 : ZMod 4982231) ^ 77846 = (3832449 : ZMod 4982231) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (7 : ZMod 4982231) ^ 77847 = (1915988 : ZMod 4982231) := zmod_pow_mul_step _ h21 h0 (by norm_num) (by norm_num)
    have h23 : (7 : ZMod 4982231) ^ 155694 = (2570724 : ZMod 4982231) := zmod_pow_sq_step _ h22 (by norm_num) (by norm_num)
    have h24 : (7 : ZMod 4982231) ^ 311388 = (1360998 : ZMod 4982231) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (7 : ZMod 4982231) ^ 311389 = (4544755 : ZMod 4982231) := zmod_pow_mul_step _ h24 h0 (by norm_num) (by norm_num)
    have h26 : (7 : ZMod 4982231) ^ 622778 = (2811173 : ZMod 4982231) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (7 : ZMod 4982231) ^ 1245556 = (3379504 : ZMod 4982231) := zmod_pow_sq_step _ h26 (by norm_num) (by norm_num)
    have h28 : (7 : ZMod 4982231) ^ 1245557 = (3727604 : ZMod 4982231) := zmod_pow_mul_step _ h27 h0 (by norm_num) (by norm_num)
    have h29 : (7 : ZMod 4982231) ^ 2491114 = (2846989 : ZMod 4982231) := zmod_pow_sq_step _ h28 (by norm_num) (by norm_num)
    have h30 : (7 : ZMod 4982231) ^ 2491115 = (4982230 : ZMod 4982231) := zmod_pow_mul_step _ h29 h0 (by norm_num) (by norm_num)
    have hdiv : (4982231 - 1) / 2 = 2491115 := by norm_num
    rw [hdiv, h30]
    exact zmod_natCast_ne_one 4982231 4982230 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (7 : ZMod 4982231) ^ 1 = (7 : ZMod 4982231) := pow_one _
    have h1 : (7 : ZMod 4982231) ^ 2 = (49 : ZMod 4982231) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (7 : ZMod 4982231) ^ 3 = (343 : ZMod 4982231) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (7 : ZMod 4982231) ^ 6 = (117649 : ZMod 4982231) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (7 : ZMod 4982231) ^ 7 = (823543 : ZMod 4982231) := zmod_pow_mul_step _ h3 h0 (by norm_num) (by norm_num)
    have h5 : (7 : ZMod 4982231) ^ 14 = (1931281 : ZMod 4982231) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (7 : ZMod 4982231) ^ 15 = (3554505 : ZMod 4982231) := zmod_pow_mul_step _ h5 h0 (by norm_num) (by norm_num)
    have h7 : (7 : ZMod 4982231) ^ 30 = (1433122 : ZMod 4982231) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (7 : ZMod 4982231) ^ 60 = (3617292 : ZMod 4982231) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (7 : ZMod 4982231) ^ 120 = (3013581 : ZMod 4982231) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (7 : ZMod 4982231) ^ 121 = (1166143 : ZMod 4982231) := zmod_pow_mul_step _ h9 h0 (by norm_num) (by norm_num)
    have h11 : (7 : ZMod 4982231) ^ 242 = (4491692 : ZMod 4982231) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (7 : ZMod 4982231) ^ 243 = (1548458 : ZMod 4982231) := zmod_pow_mul_step _ h11 h0 (by norm_num) (by norm_num)
    have h13 : (7 : ZMod 4982231) ^ 486 = (3580090 : ZMod 4982231) := zmod_pow_sq_step _ h12 (by norm_num) (by norm_num)
    have h14 : (7 : ZMod 4982231) ^ 972 = (1066819 : ZMod 4982231) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (7 : ZMod 4982231) ^ 973 = (2485502 : ZMod 4982231) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (7 : ZMod 4982231) ^ 1946 = (2863554 : ZMod 4982231) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (7 : ZMod 4982231) ^ 3892 = (1388569 : ZMod 4982231) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (7 : ZMod 4982231) ^ 7784 = (470761 : ZMod 4982231) := zmod_pow_sq_step _ h17 (by norm_num) (by norm_num)
    have h19 : (7 : ZMod 4982231) ^ 15568 = (1302010 : ZMod 4982231) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (7 : ZMod 4982231) ^ 15569 = (4131839 : ZMod 4982231) := zmod_pow_mul_step _ h19 h0 (by norm_num) (by norm_num)
    have h21 : (7 : ZMod 4982231) ^ 31138 = (706245 : ZMod 4982231) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (7 : ZMod 4982231) ^ 62276 = (890153 : ZMod 4982231) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    have h23 : (7 : ZMod 4982231) ^ 62277 = (1248840 : ZMod 4982231) := zmod_pow_mul_step _ h22 h0 (by norm_num) (by norm_num)
    have h24 : (7 : ZMod 4982231) ^ 124554 = (3611208 : ZMod 4982231) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (7 : ZMod 4982231) ^ 124555 = (367301 : ZMod 4982231) := zmod_pow_mul_step _ h24 h0 (by norm_num) (by norm_num)
    have h26 : (7 : ZMod 4982231) ^ 249110 = (1173583 : ZMod 4982231) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (7 : ZMod 4982231) ^ 249111 = (3232850 : ZMod 4982231) := zmod_pow_mul_step _ h26 h0 (by norm_num) (by norm_num)
    have h28 : (7 : ZMod 4982231) ^ 498222 = (3473642 : ZMod 4982231) := zmod_pow_sq_step _ h27 (by norm_num) (by norm_num)
    have h29 : (7 : ZMod 4982231) ^ 498223 = (4386570 : ZMod 4982231) := zmod_pow_mul_step _ h28 h0 (by norm_num) (by norm_num)
    have h30 : (7 : ZMod 4982231) ^ 996446 = (2446256 : ZMod 4982231) := zmod_pow_sq_step _ h29 (by norm_num) (by norm_num)
    have hdiv : (4982231 - 1) / 5 = 996446 := by norm_num
    rw [hdiv, h30]
    exact zmod_natCast_ne_one 4982231 2446256 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 11 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (7 : ZMod 4982231) ^ 1 = (7 : ZMod 4982231) := pow_one _
    have h1 : (7 : ZMod 4982231) ^ 2 = (49 : ZMod 4982231) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (7 : ZMod 4982231) ^ 3 = (343 : ZMod 4982231) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (7 : ZMod 4982231) ^ 6 = (117649 : ZMod 4982231) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (7 : ZMod 4982231) ^ 12 = (649483 : ZMod 4982231) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (7 : ZMod 4982231) ^ 13 = (4546381 : ZMod 4982231) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (7 : ZMod 4982231) ^ 26 = (2718932 : ZMod 4982231) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (7 : ZMod 4982231) ^ 27 = (4085831 : ZMod 4982231) := zmod_pow_mul_step _ h6 h0 (by norm_num) (by norm_num)
    have h8 : (7 : ZMod 4982231) ^ 54 = (3726551 : ZMod 4982231) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (7 : ZMod 4982231) ^ 55 = (1174702 : ZMod 4982231) := zmod_pow_mul_step _ h8 h0 (by norm_num) (by norm_num)
    have h10 : (7 : ZMod 4982231) ^ 110 = (1250965 : ZMod 4982231) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (7 : ZMod 4982231) ^ 220 = (4638587 : ZMod 4982231) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (7 : ZMod 4982231) ^ 221 = (2576723 : ZMod 4982231) := zmod_pow_mul_step _ h11 h0 (by norm_num) (by norm_num)
    have h13 : (7 : ZMod 4982231) ^ 442 = (1027813 : ZMod 4982231) := zmod_pow_sq_step _ h12 (by norm_num) (by norm_num)
    have h14 : (7 : ZMod 4982231) ^ 884 = (2177346 : ZMod 4982231) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (7 : ZMod 4982231) ^ 1768 = (3660128 : ZMod 4982231) := zmod_pow_sq_step _ h14 (by norm_num) (by norm_num)
    have h16 : (7 : ZMod 4982231) ^ 1769 = (709741 : ZMod 4982231) := zmod_pow_mul_step _ h15 h0 (by norm_num) (by norm_num)
    have h17 : (7 : ZMod 4982231) ^ 3538 = (3821826 : ZMod 4982231) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (7 : ZMod 4982231) ^ 7076 = (2156117 : ZMod 4982231) := zmod_pow_sq_step _ h17 (by norm_num) (by norm_num)
    have h19 : (7 : ZMod 4982231) ^ 7077 = (146126 : ZMod 4982231) := zmod_pow_mul_step _ h18 h0 (by norm_num) (by norm_num)
    have h20 : (7 : ZMod 4982231) ^ 14154 = (3948041 : ZMod 4982231) := zmod_pow_sq_step _ h19 (by norm_num) (by norm_num)
    have h21 : (7 : ZMod 4982231) ^ 28308 = (3462868 : ZMod 4982231) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (7 : ZMod 4982231) ^ 56616 = (1996460 : ZMod 4982231) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    have h23 : (7 : ZMod 4982231) ^ 113232 = (2962597 : ZMod 4982231) := zmod_pow_sq_step _ h22 (by norm_num) (by norm_num)
    have h24 : (7 : ZMod 4982231) ^ 226464 = (3849873 : ZMod 4982231) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (7 : ZMod 4982231) ^ 226465 = (2037956 : ZMod 4982231) := zmod_pow_mul_step _ h24 h0 (by norm_num) (by norm_num)
    have h26 : (7 : ZMod 4982231) ^ 452930 = (2162871 : ZMod 4982231) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have hdiv : (4982231 - 1) / 11 = 452930 := by norm_num
    rw [hdiv, h26]
    exact zmod_natCast_ne_one 4982231 2162871 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 45293 := Nat.prime_eq_prime_of_dvd_pow hq (prime_45293) hq_dvd
    subst hq_eq
    have h0 : (7 : ZMod 4982231) ^ 1 = (7 : ZMod 4982231) := pow_one _
    have h1 : (7 : ZMod 4982231) ^ 2 = (49 : ZMod 4982231) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (7 : ZMod 4982231) ^ 3 = (343 : ZMod 4982231) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (7 : ZMod 4982231) ^ 6 = (117649 : ZMod 4982231) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (7 : ZMod 4982231) ^ 12 = (649483 : ZMod 4982231) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (7 : ZMod 4982231) ^ 13 = (4546381 : ZMod 4982231) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (7 : ZMod 4982231) ^ 26 = (2718932 : ZMod 4982231) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (7 : ZMod 4982231) ^ 27 = (4085831 : ZMod 4982231) := zmod_pow_mul_step _ h6 h0 (by norm_num) (by norm_num)
    have h8 : (7 : ZMod 4982231) ^ 54 = (3726551 : ZMod 4982231) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (7 : ZMod 4982231) ^ 55 = (1174702 : ZMod 4982231) := zmod_pow_mul_step _ h8 h0 (by norm_num) (by norm_num)
    have h10 : (7 : ZMod 4982231) ^ 110 = (1250965 : ZMod 4982231) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have hdiv : (4982231 - 1) / 45293 = 110 := by norm_num
    rw [hdiv, h10]
    exact zmod_natCast_ne_one 4982231 1250965 (by norm_num)
  exact (hq.not_dvd_one hd').elim

private lemma prime_2521008887 : Nat.Prime 2521008887 := by
  apply lucas_primality 2521008887 (5 : ZMod 2521008887)
  · have h0 : (5 : ZMod 2521008887) ^ 1 = (5 : ZMod 2521008887) := pow_one _
    have h1 : (5 : ZMod 2521008887) ^ 2 = (25 : ZMod 2521008887) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (5 : ZMod 2521008887) ^ 4 = (625 : ZMod 2521008887) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (5 : ZMod 2521008887) ^ 8 = (390625 : ZMod 2521008887) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (5 : ZMod 2521008887) ^ 9 = (1953125 : ZMod 2521008887) := zmod_pow_mul_step _ h3 h0 (by norm_num) (by norm_num)
    have h5 : (5 : ZMod 2521008887) ^ 18 = (410819594 : ZMod 2521008887) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (5 : ZMod 2521008887) ^ 36 = (2234726014 : ZMod 2521008887) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (5 : ZMod 2521008887) ^ 37 = (1089594522 : ZMod 2521008887) := zmod_pow_mul_step _ h6 h0 (by norm_num) (by norm_num)
    have h8 : (5 : ZMod 2521008887) ^ 74 = (495287727 : ZMod 2521008887) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (5 : ZMod 2521008887) ^ 75 = (2476438635 : ZMod 2521008887) := zmod_pow_mul_step _ h8 h0 (by norm_num) (by norm_num)
    have h10 : (5 : ZMod 2521008887) ^ 150 = (259556357 : ZMod 2521008887) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (5 : ZMod 2521008887) ^ 300 = (2139766439 : ZMod 2521008887) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (5 : ZMod 2521008887) ^ 600 = (1483498816 : ZMod 2521008887) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (5 : ZMod 2521008887) ^ 601 = (2375476306 : ZMod 2521008887) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (5 : ZMod 2521008887) ^ 1202 = (338239557 : ZMod 2521008887) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (5 : ZMod 2521008887) ^ 2404 = (341280430 : ZMod 2521008887) := zmod_pow_sq_step _ h14 (by norm_num) (by norm_num)
    have h16 : (5 : ZMod 2521008887) ^ 4808 = (1993523966 : ZMod 2521008887) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (5 : ZMod 2521008887) ^ 9616 = (1949210352 : ZMod 2521008887) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (5 : ZMod 2521008887) ^ 19232 = (1904296940 : ZMod 2521008887) := zmod_pow_sq_step _ h17 (by norm_num) (by norm_num)
    have h19 : (5 : ZMod 2521008887) ^ 19233 = (1958458039 : ZMod 2521008887) := zmod_pow_mul_step _ h18 h0 (by norm_num) (by norm_num)
    have h20 : (5 : ZMod 2521008887) ^ 38466 = (916143344 : ZMod 2521008887) := zmod_pow_sq_step _ h19 (by norm_num) (by norm_num)
    have h21 : (5 : ZMod 2521008887) ^ 38467 = (2059707833 : ZMod 2521008887) := zmod_pow_mul_step _ h20 h0 (by norm_num) (by norm_num)
    have h22 : (5 : ZMod 2521008887) ^ 76934 = (2269783363 : ZMod 2521008887) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    have h23 : (5 : ZMod 2521008887) ^ 76935 = (1264881267 : ZMod 2521008887) := zmod_pow_mul_step _ h22 h0 (by norm_num) (by norm_num)
    have h24 : (5 : ZMod 2521008887) ^ 153870 = (67670061 : ZMod 2521008887) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (5 : ZMod 2521008887) ^ 307740 = (983130311 : ZMod 2521008887) := zmod_pow_sq_step _ h24 (by norm_num) (by norm_num)
    have h26 : (5 : ZMod 2521008887) ^ 615480 = (1132998417 : ZMod 2521008887) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (5 : ZMod 2521008887) ^ 1230960 = (271509997 : ZMod 2521008887) := zmod_pow_sq_step _ h26 (by norm_num) (by norm_num)
    have h28 : (5 : ZMod 2521008887) ^ 1230961 = (1357549985 : ZMod 2521008887) := zmod_pow_mul_step _ h27 h0 (by norm_num) (by norm_num)
    have h29 : (5 : ZMod 2521008887) ^ 2461922 = (1494750177 : ZMod 2521008887) := zmod_pow_sq_step _ h28 (by norm_num) (by norm_num)
    have h30 : (5 : ZMod 2521008887) ^ 4923844 = (2506055665 : ZMod 2521008887) := zmod_pow_sq_step _ h29 (by norm_num) (by norm_num)
    have h31 : (5 : ZMod 2521008887) ^ 4923845 = (2446242777 : ZMod 2521008887) := zmod_pow_mul_step _ h30 h0 (by norm_num) (by norm_num)
    have h32 : (5 : ZMod 2521008887) ^ 9847690 = (2064907102 : ZMod 2521008887) := zmod_pow_sq_step _ h31 (by norm_num) (by norm_num)
    have h33 : (5 : ZMod 2521008887) ^ 19695380 = (51920395 : ZMod 2521008887) := zmod_pow_sq_step _ h32 (by norm_num) (by norm_num)
    have h34 : (5 : ZMod 2521008887) ^ 19695381 = (259601975 : ZMod 2521008887) := zmod_pow_mul_step _ h33 h0 (by norm_num) (by norm_num)
    have h35 : (5 : ZMod 2521008887) ^ 39390762 = (226062250 : ZMod 2521008887) := zmod_pow_sq_step _ h34 (by norm_num) (by norm_num)
    have h36 : (5 : ZMod 2521008887) ^ 39390763 = (1130311250 : ZMod 2521008887) := zmod_pow_mul_step _ h35 h0 (by norm_num) (by norm_num)
    have h37 : (5 : ZMod 2521008887) ^ 78781526 = (306303029 : ZMod 2521008887) := zmod_pow_sq_step _ h36 (by norm_num) (by norm_num)
    have h38 : (5 : ZMod 2521008887) ^ 78781527 = (1531515145 : ZMod 2521008887) := zmod_pow_mul_step _ h37 h0 (by norm_num) (by norm_num)
    have h39 : (5 : ZMod 2521008887) ^ 157563054 = (312876120 : ZMod 2521008887) := zmod_pow_sq_step _ h38 (by norm_num) (by norm_num)
    have h40 : (5 : ZMod 2521008887) ^ 157563055 = (1564380600 : ZMod 2521008887) := zmod_pow_mul_step _ h39 h0 (by norm_num) (by norm_num)
    have h41 : (5 : ZMod 2521008887) ^ 315126110 = (564180728 : ZMod 2521008887) := zmod_pow_sq_step _ h40 (by norm_num) (by norm_num)
    have h42 : (5 : ZMod 2521008887) ^ 630252220 = (1690472413 : ZMod 2521008887) := zmod_pow_sq_step _ h41 (by norm_num) (by norm_num)
    have h43 : (5 : ZMod 2521008887) ^ 630252221 = (889335404 : ZMod 2521008887) := zmod_pow_mul_step _ h42 h0 (by norm_num) (by norm_num)
    have h44 : (5 : ZMod 2521008887) ^ 1260504442 = (1512605332 : ZMod 2521008887) := zmod_pow_sq_step _ h43 (by norm_num) (by norm_num)
    have h45 : (5 : ZMod 2521008887) ^ 1260504443 = (2521008886 : ZMod 2521008887) := zmod_pow_mul_step _ h44 h0 (by norm_num) (by norm_num)
    have h46 : (5 : ZMod 2521008887) ^ 2521008886 = (1 : ZMod 2521008887) := zmod_pow_sq_step _ h45 (by norm_num) (by norm_num)
    simpa using h46
  intro q hq hd
  have hd' : q ∣ 2 ^ 1 * (11 ^ 1 * (23 ^ 1 * (4982231 ^ 1 * (1)))) := by simpa only [show 2521008887 - 1 = 2 ^ 1 * (11 ^ 1 * (23 ^ 1 * (4982231 ^ 1 * (1)))) by norm_num] using hd
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (5 : ZMod 2521008887) ^ 1 = (5 : ZMod 2521008887) := pow_one _
    have h1 : (5 : ZMod 2521008887) ^ 2 = (25 : ZMod 2521008887) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (5 : ZMod 2521008887) ^ 4 = (625 : ZMod 2521008887) := zmod_pow_sq_step _ h1 (by norm_num) (by norm_num)
    have h3 : (5 : ZMod 2521008887) ^ 8 = (390625 : ZMod 2521008887) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (5 : ZMod 2521008887) ^ 9 = (1953125 : ZMod 2521008887) := zmod_pow_mul_step _ h3 h0 (by norm_num) (by norm_num)
    have h5 : (5 : ZMod 2521008887) ^ 18 = (410819594 : ZMod 2521008887) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (5 : ZMod 2521008887) ^ 36 = (2234726014 : ZMod 2521008887) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (5 : ZMod 2521008887) ^ 37 = (1089594522 : ZMod 2521008887) := zmod_pow_mul_step _ h6 h0 (by norm_num) (by norm_num)
    have h8 : (5 : ZMod 2521008887) ^ 74 = (495287727 : ZMod 2521008887) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (5 : ZMod 2521008887) ^ 75 = (2476438635 : ZMod 2521008887) := zmod_pow_mul_step _ h8 h0 (by norm_num) (by norm_num)
    have h10 : (5 : ZMod 2521008887) ^ 150 = (259556357 : ZMod 2521008887) := zmod_pow_sq_step _ h9 (by norm_num) (by norm_num)
    have h11 : (5 : ZMod 2521008887) ^ 300 = (2139766439 : ZMod 2521008887) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (5 : ZMod 2521008887) ^ 600 = (1483498816 : ZMod 2521008887) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (5 : ZMod 2521008887) ^ 601 = (2375476306 : ZMod 2521008887) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (5 : ZMod 2521008887) ^ 1202 = (338239557 : ZMod 2521008887) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (5 : ZMod 2521008887) ^ 2404 = (341280430 : ZMod 2521008887) := zmod_pow_sq_step _ h14 (by norm_num) (by norm_num)
    have h16 : (5 : ZMod 2521008887) ^ 4808 = (1993523966 : ZMod 2521008887) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (5 : ZMod 2521008887) ^ 9616 = (1949210352 : ZMod 2521008887) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (5 : ZMod 2521008887) ^ 19232 = (1904296940 : ZMod 2521008887) := zmod_pow_sq_step _ h17 (by norm_num) (by norm_num)
    have h19 : (5 : ZMod 2521008887) ^ 19233 = (1958458039 : ZMod 2521008887) := zmod_pow_mul_step _ h18 h0 (by norm_num) (by norm_num)
    have h20 : (5 : ZMod 2521008887) ^ 38466 = (916143344 : ZMod 2521008887) := zmod_pow_sq_step _ h19 (by norm_num) (by norm_num)
    have h21 : (5 : ZMod 2521008887) ^ 38467 = (2059707833 : ZMod 2521008887) := zmod_pow_mul_step _ h20 h0 (by norm_num) (by norm_num)
    have h22 : (5 : ZMod 2521008887) ^ 76934 = (2269783363 : ZMod 2521008887) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    have h23 : (5 : ZMod 2521008887) ^ 76935 = (1264881267 : ZMod 2521008887) := zmod_pow_mul_step _ h22 h0 (by norm_num) (by norm_num)
    have h24 : (5 : ZMod 2521008887) ^ 153870 = (67670061 : ZMod 2521008887) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (5 : ZMod 2521008887) ^ 307740 = (983130311 : ZMod 2521008887) := zmod_pow_sq_step _ h24 (by norm_num) (by norm_num)
    have h26 : (5 : ZMod 2521008887) ^ 615480 = (1132998417 : ZMod 2521008887) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (5 : ZMod 2521008887) ^ 1230960 = (271509997 : ZMod 2521008887) := zmod_pow_sq_step _ h26 (by norm_num) (by norm_num)
    have h28 : (5 : ZMod 2521008887) ^ 1230961 = (1357549985 : ZMod 2521008887) := zmod_pow_mul_step _ h27 h0 (by norm_num) (by norm_num)
    have h29 : (5 : ZMod 2521008887) ^ 2461922 = (1494750177 : ZMod 2521008887) := zmod_pow_sq_step _ h28 (by norm_num) (by norm_num)
    have h30 : (5 : ZMod 2521008887) ^ 4923844 = (2506055665 : ZMod 2521008887) := zmod_pow_sq_step _ h29 (by norm_num) (by norm_num)
    have h31 : (5 : ZMod 2521008887) ^ 4923845 = (2446242777 : ZMod 2521008887) := zmod_pow_mul_step _ h30 h0 (by norm_num) (by norm_num)
    have h32 : (5 : ZMod 2521008887) ^ 9847690 = (2064907102 : ZMod 2521008887) := zmod_pow_sq_step _ h31 (by norm_num) (by norm_num)
    have h33 : (5 : ZMod 2521008887) ^ 19695380 = (51920395 : ZMod 2521008887) := zmod_pow_sq_step _ h32 (by norm_num) (by norm_num)
    have h34 : (5 : ZMod 2521008887) ^ 19695381 = (259601975 : ZMod 2521008887) := zmod_pow_mul_step _ h33 h0 (by norm_num) (by norm_num)
    have h35 : (5 : ZMod 2521008887) ^ 39390762 = (226062250 : ZMod 2521008887) := zmod_pow_sq_step _ h34 (by norm_num) (by norm_num)
    have h36 : (5 : ZMod 2521008887) ^ 39390763 = (1130311250 : ZMod 2521008887) := zmod_pow_mul_step _ h35 h0 (by norm_num) (by norm_num)
    have h37 : (5 : ZMod 2521008887) ^ 78781526 = (306303029 : ZMod 2521008887) := zmod_pow_sq_step _ h36 (by norm_num) (by norm_num)
    have h38 : (5 : ZMod 2521008887) ^ 78781527 = (1531515145 : ZMod 2521008887) := zmod_pow_mul_step _ h37 h0 (by norm_num) (by norm_num)
    have h39 : (5 : ZMod 2521008887) ^ 157563054 = (312876120 : ZMod 2521008887) := zmod_pow_sq_step _ h38 (by norm_num) (by norm_num)
    have h40 : (5 : ZMod 2521008887) ^ 157563055 = (1564380600 : ZMod 2521008887) := zmod_pow_mul_step _ h39 h0 (by norm_num) (by norm_num)
    have h41 : (5 : ZMod 2521008887) ^ 315126110 = (564180728 : ZMod 2521008887) := zmod_pow_sq_step _ h40 (by norm_num) (by norm_num)
    have h42 : (5 : ZMod 2521008887) ^ 630252220 = (1690472413 : ZMod 2521008887) := zmod_pow_sq_step _ h41 (by norm_num) (by norm_num)
    have h43 : (5 : ZMod 2521008887) ^ 630252221 = (889335404 : ZMod 2521008887) := zmod_pow_mul_step _ h42 h0 (by norm_num) (by norm_num)
    have h44 : (5 : ZMod 2521008887) ^ 1260504442 = (1512605332 : ZMod 2521008887) := zmod_pow_sq_step _ h43 (by norm_num) (by norm_num)
    have h45 : (5 : ZMod 2521008887) ^ 1260504443 = (2521008886 : ZMod 2521008887) := zmod_pow_mul_step _ h44 h0 (by norm_num) (by norm_num)
    have hdiv : (2521008887 - 1) / 2 = 1260504443 := by norm_num
    rw [hdiv, h45]
    exact zmod_natCast_ne_one 2521008887 2521008886 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 11 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (5 : ZMod 2521008887) ^ 1 = (5 : ZMod 2521008887) := pow_one _
    have h1 : (5 : ZMod 2521008887) ^ 2 = (25 : ZMod 2521008887) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (5 : ZMod 2521008887) ^ 3 = (125 : ZMod 2521008887) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (5 : ZMod 2521008887) ^ 6 = (15625 : ZMod 2521008887) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (5 : ZMod 2521008887) ^ 12 = (244140625 : ZMod 2521008887) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (5 : ZMod 2521008887) ^ 13 = (1220703125 : ZMod 2521008887) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (5 : ZMod 2521008887) ^ 26 = (1583204265 : ZMod 2521008887) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (5 : ZMod 2521008887) ^ 27 = (352994664 : ZMod 2521008887) := zmod_pow_mul_step _ h6 h0 (by norm_num) (by norm_num)
    have h8 : (5 : ZMod 2521008887) ^ 54 = (2185105612 : ZMod 2521008887) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (5 : ZMod 2521008887) ^ 108 = (274558621 : ZMod 2521008887) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (5 : ZMod 2521008887) ^ 109 = (1372793105 : ZMod 2521008887) := zmod_pow_mul_step _ h9 h0 (by norm_num) (by norm_num)
    have h11 : (5 : ZMod 2521008887) ^ 218 = (1376676575 : ZMod 2521008887) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (5 : ZMod 2521008887) ^ 436 = (833857488 : ZMod 2521008887) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (5 : ZMod 2521008887) ^ 437 = (1648278553 : ZMod 2521008887) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (5 : ZMod 2521008887) ^ 874 = (1529430931 : ZMod 2521008887) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (5 : ZMod 2521008887) ^ 1748 = (1258482943 : ZMod 2521008887) := zmod_pow_sq_step _ h14 (by norm_num) (by norm_num)
    have h16 : (5 : ZMod 2521008887) ^ 3496 = (539117895 : ZMod 2521008887) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (5 : ZMod 2521008887) ^ 3497 = (174580588 : ZMod 2521008887) := zmod_pow_mul_step _ h16 h0 (by norm_num) (by norm_num)
    have h18 : (5 : ZMod 2521008887) ^ 6994 = (1909773059 : ZMod 2521008887) := zmod_pow_sq_step _ h17 (by norm_num) (by norm_num)
    have h19 : (5 : ZMod 2521008887) ^ 13988 = (1050535710 : ZMod 2521008887) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (5 : ZMod 2521008887) ^ 27976 = (715874288 : ZMod 2521008887) := zmod_pow_sq_step _ h19 (by norm_num) (by norm_num)
    have h21 : (5 : ZMod 2521008887) ^ 55952 = (425430922 : ZMod 2521008887) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (5 : ZMod 2521008887) ^ 111904 = (217988481 : ZMod 2521008887) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    have h23 : (5 : ZMod 2521008887) ^ 111905 = (1089942405 : ZMod 2521008887) := zmod_pow_mul_step _ h22 h0 (by norm_num) (by norm_num)
    have h24 : (5 : ZMod 2521008887) ^ 223810 = (665191374 : ZMod 2521008887) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (5 : ZMod 2521008887) ^ 223811 = (804947983 : ZMod 2521008887) := zmod_pow_mul_step _ h24 h0 (by norm_num) (by norm_num)
    have h26 : (5 : ZMod 2521008887) ^ 447622 = (1620817513 : ZMod 2521008887) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (5 : ZMod 2521008887) ^ 895244 = (2264005885 : ZMod 2521008887) := zmod_pow_sq_step _ h26 (by norm_num) (by norm_num)
    have h28 : (5 : ZMod 2521008887) ^ 1790488 = (1794229863 : ZMod 2521008887) := zmod_pow_sq_step _ h27 (by norm_num) (by norm_num)
    have h29 : (5 : ZMod 2521008887) ^ 1790489 = (1408122654 : ZMod 2521008887) := zmod_pow_mul_step _ h28 h0 (by norm_num) (by norm_num)
    have h30 : (5 : ZMod 2521008887) ^ 3580978 = (2268890627 : ZMod 2521008887) := zmod_pow_sq_step _ h29 (by norm_num) (by norm_num)
    have h31 : (5 : ZMod 2521008887) ^ 7161956 = (629493219 : ZMod 2521008887) := zmod_pow_sq_step _ h30 (by norm_num) (by norm_num)
    have h32 : (5 : ZMod 2521008887) ^ 7161957 = (626457208 : ZMod 2521008887) := zmod_pow_mul_step _ h31 h0 (by norm_num) (by norm_num)
    have h33 : (5 : ZMod 2521008887) ^ 14323914 = (1023658757 : ZMod 2521008887) := zmod_pow_sq_step _ h32 (by norm_num) (by norm_num)
    have h34 : (5 : ZMod 2521008887) ^ 28647828 = (1015063297 : ZMod 2521008887) := zmod_pow_sq_step _ h33 (by norm_num) (by norm_num)
    have h35 : (5 : ZMod 2521008887) ^ 57295656 = (1771107513 : ZMod 2521008887) := zmod_pow_sq_step _ h34 (by norm_num) (by norm_num)
    have h36 : (5 : ZMod 2521008887) ^ 114591312 = (1499075290 : ZMod 2521008887) := zmod_pow_sq_step _ h35 (by norm_num) (by norm_num)
    have h37 : (5 : ZMod 2521008887) ^ 114591313 = (2453358676 : ZMod 2521008887) := zmod_pow_mul_step _ h36 h0 (by norm_num) (by norm_num)
    have h38 : (5 : ZMod 2521008887) ^ 229182626 = (2271204653 : ZMod 2521008887) := zmod_pow_sq_step _ h37 (by norm_num) (by norm_num)
    have hdiv : (2521008887 - 1) / 11 = 229182626 := by norm_num
    rw [hdiv, h38]
    exact zmod_natCast_ne_one 2521008887 2271204653 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 23 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hq_dvd
    subst hq_eq
    have h0 : (5 : ZMod 2521008887) ^ 1 = (5 : ZMod 2521008887) := pow_one _
    have h1 : (5 : ZMod 2521008887) ^ 2 = (25 : ZMod 2521008887) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (5 : ZMod 2521008887) ^ 3 = (125 : ZMod 2521008887) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (5 : ZMod 2521008887) ^ 6 = (15625 : ZMod 2521008887) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (5 : ZMod 2521008887) ^ 12 = (244140625 : ZMod 2521008887) := zmod_pow_sq_step _ h3 (by norm_num) (by norm_num)
    have h5 : (5 : ZMod 2521008887) ^ 13 = (1220703125 : ZMod 2521008887) := zmod_pow_mul_step _ h4 h0 (by norm_num) (by norm_num)
    have h6 : (5 : ZMod 2521008887) ^ 26 = (1583204265 : ZMod 2521008887) := zmod_pow_sq_step _ h5 (by norm_num) (by norm_num)
    have h7 : (5 : ZMod 2521008887) ^ 52 = (2507572756 : ZMod 2521008887) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (5 : ZMod 2521008887) ^ 104 = (169851091 : ZMod 2521008887) := zmod_pow_sq_step _ h7 (by norm_num) (by norm_num)
    have h9 : (5 : ZMod 2521008887) ^ 208 = (1024705951 : ZMod 2521008887) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (5 : ZMod 2521008887) ^ 209 = (81511981 : ZMod 2521008887) := zmod_pow_mul_step _ h9 h0 (by norm_num) (by norm_num)
    have h11 : (5 : ZMod 2521008887) ^ 418 = (931562590 : ZMod 2521008887) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (5 : ZMod 2521008887) ^ 836 = (1007557353 : ZMod 2521008887) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (5 : ZMod 2521008887) ^ 1672 = (1301046681 : ZMod 2521008887) := zmod_pow_sq_step _ h12 (by norm_num) (by norm_num)
    have h14 : (5 : ZMod 2521008887) ^ 3344 = (1067523498 : ZMod 2521008887) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have h15 : (5 : ZMod 2521008887) ^ 3345 = (295599716 : ZMod 2521008887) := zmod_pow_mul_step _ h14 h0 (by norm_num) (by norm_num)
    have h16 : (5 : ZMod 2521008887) ^ 6690 = (546252534 : ZMod 2521008887) := zmod_pow_sq_step _ h15 (by norm_num) (by norm_num)
    have h17 : (5 : ZMod 2521008887) ^ 13380 = (547705066 : ZMod 2521008887) := zmod_pow_sq_step _ h16 (by norm_num) (by norm_num)
    have h18 : (5 : ZMod 2521008887) ^ 26760 = (1940818844 : ZMod 2521008887) := zmod_pow_sq_step _ h17 (by norm_num) (by norm_num)
    have h19 : (5 : ZMod 2521008887) ^ 53520 = (1249891149 : ZMod 2521008887) := zmod_pow_sq_step _ h18 (by norm_num) (by norm_num)
    have h20 : (5 : ZMod 2521008887) ^ 107040 = (1452315905 : ZMod 2521008887) := zmod_pow_sq_step _ h19 (by norm_num) (by norm_num)
    have h21 : (5 : ZMod 2521008887) ^ 214080 = (923024673 : ZMod 2521008887) := zmod_pow_sq_step _ h20 (by norm_num) (by norm_num)
    have h22 : (5 : ZMod 2521008887) ^ 428160 = (2008546623 : ZMod 2521008887) := zmod_pow_sq_step _ h21 (by norm_num) (by norm_num)
    have h23 : (5 : ZMod 2521008887) ^ 856320 = (2314854304 : ZMod 2521008887) := zmod_pow_sq_step _ h22 (by norm_num) (by norm_num)
    have h24 : (5 : ZMod 2521008887) ^ 1712640 = (2257947184 : ZMod 2521008887) := zmod_pow_sq_step _ h23 (by norm_num) (by norm_num)
    have h25 : (5 : ZMod 2521008887) ^ 1712641 = (1205700372 : ZMod 2521008887) := zmod_pow_mul_step _ h24 h0 (by norm_num) (by norm_num)
    have h26 : (5 : ZMod 2521008887) ^ 3425282 = (2273417500 : ZMod 2521008887) := zmod_pow_sq_step _ h25 (by norm_num) (by norm_num)
    have h27 : (5 : ZMod 2521008887) ^ 3425283 = (1283051952 : ZMod 2521008887) := zmod_pow_mul_step _ h26 h0 (by norm_num) (by norm_num)
    have h28 : (5 : ZMod 2521008887) ^ 6850566 = (1596648487 : ZMod 2521008887) := zmod_pow_sq_step _ h27 (by norm_num) (by norm_num)
    have h29 : (5 : ZMod 2521008887) ^ 6850567 = (420215774 : ZMod 2521008887) := zmod_pow_mul_step _ h28 h0 (by norm_num) (by norm_num)
    have h30 : (5 : ZMod 2521008887) ^ 13701134 = (2338279776 : ZMod 2521008887) := zmod_pow_sq_step _ h29 (by norm_num) (by norm_num)
    have h31 : (5 : ZMod 2521008887) ^ 13701135 = (1607363332 : ZMod 2521008887) := zmod_pow_mul_step _ h30 h0 (by norm_num) (by norm_num)
    have h32 : (5 : ZMod 2521008887) ^ 27402270 = (1374949611 : ZMod 2521008887) := zmod_pow_sq_step _ h31 (by norm_num) (by norm_num)
    have h33 : (5 : ZMod 2521008887) ^ 54804540 = (2044675512 : ZMod 2521008887) := zmod_pow_sq_step _ h32 (by norm_num) (by norm_num)
    have h34 : (5 : ZMod 2521008887) ^ 54804541 = (139342012 : ZMod 2521008887) := zmod_pow_mul_step _ h33 h0 (by norm_num) (by norm_num)
    have h35 : (5 : ZMod 2521008887) ^ 109609082 = (986702572 : ZMod 2521008887) := zmod_pow_sq_step _ h34 (by norm_num) (by norm_num)
    have hdiv : (2521008887 - 1) / 23 = 109609082 := by norm_num
    rw [hdiv, h35]
    exact zmod_natCast_ne_one 2521008887 986702572 (by norm_num)
  rcases hq.dvd_mul.mp hd' with hq_dvd | hd'
  · have hq_eq : q = 4982231 := Nat.prime_eq_prime_of_dvd_pow hq (prime_4982231) hq_dvd
    subst hq_eq
    have h0 : (5 : ZMod 2521008887) ^ 1 = (5 : ZMod 2521008887) := pow_one _
    have h1 : (5 : ZMod 2521008887) ^ 2 = (25 : ZMod 2521008887) := zmod_pow_sq_step _ h0 (by norm_num) (by norm_num)
    have h2 : (5 : ZMod 2521008887) ^ 3 = (125 : ZMod 2521008887) := zmod_pow_mul_step _ h1 h0 (by norm_num) (by norm_num)
    have h3 : (5 : ZMod 2521008887) ^ 6 = (15625 : ZMod 2521008887) := zmod_pow_sq_step _ h2 (by norm_num) (by norm_num)
    have h4 : (5 : ZMod 2521008887) ^ 7 = (78125 : ZMod 2521008887) := zmod_pow_mul_step _ h3 h0 (by norm_num) (by norm_num)
    have h5 : (5 : ZMod 2521008887) ^ 14 = (1061497851 : ZMod 2521008887) := zmod_pow_sq_step _ h4 (by norm_num) (by norm_num)
    have h6 : (5 : ZMod 2521008887) ^ 15 = (265471481 : ZMod 2521008887) := zmod_pow_mul_step _ h5 h0 (by norm_num) (by norm_num)
    have h7 : (5 : ZMod 2521008887) ^ 30 = (1267181921 : ZMod 2521008887) := zmod_pow_sq_step _ h6 (by norm_num) (by norm_num)
    have h8 : (5 : ZMod 2521008887) ^ 31 = (1293891831 : ZMod 2521008887) := zmod_pow_mul_step _ h7 h0 (by norm_num) (by norm_num)
    have h9 : (5 : ZMod 2521008887) ^ 62 = (1253753701 : ZMod 2521008887) := zmod_pow_sq_step _ h8 (by norm_num) (by norm_num)
    have h10 : (5 : ZMod 2521008887) ^ 63 = (1226750731 : ZMod 2521008887) := zmod_pow_mul_step _ h9 h0 (by norm_num) (by norm_num)
    have h11 : (5 : ZMod 2521008887) ^ 126 = (1754509629 : ZMod 2521008887) := zmod_pow_sq_step _ h10 (by norm_num) (by norm_num)
    have h12 : (5 : ZMod 2521008887) ^ 252 = (1483236112 : ZMod 2521008887) := zmod_pow_sq_step _ h11 (by norm_num) (by norm_num)
    have h13 : (5 : ZMod 2521008887) ^ 253 = (2374162786 : ZMod 2521008887) := zmod_pow_mul_step _ h12 h0 (by norm_num) (by norm_num)
    have h14 : (5 : ZMod 2521008887) ^ 506 = (132792391 : ZMod 2521008887) := zmod_pow_sq_step _ h13 (by norm_num) (by norm_num)
    have hdiv : (2521008887 - 1) / 4982231 = 506 := by norm_num
    rw [hdiv, h14]
    exact zmod_natCast_ne_one 2521008887 132792391 (by norm_num)
  exact (hq.not_dvd_one hd').elim

private lemma mills_lower_unconditional {A : ℝ} (hA1 : 1 < A) (hM : Mills.IsMills A) :
    (1.3063778838 : ℝ) < A := by
  have hA0 : 0 ≤ A := by linarith
  have hp1 : Nat.Prime ⌊A ^ 3⌋₊ := Nat.prime_iff.mpr (hM ⟨1, by omega⟩)
  have h1 : (2 : ℝ) ≤ A ^ 3 := by
    have h2 : (2 : ℕ) ≤ ⌊A ^ 3⌋₊ := hp1.two_le
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  have hp2 : Nat.Prime ⌊A ^ 9⌋₊ := Nat.prime_iff.mpr (hM ⟨2, by omega⟩)
  have h2_8 : 8 ≤ ⌊A ^ 9⌋₊ := by
    apply Nat.le_floor
    have : (2 : ℝ) ^ 3 ≤ (A ^ 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    have hpow : (A ^ 3) ^ 3 = A ^ 9 := by ring
    push_cast
    linarith
  have h2_11 : 11 ≤ ⌊A ^ 9⌋₊ := by
    by_contra hlt
    exact no_prime_8_11 ⌊A ^ 9⌋₊ h2_8 (by omega) hp2
  have h2 : (11 : ℝ) ≤ A ^ 9 :=
    (Nat.cast_le.mpr h2_11).trans (Nat.floor_le (by positivity))
  have hp3 : Nat.Prime ⌊A ^ 27⌋₊ := Nat.prime_iff.mpr (hM ⟨3, by omega⟩)
  have h3_1331 : 1331 ≤ ⌊A ^ 27⌋₊ := by
    apply Nat.le_floor
    have : (11 : ℝ) ^ 3 ≤ (A ^ 9) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    have hpow : (A ^ 9) ^ 3 = A ^ 27 := by ring
    push_cast
    linarith
  have h3_1361 : 1361 ≤ ⌊A ^ 27⌋₊ := by
    by_contra hlt
    exact no_prime_1331_1361 ⌊A ^ 27⌋₊ h3_1331 (by omega) hp3
  have h3 : (1361 : ℝ) ≤ A ^ 27 :=
    (Nat.cast_le.mpr h3_1361).trans (Nat.floor_le (by positivity))
  have hp4 : Nat.Prime ⌊A ^ 81⌋₊ := Nat.prime_iff.mpr (hM ⟨4, by omega⟩)
  have h4_lo : 2521008881 ≤ ⌊A ^ 81⌋₊ := by
    apply Nat.le_floor
    have : (1361 : ℝ) ^ 3 ≤ (A ^ 27) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
    have hpow : (A ^ 27) ^ 3 = A ^ 81 := by ring
    push_cast
    linarith
  have h4_hi : 2521008887 ≤ ⌊A ^ 81⌋₊ := by
    by_contra hlt
    exact no_prime_2521008881_2521008887 ⌊A ^ 81⌋₊ h4_lo (by omega) hp4
  have h4 : (2521008887 : ℝ) ≤ A ^ 81 :=
    (Nat.cast_le.mpr h4_hi).trans (Nat.floor_le (by positivity))
  by_contra hle
  push Not at hle
  have hpow_le : A ^ 81 ≤ (1.3063778838 : ℝ) ^ 81 := pow_le_pow_left₀ hA0 hle 81
  have hnum : (1.3063778838 : ℝ) ^ 81 < 2521008887 := by norm_num
  linarith

private lemma prime_in_cube_of_chebyshev
    (hθ : ∀ x : ℝ, (2521008887 : ℝ) ^ 3 ≤ x →
      |∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p - x| ≤
        Real.sqrt x * (Real.log x) ^ 2)
    (n : ℕ) (hn : 2521008887 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p + 1 < (n + 1) ^ 3 := by
  let x : ℝ := (n : ℝ) ^ 3
  let y : ℝ := ((n + 1 : ℕ) : ℝ) ^ 3 - 2
  have hnR : (2521008887 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_ge : (2521008887 : ℝ) ^ 3 ≤ x := by
    dsimp only [x]
    exact pow_le_pow_left₀ (by norm_num) hnR 3
  have hy_sub_x : 3 * (n : ℝ) ^ 2 ≤ y - x := by
    dsimp only [x, y]
    push_cast
    nlinarith
  have hx_lt_y : x < y := by
    have : (0 : ℝ) < 3 * (n : ℝ) ^ 2 := by positivity
    linarith
  have hy_ge : (2521008887 : ℝ) ^ 3 ≤ y := hx_ge.trans hx_lt_y.le
  have hx_pos : (0 : ℝ) < x := by
    have : (0 : ℝ) < (2521008887 : ℝ) ^ 3 := by positivity
    linarith
  have hy_pos : (0 : ℝ) < y := hx_pos.trans hx_lt_y
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (2521008887 : ℝ) ^ 3 := by norm_num
    linarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hlog_mono : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hx_lt_y.le
  have hsqrt_mono : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hx_lt_y.le
  have herr_mono : Real.sqrt x * (Real.log x) ^ 2 ≤ Real.sqrt y * (Real.log y) ^ 2 := by
    apply mul_le_mul hsqrt_mono _ (sq_nonneg _) (Real.sqrt_nonneg y)
    exact pow_le_pow_left₀ hlogx_nonneg hlog_mono 2
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let u : ℝ := ((n : ℝ) + 1) ^ ((1 : ℝ) / 12)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn1_pos _
  have hu12 : u ^ 12 = (n : ℝ) + 1 := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
    norm_num
  have hy_le_u36 : y ≤ u ^ 36 := by
    have h36 : u ^ 36 = ((n : ℝ) + 1) ^ 3 := by
      calc u ^ 36 = (u ^ 12) ^ 3 := by ring
        _ = ((n : ℝ) + 1) ^ 3 := by rw [hu12]
    dsimp only [y]
    push_cast
    linarith
  have hsqrt_y : Real.sqrt y ≤ u ^ 18 := by
    have : y ≤ (u ^ 18) ^ 2 := by
      have : (u ^ 18) ^ 2 = u ^ 36 := by ring
      linarith
    calc Real.sqrt y ≤ Real.sqrt ((u ^ 18) ^ 2) := Real.sqrt_le_sqrt this
      _ = u ^ 18 := Real.sqrt_sq (by positivity)
  have hlog_y : Real.log y ≤ 36 * u := by
    have h1 : Real.log y ≤ Real.log (u ^ 36) := Real.log_le_log hy_pos hy_le_u36
    have h2 : Real.log (u ^ 36) = 36 * Real.log u := by
      rw [Real.log_pow]
      norm_num
    have h3 : Real.log u ≤ u := by
      have := Real.log_le_sub_one_of_pos hu_pos
      linarith
    linarith
  have hlog_y_nonneg : 0 ≤ Real.log y := hlogx_nonneg.trans hlog_mono
  have hsq_log : (Real.log y) ^ 2 ≤ (36 * u) ^ 2 :=
    pow_le_pow_left₀ hlog_y_nonneg hlog_y 2
  have herr_ub : 2 * (Real.sqrt y * (Real.log y) ^ 2) ≤ 2592 * u ^ 20 := by
    have hmul : Real.sqrt y * (Real.log y) ^ 2 ≤ u ^ 18 * (36 * u) ^ 2 :=
      mul_le_mul hsqrt_y hsq_log (sq_nonneg _) (by positivity)
    linarith [show 2 * (u ^ 18 * (36 * u) ^ 2) = 2592 * u ^ 20 by ring]
  have hu4_gt : (1296 : ℝ) < u ^ 4 := by
    by_contra hle
    push Not at hle
    have h1 : (u ^ 4) ^ 3 ≤ (1296 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
    have h2 : (u ^ 4) ^ 3 = (n : ℝ) + 1 := by
      calc (u ^ 4) ^ 3 = u ^ 12 := by ring
        _ = (n : ℝ) + 1 := hu12
    have h3 : (1296 : ℝ) ^ 3 < 2521008887 + 1 := by norm_num
    linarith
  have hgap : 2 * (Real.sqrt y * (Real.log y) ^ 2) < 3 * (n : ℝ) ^ 2 := by
    have h1 : 2592 * u ^ 20 < 2 * u ^ 24 := by
      have hu20 : 0 < u ^ 20 := by positivity
      have : 2592 * u ^ 20 < (2 * u ^ 4) * u ^ 20 := by
        apply mul_lt_mul_of_pos_right _ hu20
        linarith
      linarith [show (2 * u ^ 4) * u ^ 20 = 2 * u ^ 24 by ring]
    have h2 : 2 * u ^ 24 = 2 * ((n : ℝ) + 1) ^ 2 := by
      have : u ^ 24 = (u ^ 12) ^ 2 := by ring
      rw [this, hu12]
    have h3 : 2 * ((n : ℝ) + 1) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
    linarith
  have hθx := (abs_le.mp (hθ x hx_ge)).2
  have hθy := (abs_le.mp (hθ y hy_ge)).1
  have hsum_pos :
      0 < (∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, Real.log p) -
          (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p) := by
    linarith
  have hsub : (Finset.Iic ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Iic ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, hp'.2⟩
    exact (Finset.mem_Iic.mp hp'.1).trans (Nat.floor_mono hx_lt_y.le)
  have hsdiff_sum :
      ∑ p ∈ ((Finset.Iic ⌊y⌋₊).filter Nat.Prime) \ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime),
        Real.log p =
      (∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, Real.log p) -
        (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p) := by
    rw [Finset.sum_sdiff_eq_sub hsub]
  have hne : (((Finset.Iic ⌊y⌋₊).filter Nat.Prime) \ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsdiff_sum
    linarith
  obtain ⟨p, hp_mem⟩ := hne
  obtain ⟨hp_y, hp_nx⟩ := Finset.mem_sdiff.mp hp_mem
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_y).2
  have hp_le_y : p ≤ ⌊y⌋₊ := Finset.mem_Iic.mp (Finset.mem_filter.mp hp_y).1
  have hp_gt_x : ⌊x⌋₊ < p := by
    by_contra hle
    exact hp_nx (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hp_prime⟩)
  have hfx : ⌊x⌋₊ = n ^ 3 := by
    dsimp only [x]
    exact_mod_cast Nat.floor_natCast (n ^ 3)
  have hfy : ⌊y⌋₊ = (n + 1) ^ 3 - 2 := by
    have hge2 : 2 ≤ (n + 1) ^ 3 := by
      have : 1 ≤ n + 1 := by omega
      nlinarith
    have hy_cast : y = (((n + 1) ^ 3 - 2 : ℕ) : ℝ) := by
      dsimp only [y]
      rw [Nat.cast_sub hge2]
      push_cast
      rfl
    rw [hy_cast, Nat.floor_natCast]
  refine ⟨p, hp_prime, by omega, ?_⟩
  have hge2 : 2 ≤ (n + 1) ^ 3 := by nlinarith
  omega

private lemma exists_mills_lt_upper
    (hstep : ∀ n : ℕ, 2521008887 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p + 1 < (n + 1) ^ 3) :
    ∃ B : ℝ, 1 < B ∧ Mills.IsMills B ∧ B < 1.3063778839 := by
  classical
  let T := { m : ℕ // 2521008887 ≤ m ∧ m.Prime }
  let step : T → T := fun t =>
    let p := Classical.choose (hstep t.1 t.2.1)
    let hp := Classical.choose_spec (hstep t.1 t.2.1)
    ⟨p, by
      have ht := t.2.1
      have hgt := hp.2.1
      have hpow : t.1 ≤ t.1 ^ 3 := by nlinarith
      omega, hp.1⟩
  let t0 : T := ⟨2521008887, le_rfl, prime_2521008887⟩
  let q : ℕ → ℕ := fun k =>
    match k with
    | 0 => 2
    | 1 => 11
    | 2 => 1361
    | k + 3 => (step^[k] t0).1
  have hq_prime : ∀ k : ℕ, (q k).Prime := by
    intro k
    match k with
    | 0 => exact Nat.prime_two
    | 1 => norm_num [q]
    | 2 => norm_num [q]
    | k + 3 => exact (step^[k] t0).2.2
  have hq_step : ∀ k : ℕ, q k ^ 3 < q (k + 1) ∧ q (k + 1) + 1 < (q k + 1) ^ 3 := by
    intro k
    match k with
    | 0 => norm_num [q]
    | 1 => norm_num [q]
    | 2 =>
      change 1361 ^ 3 < 2521008887 ∧ 2521008887 + 1 < (1361 + 1) ^ 3
      norm_num
    | k + 3 =>
      change (step^[k] t0).1 ^ 3 < (step^[k + 1] t0).1 ∧
        (step^[k + 1] t0).1 + 1 < ((step^[k] t0).1 + 1) ^ 3
      rw [Function.iterate_succ_apply']
      exact (Classical.choose_spec (hstep (step^[k] t0).1 (step^[k] t0).2.1)).2
  let u : ℕ → ℝ := fun k => (q k : ℝ) ^ ((3 : ℝ) ^ (-(k + 1 : ℤ)))
  let v : ℕ → ℝ := fun k => ((q k : ℝ) + 1) ^ ((3 : ℝ) ^ (-(k + 1 : ℤ)))
  have hq_pos : ∀ k, (0 : ℝ) < (q k : ℝ) := fun k => by exact_mod_cast (hq_prime k).pos
  have hu_pos : ∀ k, 0 < u k := fun k => Real.rpow_pos_of_pos (hq_pos k) _
  have hv_pos : ∀ k, 0 < v k := fun k => Real.rpow_pos_of_pos (by linarith [hq_pos k]) _
  have hu_pow : ∀ k : ℕ, (u k) ^ (3 ^ (k + 1)) = (q k : ℝ) := by
    intro k
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hq_pos k).le]
    have hexp : (3 : ℝ) ^ (-(k + 1 : ℤ)) * ((3 ^ (k + 1) : ℕ) : ℝ) = 1 := by
      rw [zpow_neg, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
      exact inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))
    rw [hexp, Real.rpow_one]
  have hv_pow : ∀ k : ℕ, (v k) ^ (3 ^ (k + 1)) = (q k : ℝ) + 1 := by
    intro k
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hq_pos k])]
    have hexp : (3 : ℝ) ^ (-(k + 1 : ℤ)) * ((3 ^ (k + 1) : ℕ) : ℝ) = 1 := by
      rw [zpow_neg, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
      exact inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))
    rw [hexp, Real.rpow_one]
  have hu_lt : ∀ k : ℕ, u k < u (k + 1) := by
    intro k
    by_contra hle
    push Not at hle
    have hpow : u (k + 1) ^ (3 ^ (k + 2)) ≤ u k ^ (3 ^ (k + 2)) :=
      pow_le_pow_left₀ (hu_pos _).le hle _
    have hL : u (k + 1) ^ (3 ^ (k + 2)) = (q (k + 1) : ℝ) := hu_pow (k + 1)
    have hR : u k ^ (3 ^ (k + 2)) = (q k : ℝ) ^ 3 := by
      rw [pow_succ, pow_mul, hu_pow k]
    have hstep_lt : (q k : ℝ) ^ 3 < (q (k + 1) : ℝ) := by exact_mod_cast (hq_step k).1
    linarith
  have hv_lt : ∀ k : ℕ, v (k + 1) < v k := by
    intro k
    by_contra hle
    push Not at hle
    have hpow : v k ^ (3 ^ (k + 2)) ≤ v (k + 1) ^ (3 ^ (k + 2)) :=
      pow_le_pow_left₀ (hv_pos _).le hle _
    have hR : v (k + 1) ^ (3 ^ (k + 2)) = (q (k + 1) : ℝ) + 1 := hv_pow (k + 1)
    have hL : v k ^ (3 ^ (k + 2)) = ((q k : ℝ) + 1) ^ 3 := by
      rw [pow_succ, pow_mul, hv_pow k]
    have hstep_lt : (q (k + 1) : ℝ) + 1 < ((q k : ℝ) + 1) ^ 3 := by exact_mod_cast (hq_step k).2
    linarith
  have huv_lt : ∀ k : ℕ, u k < v k := by
    intro k
    by_contra hle
    push Not at hle
    have hpow : v k ^ (3 ^ (k + 1)) ≤ u k ^ (3 ^ (k + 1)) :=
      pow_le_pow_left₀ (hv_pos _).le hle _
    rw [hu_pow k, hv_pow k] at hpow
    linarith
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun k => (hu_lt k).le
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k => (hv_lt k).le
  have huv_all : ∀ j k : ℕ, u j < v k := by
    intro j k
    let m := max j k
    calc u j ≤ u m := hu_mono (le_max_left j k)
      _ < v m := huv_lt m
      _ ≤ v k := hv_anti (le_max_right j k)
  have hbdd : BddAbove (Set.range u) := ⟨v 0, by rintro _ ⟨j, rfl⟩; exact (huv_all j 0).le⟩
  let B : ℝ := sSup (Set.range u)
  have hB_ge : ∀ k : ℕ, u k ≤ B := fun k => le_csSup hbdd ⟨k, rfl⟩
  have hB_lt : ∀ k : ℕ, B < v k := by
    intro k
    have hle : B ≤ v (k + 1) := csSup_le (Set.range_nonempty u) (by rintro _ ⟨j, rfl⟩; exact (huv_all j (k + 1)).le)
    exact hle.trans_lt (hv_lt k)
  have hB_gt1 : 1 < B := by
    have hu0_gt1 : (1 : ℝ) < u 0 := by
      by_contra hle
      push Not at hle
      have hpow : u 0 ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (hu_pos 0).le hle 3
      have h0 : u 0 ^ 3 = (2 : ℝ) := by simpa [q] using hu_pow 0
      linarith
    exact hu0_gt1.trans_le (hB_ge 0)
  have hB_mills : Mills.IsMills B := by
    intro n
    let k : ℕ := (n : ℕ) - 1
    have hnk : (n : ℕ) = k + 1 := by have := n.pos; omega
    have hlo : (q k : ℝ) ≤ B ^ (3 ^ (k + 1)) := by
      calc (q k : ℝ) = u k ^ (3 ^ (k + 1)) := (hu_pow k).symm
        _ ≤ B ^ (3 ^ (k + 1)) := pow_le_pow_left₀ (hu_pos k).le (hB_ge k) _
    have hhi : B ^ (3 ^ (k + 1)) < (q k : ℝ) + 1 := by
      calc B ^ (3 ^ (k + 1)) < v k ^ (3 ^ (k + 1)) :=
            pow_lt_pow_left₀ (hB_lt k) (by linarith) (by positivity)
        _ = (q k : ℝ) + 1 := hv_pow k
    have hfl : ⌊B ^ (3 ^ (n : ℕ))⌋₊ = q k := by
      rw [hnk, Nat.floor_eq_iff (by positivity)]
      exact ⟨hlo, hhi⟩
    rw [hfl]
    exact Nat.prime_iff.mp (hq_prime k)
  have hB_ub : B < 1.3063778839 := by
    by_contra hge
    push Not at hge
    have hpow : (1.3063778839 : ℝ) ^ 81 ≤ B ^ 81 := pow_le_pow_left₀ (by norm_num) hge 81
    have hB81 : B ^ 81 < (2521008888 : ℝ) := by
      have hlt3 : B < v 3 := hB_lt 3
      have h81 : B ^ 81 < v 3 ^ 81 := pow_lt_pow_left₀ hlt3 (by linarith) (by positivity)
      have hv3 : v 3 ^ 81 = (2521008888 : ℝ) := by
        have := hv_pow 3
        change v 3 ^ 81 = (2521008887 : ℝ) + 1 at this
        linarith
      linarith
    have hnum : (2521008888 : ℝ) < (1.3063778839 : ℝ) ^ 81 := by norm_num
    linarith
  exact ⟨B, hB_gt1, hB_mills, hB_ub⟩

/-- The Riemann Hypothesis. -/
def H1 : Prop :=
  RiemannHypothesis

/-- Explicit conditional Chebyshev error bound `|θ(x) - x| ≤ √x (log x)^2` for `x ≥ 2521008887^3` (weaker by `8π` than Schoenfeld 1976, Theorem 10). -/
def H2 : Prop :=
  RiemannHypothesis → ∀ x : ℝ, (2521008887 : ℝ) ^ 3 ≤ x →
    |∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p - x| ≤
      Real.sqrt x * (Real.log x) ^ 2

theorem main : H1 → H2 → type_of% @Mills.mem_Ioo := by
  intro hRH hθ A hA
  have hlo : (1.3063778838 : ℝ) < A := mills_lower_unconditional hA.1.1 hA.1.2
  have hstep : ∀ n : ℕ, 2521008887 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p + 1 < (n + 1) ^ 3 :=
    prime_in_cube_of_chebyshev (hθ hRH)
  obtain ⟨B, hB1, hBM, hBub⟩ := exists_mills_lt_upper hstep
  have hAB : A ≤ B := hA.2 ⟨hB1, hBM⟩
  exact ⟨hlo, hAB.trans_lt hBub⟩

end OMA.R_Mills_mem_Ioo_R1
