import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1

-- Credit: @jleguina
/-!
# Seven lonely runners on the bounded sieved regime: reduction to a prime sieve

Target: step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2`, the case `k = 6`
(seven runners, speeds `w : Fin 6 → ℕ`) under the sieve conditions of the parent reduction and
the bound `∑_{∅ ≠ S} gcd(w_S) ≤ 21^5`. The seven-runner case of the conjecture is a theorem of
Barajas and Serra (2008); this chain proves the bounded regime by a finite sieve instead.

Method (the prime sieve of Rosenfeld, arXiv:2509.14111, with the sieve setup of
Trakulthongchai, arXiv:2511.22427, as used for `k = 5` in step `R1.H2.R1.H1`): if no time is
lonely, every prime `p` of a fixed list divides some speed. Each hypothesis states, for one group
of primes, that six speeds none of which is divisible by `p`, one or two of them divisible by 7,
always have a lonely time of the form `s / (7p)` (the hypotheses of the parent step give one or
two speeds divisible by 7). Some speed is divisible by each of 4, 3, 5 and 7, so the product of
the speeds is divisible by `420` times the product `N` of the 19 primes. AM-GM and
`∑ w ≤ ∑_{∅ ≠ S} gcd(w_S) ≤ 21^5` give `6^6 ∏ w ≤ 21^30`, while `6^6 · 420 · N > 21^30`.
The primes are 13, 19 and 31 to 107 except 43; the groups balance the cost of the four checks.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1

open Finset

/-- The sieve for the primes 37, 41, 53, 73, 107. -/
def H1 : Prop :=
  ∀ p ∈ ({37, 41, 53, 73, 107} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- The sieve for the primes 47, 67, 79, 103. -/
def H2 : Prop :=
  ∀ p ∈ ({47, 67, 79, 103} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- The sieve for the primes 13, 31, 59, 89, 101. -/
def H3 : Prop :=
  ∀ p ∈ ({13, 31, 59, 89, 101} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- The sieve for the primes 19, 61, 71, 83, 97. -/
def H4 : Prop :=
  ∀ p ∈ ({19, 61, 71, 83, 97} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

/-- A point `q + f` with `q` an integer and `1/7 ≤ f ≤ 6/7` is at distance at least `1/7` from
`0` on the unit circle. -/
theorem dist_ge_seventh (y f : ℝ) (q : ℤ) (hy : y = q + f) (h1 : 1 / 7 ≤ f) (h2 : f ≤ 6 / 7) :
    dist (y : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round ((q : ℝ) + f) = m
  rcases le_or_gt (m - q) 0 with h | h
  · have h' : ((m : ℝ) - q) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - q := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - q := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 7p` in `[p, 6p]` makes `s / (7p)` a lonely time for the speed `x`. -/
theorem lonely_of_mod (p s x : ℕ) (hp : 0 < p) (h1 : p ≤ s * x % (7 * p))
    (h2 : s * x % (7 * p) ≤ 6 * p) :
    dist ((((s : ℝ) / (7 * p : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < 7 * p := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = s * x / (7 * p) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = s * x % (7 * p) := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hdm : ((s : ℝ) * x) = (7 * p : ℝ) * (q : ℝ) + (r : ℝ) := by
    have := (Nat.div_add_mod (s * x) (7 * p)).symm
    rw [← hq, ← hr] at this
    exact_mod_cast this
  have h1' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  refine dist_ge_seventh _ ((r : ℝ) / (7 * p : ℝ)) (q : ℤ) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN]
    linarith
  · rw [div_le_iff₀ hN]
    linarith

/-- AM-GM for six nonnegative reals. -/
theorem amgm6 (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) : ∏ i, z i ≤ ((∑ i, z i) / 6) ^ 6 := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (1 / 6 : ℝ)) z
    (fun _ _ => by norm_num) (by simp) (fun i _ => hz i)
  have hl : (∏ i, z i ^ (1 / 6 : ℝ)) ^ 6 = ∏ i, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i)]
    norm_num
  have hr : ∑ i, (1 / 6 : ℝ) * z i = (∑ i, z i) / 6 := by
    rw [← Finset.mul_sum]
    ring
  rw [← hl, ← hr]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hz i) _)) h 6

/-- AM-GM in natural numbers: `6^6 ∏ w ≤ (∑ w)^6`. -/
theorem amgm6_nat (w : Fin 6 → ℕ) : 6 ^ 6 * ∏ i, w i ≤ (∑ i, w i) ^ 6 := by
  have h := amgm6 (fun i => (w i : ℝ)) (fun i => by positivity)
  have h' : (6 : ℝ) ^ 6 * ∏ i, (w i : ℝ) ≤ (∑ i, (w i : ℝ)) ^ 6 := by
    have h6 : ((∑ i, (w i : ℝ)) / 6) ^ 6 = (∑ i, (w i : ℝ)) ^ 6 / 6 ^ 6 := by ring
    rw [h6, le_div_iff₀ (by norm_num)] at h
    linarith
  exact_mod_cast h'

/-- The sum of the speeds is at most the subset-gcd sum. -/
theorem sum_le_gcd_sum (w : Fin 6 → ℕ) :
    ∑ i, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 6)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i, w i = ∑ S ∈ (Finset.univ : Finset (Fin 6)).image (fun i => ({i} : Finset (Fin 6))),
      S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _
    exact Nat.zero_le _

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 w hpos _ _ _ hdiv _ h7 _ hsum
  by_contra hno
  have h7lo : 1 ≤ (Finset.univ.filter (fun i => 7 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 7 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  -- every prime of the sieve divides some speed
  have key : ∀ p : ℕ, 0 < p →
      (∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
        1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
        (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
        ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p) →
      p ∣ ∏ i, w i := by
    intro p hp hP
    by_cases hd : ∃ i, p ∣ w i
    · obtain ⟨i, hi⟩ := hd
      exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    · obtain ⟨s, hs⟩ := hP w (fun i hi => hd ⟨i, hi⟩) h7lo h7
      exact absurd ⟨(s : ℝ) / (7 * p : ℝ), by positivity,
        fun i => lonely_of_mod p s (w i) hp (hs i).1 (hs i).2⟩ hno
  have hd1 : ∀ p ∈ ({37, 41, 53, 73, 107} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h1 p hp)
  have hd2 : ∀ p ∈ ({47, 67, 79, 103} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h2 p hp)
  have hd3 : ∀ p ∈ ({13, 31, 59, 89, 101} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h3 p hp)
  have hd4 : ∀ p ∈ ({19, 61, 71, 83, 97} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h4 p hp)
  set P : Finset ℕ := {37, 41, 53, 73, 107, 47, 67, 79, 103, 13, 31, 59, 89, 101, 19, 61, 71, 83,
    97} with hPdef
  have hPdvd : ∏ p ∈ P, p ∣ ∏ i, w i := by
    apply Finset.prod_primes_dvd
    · intro a ha
      rw [hPdef] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.prime_iff.mp (by norm_num)
    · intro a ha
      rw [hPdef] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hd1 _ (by simp), hd1 _ (by simp), hd1 _ (by simp), hd1 _ (by simp),
        hd1 _ (by simp), hd2 _ (by simp), hd2 _ (by simp), hd2 _ (by simp), hd2 _ (by simp),
        hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp),
        hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp)]
  have hsmall : ∀ j, 2 ≤ j → j ≤ 7 → j ∣ ∏ i, w i := by
    intro j hj2 hj7
    obtain ⟨i, hi⟩ := hdiv j hj2 hj7
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h420 : 420 ∣ ∏ i, w i := by
    have h12 : 12 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3)
      (hsmall 4 (by norm_num) (by norm_num)) (hsmall 3 (by norm_num) (by norm_num))
    have h60 : 60 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12 5)
      h12 (hsmall 5 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 60 7)
      h60 (hsmall 7 (by norm_num) (by norm_num))
  have hPval : ∏ p ∈ P, p = 2278584371888353098558292597922681 := by
    rw [hPdef]
    decide
  have hcop : Nat.Coprime 420 2278584371888353098558292597922681 := by norm_num
  have hall : 420 * 2278584371888353098558292597922681 ∣ ∏ i, w i := by
    rw [← hPval] at hcop ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h420 hPdvd
  have hpos' : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hle : 420 * 2278584371888353098558292597922681 ≤ ∏ i, w i := Nat.le_of_dvd hpos' hall
  have hS : ∑ i, w i ≤ 21 ^ 5 := by
    have := sum_le_gcd_sum w
    have h75 : (Nat.choose 7 2) ^ 5 = 21 ^ 5 := by decide
    rw [h75] at hsum
    omega
  have hamgm := amgm6_nat w
  have hpow : (∑ i, w i) ^ 6 ≤ (21 ^ 5) ^ 6 := Nat.pow_le_pow_left hS 6
  have hfinal : 6 ^ 6 * (420 * 2278584371888353098558292597922681) ≤ (21 ^ 5) ^ 6 :=
    le_trans (Nat.mul_le_mul_left _ hle) (le_trans hamgm hpow)
  norm_num at hfinal

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
