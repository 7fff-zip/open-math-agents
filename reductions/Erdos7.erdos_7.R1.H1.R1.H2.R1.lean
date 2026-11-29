import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

-- Reduction Erdos7.erdos_7.R1.H1.R1.H2.R1 of step Erdos7.erdos_7.R1.H1.R1.H2
-- Credit: @prathameshnium

/-!
# Hough--Nielsen via the distortion method: analysis versus arithmetic

This follows Balister, Bollobás, Morris, Sahasrabudhe and Tiba, *The Erdős–Selfridge problem
with square-free moduli* (arXiv:1901.11465), Theorems 3.1 and 3.2. Take the distinct primes
`p₁ < ⋯ < pₙ` of `Q = lcm D` and distortion `δᵢ = 1/4` at every stage, so `ν(pⱼ) = 4/3` and
`4δᵢ(1-δᵢ) = 3/4`. Theorem 3.2 bounds the moments of the stage-`i` covered proportion by
`M₁ ≤ S₁/(pᵢ-1)` and `M₂ ≤ S₂/(pᵢ-1)²`, where
`S₁ = ∏_{j<i} (1 + (4/3)/(pⱼ-1))` and `S₂ = ∏_{j<i} (1 + (4/3)(3pⱼ-1)/(pⱼ-1)²)`.
Theorem 3.1 says the progressions do not cover `ℤ` once
`η = Σᵢ min(S₁/(pᵢ-1), (4/3)·S₂/(pᵢ-1)²) < 1`.

The fold below carries `(S₁, S₂, η)` along the list of primes.

* `H1` is the analytic part, BBMST Theorems 3.1 and 3.2: if `η < 1` for the sorted prime
  factors of `lcm D`, the classes miss some integer. Prime powers are allowed.
* `H2` is the numerical part: `η < 1` for every increasing list of primes `≥ 5`. Deleting primes
  only lowers `η`, so this reduces to the full prime sequence. There a direct computation gives
  `η < 0.82`: about `0.8191` from the primes below `10⁵`, and a tail of about `0.002`. A
  certificate can sum the primes below `5·10⁴` (`≈ 0.817`) and bound the rest blockwise over
  integers coprime to `2310` (`≈ 0.057`).

`main` supplies the passage between them: every prime factor of `lcm D` divides some modulus,
so it is at least `5`.
-/

namespace OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R1

/-- BBMST Theorems 3.1 + 3.2 with `δ = 1/4`: a small distortion budget `η` forces noncoverage. -/
def H1 : Prop := ∀ (D : Finset ℕ) (r : ℕ → ℤ),
  (∀ d ∈ D, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d) →
  (((D.lcm id).primeFactors.sort (· ≤ ·)).foldl
      (fun (s : ℚ × ℚ × ℚ) (p : ℕ) =>
        (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
         s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
         s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2))))
      (1, 1, 0)).2.2 < 1 →
  ∃ z : ℤ, ∀ d ∈ D, ¬ (d : ℤ) ∣ z - r d

/-- The numerical certificate: the distortion budget stays below `1` for primes `≥ 5`. -/
def H2 : Prop := ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime ∧ 5 ≤ p) →
  (ps.foldl
      (fun (s : ℚ × ℚ × ℚ) (p : ℕ) =>
        (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
         s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
         s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2))))
      (1, 1, 0)).2.2 < 1

/-- A prime factor of `lcm D` divides one of the moduli. -/
theorem prime_dvd_mem_of_dvd_lcm {D : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : p ∣ D.lcm id) :
    ∃ d ∈ D, p ∣ d := by
  have hprod : D.lcm id ∣ ∏ d ∈ D, d :=
    Finset.lcm_dvd fun d hd => Finset.dvd_prod_of_mem (fun x => x) hd
  exact (Prime.dvd_finsetProd_iff hp.prime _).mp (h.trans hprod)

/-- Moduli coprime to `6` have all their prime factors at least `5`. -/
theorem five_le_of_mem_primeFactors {D : Finset ℕ} (hD : ∀ d ∈ D, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d)
    {p : ℕ} (hp : p ∈ (D.lcm id).primeFactors) : p.Prime ∧ 5 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  refine ⟨hpr, ?_⟩
  obtain ⟨d, hd, hpd⟩ := prime_dvd_mem_of_dvd_lcm hpr (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨-, hodd, h3⟩ := hD d hd
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
  have h3' : p ≠ 3 := by
    rintro rfl
    exact h3 hpd
  have h4 : p ≠ 4 := by
    rintro rfl
    exact absurd hpr (by decide)
  have := hpr.two_le
  omega

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R1_H1_R1.H2 := by
  intro h1 h2 D r hD
  apply h1 D r hD
  apply h2
  · exact (Finset.sortedLT_sort _).pairwise
  · intro p hp
    exact five_le_of_mem_primeFactors hD ((Finset.mem_sort _).mp hp)

end OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R1
