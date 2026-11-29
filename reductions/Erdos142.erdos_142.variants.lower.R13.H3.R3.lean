import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- A finite cyclic density threshold, with the scale parameter uniform in the prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ᶠ m : ℕ in atTop,
    ∀ p : ℕ, p.Prime → 2 ^ m ≤ p → ∀ A : Finset (ZMod p),
      p < m ^ 2 * A.card →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i • d ∈ A

/-- An interval admits a prime cyclic model of bounded size in which
every nonconstant progression lifts, possibly in reversed order. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 4 * N ∧
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      ∃ A : Finset (ZMod p), A.card = S.card ∧ ∀ k : ℕ, 2 ≤ k →
        (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i • d ∈ A) →
        ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13.H3 := by
  intro hcyc hmodel k hk hres δ hδ
  obtain ⟨J, hJ⟩ := exists_nat_ge (4 / δ)
  filter_upwards [hcyc k hk hres, eventually_ge_atTop J,
    eventually_ge_atTop (1 : ℕ)] with j hj hjJ hj1
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) (4 ^ j)
  obtain ⟨p, hp, hlow, hhigh, hmap⟩ := hmodel (4 ^ j) (by positivity)
  obtain ⟨A, hA, hlift⟩ := hmap S hS
  have hsize : j ^ 2 * A.card ≤ p := by
    by_contra! h
    have hpow : (2 : ℕ) ^ j ≤ p := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans hlow
    exact (apFree_iff (by omega)).mp hfree (hlift k (by omega) (hj p hp hpow A h))
  rw [hA, ← hcard] at hsize
  have hb : (j : ℝ) ^ 2 * (r k (4 ^ j) : ℝ) ≤ 4 * (4 : ℝ) ^ j := by
    exact_mod_cast hsize.trans hhigh
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hδj : 4 ≤ δ * (j : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact hJ.trans (by exact_mod_cast hjJ)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := (j : ℝ)) _ hjpos
  calc
    _ = (j : ℝ) ^ 2 * r k (4 ^ j) := by ring
    _ ≤ 4 * (4 : ℝ) ^ j := hb
    _ ≤ (δ * (j : ℝ)) * (4 : ℝ) ^ j := by gcongr
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3
