import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5
import Mathlib

/-!
# Reducing smooth cyclotomic values to squarefree indices and index four

For a prime p with p² dividing j, Φⱼ(x) equals Φⱼ/ₚ(xᵖ).
The positive power map is injective, so this change of variable preserves
the number of distinct arguments. Iterating it at a fixed j gives one
common final index and one common exponent for every argument.
The descent must stop at four instead of two: Φ₂(x) = x+1 can be a
power of two at infinitely many x. At index four the polynomial is x²+1.

This is a reduction of the smooth-value question in PR 65160. That PR
uses related expansion identities for the exponents in the parent
unitary-perfect-number problem. Here the descent is inside its uniform
counting hypothesis, preserving cardinality under the change of variable.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2

open Finset Polynomial

/-- A uniform smooth-value bound for the fixed quadratic Φ₄(X)=X²+1. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ B : ℕ, ∀ T V : Finset ℕ, T.card ≤ s →
    (∀ x ∈ V, 2 ≤ x ∧ (eval (x : ℤ) (cyclotomic 4 ℤ)).natAbs.primeFactors ⊆ T) →
    V.card ≤ B

/-- A uniform per-index bound for squarefree cyclotomic indices of size at most M. -/
def H2 : Prop :=
  ∀ M s : ℕ, ∃ B : ℕ, ∀ j : ℕ, 3 ≤ j → j ≤ M → Squarefree j →
    ∀ T V : Finset ℕ, T.card ≤ s →
      (∀ x ∈ V, 2 ≤ x ∧ (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T) →
      V.card ≤ B

theorem normalize_index (j : ℕ) (hj : 3 ≤ j) :
    ∃ b e : ℕ, 3 ≤ b ∧ b ≤ j ∧ 0 < e ∧ (Squarefree b ∨ b = 4) ∧
      ∀ x : ℕ, eval (x : ℤ) (cyclotomic j ℤ) =
        eval ((x ^ e : ℕ) : ℤ) (cyclotomic b ℤ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hbase : Squarefree j ∨ j = 4
    · exact ⟨j, 1, hj, le_rfl, by decide, hbase, by simp⟩
    have hns : ¬ Squarefree j := fun h => hbase (Or.inl h)
    have hfour : j ≠ 4 := fun h => hbase (Or.inr h)
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, t, ht⟩ := hns
    let m := p * t
    have hp2 := hp.two_le
    have htpos : 0 < t := by
      by_contra! ht0
      have : t = 0 := by omega
      simp [this] at ht
      omega
    have hpm : p ≤ m := Nat.le_mul_of_pos_right p htpos
    have hjmp : j = m * p := by rw [ht]; dsimp [m]; ring
    have hm_lt : m < j := by
      rw [hjmp]
      have hh := Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) (show 0 < m by omega)
      simpa using hh
    have hm3 : 3 ≤ m := by
      by_contra! hsmall
      have hm2 : m = 2 := by omega
      have hp_eq : p = 2 := by omega
      exact hfour (by simpa [hm2, hp_eq] using hjmp)
    obtain ⟨b, e, hb, hbm, he, hg, hval⟩ := ih m hm_lt hm3
    refine ⟨b, p * e, hb, by omega, Nat.mul_pos hp.pos he, hg, ?_⟩
    intro x
    calc
      _ = eval ((x ^ p : ℕ) : ℤ) (cyclotomic m ℤ) := by
        rw [hjmp, ← cyclotomic_expand_eq_cyclotomic hp (show p ∣ m from ⟨t, rfl⟩) ℤ,
          expand_eval]
        norm_cast
      _ = _ := by simpa [pow_mul] using hval (x ^ p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H1 := by
  classical
  intro four squarefree M s
  obtain ⟨A, hA⟩ := four s
  obtain ⟨B, hB⟩ := squarefree M s
  let J := Icc 3 M
  refine ⟨J.card * max A B, ?_⟩
  intro T W hT hW
  let V (j : ℕ) : Finset ℕ := W.filter fun (x : ℕ) =>
    (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T
  have hcover : W ⊆ J.biUnion V := by
    intro x hx
    obtain ⟨_, j, hj, hjM, hs⟩ := hW x hx
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj, hjM⟩, mem_filter.mpr ⟨hx, hs⟩⟩
  apply (card_le_card hcover).trans
  apply card_biUnion_le_card_mul
  intro j hj
  obtain ⟨hj3, hjM⟩ := mem_Icc.mp hj
  obtain ⟨b, e, hb, hbj, he, hbase, hval⟩ := normalize_index j hj3
  let Z : Finset ℕ := (V j).image fun (x : ℕ) => x ^ e
  have hcard : Z.card = (V j).card :=
    card_image_of_injective _ (Nat.pow_left_injective (by omega : e ≠ 0))
  have hsmooth : ∀ y ∈ Z, 2 ≤ y ∧ (eval (y : ℤ) (cyclotomic b ℤ)).natAbs.primeFactors ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show y ∈ (V j).image (fun (x : ℕ) => x ^ e) from hy)
    obtain ⟨hxW,hxT⟩ := mem_filter.mp hx
    have hx2 := (hW x hxW).1
    refine ⟨?_, ?_⟩
    · exact hx2.trans (Nat.le_self_pow (by omega : e ≠ 0) x)
    · rw [← hval x]
      exact hxT
  rw [← hcard]
  rcases hbase with hsf | rfl
  · exact (hB b hb (hbj.trans hjM) hsf T Z hT hsmooth).trans (le_max_right A B)
  · exact (hA T Z hT hsmooth).trans (le_max_left A B)

/-- Both remaining bounds follow back from the original counting problem. -/
theorem converse (whole : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H1) : H1 ∧ H2 := by
  constructor
  · intro s
    obtain ⟨C, hC⟩ := whole 4 s
    refine ⟨C, ?_⟩
    intro T V hT hv
    apply hC T V hT
    intro x hx
    exact ⟨(hv x hx).1, 4, by decide, le_rfl, (hv x hx).2⟩
  · intro M s
    obtain ⟨C, hC⟩ := whole M s
    refine ⟨C, ?_⟩
    intro j hj hM _hsq T V hT hv
    apply hC T V hT
    intro x hx
    exact ⟨(hv x hx).1, j, hj, hM, (hv x hx).2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2
