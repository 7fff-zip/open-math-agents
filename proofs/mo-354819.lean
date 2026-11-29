import OMAStatements.S_mo_354819
import Mathlib

/-!
# Disproof of mo-354819

Counterexample at `n = 1, i = 1`: the unique partition of `1` is `(1)`, giving
`A_1(q) = (q - 1)^2 = q^2 - 2q + 1`, whose `q^1` coefficient is `-2 ∉ {-1, 0, 1, 2}`.
-/

open OMA.S_mo_354819 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354819.main) := by
  intro h
  let p₁ : Nat.Partition 1 := ⟨{1}, by simp, by simp⟩
  have huniq : ∀ p : Nat.Partition 1, p = p₁ := by
    intro p
    ext1
    have hrep : p.parts = Multiset.replicate p.parts.card 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun x hx => ?_⟩
      have hpos : 0 < x := p.parts_pos hx
      have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle
      omega
    have hcard : p.parts.card = 1 := by
      have hsum := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum
    rw [hrep, hcard]
    rfl
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {p₁} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ p₁, fun p _ => huniq p⟩
  have hA1 : A 1 = OMA.S_mo_354819.factor 1 := by
    unfold A
    rw [huniv, Finset.sum_singleton]
    unfold term
    have hsort : p₁.parts.sort (· ≥ ·) = [1] := by
      change ({1} : Multiset ℕ).sort (· ≥ ·) = [1]
      simp
    rw [hsort]
    simp [gaps]
  have hfac1 : OMA.S_mo_354819.factor 1 = (X - 1) ^ 2 := by
    unfold OMA.S_mo_354819.factor
    have hmul : ((X : ℚ[X]) ^ (2 * 1) - 1) * (X - 1) = (X + 1) * (X - 1) ^ 2 := by ring
    have hne : (X + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun q : ℚ[X] => q.eval 0) h0
      simp at h1
    rw [hmul, mul_div_cancel_left₀ _ hne]
  have hcoeff : (A 1).coeff 1 = -2 := by
    rw [hA1, hfac1]
    have hexp : ((X - 1 : ℚ[X]) ^ 2) = X ^ 2 - 2 * X + 1 := by ring
    rw [hexp]
    simp [coeff_X, coeff_one]
  have hmem := h 1 1
  rw [hcoeff] at hmem
  norm_num at hmem
