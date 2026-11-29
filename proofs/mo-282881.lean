import OMAStatements.S_mo_282881
import Mathlib

namespace MO282881

open Matrix OMA.S_mo_282881

lemma card_lt (n m : ℕ) (h : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  have e : (Finset.univ.filter (fun j : Fin n => j.val < m)) =
      (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb h) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨a, rfl⟩; simp [a.isLt]
  rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma sum_eq_numOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∑ i, ∑ j, A i j = (numOnes A : ℝ) := by
  unfold numOnes
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h01 i j with h | h <;> simp [h]

theorem part1 (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hk : numOnes A = k) (z : ℂ) (hz : IsEigenvalue A z) : ‖z‖ ≤ Real.sqrt k := by
  set B : Matrix (Fin n) (Fin n) ℂ := A.map (fun x : ℝ => (x : ℂ)) with hB
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  have hsq : ∀ i j, A i j ^ 2 = A i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  rw [IsEigenvalue, eval_charpoly] at hz
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hz
  have hBv : ∀ i, (B *ᵥ v) i = z * v i := by
    intro i
    rw [sub_mulVec] at hv
    have := congrFun hv i
    simp only [Pi.sub_apply, scalar_apply, mulVec_diagonal, Pi.zero_apply] at this
    linear_combination -this
  have hrow : ∀ i, ‖(B *ᵥ v) i‖ ≤ ∑ j, A i j * ‖v j‖ := by
    intro i
    calc ‖(B *ᵥ v) i‖ = ‖∑ j, (A i j : ℂ) * v j‖ := by simp [hB, mulVec, dotProduct]
      _ ≤ ∑ j, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j, A i j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn i j)]
  set S := ∑ j, ‖v j‖ ^ 2 with hS
  have hSpos : 0 < S := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    have : 0 < ‖v j‖ ^ 2 := by positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ j))
  have key : ‖z‖ ^ 2 * S ≤ (k : ℝ) * S := by
    calc ‖z‖ ^ 2 * S = ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := by
          rw [hS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hBv i, norm_mul, mul_pow]
      _ ≤ ∑ i, (∑ j, A i j * ‖v j‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ ≤ ∑ i, (∑ j, A i j ^ 2) * S := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (k : ℝ) * S := by
          simp_rw [hsq]
          rw [← Finset.sum_mul, sum_eq_numOnes A h01, hk]
  have h2 : ‖z‖ ^ 2 ≤ (k : ℝ) := le_of_mul_le_mul_right key hSpos
  have := Real.abs_le_sqrt h2
  rwa [abs_of_nonneg (norm_nonneg _)] at this

theorem part2 (n k m : ℕ) (hm0 : 0 < m) (hmn : m ≤ n) (hk : k = m ^ 2) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧ numOnes A = k ∧
      IsEigenvalue A (m : ℂ) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℝ,
      ∀ i j, A i j = if i.val < m ∧ j.val < m then 1 else 0 :=
    ⟨Matrix.of fun i j => if i.val < m ∧ j.val < m then 1 else 0, fun i j => rfl⟩
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := by
    intro i j
    rw [hA]
    by_cases h : i.val < m ∧ j.val < m <;> simp [h]
  have hrowsum : ∀ i : Fin n, ∑ j : Fin n, (if j.val < m then (1 : ℝ) else 0) = m := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, card_lt n m hmn]
    simp
  refine ⟨A, h01, ?_, ?_⟩
  · have h := sum_eq_numOnes A h01
    have : ∑ i, ∑ j, A i j = ((m : ℝ) * m) := by
      have e : ∀ i : Fin n, ∑ j, A i j = if i.val < m then (m : ℝ) else 0 := by
        intro i
        by_cases hi : i.val < m
        · simp only [hA, hi, true_and, if_true]
          exact hrowsum i
        · simp [hA, hi]
      simp_rw [e]
      rw [← Finset.sum_filter, Finset.sum_const, card_lt n m hmn]
      simp
    rw [this] at h
    have h' : ((numOnes A : ℕ) : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by rw [← h]; push_cast; ring
    rw [hk]; exact_mod_cast h'
  · rw [IsEigenvalue, eval_charpoly]
    apply exists_mulVec_eq_zero_iff.mp
    have hrowC : ∑ j : Fin n, (if j.val < m then (1 : ℂ) else 0) = m := by
      rw [← Finset.sum_filter, Finset.sum_const, card_lt n m hmn]
      simp
    set v : Fin n → ℂ := fun j => if j.val < m then 1 else 0 with hv
    have e' : ∀ j : Fin n, (((if j.val < m then (1 : ℝ) else 0 : ℝ)) : ℂ) *
        (if j.val < m then (1 : ℂ) else 0) = if j.val < m then (1 : ℂ) else 0 := by
      intro j; by_cases hj : j.val < m <;> simp [hj]
    have hBv : (A.map (fun x : ℝ => (x : ℂ))) *ᵥ v = (m : ℂ) • v := by
      funext i
      simp only [mulVec, dotProduct, map_apply, hA, Pi.smul_apply, smul_eq_mul, hv]
      by_cases hi : i.val < m
      · simp only [hi, true_and, ↓reduceIte, mul_one]
        rw [Finset.sum_congr rfl (fun j _ => e' j), hrowC]
      · simp [hi]
    refine ⟨v, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp [hv, hm0] at this
    · rw [sub_mulVec, hBv]
      funext i
      simp

theorem sol : type_of% @OMA.S_mo_282881.main := by
  intro n k
  exact ⟨fun A h01 hk z hz => part1 n k A h01 hk z hz,
    fun m hm0 hmn hk => part2 n k m hm0 hmn hk⟩

end MO282881

theorem OMA.solution : type_of% @OMA.S_mo_282881.main := MO282881.sol
