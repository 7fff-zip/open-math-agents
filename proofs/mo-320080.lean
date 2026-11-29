import OMAStatements.S_mo_320080
import Mathlib

namespace OMA.P_mo_320080
open OMA.S_mo_320080

def e (m : ℕ) : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 else 0

def T (m : ℕ) : Tensor4 (m + 2) := fun i j k l => e m i * e m j * e m k * e m l

lemma e_mul_self (m : ℕ) (i : Fin (m + 2)) : e m i * e m i = e m i := by
  unfold e; split_ifs <;> simp

lemma sum_e (m : ℕ) : ∑ i, e m i = 1 := by
  simp [e]

lemma key (m : ℕ) (i j k l : Fin (m + 2)) :
    ∑ a, ∑ b, T m i j a b * T m a b k l = T m i j k l := by
  have h : ∀ a b, T m i j a b * T m a b k l = T m i j k l * (e m a * e m a) * (e m b * e m b) := by
    intro a b; unfold T; ring
  simp only [h, e_mul_self, ← Finset.mul_sum, sum_e, mul_one]

lemma quartic_eq (m : ℕ) (x : Fin (m + 2) → ℝ) : quartic (T m) x = x 0 ^ 4 := by
  have h : ∀ i j k l, T m i j k l * x i * x j * x k * x l =
      (e m i * x i) * (e m j * x j) * (e m k * x k) * (e m l * x l) := by
    intro i j k l; unfold T; ring
  unfold quartic
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]
  simp [e]
  ring

end OMA.P_mo_320080

open OMA.P_mo_320080 in
theorem OMA.solution : type_of% @OMA.S_mo_320080.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨T m, 3, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l
    refine ⟨?_, ?_, ?_⟩ <;> (unfold T; ring)
  · intro h
    have := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
    simp [T, e] at this
  · intro i j k l
    rw [key, key, key]
    unfold T; ring
  · intro x
    rw [quartic_eq]
    positivity
  · refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
    · rw [quartic_eq]
      simp
