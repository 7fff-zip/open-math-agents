import OMAStatements.S_oeis_a038348
import Mathlib

namespace OMA.S_oeis_a038348

lemma scalar_pos (j : ℕ) : 0 < scalar j := by
  unfold scalar
  split_ifs
  · apply div_pos
    · have h : 0 ≤ ∑' m : ℕ, (((m:ℝ)+2)^j)⁻¹ := by
        apply tsum_nonneg
        intro m
        positivity
      linarith
    · positivity
  · norm_num

lemma contribution_pos {n : ℕ} (p : Nat.Partition n) : 0 < contribution p := by
  unfold contribution
  apply div_pos
  · apply mul_pos
    · exact_mod_cast Nat.factorial_pos n
    · apply Multiset.prod_pos
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      exact div_pos (scalar_pos j) (by exact_mod_cast p.parts_pos hj)
  · apply Finset.prod_pos
    intro j hj
    exact_mod_cast Nat.factorial_pos (p.parts.count j)

lemma atoms_sum (j : ℕ) : (atoms j).sum = j := by
  unfold atoms
  split_ifs with h
  · simp only [Multiset.sum_replicate, nsmul_eq_mul]
    change (j / 2) * 2 = j
    omega
  · simp

lemma collect_sum (m : Multiset ℕ) : (collect m).sum = m.sum := by
  induction m using Multiset.induction with
  | empty => simp [collect]
  | @cons a m ih =>
    simp only [collect, Multiset.cons_bind, Multiset.sum_add, Multiset.sum_cons, atoms_sum] at *
    rw [ih]

lemma collect_allowed (m : Multiset ℕ) {j : ℕ} (h : j ∈ collect m) :
    j = 2 ∨ j % 2 = 1 := by
  obtain ⟨x, hx, hj⟩ := Multiset.mem_bind.mp h
  unfold atoms at hj
  split_ifs at hj with he
  · simp only [Multiset.mem_replicate] at hj
    exact Or.inl hj.2
  · simp only [Multiset.mem_singleton] at hj
    subst j
    omega

lemma collect_fixed (m : Multiset ℕ) (h : ∀ j ∈ m, j = 2 ∨ j % 2 = 1) :
    collect m = m := by
  induction m using Multiset.induction with
  | empty => simp [collect]
  | @cons a m ih =>
    have ha := h a (Multiset.mem_cons_self a m)
    have hm : ∀ j ∈ m, j = 2 ∨ j % 2 = 1 := by
      intro j hj
      exact h j (Multiset.mem_cons_of_mem hj)
    simp only [collect, Multiset.cons_bind]
    have hatom : atoms a = {a} := by
      rcases ha with rfl | ha
      · decide
      · simp [atoms, show ¬ a % 2 = 0 by omega]
    rw [hatom]
    simpa [collect] using congrArg (fun x => ({a} : Multiset ℕ) + x) (ih hm)

lemma coefficient_ne {n : ℕ} (p : Nat.Partition n) : coefficient n (collect p.parts) ≠ 0 := by
  classical
  unfold coefficient
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro q hq
    split_ifs
    · exact le_of_lt (contribution_pos q)
    · exact le_refl _
  · exact ⟨p, Finset.mem_univ _, by simp [contribution_pos]⟩

lemma terms_eq (n : ℕ) : terms n = (Finset.univ : Finset (Nat.Partition n)).image (fun p => collect p.parts) := by
  classical
  ext m
  simp only [terms, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact And.left
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p, rfl⟩, coefficient_ne p⟩

end OMA.S_oeis_a038348

open OMA.S_oeis_a038348

theorem OMA.solution : type_of% @OMA.S_oeis_a038348.main := by
  classical
  intro n
  rw [terms_eq]
  unfold a
  symm
  apply Finset.card_bij (fun p _ => p.parts)
  · intro p hp
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, collect_fixed p.parts hp⟩
  · intro p hp q hq h
    exact Nat.Partition.ext h
  · intro m hm
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
    let p : Nat.Partition n := ⟨collect q.parts, by
      intro j hj
      have h := collect_allowed q.parts hj
      omega, by rw [collect_sum, q.parts_sum]⟩
    refine ⟨p, ?_, rfl⟩
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    exact collect_allowed q.parts hj