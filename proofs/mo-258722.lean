import OMAStatements.S_mo_258722
import Mathlib

/-!
`min a b = #{i : 1 ≤ i ≤ a, i ≤ b}`, so `Σ_b min(a, b) = Σ_{1 ≤ i ≤ a} μ'_i` (induction on the
parts of `μ`). Summing over the parts `a ≤ r` of `λ` (induction on the parts of `λ`), the
indicator `[i ≤ a]` turns `Σ_{1 ≤ i ≤ a}` into `Σ_{1 ≤ i ≤ r}` and collects `λ'_i`.
-/

namespace OMA.MO258722Proof

theorem count_le_min (a b : ℕ) :
    ((Finset.Icc 1 a).filter (fun i => i ≤ b)).card = min a b := by
  have : (Finset.Icc 1 a).filter (fun i => i ≤ b) = Finset.Icc 1 (min a b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  omega

theorem inner (a : ℕ) (B : Multiset ℕ) :
    (B.map (fun b => min a b)).sum =
      ∑ i ∈ Finset.Icc 1 a, (B.filter (fun b => i ≤ b)).card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    have h1 : ∀ i, (Multiset.filter (fun b => i ≤ b) (b ::ₘ B)).card =
        (if i ≤ b then 1 else 0) + (B.filter (fun b => i ≤ b)).card := by
      intro i
      by_cases h : i ≤ b
      · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, if_pos h]
        exact Nat.add_comm _ _
      · rw [Multiset.filter_cons_of_neg _ h, if_neg h]
        exact (Nat.zero_add _).symm
    simp only [Multiset.map_cons, Multiset.sum_cons, h1, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_boole, count_le_min]
    simp

theorem outer (N : ℕ) (B : Multiset ℕ) : ∀ A : Multiset ℕ, (∀ a ∈ A, a ≤ N) →
    (A.map (fun a => (B.map (fun b => min a b)).sum)).sum =
      ∑ i ∈ Finset.Icc 1 N,
        (A.filter (fun a => i ≤ a)).card * (B.filter (fun b => i ≤ b)).card := by
  intro A
  induction A using Multiset.induction_on with
  | empty => intro _; simp
  | cons a A ih =>
    intro hA
    have haN : a ≤ N := hA a (Multiset.mem_cons_self a A)
    have hA' : ∀ x ∈ A, x ≤ N := fun x hx => hA x (Multiset.mem_cons_of_mem hx)
    have h1 : ∀ i, (Multiset.filter (fun a => i ≤ a) (a ::ₘ A)).card =
        (if i ≤ a then 1 else 0) + (A.filter (fun a => i ≤ a)).card := by
      intro i
      by_cases h : i ≤ a
      · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, if_pos h]
        exact Nat.add_comm _ _
      · rw [Multiset.filter_cons_of_neg _ h, if_neg h]
        exact (Nat.zero_add _).symm
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih hA', inner]
    simp only [h1, add_mul, Finset.sum_add_distrib]
    congr 1
    have h2 : ∀ i, (if i ≤ a then 1 else 0) * (B.filter (fun b => i ≤ b)).card =
        if i ≤ a then (B.filter (fun b => i ≤ b)).card else 0 := by
      intro i
      split_ifs <;> simp
    simp only [h2]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega

end OMA.MO258722Proof

open OMA.MO258722Proof in
theorem OMA.solution : type_of% @OMA.S_mo_258722.main := by
  intro r s l m
  apply outer r m.parts l.parts
  intro a ha
  rw [← l.parts_sum]
  exact Multiset.le_sum_of_mem ha
