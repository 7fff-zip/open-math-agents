import OMAStatements.S_mo_352675
import Mathlib

open OMA.S_mo_352675

private def good {n : ℕ} (A : Finset (Pt n)) (p : Pt n) (w : List (Pt n)) : Prop :=
  w.Nodup ∧ (∀ x ∈ w, x ∈ A) ∧ (p::w).IsChain adj

private lemma goodCons {n : ℕ} (A : Finset (Pt n)) (p q : Pt n) (w : List (Pt n)) :
    good A p (q::w) ↔ q ∈ A ∧ adj p q ∧ good (A.erase q) q w := by
  simp only [good, List.nodup_cons, List.forall_mem_cons, List.isChain_cons_cons,
    Finset.mem_erase]
  grind

private lemma count {n : ℕ} (l : ℕ) (p : Pt n) (A : Finset (Pt n)) : by
    classical
    exact (∑ w : Fin l → Pt n, if good A p (List.ofFn w) then 1 else 0) = ways l p A := by
  classical
  induction l generalizing p A with
  | zero => simp [good,ways]
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l+1) => Pt n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, goodCons]
    rw [ways]
    have e : (∑ q ∈ A, if adj p q then ways l q (A.erase q) else 0) =
        ∑ q : Pt n, if q ∈ A then (if adj p q then ways l q (A.erase q) else 0) else 0 := by
      simp [← Finset.sum_filter]
    rw [e]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q ∈ A <;> by_cases h : adj p q <;> simp [hq,h,ih]

theorem OMA.solution : type_of% @OMA.S_mo_352675.main := by
  intro n
  apply Finset.sum_congr rfl
  intro l _
  classical
  rw [← count]
  unfold pathCount
  apply Finset.sum_congr rfl
  intro w _
  simp only [List.nodup_cons, good, Finset.mem_erase, Finset.mem_univ, and_true]
  grind
