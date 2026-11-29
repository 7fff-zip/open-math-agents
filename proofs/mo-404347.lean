import OMAStatements.S_mo_404347
import Mathlib

private theorem liftEntry (n : ℕ) (K : ℕ → Type) (t : ∀ i, K (i+1) → K i)
    (ht : ∀ i, Function.Surjective (t i)) (u : K n) :
    ∃ a : ∀ i, K i, (∀ i, t i (a (i+1)) = a i) ∧ a n = u := by
  induction n generalizing K with
  | zero =>
    let a : ∀ i, K i := Nat.rec u (fun i x ↦ (ht i x).choose)
    exact ⟨a, fun i ↦ (ht i (a i)).choose_spec, rfl⟩
  | succ n ih =>
    obtain ⟨b,hb,hu⟩ := ih (fun i ↦ K (i+1)) (fun i ↦ t (i+1)) (fun i ↦ ht (i+1)) u
    let a : ∀ i, K i
      | 0 => t 0 (b 0)
      | i+1 => b i
    exact ⟨a, fun | 0 => rfl | i+1 => hb i, hu⟩

theorem OMA.solution : type_of% @OMA.S_mo_404347.main := by
  intro K fields algebras finite separable n α π
  have h (u : K n) := liftEntry n K (fun i ↦ Algebra.trace (K i) (K (i+1)))
    (fun i ↦ Algebra.trace_surjective (K i) (K (i+1))) u
  exact ⟨h α, fun k ↦ h (π^k * α)⟩
