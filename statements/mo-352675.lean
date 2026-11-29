import Mathlib

/-! MathOverflow 352675. Subset recurrence for all endpoints and all
lengths in the finite strip, including the trivial walk. The initial
available set excludes the origin and each move deletes its destination. -/
namespace OMA.S_mo_352675

abbrev Pt (n : ℕ) := Fin (n+1) × Fin 3

def adj {n : ℕ} (p q : Pt n) : Prop :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val = 1

instance {n : ℕ} : DecidableRel (@adj n) := fun _ _ => inferInstanceAs (Decidable (_ = 1))

def pathCount (n l : ℕ) : ℕ :=
  ∑ w : Fin l → Pt n,
    let path := ((0,0) : Pt n) :: List.ofFn w
    if path.Nodup ∧ path.IsChain adj then 1 else 0

def ways {n : ℕ} : ℕ → Pt n → Finset (Pt n) → ℕ
  | 0, _, _ => 1
  | l+1, p, A => ∑ q ∈ A, if adj p q then ways l q (A.erase q) else 0

theorem main : ∀ n : ℕ,
    (∑ l ∈ Finset.range (3*(n+1)), pathCount n l) =
      ∑ l ∈ Finset.range (3*(n+1)), ways l ((0,0) : Pt n) (Finset.univ.erase (0,0)) := by sorry

end OMA.S_mo_352675
