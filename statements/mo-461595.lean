import Mathlib

/-!
A positive modulus is iteratively Kummer over q exactly when it divides a
positive multiple N coprime to q satisfying the single congruence q^N = 1 mod N.
Source: https://mathoverflow.net/q/461595
-/

namespace OMA.S_mo_461595

inductive IK (q : ℕ) : ℕ → Prop where
  | one : IK q 1
  | step {m : ℕ} : 1 < m → q.Coprime m → IK q (orderOf (q : ZMod m)) → IK q m

theorem main : ∀ q m : ℕ, 0 < q → 0 < m → (IK q m ↔
    ∃ N : ℕ, 0 < N ∧ m ∣ N ∧ q.Coprime N ∧ Nat.ModEq N (q^N) 1) := by sorry

end OMA.S_mo_461595
