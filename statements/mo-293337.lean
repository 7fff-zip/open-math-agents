import Mathlib

namespace OMA.S_mo_293337

/-- The truncated p-adic valuation is the largest exponent up to M whose
power divides the least nonnegative representative. -/
def truncatedPadicVal (p M : ℕ) (x : ZMod (p ^ M)) : Fin (M + 1) :=
  ⟨Nat.findGreatest (fun k => p ^ k ∣ x.val) M, Nat.lt_succ_of_le (Nat.findGreatest_le M)⟩

/-- The unit layers are the fibers of the truncated valuation. Its value is
the ordinary valuation of any integer lift capped at M, and the uncapped
valuations of all lifts attain this value as their minimum.
Here `emultiplicity` takes values in ℕ∞, so the integer zero has value ∞. -/
theorem main : ∀ (p M : ℕ), p.Prime →
    (truncatedPadicVal p M 0).val = M ∧
    (∀ (x : ZMod (p ^ M)) (m : Fin (M + 1)),
      truncatedPadicVal p M x = m ↔
        ∃ u : (ZMod (p ^ M))ˣ, x = (p : ZMod (p ^ M)) ^ m.val * ↑u) ∧
    (∀ y : ℤ, ((truncatedPadicVal p M (y : ZMod (p ^ M))).val : ℕ∞) =
      min (M : ℕ∞) (emultiplicity (p : ℤ) y)) ∧
    (∀ x : ZMod (p ^ M),
      IsLeast {v : ℕ∞ | ∃ y : ℤ, (y : ZMod (p ^ M)) = x ∧ emultiplicity (p : ℤ) y = v}
        ((truncatedPadicVal p M x).val : ℕ∞)) := by
  sorry

end OMA.S_mo_293337
