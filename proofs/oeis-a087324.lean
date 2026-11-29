import OMAStatements.S_oeis_a087324
import Mathlib

/-! The empty signature belongs only to `n = 1`, whose 9's complement `8` has a nonempty signature. -/

open OMA.S_oeis_a087324 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087324.main) := by
  intro h
  obtain ⟨n, ⟨h1, -, h3⟩, hs⟩ := h.2 0 (by simp)
  have : n.primeFactors = ∅ := by simpa [sig] using hs
  obtain rfl : n = 1 := by rw [Nat.primeFactors_eq_empty] at this; omega
  have : sig 8 = 0 := (show comp9 1 = 8 by decide) ▸ h3.symm.trans hs
  simp [sig, Nat.primeFactors_eq_empty] at this
