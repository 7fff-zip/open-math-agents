import Mathlib

namespace OMA.S_oeis_a045999

/-- Read a word right to left, with an open run of symbol d and parity odd.
The pair written in this orientation is the symbol followed by the parity. -/
def scanRuns (d odd : Bool) : List Bool → List Bool
  | [] => [d,odd]
  | c::cs =>
    if c=d then scanRuns d (!odd) cs
    else d::odd::scanRuns c true cs

def describe (w : List Bool) : List Bool :=
  match w.reverse with
  | [] => []
  | d::cs => (scanRuns d true cs).reverse

/-- Ordinary left-to-right binary words, with zero digits retained at both ends. -/
def word : ℕ → List Bool
  | 0 => [true]
  | t+1 => describe (word t)

noncomputable def duration (m : ℕ) : ℕ := by
  classical
  exact if m=1 then 2 else if Even m then 1 else
    if 3 ∣ m+1 ∧ ∃ a : ℕ, (m+1)/3=2^a then 3+(m+1)/3 else 3

/-- The initial singleton and the precise consecutive intervals for every later length.
The block-start parameter is zero-based among the words following the initial 1. -/
theorem main :
    (word 0).length = 1 ∧
    Monotone (fun t : ℕ => (word (t+1)).length) ∧
    (∀ t : ℕ, ∃ m : ℕ, 0 < m ∧ (word (t+1)).length = 2*m) ∧
    (∀ m : ℕ, 0 < m → ∃ start : ℕ, ∀ t : ℕ,
      (word (t+1)).length = 2*m ↔ start ≤ t ∧ t < start + duration m) := by
  sorry

end OMA.S_oeis_a045999

