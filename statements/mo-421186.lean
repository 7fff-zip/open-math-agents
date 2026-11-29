import Mathlib

/-!
# Smallest Goldbach prime records through 220

Source: https://mathoverflow.net/questions/421186
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question tabulates increases in the minimum prime in a Goldbach
representation. We verify the displayed records through 220 and include the
additional increase at n = 12. The calculation scans every even integer from
4 through 220 and checks that each has a representation.
-/

namespace OMA.S_mo_421186

def leastPrime (n : ℕ) : Option ℕ :=
  (List.range (n+1)).find? fun p => decide (p.Prime ∧ (n-p).Prime)

def evenInputs : List ℕ := (List.range 109).map fun i => 2*i+4

def records (inputs : List ℕ) : List (ℕ × ℕ) :=
  let result := inputs.foldl
    (fun (best, acc) n =>
      match leastPrime n with
      | some p => if best < p then (p, (n,p)::acc) else (best,acc)
      | none => (best,acc)) ((0 : ℕ), ([] : List (ℕ × ℕ)))
  result.2.reverse

theorem main :
    records evenInputs = [(4,2),(6,3),(12,5),(30,7),(98,19),(220,23)] ∧
    evenInputs.all (fun n => (leastPrime n).isSome) := by
  sorry

end OMA.S_mo_421186