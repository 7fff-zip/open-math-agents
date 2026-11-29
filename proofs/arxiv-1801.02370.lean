import OMAStatements.S_arxiv_1801_02370
import Mathlib

-- Proof of the statement in #71816: above every natural number there is a prime (Euclid).
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02370.main := fun n =>
  let ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  ⟨p, hpp, by omega⟩
