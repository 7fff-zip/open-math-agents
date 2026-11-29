import OMAStatements.S_mo_481268
import Mathlib

-- Problem: MathOverflow 481268 (disproof: no such A and f exist)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Suppose every integer z is uniquely a + t^2 with a ∈ A, t ≥ f(a). Fix a1 ∈ A and let z lie
far below a1, represented as a2 + s^2, and put d = a1 - a2 > 0. If d = 2k + 1 then
a2 + (k+1)^2 = a1 + k^2, and if d = 4k then a2 + (k+1)^2 = a1 + (k-1)^2; for z low enough both
exponents are admissible, so some integer would have two representations. Hence a1 - a2 ≡ 2
(mod 4) for every representative a2 of every z far below a1. Applying this to a1, to such an a2,
and to a representative a3 of a point far below a2 gives a1 - a2 ≡ a2 - a3 ≡ a1 - a3 ≡ 2
(mod 4), which is impossible. -/

namespace MO481268Disproof

theorem key (A : Set ℤ) (f : ℤ → ℕ)
    (hu : ∀ z : ℤ, ∃! r : ℤ × ℕ, r.1 ∈ A ∧ f r.1 ≤ r.2 ∧ z = r.1 + (r.2 : ℤ) ^ 2)
    (a1 : ℤ) (h1 : a1 ∈ A) (a2 : ℤ) (s2 : ℕ) (h2 : a2 ∈ A) (hs2 : f a2 ≤ s2)
    (hz : a2 + (s2 : ℤ) ^ 2 ≤ a1 - 4 * (f a1 : ℤ) - 4) : (a1 - a2) % 4 = 2 := by
  have hf1 : (0 : ℤ) ≤ (f a1 : ℤ) := by positivity
  have hs2' : (f a2 : ℤ) ≤ (s2 : ℤ) := by exact_mod_cast hs2
  have hsq0 : (0 : ℤ) ≤ (s2 : ℤ) ^ 2 := by positivity
  have hδge : (s2 : ℤ) ^ 2 + 4 * (f a1 : ℤ) + 4 ≤ a1 - a2 := by linarith
  have hδpos : 0 < a1 - a2 := by linarith
  have hsq1 : (0 : ℤ) ≤ ((s2 : ℤ) - 1) ^ 2 := sq_nonneg _
  have hsq2 : (0 : ℤ) ≤ ((s2 : ℤ) - 2) ^ 2 := sq_nonneg _
  have coll : ∀ t t' : ℕ, f a2 ≤ t → f a1 ≤ t' → a2 + (t : ℤ) ^ 2 = a1 + (t' : ℤ) ^ 2 → False := by
    intro t t' ht ht' he
    obtain ⟨r, _, huniq⟩ := hu (a2 + (t : ℤ) ^ 2)
    have e1 := huniq (a2, t) ⟨h2, ht, rfl⟩
    have e2 := huniq (a1, t') ⟨h1, ht', he⟩
    have e3 : (a2, t) = (a1, t') := e1.trans e2.symm
    have h12 : a2 = a1 := congrArg Prod.fst e3
    linarith
  rcases (by omega : (a1 - a2) % 2 = 1 ∨ (a1 - a2) % 4 = 0 ∨ (a1 - a2) % 4 = 2) with hodd | h0 | h2'
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k : ℕ, a1 - a2 = 2 * (k : ℤ) + 1 :=
      ⟨((a1 - a2 - 1) / 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    have hA : (s2 : ℤ) ≤ (k : ℤ) + 1 := by nlinarith
    have hB : (f a1 : ℤ) ≤ (k : ℤ) := by nlinarith
    refine coll (k + 1) k (by omega) (by omega) ?_
    push_cast
    linear_combination (-1 : ℤ) * hk
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k : ℕ, a1 - a2 = 4 * (k : ℤ) :=
      ⟨((a1 - a2) / 4).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    have hk1 : 1 ≤ k := by omega
    have hA : (s2 : ℤ) ≤ (k : ℤ) + 1 := by nlinarith
    have hB : (f a1 : ℤ) ≤ (k : ℤ) - 1 := by nlinarith
    refine coll (k + 1) (k - 1) (by omega) (by omega) ?_
    rw [Nat.cast_sub hk1]
    push_cast
    linear_combination (-1 : ℤ) * hk
  · exact h2'

end MO481268Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481268.main) := by
  rintro ⟨A, f, -, hu⟩
  obtain ⟨⟨a1, s1⟩, ⟨ha1, -, -⟩, -⟩ := hu 0
  obtain ⟨⟨a2, s2⟩, ⟨ha2, hs2, he2⟩, -⟩ := hu (a1 - 4 * (f a1 : ℤ) - 4)
  dsimp only at ha1 ha2 hs2 he2
  have k12 := MO481268Disproof.key A f hu a1 ha1 a2 s2 ha2 hs2 (by linarith)
  obtain ⟨⟨a3, s3⟩, ⟨ha3, hs3, he3⟩, -⟩ := hu (a2 - 4 * (f a2 : ℤ) - 4)
  dsimp only at ha3 hs3 he3
  have k23 := MO481268Disproof.key A f hu a2 ha2 a3 s3 ha3 hs3 (by linarith)
  have p1 : (0 : ℤ) ≤ (s2 : ℤ) ^ 2 := by positivity
  have p2 : (0 : ℤ) ≤ (f a2 : ℤ) := by positivity
  have k13 := MO481268Disproof.key A f hu a1 ha1 a3 s3 ha3 hs3 (by linarith)
  omega
