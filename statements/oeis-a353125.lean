import Mathlib

/-!
# OEIS A353125: conjecture on multiplicities versus prime partitions

Source: https://oeis.org/A353125

Credit: @max-otc

Sequence: a(1)=2. If a(n) is novel (not among a(1..n-1)), a(n+1)=sopfr(a(n)) (sum of prime factors with multiplicity); otherwise a(n+1)=k*a(n), where k is the number of j in 1..n with a(j)=a(n).
Claim: let M(m) be the number of indices n ≥ 1 with a(n)=m, and let A000607(m) be the number of partitions of m into prime parts. For composite m in {6,9,15,25,35,49,77,121,143,169}, M(m) = A000607(m); for every other composite m, M(m) > A000607(m).
Conventions: offset 1; M is the Set.encard of the index set, in ℕ∞; composite means 1 < m and m not prime.
-/

namespace OMA.S_oeis_a353125

/-- One step on the reversed history list (head is the latest term). -/
def step (l : List ℕ) : List ℕ :=
  match l with
  | [] => [2]
  | x :: t => (if x ∈ t then l.count x * x else x.primeFactorsList.sum) :: l

/-- Reversed list of the first n+1 terms. -/
def terms (n : ℕ) : List ℕ := Nat.rec [2] (fun _ l => step l) n

/-- The sequence a(n), n ≥ 1. -/
def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- A000607: number of partitions of n into prime parts. -/
def A000607 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ i ∈ p.parts, i.Prime)).card

/-- Multiplicity of m in the sequence. -/
noncomputable def M (m : ℕ) : ℕ∞ := {n : ℕ | 1 ≤ n ∧ a n = m}.encard

theorem main : ∀ m : ℕ, 1 < m → ¬ m.Prime →
    (m ∈ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m = (A000607 m : ℕ∞)) ∧
    (m ∉ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m > (A000607 m : ℕ∞)) := by
  sorry

end OMA.S_oeis_a353125
