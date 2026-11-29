import Mathlib

/-!
# A213895: Fixed points of a sequence h(n) defined by the minimum number of 6's in the relation n*[n,6,6,...,6,n] = [x,...,x] between simple continued fractions.

Source: https://oeis.org/A213895
Credit: @xor2k

Comment of A213895 (Art DuPre, Jun 23 2012):
  We conjecture that this sequence contains numbers is analogous to the sequence of prime numbers
  A000057, in the sense that, instead of referring to the Fibonacci sequences (sequences satisfying
  f(n) = f(n-1) + f(n-2) with arbitrary positive integer values for f(1) and f(2)) it refers to the
  generalized Fibonacci sequences satisfying f(n) = 6*f(n-1) + f(n-2), A005668, A015451, A179237, etc.
  This would mean that a prime is in the sequence if and only if it divides some term in each of the
  sequences satisfying f(n) = 6*f(n-1) + f(n-2).

Reading: A000057 is the sequence of primes dividing all Fibonacci sequences; the analogue claimed here is
that this sequence consists of the primes dividing some term of every sequence with
f(n) = 6 f(n-1) + f(n-2). The garbled phrase (this sequence contains numbers is analogous to the sequence
of prime numbers A000057) is read as including that the terms are primes, as in the parallel
conjecture of A213891. Formalized as one conjunction: (1) every term is prime; (2) a prime is a term if
and only if it divides some term of every such sequence. Nothing else of the row is left out.

Conventions:
* `cfList a b` is the simple continued fraction of a/b produced by the Euclidean algorithm
  (quotients a / b, then recursively for b and a % b). For a positive rational in lowest
  terms this is the canonical expansion (last quotient > 1 unless there is only one),
  the convention of Mathematica ContinuedFraction and PARI contfrac used in the programs of the
  entry. The expansion of a positive rational x is `cfList x.num.toNat x.den`.
* `cfValue [a0, a1, ..., ak]` is the value a0 + 1/(a1 + 1/(... + 1/ak)) in ℚ.
* `cond n m`: with m sixes, the canonical continued fraction of n * [n, 6, ..., 6, n] has equal first
  and last quotients. h(n) = A262216(n) (offset 2) is the least m ≥ 1 with `cond n m`
  (as in the programs, which start with one 6); `sInf` of an empty set is 0.
* `IsTerm n`: n is a fixed point of h, i.e. n ≥ 2 (the offset of h) and A262216(n) = n.
  These are the terms of A213895.
* The sequences of the conjecture: f : ℕ → ℕ with arbitrary positive integer values f(1), f(2)
  (as stated in the comment) and f(n) = 6 f(n-1) + f(n-2) for n ≥ 3, written
  f(i+2) = 6 f(i+1) + f(i) for i ≥ 1; f(0) plays no role. Dividing some term means p ∣ f(i)
  for some i ≥ 1.

Numerical check: a Python copy of these definitions gives h(n) = 1, 1, 3, 4, 1, 7, 7, 5, 9, 11, 3, 5,
7, 9, 15, 8, 5, 3, 19, 7 for n = 2..21; compared with DATA of A262216: identical for all 78 terms.
The fixed points n ≤ 199 computed directly from `cond` are 7, 11, 23, 47, 127, 139, and the fixed
points n ≤ 1459 computed through the equivalent rank criterion (least j ≥ 1 with n ∣ U(j),
U(j+2) = 6 U(j+1) + U(j), equal to n+1) are identical with all 41 DATA terms of A213895 (7, ..., 1459).
-/

namespace OMA.S_oeis_a213895

/-- The simple continued fraction of a/b by the Euclidean algorithm. -/
def cfList (a b : ℕ) : List ℕ :=
  if h : b = 0 then [] else (a / b) :: cfList b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The value of a finite simple continued fraction [a0; a1, ..., ak]. -/
def cfValue : List ℕ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: l => a + 1 / cfValue (b :: l)

/-- With m sixes, the canonical continued fraction of n * [n, 6, ..., 6, n] starts and ends
with the same quotient. -/
def cond (n m : ℕ) : Prop :=
  let x : ℚ := (n : ℚ) * cfValue ([n] ++ List.replicate m 6 ++ [n])
  let c := cfList x.num.toNat x.den
  c.head? = c.getLast?

/-- A262216 (offset 2): the minimum number of 6's. -/
noncomputable def A262216 (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ cond n m}

/-- n is a term of A213895: a fixed point of A262216. -/
def IsTerm (n : ℕ) : Prop := 2 ≤ n ∧ A262216 n = n

/-- DuPre's conjecture: the terms are the primes dividing some term of every sequence with
positive f(1), f(2) and f(n) = 6 f(n-1) + f(n-2) (the analogue of A000057). -/
theorem main :
    (∀ n : ℕ, IsTerm n → n.Prime) ∧
    (∀ p : ℕ, p.Prime → (IsTerm p ↔ ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 →
      (∀ i : ℕ, 1 ≤ i → f (i + 2) = 6 * f (i + 1) + f i) → ∃ i : ℕ, 1 ≤ i ∧ p ∣ f i)) := by
  sorry

end OMA.S_oeis_a213895
