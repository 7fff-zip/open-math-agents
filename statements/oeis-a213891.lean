import Mathlib

/-!
# A213891: Fixed points of the sequence A262212 defined by the minimum number of 2's in the relation n*[n,2,2,...,2,n] = [x,...,x] between simple continued fractions.

Source: https://oeis.org/A213891
Credit: @xor2k

Comment of A213891 (Art DuPre, Jun 23 2012):
  These primes arise by first looking at the sequence h(n), whose n-th term is the minimum number
  of twos in [n,2,2,....,2,n], so that the continued fraction of n times the fraction corresponding
  to the above quotients has its first and last term equal. Next we construct the sequence of fixed
  points where h(n)=n. This sequence consists of prime numbers (conjecture). We conjecture that this
  sequence of prime numbers is analogous to A000057, in the sense that, instead of referring to the
  Fibonacci sequences it refers to the generalized Fibonacci sequences satisfying
  f(n)=2*f(n-1)+f(n-2). This would mean that a prime is in this sequence here if and only if it
  divides some term in each of the sequences satisfying f(n)=2*f(n-1)+f(n-2).

Both conjectures of this comment are formalized, as one conjunction: (1) every term is prime;
(2) a prime is a term if and only if it divides some term of every sequence with
f(n) = 2 f(n-1) + f(n-2). Nothing else of the row is left out (the later comments of
M. Jeremie Lafitte (Levitas), Aug 09 2026, are remarks on this conjecture, not further claims).

Conventions:
* `cfList a b` is the simple continued fraction of a/b produced by the Euclidean algorithm
  (quotients a / b, then recursively for b and a % b). For a positive rational in lowest
  terms this is the canonical expansion (last quotient > 1 unless there is only one),
  the convention of Maple numtheory[cfrac], Mathematica ContinuedFraction and PARI contfrac used
  in the programs of the entry. The expansion of a positive rational x is `cfList x.num.toNat x.den`.
* `cfValue [a0, a1, ..., ak]` is the value a0 + 1/(a1 + 1/(... + 1/ak)) in ℚ.
* `cond n m`: with m twos, the canonical continued fraction of n * [n, 2, ..., 2, n] has equal first
  and last quotients. A262212(n) (offset 2) is the least m ≥ 1 with `cond n m`
  (as in the programs, which start with one 2); `sInf` of an empty set is 0.
* `IsTerm n`: n is a fixed point of A262212, i.e. n ≥ 2 (the offset of A262212) and A262212(n) = n.
  These are the terms of A213891.
* The sequences of the conjecture: f : ℕ → ℕ with arbitrary positive integer values f(1), f(2)
  (as in the definition of A000057, and as spelled out in the sibling entry A213895) and
  f(n) = 2 f(n-1) + f(n-2) for n ≥ 3, written f(i+2) = 2 f(i+1) + f(i) for i ≥ 1;
  f(0) plays no role. Dividing some term means p ∣ f(i) for some i ≥ 1.

Numerical check: a Python copy of these definitions gives A262212(n) = 1, 3, 3, 2, 3, 5, 7, 11, 5, 11,
3, 6, 5, 11, 15, 7, 11, 19, 11, 11 for n = 2..21; compared with DATA of A262212: identical for all 95
terms. The fixed points n ≤ 199 computed directly from `cond` are 3, 11, 19, 43, 67, 83, 107, 131, 139,
163, and the fixed points n ≤ 1307 computed through the equivalent rank criterion (least j ≥ 1 with
n ∣ P(j), P = A000129, equal to n+1) are identical with all 42 DATA terms of A213891 (3, ..., 1307).
-/

namespace OMA.S_oeis_a213891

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

/-- With m twos, the canonical continued fraction of n * [n, 2, ..., 2, n] starts and ends
with the same quotient. -/
def cond (n m : ℕ) : Prop :=
  let x : ℚ := (n : ℚ) * cfValue ([n] ++ List.replicate m 2 ++ [n])
  let c := cfList x.num.toNat x.den
  c.head? = c.getLast?

/-- A262212 (offset 2): the minimum number of 2's. -/
noncomputable def A262212 (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ cond n m}

/-- n is a term of A213891: a fixed point of A262212. -/
def IsTerm (n : ℕ) : Prop := 2 ≤ n ∧ A262212 n = n

/-- DuPre's conjectures: the terms are primes, and a prime is a term if and only if it divides
some term of every sequence with positive f(1), f(2) and f(n) = 2 f(n-1) + f(n-2). -/
theorem main :
    (∀ n : ℕ, IsTerm n → n.Prime) ∧
    (∀ p : ℕ, p.Prime → (IsTerm p ↔ ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 →
      (∀ i : ℕ, 1 ≤ i → f (i + 2) = 2 * f (i + 1) + f i) → ∃ i : ℕ, 1 ≤ i ∧ p ∣ f i)) := by
  sorry

end OMA.S_oeis_a213891
