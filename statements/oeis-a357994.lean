import Mathlib

/-!
# OEIS A357994: permutation conjecture

Source: https://oeis.org/A357994

Credit: @max-otc

Claim: the sequence is a permutation of the positive integers, and the primes appear in their natural (increasing) order.
Conventions: offset 1, a(1)=1, a(2)=2. The list of earlier terms is kept most recent first.
Not stated here: the remark that the primes are the slowest numbers to appear (as in A352187), which is vague.
-/

namespace OMA.S_oeis_a357994

/-- Least multiple of `p` not in the list `l`. A search over the first `l.length + 1` multiples
always finds one. -/
def firstNew (p : ℕ) (l : List ℕ) : ℕ :=
  (((List.range (l.length + 1)).map (fun k => p * (k + 1))).find? (fun m => decide (m ∉ l))).getD 0

/-- Next term, given the earlier terms with the latest first (`x = a(n-1)`, `y = a(n-2)`).
If some prime divisor of `x` does not divide `y`, take the max over such primes `p` of the
least unused multiple of `p`. Otherwise take the least unused multiple of the squarefree
kernel of `x`. -/
def nxt (l : List ℕ) : ℕ :=
  match l with
  | x :: y :: _ =>
    let cands := (List.range (x + 1)).filter (fun p => decide (p.Prime ∧ p ∣ x ∧ ¬ p ∣ y))
    if cands.isEmpty then firstNew (x.primeFactors.prod id) l
    else (cands.map (fun p => firstNew p l)).foldr max 0
  | _ => 0

/-- `seqList k` holds the terms a(1..k+2), latest first. -/
def seqList : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => nxt (seqList k) :: seqList k

/-- The sequence A357994 with offset 1 (a 0 is a dummy value 0). -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 0 then 0 else (seqList (n - 2)).headD 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = p → a j = q → i < j := by
  sorry

end OMA.S_oeis_a357994
