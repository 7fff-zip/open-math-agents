import Mathlib

/-!
# The ordered tree of Platt's A165565

This is the threefold nested recurrence at every positive lag k=d+1.
The OEIS sequence is d=2. Indices are children and their sequence values
are parents. The formulas list every edge, its multiplicity and the crossing
set of each off-center strand in the numerical order of both endpoint rows.
Deleting fixed-point loops gives the rooted tree above k with its explicit
initial layers.

Daniel Platt, https://oeis.org/A165565 . Unit-lag comparator:
https://oeis.org/A005374 .
-/

namespace OMA.S_oeis_a165565

/-- The second argument is the input. The lag is d+1. Each recursive call
returns a value bounded by its input, so all three nested calls decrease. -/
def bounded (d n : ℕ) : {v : ℕ // v ≤ n} :=
  if _h : n < d+1 then ⟨0, Nat.zero_le _⟩ else
    let x := bounded d (n-(d+1))
    let y := bounded d x.val
    let z := bounded d y.val
    ⟨n-z.val, Nat.sub_le _ _⟩
termination_by n
decreasing_by
  all_goals
    have small : n-(d+1)<n := by omega
    first | exact small | exact x.property.trans_lt small | exact y.property.trans_lt (x.property.trans_lt small)

def seq (d n : ℕ) := (bounded d n).val

/-- Hofstadter's ordinary (unit-lag) H function. -/
def F := seq 0

/-- A strict backward unit increment, with the convention that zero is not rising. -/
def Rising (f : ℕ → ℕ) (x : ℕ) := f (x-1)<f x

def upper (f : ℕ → ℕ) (m : ℕ) := m+f (f m)
def lower (f : ℕ → ℕ) (m : ℕ) := upper f (m-1)+1

def Branching (f : ℕ → ℕ) (m : ℕ) := Rising f m ∧ Rising f (f m)

def delta (q : ℕ) := F q-F (q-1)

/-- Two edges cross when their two endpoint orders are opposite. -/
def Crosses (f : ℕ → ℕ) (i j : ℕ) :=
  (i < j ∧ f j < f i) ∨ (j < i ∧ f i < f j)

open scoped Classical

/-- Complete ordered child lists and crossing counts. The value k is the
lag d+1. A D vertex is k*m at a branching quotient. Its r-th adjacent
C strand is k*m+r, for 0 < r < k, whenever m branches. -/
structure Diagram (d : ℕ) : Prop where
  initial : ∀ i, seq d i=0 ↔ i < d+1
  range_eq : ∀ v, (∃ i,seq d i=v) ↔ v=0 ∨ d+1 ≤ v
  fixed_seeds : ∀ i, d+1 ≤ i → i < 2*(d+1) → seq d i=i
  descending : ∀ i, 2*(d+1) ≤ i → seq d i < i
  connected : ∀ i, 2*(d+1) ≤ i → ∃ t : ℕ, (seq d)^[t] i=d+1
  dilation_eq : ∀ q r, r < d+1 → seq d ((d+1)*q+r)=(d+1)*F q+r*delta q
  child_list : ∀ m r i, 0 < m → r < d+1 →
    (seq d i=(d+1)*m+r ↔ i=(d+1)*lower F m+r ∨
      r=0 ∧ Branching F m ∧ ∃ s < d+1, i=(d+1)*(lower F m+1)+s)
  child_count : ∀ m r, 0 < m → r < d+1 →
    {i | seq d i=(d+1)*m+r}.ncard = (if r=0 ∧ Branching F m then d+2 else 1)
  crossings : ∀ m r j, 0 < m → 0 < r → r < d+1 →
    (Crosses (seq d) ((d+1)*lower F m+r) j ↔
      Branching F m ∧ ∃ s < d+1, j=(d+1)*(lower F m+1)+s)
  crossing_count : ∀ m r, 0 < m → 0 < r → r < d+1 →
    {j | Crosses (seq d) ((d+1)*lower F m+r) j}.ncard = (if Branching F m then d+1 else 0)
  root_children : ∀ i, (seq d i=d+1 ∧ i≠d+1) ↔ 2*(d+1) ≤ i ∧ i < 3*(d+1)
  seed_edges : ∀ s, s < d+1 → seq d ((d+1)*2+s)=d+1 ∧
    seq d ((d+1)*3+s)=(d+1)*2+s ∧ seq d ((d+1)*4+s)=(d+1)*3+s
  first_proper : ¬ Branching F 2 ∧ ¬ Branching F 3 ∧ Branching F 4
  root : Branching F 1
  first_child : ∀ m, 0 < m → Branching F m → Branching F (lower F m)
  second_child : ∀ m, 0 < m → Branching F m →
    let y := lower F m+1
    ¬ Branching F y ∧ ¬ Branching F (lower F y) ∧ Branching F (lower F (lower F y))


theorem main : ∀ d : ℕ, Diagram d := by
  sorry

end OMA.S_oeis_a165565
