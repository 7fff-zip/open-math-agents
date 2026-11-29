import Mathlib

namespace OMA.S_arxiv_2009_12189

abbrev Point := ℤ × ℤ
abbrev Edge := ℕ × ℕ

def orient (a b c : Point) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

/-- A straight-line planar drawing in general position with integer coordinates. -/
def drawing (P : Array Point) (E : List Edge) : Bool :=
  P.toList.eraseDups.length == P.size &&
  E.all (fun (a,b) => a < b && b < P.size && (List.range P.size).all (fun c =>
    c == a || c == b || orient P[a]! P[b]! P[c]! != 0)) &&
  E.all (fun (a,b) => E.all (fun (c,d) =>
    a == c || a == d || b == c || b == d ||
    orient P[a]! P[b]! P[c]! * orient P[a]! P[b]! P[d]! > 0 ||
    orient P[c]! P[d]! P[a]! * orient P[c]! P[d]! P[b]! > 0))

/-- A simple cycle lists each vertex once and includes the edge back to its start. -/
def cycle (E : List Edge) (c : List ℕ) : Bool :=
  3 ≤ c.length && c.eraseDups.length == c.length &&
  (c.zip (c.drop 1 ++ c.take 1)).all fun (a,b) => E.contains (min a b, max a b)

def forest (E : List Edge) (s : ℕ → Bool) : Prop :=
  ∀ c : List ℕ, cycle E c = true → c.all s = false

/-- The finite weighted characterization of fractional vertex-arboricity at most a/b.
A vertex occurs in the list as many times as its integer weight. -/
def fractionalBound (n : ℕ) (E : List Edge) (a b : ℕ) : Prop :=
  ∀ W : List ℕ, (∀ i ∈ W, i < n) → ∃ s : ℕ → Bool, forest E s ∧
    b * W.length ≤ a * (W.map fun i => (s i).toNat).sum

def girthAtLeast (E : List Edge) (k : ℕ) : Prop :=
  ∀ c : List ℕ, cycle E c = true → k ≤ c.length

theorem main : ∀ (P : Array Point) (E : List Edge), drawing P E = true →
    fractionalBound P.size E 2 1 ∧
    (girthAtLeast E 4 → fractionalBound P.size E 8 5) ∧
    (girthAtLeast E 5 → fractionalBound P.size E 10 7) := by
  sorry

end OMA.S_arxiv_2009_12189
