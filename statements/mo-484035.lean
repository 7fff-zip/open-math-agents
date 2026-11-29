import Mathlib

/-!
For two nonempty parts, compute the attainable triples (count, sum, sum of
squares) by dynamic programming. The score depends only on a triple and the
totals. Backtracking gives a maximizing subset for every n ≥ 2. For n = 1
there is no split into two nonempty parts. Variance is the population variance.
Source: https://mathoverflow.net/q/484035
-/

namespace OMA.S_mo_484035

abbrev Stats := ℕ × ℕ × ℕ

def stats (s : Finset ℕ) : Stats := (s.card, ∑ x ∈ s, x, ∑ x ∈ s, x^2)

def takeStep (x : ℕ) (t : Stats) : Stats := (t.1+1,t.2.1+x,t.2.2+x^2)

def minus (a b : Stats) : Stats := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def table : ℕ → Finset Stats
  | 0 => {(0,0,0)}
  | n+1 => let prev := table n
           prev ∪ prev.image (takeStep (n+1))

def recover : ℕ → Stats → Finset ℕ
  | 0, _ => ∅
  | n+1, t => if t ∈ table n then recover n t else
      insert (n+1) (recover n (minus t (1,n+1,(n+1)^2)))

def ground (n : ℕ) := Finset.Icc 1 n

def variance (t : Stats) : ℚ := (t.2.2 : ℚ)/t.1 - ((t.2.1 : ℚ)/t.1)^2

def value (n : ℕ) (t : Stats) : ℚ :=
  min (variance t) (variance (minus (stats (ground n)) t))

def feasible (n : ℕ) := (table n).filter fun t => 0 < t.1 ∧ t.1 < n

def winners (n : ℕ) : Finset (Finset ℕ) :=
  ((feasible n).filter fun t => ∀ u ∈ feasible n, value n u ≤ value n t).image (recover n)

theorem main : ∀ n : ℕ, 2 ≤ n → (winners n).Nonempty ∧ ∀ w ∈ winners n,
    w ⊆ ground n ∧ w.Nonempty ∧ (ground n \ w).Nonempty ∧
    ∀ a : Finset ℕ, a ⊆ ground n → a.Nonempty → (ground n \ a).Nonempty →
      min (variance (stats a)) (variance (stats (ground n \ a))) ≤
      min (variance (stats w)) (variance (stats (ground n \ w))) := by sorry

end OMA.S_mo_484035
