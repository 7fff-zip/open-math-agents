import Mathlib

/-!
# OEIS A132075: The limit of reversed greedy prime-sum rows

Sources: https://oeis.org/A132075 and https://oeis.org/A088643

The construction starts at [1,2,3]. It takes the first reversed row whose
initial quarter strictly extends the current prefix. The full-row and
convergence conjectures use reversed rows with no truncation.
-/

namespace OMA.S_oeis_a132075

def Eligible (n : ℕ) (r : List ℕ) (j m : ℕ) : Prop :=
  0 < m ∧ m < n ∧ m ∉ r.take (j + 1) ∧ ((r.getD j 0) + m).Prime

def IsRow (n : ℕ) (r : List ℕ) : Prop :=
  0 < n ∧ r.head? = some n ∧
    (∀ j, j + 1 < r.length → IsGreatest {m | Eligible n r j m} (r.getD (j + 1) 0)) ∧
    ∀ m, ¬ Eligible n r (r.length - 1) m

def prefixValues (a : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map a

def quarter (r : List ℕ) : List ℕ := r.reverse.take (r.length / 4)

def ExtendsWith (n : ℕ) (l : List ℕ) : Prop :=
  ∃ r, IsRow n r ∧ l.length < (quarter r).length ∧ (quarter r).take l.length = l

def BuiltFromRows (a : ℕ → ℕ) : Prop :=
  ∃ p : ℕ → List ℕ, p 0 = [1, 2, 3] ∧
    (∀ k, p k = prefixValues a (p k).length) ∧
    ∀ k, ∃ n r, IsLeast {m | ExtendsWith m (p k)} n ∧ IsRow n r ∧ p (k + 1) = quarter r

def ContainsRow (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ r, IsRow n r ∧ r.reverse = prefixValues a r.length

theorem main :
    ∃ a : ℕ → ℕ, BuiltFromRows a ∧
      (∀ m : ℕ, 0 < m → ∃! i, a i = m) ∧
      (∀ n, IsGreatest {m : ℕ | (∃ i ≤ n, a i = m) ∧ (m + a (n + 1)).Prime} (a n)) ∧
      {n | ContainsRow a n}.Infinite ∧
      (∀ b : ℕ → ℕ, {n | ContainsRow b n}.Infinite → b = a) ∧
      ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → r.reverse.take k = prefixValues a k := by
  sorry

end OMA.S_oeis_a132075
