import OMAStatements.S_erdos_1212

-- Reduction erdos-1212.R1 of Erdős Problem 1212
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_erdos_1212_R1

open OMA.S_erdos_1212

/-- The hard, number-theoretic step (percolation form of the problem): some good vertex
(coprime coordinates, both at least 2, not both prime) has infinitely many good vertices
reachable from it by moves along good vertices only, i.e. its connected component in the
subgraph of good vertices is infinite. -/
def H1 : Prop :=
  ∃ v : ℕ × ℕ,
    (Nat.gcd v.1 v.2 = 1 ∧ 1 < min v.1 v.2 ∧ (¬ v.1.Prime ∨ ¬ v.2.Prime)) ∧
    Set.Infinite {w : ℕ × ℕ | Relation.ReflTransGen
      (fun a b : ℕ × ℕ =>
        (Nat.gcd a.1 a.2 = 1 ∧ 1 < min a.1 a.2 ∧ (¬ a.1.Prime ∨ ¬ a.2.Prime)) ∧
        (Nat.gcd b.1 b.2 = 1 ∧ 1 < min b.1 b.2 ∧ (¬ b.1.Prime ∨ ¬ b.2.Prime)) ∧
        LatticeAdj a b) v w}

/-- König's infinity lemma (D. König, 1927) for the grid `ℕ × ℕ`, which is locally finite
(each vertex has at most four neighbours): if the component of `v` inside a vertex set `G`
is infinite, then there is a ray in `G`, an infinite path of pairwise distinct vertices,
consecutive ones adjacent. Purely combinatorial and classical. -/
def H2 : Prop :=
  ∀ (G : ℕ × ℕ → Prop) (v : ℕ × ℕ), G v →
    Set.Infinite {w : ℕ × ℕ | Relation.ReflTransGen
      (fun a b : ℕ × ℕ => G a ∧ G b ∧ LatticeAdj a b) v w} →
    ∃ P : ℕ → ℕ × ℕ, Function.Injective P ∧ (∀ n, G (P n)) ∧
      ∀ n, LatticeAdj (P n) (P (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1212.main := by
  rintro ⟨v, hv, hinf⟩ h2
  obtain ⟨P, hP, hG, hA⟩ := h2
    (fun a => Nat.gcd a.1 a.2 = 1 ∧ 1 < min a.1 a.2 ∧ (¬ a.1.Prime ∨ ¬ a.2.Prime)) v hv hinf
  exact ⟨P, hP, fun n => (hG n).1, hA, fun n => (hG n).2⟩

end OMA.R_erdos_1212_R1
