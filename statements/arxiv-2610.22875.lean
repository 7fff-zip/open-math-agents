import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2610_22875

abbrev Cell (m n : ℕ) := Fin m × Fin n

structure Configuration (m n : ℕ) where
  single : Finset (Cell m n)
  double : Finset (Cell m n × Cell m n)

def occupied {m n : ℕ} (G : Configuration m n) : Finset (Cell m n) :=
  G.single ∪ G.double.biUnion (fun edge => {edge.1, edge.2})

def length {m n : ℕ} (G : Configuration m n) : ℕ :=
  G.single.card + G.double.card

def NoFourCycle {m n : ℕ} (E : Finset (Cell m n)) : Prop :=
  ∀ (i k : Fin m) (j l : Fin n), i ≠ k → j ≠ l →
    ¬ ((i, j) ∈ E ∧ (i, l) ∈ E ∧ (k, j) ∈ E ∧ (k, l) ∈ E)

def displayedForm {m n : ℕ} (G : Configuration m n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ c ∈ G.single, (x c.1 * y c.2) ^ 2) +
    ∑ e ∈ G.double, (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2) ^ 2

def IsIrreducible {m n : ℕ} (G : Configuration m n) : Prop :=
  ∀ k : ℕ, k < length G →
    ¬ ∃ B : Fin k → Matrix (Fin m) (Fin n) ℝ,
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        displayedForm G x y =
          ∑ a : Fin k, (∑ i : Fin m, ∑ j : Fin n, B a i j * x i * y j) ^ 2

def Admissible {m n : ℕ} (G : Configuration m n) : Prop :=
  (occupied G).card = G.single.card + 2 * G.double.card ∧
    NoFourCycle G.single ∧ IsIrreducible G

noncomputable def zarankiewicz (m n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ E : Finset (Cell m n), NoFourCycle E ∧ r = E.card}

noncomputable def secondOrder (m n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ G : Configuration m n, Admissible G ∧
    G.single.card = zarankiewicz m n ∧ r = length G}

noncomputable def augmented (m n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ G : Configuration m n, Admissible G ∧ r = length G}

noncomputable def limitedHoleCount (m n : ℕ) : ℕ :=
  m * n + zarankiewicz m n - 2 * secondOrder m n

/-- Conjecture 13, the sharp hole budget for the augmented Zarankiewicz number. -/
theorem main :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      augmented m n ≤ secondOrder m n + limitedHoleCount m n / 3 := by
  sorry

end OMA.S_arxiv_2610_22875
