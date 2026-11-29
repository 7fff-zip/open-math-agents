import Mathlib

namespace OMA.S_arxiv_2509_02841

def Incomparable {V : Type} [PartialOrder V] (x y : V) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

def IsThreePlusOneFree (V : Type) [PartialOrder V] : Prop :=
  ∀ a b c d : V, a < b → b < c →
    Incomparable a d → Incomparable b d → ¬ Incomparable c d

def diagram {n : ℕ} (μ : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (μ.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _).sortedGE

abbrev Cells {n : ℕ} (μ : n.Partition) :=
  {x : ℕ × ℕ // x ∈ (diagram μ).cells}

abbrev Column {n : ℕ} (μ : n.Partition) (j : ℕ) :=
  {x : Cells μ // x.val.2 = j}

/-- Column increase, row non-descent, and the matching criterion of Corollary 3.8. -/
def IsStrong {V : Type} [PartialOrder V] {n : ℕ} {μ : n.Partition} (T : Cells μ ≃ V) : Prop :=
  (∀ x y : Cells μ, x.val.2 = y.val.2 → x.val.1 + 1 = y.val.1 → T x < T y) ∧
  (∀ x y : Cells μ, x.val.1 = y.val.1 → x.val.2 + 1 = y.val.2 → ¬ T y < T x) ∧
  ∀ j : ℕ, ∃ f : Column μ (j + 1) ↪ Column μ j,
    ∀ x, Incomparable (T x.val) (T (f x).val)

noncomputable def chromaticPolynomial (V : Type) [PartialOrder V] [Fintype V] :
    MvPolynomial (Fin (Fintype.card V)) ℤ := by
  classical
  exact ∑ c : V → Fin (Fintype.card V),
    if ∀ x y : V, Incomparable x y → c x ≠ c y then ∏ x : V, MvPolynomial.X (c x) else 0

/-- Conjecture 1.3, the strong-tableau lower bound for elementary coefficients. -/
theorem main :
    ∀ (V : Type) [PartialOrder V] [Fintype V], IsThreePlusOneFree V →
      ∃ c : (Fintype.card V).Partition → ℤ,
        chromaticPolynomial V =
          ∑ μ, MvPolynomial.C (c μ) * MvPolynomial.esymmPart _ ℤ μ ∧
        ∀ μ, (Nat.card {T : Cells μ ≃ V // IsStrong T} : ℤ) ≤ c μ := by
  sorry

end OMA.S_arxiv_2509_02841
