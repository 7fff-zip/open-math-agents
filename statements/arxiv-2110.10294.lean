import Mathlib

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_arxiv_2110_10294

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Heights (d : ℕ) := Site d → ℤ
abbrev Box (d R : ℕ) := Fin d → Fin (2 * R + 1)

def location {d R : ℕ} (b : Box d R) : Site d :=
  fun i => ((b i).val : ℤ) - (R : ℤ)

def unitSite {d : ℕ} (i : Fin d) : Site d :=
  fun j => if i = j then 1 else 0

def deposit {d : ℕ} (h : Heights d) (x : Site d) : Heights d :=
  let candidates := insert (h x + 1) ((Finset.univ : Finset (Fin d)).image
    (fun i => max (h (x + unitSite i)) (h (x - unitSite i))))
  Function.update h x (candidates.max' (Finset.insert_nonempty _ _))

def pinned {d : ℕ} (h : Heights d) : Heights d :=
  fun x => h x - h 0

def agrees {d : ℕ} (S : Finset (Site d)) (h a : Heights d) : Prop :=
  ∀ x ∈ S, h x = a x

def sampleWord {d R m : ℕ} (h : Heights d) (w : Fin m → Box d R) : Heights d :=
  pinned ((List.ofFn w).foldl (fun z b => deposit z (location b)) h)

noncomputable def finiteBoxProbability {d : ℕ} (μ : Measure (Heights d))
    (t : ℝ) (S : Finset (Site d)) (a : Heights d) (R : ℕ) : ℝ :=
  Real.exp (-(Fintype.card (Box d R) : ℝ) * t) *
    ∑' m : ℕ, t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → Box d R, (μ {h | agrees S (sampleWord h w) a}).toReal

def IsInvariant {d : ℕ} (μ : Measure (Heights d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ {h | h 0 = 0} = 1 ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ (S : Finset (Site d)) (a : Heights d),
      Tendsto (finiteBoxProbability μ t S a) atTop (𝓝 (μ {h | agrees S h a}).toReal)

/-- The pinned infinite-lattice deposition process has multiple invariant laws. -/
theorem main :
    ∀ d : ℕ, 0 < d →
      ∃ μ ν : Measure (Heights d), IsInvariant μ ∧ IsInvariant ν ∧ μ ≠ ν := by
  sorry

end OMA.S_arxiv_2110_10294
