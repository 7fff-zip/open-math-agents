import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2609_12983

inductive Step where
  | east
  | north
  deriving DecidableEq

def northCount (w : List Step) : ℕ := w.count Step.north

def eastAfter (w : List Step) (i : ℕ) : ℕ :=
  ((Finset.range w.length).filter
    (fun j => w[j]? = some Step.east ∧ northCount (w.take j) = i)).card

def IsIncrement (w : List Step) (δ : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ northCount w → δ i ≤ eastAfter w i

abbrev Dyck (w : List Step) :=
  {p : Fin w.length → Step // northCount (List.ofFn p) = northCount w ∧
    ∀ j : ℕ, northCount (w.take j) ≤ northCount ((List.ofFn p).take j)}

def altitude (δ : ℕ → ℕ) (w : List Step) : ℤ :=
  (w.foldl (fun (s : ℕ × ℤ) t =>
    match t with
    | .east => (s.1, s.2 - 1)
    | .north => (s.1 + 1, s.2 + (δ (s.1 + 1) : ℤ))) (0, 0)).2

def Rotation (δ : ℕ → ℕ) (p q : List Step) : Prop :=
  ∃ a b c : List Step,
    let start := a ++ [Step.east]
    let segment := Step.north :: b
    p = start ++ segment ++ c ∧ q = a ++ segment ++ (Step.east :: c) ∧
    altitude δ (start ++ segment) = altitude δ start ∧
    ∀ i : ℕ, 0 < i → i < segment.length →
      altitude δ (start ++ segment.take i) ≠ altitude δ start

def AltLE {w : List Step} (δ : ℕ → ℕ) (p q : Dyck w) : Prop :=
  Relation.ReflTransGen
    (fun x y : Dyck w => Rotation δ (List.ofFn x.val) (List.ofFn y.val)) p q

def Covers {L : Type} [Lattice L] (a b : L) : Prop :=
  a < b ∧ ∀ z : L, a < z → ¬ z < b

def Label {L : Type} [Lattice L] (a b j : L) : Prop :=
  Covers a b ∧ IsLeast {z : L | z ⊔ a = b} j

def IsRowmotion {L : Type} [Lattice L] (r : Equiv.Perm L) : Prop :=
  ∀ x j : L, (∃ y : L, Label x y j) ↔ ∃ y : L, Label y (r x) j

noncomputable def downDegree {L : Type} [Lattice L] (x : L) : ℕ :=
  {y : L | Covers y x}.ncard

noncomputable def orbit {L : Type} [Fintype L] (r : Equiv.Perm L) (x : L) : Finset L := by
  classical
  exact Finset.univ.filter fun y => ∃ k : ℕ, (r^[k]) x = y

/-- Theorem 1.1, orbit invariance for all alternate Tamari lattices on the same path. -/
theorem main :
    ∀ (w : List Step) (δ₁ δ₂ : ℕ → ℕ), IsIncrement w δ₁ → IsIncrement w δ₂ →
      ∀ (L₁ L₂ : Type) [Fintype L₁] [Fintype L₂] [Lattice L₁] [Lattice L₂]
        (e₁ : L₁ ≃ Dyck w) (e₂ : L₂ ≃ Dyck w),
        (∀ a b : L₁, a ≤ b ↔ AltLE δ₁ (e₁ a) (e₁ b)) →
        (∀ a b : L₂, a ≤ b ↔ AltLE δ₂ (e₂ a) (e₂ b)) →
        ∃ (r₁ : Equiv.Perm L₁) (r₂ : Equiv.Perm L₂) (f : L₁ ≃ L₂),
          IsRowmotion r₁ ∧ IsRowmotion r₂ ∧
          (∀ x : L₁, f (r₁ x) = r₂ (f x)) ∧
          ∀ x : L₁, (∑ y ∈ orbit r₁ x, downDegree y) =
            ∑ y ∈ orbit r₁ x, downDegree (f y) := by
  sorry

end OMA.S_arxiv_2609_12983
