import Mathlib

namespace OMA.S_arxiv_2410_17902

noncomputable def faithfulDegree (G : Type*) [Group G] : ℕ :=
  sInf {n | ∃ f : G →* Equiv.Perm (Fin n), Function.Injective f}

def IsExceptional {G : Type*} (g : Group G) : Prop :=
  letI := g
  ∃ (N : Subgroup G) (hn : N.Normal),
    letI := hn
    faithfulDegree G < faithfulDegree (G ⧸ N)

def groupProduct {V : Type*} (g : Group V) (a b : V) : V :=
  letI := g
  a * b

def isomorphismClass {n : ℕ} (g : Group (Fin n)) : Set (Group (Fin n)) :=
  {h | ∃ e : Equiv.Perm (Fin n), ∀ a b : Fin n,
    e (groupProduct g a b) = groupProduct h (e a) (e b)}

def exceptionalClasses (n : ℕ) : Set (Set (Group (Fin n))) :=
  isomorphismClass '' {g | IsExceptional g}

/-- The conjectured count of exceptional groups of order p to the sixth power. -/
theorem main :
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      (exceptionalClasses (p ^ 6)).encard = (((11 * p + 107) / 2 : ℕ) : ℕ∞) := by
  sorry

end OMA.S_arxiv_2410_17902
