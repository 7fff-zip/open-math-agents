import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2608_00387

abbrev ImaginaryQuadratic (d : ℕ+) := QuadraticAlgebra ℚ (-((d : ℕ) : ℚ)) 0

local instance (d : ℕ+) : Fact (∀ r : ℚ, r ^ 2 ≠ -((d : ℕ) : ℚ) + 0 * r) :=
  ⟨by
    intro r h
    have hd : (0 : ℚ) < ((d : ℕ) : ℚ) := by exact_mod_cast d.pos
    nlinarith [sq_nonneg r]⟩

abbrev IdealClassGroup (d : ℕ+) := ClassGroup (NumberField.RingOfIntegers (ImaginaryQuadratic d))

/-- The image under squaring of the 2-primary ideal class group. -/
noncomputable def correctedClassGroup (d : ℕ+) : Subgroup (IdealClassGroup d) :=
  (CommGroup.primaryComponent (IdealClassGroup d) 2).map
    (powMonoidHom (α := IdealClassGroup d) 2)

noncomputable def clMass (G : Type*) [CommGroup G] : ℝ :=
  (∏' j : ℕ, (1 - 1 / (2 : ℝ) ^ (j + 1))) / (Nat.card (G ≃* G) : ℝ)

noncomputable def family (d₀ X : ℕ) : Finset (Fin X) := by
  classical
  exact Finset.univ.filter fun i => Squarefree (i.val + 1) ∧ Nat.Coprime (i.val + 1) (2 * d₀)

noncomputable def jointMass (d₀ : ℕ) (hd₀ : 1 < d₀)
    (G H : Type*) [CommGroup G] [CommGroup H] (X : ℕ) : ℝ := by
  classical
  let matchingIndices := (family d₀ X).filter fun i =>
    let d : ℕ+ := ⟨i.val + 1, Nat.succ_pos i.val⟩
    let e : ℕ+ := ⟨d₀ * (d : ℕ), Nat.mul_pos (Nat.zero_lt_of_lt hd₀) d.pos⟩
    Nonempty (correctedClassGroup d ≃* G) ∧ Nonempty (correctedClassGroup e ≃* H)
  exact (matchingIndices.card : ℝ) / ((family d₀ X).card : ℝ)

/-- Conjecture 1.2, independence of the two Gerth-corrected class group distributions. -/
theorem main :
    ∀ (d₀ : ℕ) (hd₀ : 1 < d₀), Squarefree d₀ →
      ∀ (G H : Type) [CommGroup G] [Finite G] [CommGroup H] [Finite H],
        IsPGroup 2 G → IsPGroup 2 H →
        Filter.Tendsto (jointMass d₀ hd₀ G H) Filter.atTop
          (nhds (clMass G * clMass H)) := by
  sorry

end OMA.S_arxiv_2608_00387
