import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
Decompose the simple-group multiplicity bound (`R3.H1.R2.H2.R1.H2`) by order and parity:
* `H1`: No finite nonabelian simple group has order `< 60`.
* `H2`: Up to isomorphism, there is at most one finite nonabelian simple group of order `60` (`A_5`).
* `H3`: Every finite nonabelian simple group of order `> 60` has even order (Feit-Thompson).
* `H4`: At most two nonisomorphic finite nonabelian simple groups have any given even order `> 60`.
-/

open CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1

/-- Every finite nonabelian simple group has order at least `60`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    60 ≤ Nat.card S

/-- Any two finite nonabelian simple groups of order `60` are isomorphic. -/
def H2 : Prop :=
  ∀ (S₁ S₂ : Type) [Group S₁] [Finite S₁] [IsSimpleGroup S₁]
    [Group S₂] [Finite S₂] [IsSimpleGroup S₂],
    ¬ IsMulCommutative S₁ → ¬ IsMulCommutative S₂ →
    Nat.card S₁ = 60 → Nat.card S₂ = 60 → Nonempty (S₁ ≃* S₂)

/-- Every finite nonabelian simple group of order `> 60` has even order. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    60 < Nat.card S → Even (Nat.card S)

/-- At most two nonisomorphic finite nonabelian simple groups share any even order `> 60`. -/
def H4 : Prop :=
  ∀ s : ℕ, 60 < s → Even s →
    Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

lemma orderClasses_finite (s : ℕ) :
    Finite {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose} := by
  classical
  let Dom := {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  let rep (z : Dom) : FiniteGrp.{0} := z.1.property.choose
  have hrep (z : Dom) : Nat.card (rep z) = s ∧
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep z) = z.1.1 :=
    z.1.property.choose_spec
  let _ (z : Dom) : Fintype (rep z) := Fintype.ofFinite _
  let e (z : Dom) : rep z ≃ Fin s :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, (hrep z).1])
  let tbl (z : Dom) (a b : Fin s) : Fin s := e z ((e z).symm a * (e z).symm b)
  refine Finite.of_injective tbl fun z₁ z₂ h => ?_
  let f : rep z₁ ≃* rep z₂ :=
    { toEquiv := (e z₁).trans (e z₂).symm
      map_mul' := fun x y => by
        apply (e z₂).injective
        have hh := congrFun (congrFun h (e z₁ x)) (e z₁ y)
        simpa [tbl] using hh }
  apply Subtype.ext; apply Subtype.ext
  rw [← (hrep z₁).2, ← (hrep z₂).2]
  exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := (rep z₁).toGrp) (Y := (rep z₂).toGrp) f)⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 s
  let Dom := {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  change Nat.card Dom ≤ 2
  by_cases hlt : s < 60
  · have hemp : IsEmpty Dom := ⟨fun z => by
      let _ : IsSimpleGroup z.1.property.choose := z.2.1
      have hge := h1 (z.1.property.choose : Type) z.2.2
      have hcard : Nat.card (z.1.property.choose : Type) = s := z.1.property.choose_spec.1
      omega⟩
    rw [(@Nat.card_eq_zero Dom).mpr (Or.inl hemp)]
    decide
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hgt
    · let _ : Finite Dom := orderClasses_finite 60
      have hsub : Subsingleton Dom := ⟨fun z₁ z₂ => by
        let G₁ : FiniteGrp.{0} := z₁.1.property.choose
        let G₂ : FiniteGrp.{0} := z₂.1.property.choose
        let _ : IsSimpleGroup G₁ := z₁.2.1
        let _ : IsSimpleGroup G₂ := z₂.2.1
        obtain ⟨f⟩ := h2 G₁ G₂ z₁.2.2 z₂.2.2
          z₁.1.property.choose_spec.1 z₂.1.property.choose_spec.1
        apply Subtype.ext; apply Subtype.ext
        rw [← z₁.1.property.choose_spec.2, ← z₂.1.property.choose_spec.2]
        exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
          (MulEquiv.toGrpIso (X := G₁.toGrp) (Y := G₂.toGrp) f)⟩⟩
      exact (Finite.card_le_one_iff_subsingleton.mpr hsub).trans (by decide)
    · by_cases hev : Even s
      · exact h4 s hgt hev
      · have hemp : IsEmpty Dom := ⟨fun z => by
          let _ : IsSimpleGroup z.1.property.choose := z.2.1
          have hev' := h3 (z.1.property.choose : Type) z.2.2
            (by rw [z.1.property.choose_spec.1]; exact hgt)
          rw [z.1.property.choose_spec.1] at hev'
          exact hev hev'⟩
        rw [(@Nat.card_eq_zero Dom).mpr (Or.inl hemp)]
        decide

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1
