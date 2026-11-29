import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
Decompose the even-order simple group multiplicity bound (`R3.H1.R2.H2.R1.H2.R1.H4`) into:
* `H1`: Divisibility `4 ∣ Nat.card S` for any even-order nonabelian simple group `S`.
* `H2`: Non-existence of nonabelian simple groups of order `60 < |S| < 168` divisible by `4`.
* `H3`: Uniqueness up to isomorphism of nonabelian simple groups of order `168` (`PSL_2(7)`).
* `H4`: Multiplicity `≤ 2` for multiples of `4` strictly greater than `168`.
-/

open CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1

/-- Every even-order finite nonabelian simple group has order divisible by `4`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Even (Nat.card S) → 4 ∣ Nat.card S

/-- No finite nonabelian simple group has order strictly between `60` and `168`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    4 ∣ Nat.card S → 60 < Nat.card S → Nat.card S < 168 → False

/-- Any two finite nonabelian simple groups of order `168` are isomorphic. -/
def H3 : Prop :=
  ∀ (S₁ S₂ : Type) [Group S₁] [Finite S₁] [IsSimpleGroup S₁]
    [Group S₂] [Finite S₂] [IsSimpleGroup S₂],
    ¬ IsMulCommutative S₁ → ¬ IsMulCommutative S₂ →
    Nat.card S₁ = 168 → Nat.card S₂ = 168 → Nonempty (S₁ ≃* S₂)

/-- At most two nonisomorphic finite nonabelian simple groups share any order `> 168` divisible by `4`. -/
def H4 : Prop :=
  ∀ s : ℕ, 168 < s → 4 ∣ s →
    Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 s hgt60 hev
  let Dom := {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  change Nat.card Dom ≤ 2
  by_cases hdvd4 : 4 ∣ s
  · by_cases hlt : s < 168
    · have hemp : IsEmpty Dom := ⟨fun z => by
        let _ : IsSimpleGroup z.1.property.choose := z.2.1
        have hc : Nat.card (z.1.property.choose : Type) = s := z.1.property.choose_spec.1
        exact h2 (z.1.property.choose : Type) z.2.2 (hc.symm ▸ hdvd4)
          (hc.symm ▸ hgt60) (hc.symm ▸ hlt)⟩
      rw [(@Nat.card_eq_zero Dom).mpr (Or.inl hemp)]
      decide
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hgt168
      · let _ : Finite Dom :=
          OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1.orderClasses_finite 168
        have hsub : Subsingleton Dom := ⟨fun z₁ z₂ => by
          let G₁ : FiniteGrp.{0} := z₁.1.property.choose
          let G₂ : FiniteGrp.{0} := z₂.1.property.choose
          let _ : IsSimpleGroup G₁ := z₁.2.1
          let _ : IsSimpleGroup G₂ := z₂.2.1
          obtain ⟨f⟩ := h3 G₁ G₂ z₁.2.2 z₂.2.2
            z₁.1.property.choose_spec.1 z₂.1.property.choose_spec.1
          apply Subtype.ext; apply Subtype.ext
          rw [← z₁.1.property.choose_spec.2, ← z₂.1.property.choose_spec.2]
          exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
            (MulEquiv.toGrpIso (X := G₁.toGrp) (Y := G₂.toGrp) f)⟩⟩
        exact (Finite.card_le_one_iff_subsingleton.mpr hsub).trans (by decide)
      · exact h4 s hgt168 hdvd4
  · have hemp : IsEmpty Dom := ⟨fun z => by
      let _ : IsSimpleGroup z.1.property.choose := z.2.1
      have hc : Nat.card (z.1.property.choose : Type) = s := z.1.property.choose_spec.1
      exact hdvd4 (hc ▸ h1 (z.1.property.choose : Type) z.2.2 (hc.symm ▸ hev))⟩
    rw [(@Nat.card_eq_zero Dom).mpr (Or.inl hemp)]
    decide

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1
