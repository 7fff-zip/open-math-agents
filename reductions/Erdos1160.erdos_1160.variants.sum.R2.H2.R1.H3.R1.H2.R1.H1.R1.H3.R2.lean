import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Reduce the non-solvable prescribed-Sylow bound `R1.H1.R1.H2.R1.H1.R1.H4` without 2-generation
and without the `≤ 2` simple-group order-coincidence theorem:
* `H1`: polynomial outer-automorphism index bound `|Out(S)| ≤ |S| ^ C` for finite nonabelian
  simple groups (eliminating Steinberg/Aschbacher-Guralnick 2-generation completely via
  `|Aut(S)| = |Inn(S)| * |Out(S)| = |S| * |Out(S)| ≤ |S| ^ (C + 1)` since `Z(S) = ⊥`).
* `H2`: quasi-polynomial simple-group census `≤ 2 ^ (C * (m + 1) ^ 2)` for `s < 2 ^ m`
  (exponentially weaker than `≤ 2`, eliminating Kimmerle-Lyons-Sandling-Teague).
* `H3`: Pyber's prescribed-Sylow assembly conditional on `(∃ C, ... ≤ 2 ^ (C * (m + 1) ^ 2))`
  and `(∃ C, ... ≤ s ^ C)`, provable unconditionally without CFSG from `H4.R1.H3`.
-/

open CategoryTheory Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2

def H1 : Prop := ∃ C : ℕ, ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
  ¬ IsMulCommutative S → (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S ^ C

def H2 : Prop := ∃ C : ℕ, ∀ s m : ℕ, s < 2 ^ m →
  Nat.card {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose} ≤
    2 ^ (C * (m + 1) ^ 2)

def H3 : Prop :=
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  (∃ C : ℕ, ∀ s m : ℕ, s < 2 ^ m → Nat.card (simples s) ≤ 2 ^ (C * (m + 1) ^ 2)) →
  (∃ C : ℕ, ∀ (s : ℕ) (z : simples s), Nat.card (MulAut z.val.property.choose) ≤ s ^ C) →
  ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
    g n ≤ 2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

lemma center_eq_bot_of_simple_noncomm {S : Type*} [Group S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : Subgroup.center S = ⊥ := by
  rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := h.symm ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm

lemma aut_card_le_of_out_index_le {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {C : ℕ}
    (hout : (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S ^ C) :
    Nat.card (MulAut S) ≤ Nat.card S ^ (C + 1) := by
  have hker : (MulAut.conj : S →* MulAut S).ker = Subgroup.center S := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro hg x
      have h1 := DFunLike.congr_fun hg x
      simp only [MulAut.conj_apply, MulAut.one_apply] at h1
      exact eq_mul_inv_iff_mul_eq.mp h1.symm
    · intro hg
      ext x
      simp only [MulAut.conj_apply, MulAut.one_apply]
      calc g * x * g⁻¹ = x * g * g⁻¹ := by rw [(hg x).symm]
        _ = x := mul_inv_cancel_right x g
  rw [center_eq_bot_of_simple_noncomm hnc] at hker
  have hinj : Function.Injective (MulAut.conj : S →* MulAut S) := by
    intro a b hab
    have hm : a * b⁻¹ ∈ (MulAut.conj : S →* MulAut S).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    rw [hker, Subgroup.mem_bot] at hm
    exact mul_inv_eq_one.mp hm
  have hrange : Nat.card (MulAut.conj : S →* MulAut S).range = Nat.card S :=
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have hmul : Nat.card (MulAut S) =
      Nat.card (MulAut.conj : S →* MulAut S).range * (MulAut.conj : S →* MulAut S).range.index :=
    (Subgroup.card_mul_index _).symm
  rw [hmul, hrange, pow_succ']
  exact Nat.mul_le_mul_left (Nat.card S) hout

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = n := by
    rintro ⟨_, G, hG, rfl⟩
    obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
    let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
      Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
    exact (Nat.card_congr e.toEquiv).trans hG
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (hcard x))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨C₁, hout⟩ hcensus assembly
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  have haut : ∃ C : ℕ, ∀ (s : ℕ) (z : simples s),
      Nat.card (MulAut z.val.property.choose) ≤ s ^ C := by
    refine ⟨C₁ + 1, fun s z => ?_⟩
    haveI : IsSimpleGroup z.val.property.choose := z.property.1
    have hcard : Nat.card (z.val.property.choose : FiniteGrp.{0}) = s :=
      z.val.property.choose_spec.1
    exact (aut_card_le_of_out_index_le z.property.2 (hout _ z.property.2)).trans_eq
      (congrArg (fun x : ℕ => x ^ (C₁ + 1)) hcard)
  obtain ⟨E, upper⟩ := assembly hcensus haut
  refine ⟨E, fun n m hn hlt => ?_⟩
  have hsub :
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} ⊆
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n} := by
    rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
    exact ⟨G, hG, rfl⟩
  exact (Set.ncard_le_ncard hsub (classes_finite n)).trans (upper n m hn hlt)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2
