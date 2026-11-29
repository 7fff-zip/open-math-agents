import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H3.R3.H2.R1.H1.R2

Peels the solvable radical off the abelian-minimal-kernel nonsolvable population
`R3.H1.R1.H3.R3.H2.R1.H1` and isolates its CFSG-free chief-series core:

1. Proves `quotient_nonsolvable_and_lt` (following @Thomassien's abelian kernel descent note).
2. Proves `exists_solvable_radical_fitting_free_quotient` by strong induction on `|G|` using
   `Group.isSolvable_of_ker_le_range` and Noether's third isomorphism theorem
   (`QuotientGroup.quotientQuotientEquivQuotient`): every nonsolvable group `G` possessing an
   abelian minimal normal subgroup admits a nontrivial normal solvable subgroup `R ◁ G` (`R ≠ ⊥`)
   whose quotient `G ⧸ R` is nonsolvable, strictly smaller (`|G ⧸ R| < |G|`), and **Fitting-free**
   (`∀ A : Subgroup (G ⧸ R), A.Normal → IsMulCommutative A → A = ⊥`).
3. Proves `aut_card_of_generating_pair` (`2`-generation of `S` implies `|Aut S| ≤ |S|^2`) and
   splits `R3.H1.R1.H3.R3.H2.R1.H1` into:
   - `H1`: `2`-generation of finite nonabelian simple groups,
   - `H2`: at most `2` finite nonabelian simple groups of each order `s`,
   - `H3`: conditional CFSG-free radical-extension bound over Fitting-free nonsolvable quotients.
-/

open Erdos1160 CategoryTheory Finset

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤

def H2 : Prop :=
  ∀ s : ℕ, Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

def H3 : Prop :=
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  (∀ s : ℕ, Nat.card (simples s) ≤ s ^ 2) →
  (∀ (s : ℕ) (z : simples s), Nat.card (MulAut z.val.property.choose) ≤ s ^ 2) →
  ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
        ∃ (R : Subgroup G) (hRN : R.Normal),
          let _ : R.Normal := hRN
          R ≠ ⊥ ∧ Group.IsSolvable R ∧ ¬ Group.IsSolvable (G ⧸ R) ∧
            Nat.card (G ⧸ R) < n ∧
            ∀ A : Subgroup (G ⧸ R), A.Normal → IsMulCommutative A → A = ⊥}).ncard ≤
      2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

lemma aut_card_of_generating_pair {S : Type*} [Group S] [Finite S] {u v : S}
    (hgen : Subgroup.closure ({u, v} : Set S) = ⊤) : Nat.card (MulAut S) ≤ Nat.card S ^ 2 := by
  let code (a : MulAut S) := (a u, a v)
  have inj : Function.Injective code := by
    intro a b he
    have eq : a.toMonoidHom = b.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      rcases hx with rfl | hx
      · exact congrArg Prod.fst he
      · obtain rfl : x = v := hx
        exact congrArg Prod.snd he
    ext x
    exact DFunLike.congr_fun eq x
  simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective code inj

lemma quotient_nonsolvable_and_lt {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) (hab : IsMulCommutative N)
    (hns : ¬ Group.IsSolvable G) :
    ¬ Group.IsSolvable (G ⧸ N) ∧ Nat.card (G ⧸ N) < Nat.card G := by
  refine ⟨fun hq => ?_, ?_⟩
  · have hNsolv : Group.IsSolvable N :=
      Group.isSolvable_of_comm (fun a b => hab.is_comm.comm a b)
    exact hns ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hNsolv, hq⟩)
  · have hk : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hne
    have hqpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    nlinarith

lemma exists_solvable_radical_fitting_free_quotient :
    ∀ (k : ℕ) (G : Type*) [Group G] [Finite G],
      Nat.card G = k → ¬ Group.IsSolvable G →
      (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N) →
      ∃ (R : Subgroup G) (hRN : R.Normal),
        let _ : R.Normal := hRN
        R ≠ ⊥ ∧ Group.IsSolvable R ∧ ¬ Group.IsSolvable (G ⧸ R) ∧
          Nat.card (G ⧸ R) < k ∧
          ∀ A : Subgroup (G ⧸ R), A.Normal → IsMulCommutative A → A = ⊥ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ hcard hns ⟨N, hNN, hNne, hNcomm⟩
    let _ : N.Normal := hNN
    obtain ⟨hQns, hQlt⟩ := quotient_nonsolvable_and_lt N hNne hNcomm hns
    have hNsolv : Group.IsSolvable N :=
      Group.isSolvable_of_comm (fun a b => hNcomm.is_comm.comm a b)
    by_cases hQab : ∃ B : Subgroup (G ⧸ N), B.Normal ∧ B ≠ ⊥ ∧ IsMulCommutative B
    · obtain ⟨B, hBN, hBne, hBcomm⟩ := hQab
      obtain ⟨Rbar, hRbN, hRbne, hRbsolv, hQQns, hQQlt, hQQfit⟩ :=
        ih (Nat.card (G ⧸ N)) (hcard ▸ hQlt) (G ⧸ N) rfl hQns ⟨B, hBN, hBne, hBcomm⟩
      let _ : Rbar.Normal := hRbN
      let π := QuotientGroup.mk' N
      let R : Subgroup G := Rbar.comap π
      have hRN : R.Normal := hRbN.comap π
      let _ : R.Normal := hRN
      have hNR : N ≤ R := QuotientGroup.le_comap_mk' N Rbar
      have hRne : R ≠ ⊥ := fun hR0 => hNne (le_bot_iff.mp (hR0 ▸ hNR))
      let _ : Group.IsSolvable N := hNsolv
      let _ : Group.IsSolvable Rbar := hRbsolv
      let f_in : N →* R :=
        { toFun := fun x => ⟨x.1, hNR x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let g_out : R →* Rbar :=
        { toFun := fun r => ⟨π r.1, r.2⟩
          map_one' := rfl
          map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
      have hRsolv : Group.IsSolvable R :=
        Group.isSolvable_of_ker_le_range f_in g_out (fun r hr => by
          have hπ1 : π r.1 = 1 := congrArg Subtype.val hr
          have hrN : r.1 ∈ N := (QuotientGroup.eq_one_iff r.1).mp hπ1
          exact ⟨⟨r.1, hrN⟩, rfl⟩)
      have hmap : R.map π = Rbar :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Rbar
      let eIso : (G ⧸ N) ⧸ Rbar ≃* G ⧸ R :=
        (QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
          (QuotientGroup.quotientQuotientEquivQuotient N R hNR)
      have hGRns : ¬ Group.IsSolvable (G ⧸ R) := fun hsolv =>
        hQQns (by
          let _ : Group.IsSolvable (G ⧸ R) := hsolv
          exact Group.isSolvable_of_isSolvable_injective (f := eIso.toMonoidHom) eIso.injective)
      have hGRlt : Nat.card (G ⧸ R) < k := by
        rw [← Nat.card_congr eIso.toEquiv]
        exact hQQlt.trans (hcard ▸ hQlt)
      have hGRfit : ∀ A : Subgroup (G ⧸ R), A.Normal → IsMulCommutative A → A = ⊥ := by
        intro A hAN hAcomm
        let A' : Subgroup ((G ⧸ N) ⧸ Rbar) := A.comap eIso.toMonoidHom
        have hA'N : A'.Normal := hAN.comap eIso.toMonoidHom
        have hA'comm : IsMulCommutative A' :=
          ⟨⟨fun u v => Subtype.ext (eIso.injective (by
            rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
            exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨eIso u.1, u.2⟩ ⟨eIso v.1, v.2⟩)))⟩⟩
        have hA'bot : A' = ⊥ := hQQfit A' hA'N hA'comm
        ext x
        rw [Subgroup.mem_bot]
        constructor
        · intro hx
          have hx' : eIso.symm x ∈ A' := by
            change eIso (eIso.symm x) ∈ A
            rw [eIso.apply_symm_apply]
            exact hx
          have h1 : eIso.symm x = 1 := Subgroup.mem_bot.mp (hA'bot ▸ hx')
          exact (MulEquiv.symm_apply_eq eIso).mp (h1.trans (map_one eIso.symm).symm)
        · rintro rfl
          exact A.one_mem
      exact ⟨R, hRN, hRne, hRsolv, hGRns, hGRlt, hGRfit⟩
    · have hQfit : ∀ A : Subgroup (G ⧸ N), A.Normal → IsMulCommutative A → A = ⊥ := by
        intro A hAN hAcomm
        by_contra hAne
        exact hQab ⟨A, hAN, hAne, hAcomm⟩
      exact ⟨N, hNN, hNne, hNsolv, hQns, hcard ▸ hQlt, hQfit⟩

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1.H1 := by
  classical
  intro hPair hTypes hAssembly
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  have hCensus (s : ℕ) : Nat.card (simples s) ≤ s ^ 2 := by
    by_cases small : s < 2
    · have : IsEmpty (simples s) := by
        refine ⟨fun z => ?_⟩
        have := z.property.1
        have h1 : 1 < Nat.card z.val.property.choose := Finite.one_lt_card
        rw [z.val.property.choose_spec.1] at h1
        omega
      simp
    · have : 2 ≤ s := by omega
      exact (hTypes s).trans (by nlinarith)
  have hAut (s : ℕ) (z : simples s) : Nat.card (MulAut z.val.property.choose) ≤ s ^ 2 := by
    have := z.property.1
    obtain ⟨u, v, huv⟩ := hPair z.val.property.choose z.property.2
    have cardEq : Nat.card (z.val.property.choose : FiniteGrp.{0}) = s :=
      z.val.property.choose_spec.1
    exact (aut_card_of_generating_pair huv).trans_eq (congrArg (fun x : ℕ => x ^ 2) cardEq)
  obtain ⟨E, hE⟩ := hAssembly hCensus hAut
  refine ⟨E, fun n m hn hnm => ?_⟩
  let S_rad := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ (R : Subgroup G) (hRN : R.Normal),
        let _ : R.Normal := hRN
        R ≠ ⊥ ∧ Group.IsSolvable R ∧ ¬ Group.IsSolvable (G ⧸ R) ∧
          Nat.card (G ⧸ R) < n ∧
          ∀ A : Subgroup (G ⧸ R), A.Normal → IsMulCommutative A → A = ⊥}
  have hfin : S_rad.Finite := by
    have hf_all : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
      let T := {t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t}
      let _ : Finite T := inferInstanceAs (Finite (Subtype _))
      let model (t : T) := @FiniteGrp.of (Fin n) t.property.choose inferInstance
      let c (t : T) := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (model t)
      refine (Set.finite_range c).subset ?_
      rintro _ ⟨G, hG, rfl⟩
      let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
        (finCongr hG)).symm
      let law : Group (Fin n) := e.group
      let t : T := ⟨law.mul, law, rfl⟩
      refine ⟨t, Quotient.sound ?_⟩
      let f : model t ≃* G := { e with
        map_mul' := fun a b =>
          (congrArg e (congrFun (congrFun t.property.choose_spec a) b)).trans
            (e.apply_symm_apply (e a * e b)) }
      exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩
    exact hf_all.subset (Set.image_mono fun _ h => h.1)
  refine (Set.ncard_le_ncard ?_ hfin).trans (hE n m hn hnm)
  refine Set.image_mono fun G hG => ⟨hG.1, hG.2.1, ?_⟩
  obtain ⟨N, hNN, hNne, _, hNcomm, _⟩ := hG.2.2
  exact exists_solvable_radical_fitting_free_quotient n G hG.1 hG.2.1 ⟨N, hNN, hNne, hNcomm⟩

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2
