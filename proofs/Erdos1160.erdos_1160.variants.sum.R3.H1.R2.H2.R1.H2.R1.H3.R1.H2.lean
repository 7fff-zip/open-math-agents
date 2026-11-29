import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Group

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H2`.
-/

namespace OMA.OddSimpleLt1000

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

lemma nat_card_subtype_val_ne_one {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : H // x.1 ≠ 1} = Nat.card H - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // x.1 ≠ 1} := Fintype.ofFinite _
  let e : Option {x : H // x.1 ≠ 1} ≃ H :=
    { toFun := fun o => match o with | none => 1 | some x => x.1
      invFun := fun y => if h : y.1 = 1 then none else some ⟨y, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
      right_inv := fun y => by
        by_cases h : y.1 = 1
        · dsimp; rw [dif_pos h]; exact Subtype.ext h.symm
        · dsimp; rw [dif_neg h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  omega

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card S ∣ H.index.factorial := by
  classical
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hinj : Function.Injective φ := toPermHom_quotient_injective H hH
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_eq : Nat.card S = Nat.card φ.range := Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (S ⧸ H)) := φ.range.card_subgroup_dvd_card
  rw [hcard_eq]
  refine hdvd.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma not_card_eq_pow_mul_of_not_dvd_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (p ^ k * m ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := card_dvd_index_factorial P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

/-- Sylow uniqueness test: if `|S| = p ^ k * m` with `1 ≤ k`, `p ∤ m`, and every `d ≤ m`
satisfying `d ∣ m` and `d % p = 1` has `d = 1`, then `S` cannot be nonabelian simple. -/
lemma not_card_eq_pow_mul_unique_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma card_orderOf_prime_ge_sylow_mul {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hP_card : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ Nat.card {g : S // orderOf g = p} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let Src := Σ P : Sylow p S, {x : P // x.1 ≠ 1}
  let Dst := {g : S // orderOf g = p}
  have hord_p : ∀ (P : Sylow p S) (x : P), x.1 ≠ 1 → orderOf x.1 = p := by
    intro P x hx1
    have hdvd : orderOf x.1 ∣ p := by
      have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
      rwa [hP_card P, ← Subgroup.orderOf_coe x] at hd0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso; exact hx1 (orderOf_eq_one_iff.mp h1)
    · exact hp_eq
  let f (s : Src) : Dst := ⟨s.2.1.1, hord_p s.1 s.2.1 s.2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ h
    have hg : x₁.1 = x₂.1 := congrArg Subtype.val h
    have hP_eq : P₁ = P₂ := by
      apply Sylow.ext
      have hz_le₁ : Subgroup.zpowers x₁.1 ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr x₁.2
      have hz_le₂ : Subgroup.zpowers x₁.1 ≤ P₂.toSubgroup := by
        rw [hg]; exact Subgroup.zpowers_le.mpr x₂.2
      have hz_card : Nat.card (Subgroup.zpowers x₁.1) = p := by
        rw [Nat.card_zpowers, hord_p P₁ x₁ hx₁]
      have eq_of_le_card : ∀ (H : Subgroup S), Subgroup.zpowers x₁.1 ≤ H → Nat.card H = p →
          Subgroup.zpowers x₁.1 = H := by
        intro H hle hH
        let _ : Fintype (Subgroup.zpowers x₁.1) := Fintype.ofFinite _
        let _ : Fintype H := Fintype.ofFinite _
        let inc (z : Subgroup.zpowers x₁.1) : H := ⟨z.1, hle z.2⟩
        have hinj : Function.Injective inc := fun a b hab =>
          Subtype.ext (congrArg (Subtype.val : H → S) hab)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hH]⟩
        apply le_antisymm hle
        intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
        have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
      exact (eq_of_le_card P₁.toSubgroup hz_le₁ (hP_card P₁)).symm.trans
        (eq_of_le_card P₂.toSubgroup hz_le₂ (hP_card P₂))
    subst hP_eq
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hg)))
  let _ : ∀ P : Sylow p S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
  let _ : Fintype Src := Sigma.instFintype
  let _ : Fintype Dst := Fintype.ofFinite Dst
  have hcard_fib : ∀ P : Sylow p S, Fintype.card {x : P // x.1 ≠ 1} = p - 1 := by
    intro P
    rw [← Nat.card_eq_fintype_card]
    exact (nat_card_subtype_val_ne_one P.toSubgroup).trans
      (by rw [show Nat.card P.toSubgroup = p from hP_card P])
  have hSrc_card : Fintype.card Src = Nat.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hcard_fib P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [← hSrc_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

/-- Any subgroup `H ≤ G` of index `3` in a finite group `G` of order `27` is normal in `G`. -/
lemma normal_of_card_27_index_3 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 27) (H : Subgroup G) (hidx : H.index = 3) : H.Normal := by
  classical
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hker_le_H : φ.ker ≤ H := by
    intro g hg
    let q1 : G ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact inv_inv g ▸ H.inv_mem hginv
  have hperm_card : Nat.card (Equiv.Perm (G ⧸ H)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, hidx]
    decide
  have hquot_eq : φ.ker.index = Nat.card φ.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ)
  have hidx_dvd6 : φ.ker.index ∣ 6 :=
    hquot_eq ▸ hperm_card ▸ φ.range.card_subgroup_dvd_card
  have hidx_dvd27 : φ.ker.index ∣ 27 := by
    rw [← hG]; exact ⟨Nat.card φ.ker, φ.ker.index_mul_card.symm⟩
  have hmul_rel : φ.ker.relIndex H * H.index = φ.ker.index :=
    Subgroup.relIndex_mul_index hker_le_H
  rw [hidx] at hmul_rel
  have hle6 : φ.ker.index ≤ 6 := Nat.le_of_dvd (by decide) hidx_dvd6
  have hker_idx3 : φ.ker.index = 3 := by
    set ci := φ.ker.index
    interval_cases ci <;> omega
  have hrel1 : φ.ker.relIndex H = 1 := by omega
  have heq : H = φ.ker := le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hker_le_H
  rw [heq]; infer_instance

/-- Rule out order `351 = 3 ^ 3 * 13`. -/
lemma not_simple_card_351 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 351) : False := by
  classical
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Finite (Sylow 13 S) := finite_sylow S 13
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  have h13_ge2 : 2 ≤ Nat.card (Sylow 13 S) := two_le_card_sylow hnc (by decide) (by omega)
  have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP13_card : ∀ P : Sylow 13 S, Nat.card P = 13 := fun P =>
    sylow_card_of_eq_pow_mul 13 1 27 (by decide) (by decide) (by decide) hcard P
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 27 := fun P =>
    sylow_card_of_eq_pow_mul 3 3 13 (by decide) (by decide) (by decide) hcard P
  let P13₀ : Sylow 13 S := Classical.arbitrary _
  have h13_idx : P13₀.toSubgroup.index = 27 := by
    have h := P13₀.toSubgroup.index_mul_card
    change P13₀.toSubgroup.index * Nat.card P13₀ = Nat.card S at h
    rw [hP13_card P13₀, hcard] at h; omega
  have h13_dvd : Nat.card (Sylow 13 S) ∣ 27 := h13_idx ▸ Sylow.card_dvd_index P13₀
  have h13_mod : Nat.card (Sylow 13 S) % 13 = 1 := card_sylow_modEq_one 13 S
  have hn13 : Nat.card (Sylow 13 S) = 27 := by
    have hle : Nat.card (Sylow 13 S) ≤ 27 := Nat.le_of_dvd (by decide) h13_dvd
    set c13 := Nat.card (Sylow 13 S)
    interval_cases c13 <;> omega
  have hc13 := card_orderOf_prime_ge_sylow_mul (p := 13) (by decide) hP13_card
  rw [hn13] at hc13
  have : Nontrivial (Sylow 3 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 3 S)
  have hnot_le : ¬ (P₂.toSubgroup ≤ P₁.toSubgroup) := by
    intro hle; apply hP12; apply Sylow.ext
    let _ : Fintype P₂.toSubgroup := Fintype.ofFinite _
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let inc (x : P₂.toSubgroup) : P₁.toSubgroup := ⟨x.1, hle x.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : P₁.toSubgroup → S) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show Nat.card P₂.toSubgroup = 27 from hP3_card P₂,
        show Nat.card P₁.toSubgroup = 27 from hP3_card P₁]⟩
    apply le_antisymm _ hle
    intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
  obtain ⟨y₀, hy₀P₂, hy₀_notP₁⟩ : ∃ y₀ ∈ P₂.toSubgroup, y₀ ∉ P₁.toSubgroup := by
    by_contra! hall; exact hnot_le hall
  let _ : Fintype S := Fintype.ofFinite S
  let E13 := {g : S // orderOf g = 13}
  let _ : Fintype E13 := Fintype.ofFinite E13
  let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
  let emb : E13 ⊕ (Unit ⊕ P₁.toSubgroup) → S := fun s =>
    match s with
    | Sum.inl g => g.1
    | Sum.inr (Sum.inl ()) => y₀
    | Sum.inr (Sum.inr x) => x.1
  have hord_dvd27 : ∀ (P : Sylow 3 S) (z : P.toSubgroup), orderOf z.1 ∣ 27 := fun P z => by
    have hd0 : orderOf z ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard z
    rwa [show Nat.card P.toSubgroup = 27 from hP3_card P, ← Subgroup.orderOf_coe z] at hd0
  have hemb_inj : Function.Injective emb := by
    rintro (a | (⟨⟩ | a)) (b | (⟨⟩ | b)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso; have hd := hord_dvd27 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 27 at hd; rw [← show a.1 = y₀ from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd27 P₁ b
      rw [← show a.1 = b.1 from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd27 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 27 at hd; rw [show y₀ = b.1 from h, b.2] at hd; omega
    · rfl
    · exfalso; exact hy₀_notP₁ ((show y₀ = b.1 from h) ▸ b.2)
    · exfalso; have hd := hord_dvd27 P₁ a
      rw [show a.1 = b.1 from h, b.2] at hd; omega
    · exfalso; exact hy₀_notP₁ ((show a.1 = y₀ from h) ▸ a.2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
  have hsum := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, show Nat.card P₁.toSubgroup = 27 from hP3_card P₁,
    hcard] at hsum
  change 27 * 12 ≤ Nat.card E13 at hc13
  omega

/-- Rule out order `945 = 3 ^ 3 * 5 * 7`. -/
lemma not_simple_card_945 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 945) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have hP5_card : Nat.card P5 = 5 :=
    sylow_card_of_eq_pow_mul 5 1 189 (by decide) (by decide) (by decide) hcard P5
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 27 := fun P =>
    sylow_card_of_eq_pow_mul 3 3 35 (by decide) (by decide) (by decide) hcard P
  have h5_idx : P5.toSubgroup.index = 189 := by
    have h := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at h
    rw [hP5_card, hcard] at h; omega
  have h5_dvd : Nat.card (Sylow 5 S) ∣ 189 := h5_idx ▸ Sylow.card_dvd_index P5
  have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5 : Nat.card (Sylow 5 S) = 21 := by
    have hle : Nat.card (Sylow 5 S) ≤ 189 := Nat.le_of_dvd (by decide) h5_dvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  let N5 := Subgroup.normalizer (P5 : Set S)
  have hN5_idx : N5.index = 21 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have hN5_card : Nat.card N5 = 45 := by
    have hm := N5.index_mul_card; rw [hN5_idx, hcard] at hm; omega
  -- Extract a Sylow 3-subgroup `R3` of `N5` (`|R3| = 9`)!
  let R3_sub : Sylow 3 N5 := Classical.arbitrary _
  have hR3_sub_card : Nat.card R3_sub = 9 :=
    sylow_card_of_eq_pow_mul 3 2 5 (by decide) (by decide) (by decide) hN5_card R3_sub
  let R3 : Subgroup S := R3_sub.toSubgroup.map N5.subtype
  have hR3_card : Nat.card R3 = 9 := by
    have heq := Subgroup.equivMapOfInjective R3_sub.toSubgroup N5.subtype N5.subtype_injective
    exact (Nat.card_congr heq.toEquiv.symm).trans hR3_sub_card
  have hR3_le_N5 : R3 ≤ N5 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  -- Show `R3` centralizes `P5` because `|MulAut P5| = 4` is coprime to `|R3| = 9`!
  have hcyc5 : IsCyclic P5 := isCyclic_of_prime_card hP5_card
  have hAut5 : Nat.card (MulAut P5) = 4 := by
    rw [hcyc5.card_mulAut, hP5_card]; decide
  let conj5 : R3 →* MulAut P5 := P5.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hR3_le_N5)
  have hconj5_triv : ∀ r : R3, conj5 r = 1 := by
    intro r
    have hd1 : orderOf (conj5 r) ∣ 9 := by
      have hd_r : orderOf r ∣ 9 := hR3_card ▸ orderOf_dvd_natCard r
      exact (orderOf_map_dvd conj5 r).trans hd_r
    have hd2 : orderOf (conj5 r) ∣ 4 := hAut5 ▸ orderOf_dvd_natCard (conj5 r)
    have hcop : Nat.Coprime 9 4 := by decide
    have h1 : orderOf (conj5 r) ∣ 1 := Nat.dvd_gcd hd1 hd2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  have hP5_le_NR3 : P5.toSubgroup ≤ Subgroup.normalizer (R3 : Set S) := by
    intro x hx y
    have hcomm_xr : ∀ r ∈ R3, x * r = r * x := by
      intro r hr
      have hker : (⟨r, hR3_le_N5 hr⟩ : N5) ∈ P5.toSubgroup.normalizerMonoidHom.ker :=
        MonoidHom.mem_ker.mpr (hconj5_triv ⟨r, hr⟩)
      rw [Subgroup.normalizerMonoidHom_ker] at hker
      exact hker x hx
    constructor
    · intro hy
      have hc := hcomm_xr y hy
      have heq : x * y * x⁻¹ = y := by rw [hc, mul_inv_cancel_right]
      change x * y * x⁻¹ ∈ R3
      rwa [heq]
    · intro hxy
      change x * y * x⁻¹ ∈ R3 at hxy
      have hxinv : x⁻¹ ∈ P5.toSubgroup := P5.toSubgroup.inv_mem hx
      have hc := hcomm_xr (x * y * x⁻¹) hxy
      have heq : y = x * y * x⁻¹ := by
        calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
          _ = x⁻¹ * (x * (x * y * x⁻¹)) := by rw [mul_assoc, ← hc]
          _ = x * y * x⁻¹ := inv_mul_cancel_left _ _
      rwa [heq]
  -- Also `R3 ≤ P3` for some `P3 : Sylow 3 S` (`|P3| = 27`), and `[P3 : R3] = 3` implies `P3 ≤ N(R3)`!
  obtain ⟨P3, hR3_le_P3⟩ :=
    (IsPGroup.of_card (p := 3) (n := 2) hR3_card).exists_le_sylow
  have hP3_le_NR3 : P3.toSubgroup ≤ Subgroup.normalizer (R3 : Set S) := by
    let H3 : Subgroup P3.toSubgroup := R3.subgroupOf P3.toSubgroup
    have hH3_card : Nat.card H3 = 9 := (Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hR3_le_P3 z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hR3_card
    have hH3_idx : H3.index = 3 := by
      have hm := H3.index_mul_card
      rw [hH3_card, show Nat.card P3.toSubgroup = 27 from hP3_card P3] at hm
      omega
    have hH3_norm : H3.Normal :=
      normal_of_card_27_index_3 (hP3_card P3) H3 hH3_idx
    intro g hg y
    constructor
    · intro hy
      have hconj := hH3_norm.conj_mem ⟨y, hR3_le_P3 hy⟩ hy ⟨g, hg⟩
      exact hconj
    · intro hgy
      change g * y * g⁻¹ ∈ R3 at hgy
      have hconj := hH3_norm.conj_mem ⟨g * y * g⁻¹, hR3_le_P3 hgy⟩ hgy ⟨g⁻¹, P3.toSubgroup.inv_mem hg⟩
      change g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ ∈ R3 at hconj
      have heq : g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ = y := by group
      rwa [heq] at hconj
  let NR3 := Subgroup.normalizer (R3 : Set S)
  have h5_dvd_N : 5 ∣ Nat.card NR3 := by
    rw [← show Nat.card P5.toSubgroup = 5 from hP5_card]
    exact Subgroup.card_dvd_of_le hP5_le_NR3
  have h27_dvd_N : 27 ∣ Nat.card NR3 := by
    rw [← show Nat.card P3.toSubgroup = 27 from hP3_card P3]
    exact Subgroup.card_dvd_of_le hP3_le_NR3
  have h135_dvd_N : 135 ∣ Nat.card NR3 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h27_dvd_N h5_dvd_N
  have hNR3_ne_top : NR3 ≠ ⊤ := by
    intro htop
    have hR3_norm : R3.Normal := by
      rw [← Subgroup.normalizer_eq_top_iff]; exact htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R3 hR3_norm with hbot | hRtop
    · rw [hbot, Subgroup.card_bot] at hR3_card; omega
    · rw [hRtop, Subgroup.card_top, hcard] at hR3_card; omega
  obtain ⟨d, hd⟩ := h135_dvd_N
  have hmul_N := NR3.index_mul_card
  rw [hd, hcard] at hmul_N
  have hidx_dvd7 : NR3.index ∣ 7 := ⟨d, by
    have h1 : 135 * (NR3.index * d) = 135 * 7 := by
      calc 135 * (NR3.index * d) = NR3.index * (135 * d) := by ring
        _ = 945 := hmul_N
    exact (Nat.eq_of_mul_eq_mul_left (by decide) h1).symm⟩
  have hidx_le7 : NR3.index ≤ 7 := Nat.le_of_dvd (by decide) hidx_dvd7
  have hidx_ne1 : NR3.index ≠ 1 := fun h1 => hNR3_ne_top (Subgroup.index_eq_one.mp h1)
  have hidx7 : NR3.index = 7 := by
    set ci := NR3.index
    interval_cases ci <;> omega
  have hdvd_fact := card_dvd_index_factorial NR3 hNR3_ne_top
  rw [hcard, hidx7] at hdvd_fact
  revert hdvd_fact; decide

/-- **No odd-order finite nonabelian simple group has order `< 1000`**. -/
theorem not_odd_simple_lt_1000 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S))
    (hcube : ((Nat.card S).minFac) ^ 3 ∣ Nat.card S) (hlt1000 : Nat.card S < 1000) :
    False := by
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hp_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hp3_lt : p ^ 3 < 10 ^ 3 := (Nat.le_of_dvd (by omega) hcube).trans_lt hlt1000
  have hp_lt10 : p < 10 := by
    by_contra hge10
    have : 10 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hp_357 : p = 3 ∨ p = 5 ∨ p = 7 := by
    have hnp4 : p ≠ 4 := fun h => by rw [h] at hp; revert hp; decide
    have hnp6 : p ≠ 6 := fun h => by rw [h] at hp; revert hp; decide
    have hnp8 : p ≠ 8 := fun h => by rw [h] at hp; revert hp; decide
    have hnp9 : p ≠ 9 := fun h => by rw [h] at hp; revert hp; decide
    omega
  obtain ⟨m, hm_eq⟩ := hcube
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have h0 : m = 0 := by omega
    rw [h0, mul_zero] at hm_eq; omega
  have hm_odd : Odd m := by
    by_contra hmev
    have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hmev)
    have h2S : 2 ∣ Nat.card S := hm_eq ▸ dvd_mul_of_dvd_right h2m _
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2S)
  rcases hp_357 with hp3 | hp5 | hp7
  · -- Case `p = 3`: `Nat.card S = 27 * m`, `1 ≤ m ≤ 37`, `Odd m` (`m = 2 * j + 1`, `j < 19`)!
    rw [hp3] at hm_eq
    change Nat.card S = 27 * m at hm_eq
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj_lt19 : j < 19 := by omega
    interval_cases j
    · exact not_card_prime_pow hnc 3 3 (by decide) (by omega) -- m = 1: 27
    · exact not_card_prime_pow hnc 3 4 (by decide) (by omega) -- m = 3: 81
    · exact not_card_eq_pow_mul_of_not_dvd_fact (S := S) 3 3 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 5: 135
    · exact not_card_eq_pow_mul_of_not_dvd_fact (S := S) 3 3 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 7: 189
    · exact not_card_prime_pow hnc 3 5 (by decide) (by omega) -- m = 9: 243
    · exact not_card_eq_pow_mul_unique_sylow hnc 11 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 11: 297
    · exact not_simple_card_351 hnc (by omega) -- m = 13: 351
    · exact not_card_eq_pow_mul_of_not_dvd_fact (S := S) 3 4 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 15: 405
    · exact not_card_eq_pow_mul_unique_sylow hnc 17 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 17: 459
    · exact not_card_eq_pow_mul_unique_sylow hnc 19 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 19: 513
    · exact not_card_eq_pow_mul_of_not_dvd_fact (S := S) 3 4 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 21: 567
    · exact not_card_eq_pow_mul_unique_sylow hnc 23 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 23: 621
    · exact not_card_eq_pow_mul_unique_sylow hnc 5 2 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 25: 675
    · exact not_card_prime_pow hnc 3 6 (by decide) (by omega) -- m = 27: 729
    · exact not_card_eq_pow_mul_unique_sylow hnc 29 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 29: 783
    · exact not_card_eq_pow_mul_unique_sylow hnc 31 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 31: 837
    · exact not_card_eq_pow_mul_unique_sylow hnc 11 1 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 33: 891
    · exact not_simple_card_945 hnc (by omega) -- m = 35: 945
    · exact not_card_eq_pow_mul_unique_sylow hnc 37 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 37: 999
  · -- Case `p = 5`: `Nat.card S = 125 * m`, `1 ≤ m ≤ 7`, `Odd m`, `¬ 3 ∣ Nat.card S`!
    rw [hp5] at hm_eq
    change Nat.card S = 125 * m at hm_eq
    have hn3 : ¬ 3 ∣ Nat.card S := fun hd3 => by
      have hle : p ≤ 3 := hp_def ▸ Nat.minFac_le_of_dvd (by decide) hd3
      omega
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj_lt4 : j < 4 := by omega
    interval_cases j
    · exact not_card_prime_pow hnc 5 3 (by decide) (by omega) -- m = 1: 125
    · exfalso; exact hn3 ⟨125, by omega⟩ -- m = 3: 375
    · exact not_card_prime_pow hnc 5 4 (by decide) (by omega) -- m = 5: 625
    · exact not_card_eq_pow_mul_of_not_dvd_fact (S := S) 5 3 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 7: 875
  · -- Case `p = 7`: `Nat.card S = 343 * m`, `m < 3`, `Odd m` -> `m = 1`!
    rw [hp7] at hm_eq
    change Nat.card S = 343 * m at hm_eq
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj0 : j = 0 := by omega
    exact not_card_prime_pow hnc 7 3 (by decide) (by omega)

end OMA.OddSimpleLt1000

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1.H2 :=
  fun S _ _ _ hnc hodd hcube hlt => OMA.OddSimpleLt1000.not_odd_simple_lt_1000 S hnc hodd hcube hlt
