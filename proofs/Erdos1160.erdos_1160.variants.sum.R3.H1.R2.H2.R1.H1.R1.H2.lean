import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace OMA.SimpleSmallOrders

/-- Finiteness of `Sylow p S` for finite `S`. -/
lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

/-- Permutations conjugated along an equivalence form a `MulEquiv`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by
      ext y
      simp [Equiv.permCongr_apply] }

/-- Number of non-identity elements of a finite subgroup `H`. -/
lemma nat_card_subtype_val_ne_one {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : H // x.1 ≠ 1} = Nat.card H - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // x.1 ≠ 1} := Fintype.ofFinite _
  let e : Option {x : H // x.1 ≠ 1} ≃ H :=
    { toFun := fun o => match o with | none => 1 | some x => x.1
      invFun := fun y => if h : y.1 = 1 then none else some ⟨y, h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some x => simp [x.2]
      right_inv := fun y => by
        by_cases h : y.1 = 1
        · dsimp; rw [dif_pos h]; exact Subtype.ext h.symm
        · dsimp; rw [dif_neg h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  omega

/-- A finite nonabelian simple group cannot be a `p`-group. -/
lemma not_isPGroup_of_simple_noncomm {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hP : IsPGroup p S) : False := by
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

/-- A finite nonabelian simple group cannot have prime-power order `p ^ k`. -/
lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  exact not_isPGroup_of_simple_noncomm hnc (IsPGroup.of_card hcard)

/-- Coset action on `S ⧸ H` is faithful for any proper subgroup `H < S` of a simple group `S`. -/
lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    have hex : ∃ g : S, g ∉ H := by
      by_contra! hall
      exact hH (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨g, hg⟩ := hex
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by
      rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hmk : (QuotientGroup.mk g : S ⧸ H) = QuotientGroup.mk 1 := hsmul.symm.trans hact
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hmk
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

/-- Coset representation: for any proper subgroup `H < S` of a simple group `S`,
`|S| ∣ [S : H]!`. -/
lemma card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card S ∣ H.index.factorial := by
  classical
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hinj : Function.Injective φ := toPermHom_quotient_injective H hH
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_eq : Nat.card S = Nat.card φ.range :=
    Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (S ⧸ H)) :=
    φ.range.card_subgroup_dvd_card
  rw [hcard_eq]
  refine hdvd.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

/-- Cardinality of a Sylow `p`-subgroup when `|S| = p ^ k * m` with `p ∤ m`. -/
lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

/-- Sylow index test: if `|S| = p ^ k * m` with `p ∤ m`, `1 < m`, and `|S| ∤ m!`,
then `S` cannot be simple. -/
lemma not_card_eq_pow_mul_of_not_dvd_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (p ^ k * m ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k :=
    sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx
    omega
  have hdvd := card_dvd_index_factorial P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

/-- In a finite nonabelian simple group `S`, every prime `p ∣ |S|` has `2 ≤ |Sylow p S|`. -/
lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hle1 : Nat.card (Sylow p S) ≤ 1 := by omega
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp hle1
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change Nat.card P.toSubgroup > 1 at hP_gt1
    rw [hbot] at hP_gt1
    simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1
    rw [htop] at h1
    simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If Sylow `p`-subgroups of `S` have prime order `p`, then `S` contains at least
`|Sylow p S| * (p - 1)` elements of order `p`. -/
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
    exact (nat_card_subtype_val_ne_one P.toSubgroup).trans (by rw [show Nat.card P.toSubgroup = p from hP_card P])
  have hSrc_card : Fintype.card Src = Nat.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hcard_fib P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [← hSrc_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj


/-! ### Part 2: Classification of Simple Groups of Order `60` (`S ≃* A_5`) and 2-Generation -/

/-- Any group of order `4` is commutative. -/
lemma comm_of_card_four {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 4) :
    IsMulCommutative G := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hcard

/-- If a finite nonabelian simple group `S` of order `60` has a subgroup `H` of index `5`,
then `S ≃* alternatingGroup (Fin 5)`. -/
lemma iso_alternating_of_index_five {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60)
    (H : Subgroup S) (hidx : H.index = 5) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hH_ne_top : H ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective H hH_ne_top
  let φ : S →* Equiv.Perm (Fin 5) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin 5) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  let φ_alt : S →* alternatingGroup (Fin 5) :=
    { toFun := fun x => ⟨φ x, hmem_alt x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b) }
  have hφ_alt_inj : Function.Injective φ_alt := fun a b h =>
    hφ_inj (congrArg Subtype.val h)
  have hcard_alt : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
  have hcard_S : Fintype.card S = 60 := by rwa [← Nat.card_eq_fintype_card]
  have hbij : Function.Bijective φ_alt := (Fintype.bijective_iff_injective_and_card φ_alt).mpr
    ⟨hφ_alt_inj, hcard_S.trans hcard_alt.symm⟩
  exact ⟨MulEquiv.ofBijective φ_alt hbij⟩

/-- Every finite nonabelian simple group `S` of order `60` is isomorphic to `alternatingGroup (Fin 5)`. -/
theorem simple_order_60_equiv_A5 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P =>
    sylow_card_of_eq_pow_mul 2 2 15 (by decide) (by decide) (by decide) hcard P
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have h2_idx : P₀.toSubgroup.index = 15 := by
    have h := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at h
    rw [hP2_card P₀, hcard] at h; omega
  have h2_dvd : Nat.card (Sylow 2 S) ∣ 15 := h2_idx ▸ Sylow.card_dvd_index P₀
  have h2_le15 : Nat.card (Sylow 2 S) ≤ 15 := Nat.le_of_dvd (by decide) h2_dvd
  have hn2_cases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 5 ∨
      Nat.card (Sylow 2 S) = 15 := by
    set c2 := Nat.card (Sylow 2 S)
    interval_cases c2 <;> omega
  have hnorm_idx : (Subgroup.normalizer (P₀ : Set S)).index = Nat.card (Sylow 2 S) :=
    (Sylow.card_eq_index_normalizer P₀).symm
  rcases hn2_cases with hc3 | hc5 | hc15
  · exfalso
    have hidx3 : (Subgroup.normalizer (P₀ : Set S)).index = 3 := hnorm_idx.trans hc3
    have hne_top : Subgroup.normalizer (P₀ : Set S) ≠ ⊤ := by
      intro htop; rw [htop, Subgroup.index_top] at hidx3; omega
    have hdvd := card_dvd_index_factorial (Subgroup.normalizer (P₀ : Set S)) hne_top
    rw [hcard, hidx3] at hdvd
    revert hdvd; decide
  · exact iso_alternating_of_index_five hnc hcard (Subgroup.normalizer (P₀ : Set S))
      (hnorm_idx.trans hc5)
  · by_cases hex_inter : ∃ P₁ P₂ : Sylow 2 S, P₁ ≠ P₂ ∧ P₁.toSubgroup ⊓ P₂.toSubgroup ≠ ⊥
    · obtain ⟨P₁, P₂, hne12, hI_ne_bot⟩ := hex_inter
      obtain ⟨t, ht_mem, ht_ne1⟩ : ∃ t ∈ P₁.toSubgroup ⊓ P₂.toSubgroup, t ≠ (1 : S) := by
        by_contra! hall
        exact hI_ne_bot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
      have hcomm₁ : IsMulCommutative P₁.toSubgroup := comm_of_card_four (hP2_card P₁)
      have hcomm₂ : IsMulCommutative P₂.toSubgroup := comm_of_card_four (hP2_card P₂)
      let C := Subgroup.centralizer ({t} : Set S)
      have hP1_le_C : P₁.toSubgroup ≤ C := by
        intro x hx y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hcomm₁.is_comm.comm ⟨t, ht_mem.1⟩ ⟨x, hx⟩)
      have hP2_le_C : P₂.toSubgroup ≤ C := by
        intro x hx y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hcomm₂.is_comm.comm ⟨t, ht_mem.2⟩ ⟨x, hx⟩)
      have h4_dvd_C : 4 ∣ Nat.card C := by
        rw [← show Nat.card P₁.toSubgroup = 4 from hP2_card P₁]
        exact Subgroup.card_dvd_of_le hP1_le_C
      have h4_lt_C : 4 < Nat.card C := by
        by_contra hle4
        have hc4 : Nat.card C = 4 := by
          have hpos : 0 < Nat.card C := Nat.card_pos
          have := Nat.le_of_dvd hpos h4_dvd_C; omega
        have eq_C : ∀ (P : Sylow 2 S), P.toSubgroup ≤ C → P.toSubgroup = C := fun P hle => by
          let _ : Fintype P.toSubgroup := Fintype.ofFinite _
          let _ : Fintype C := Fintype.ofFinite _
          let inc (x : P.toSubgroup) : C := ⟨x.1, hle x.2⟩
          have hinj : Function.Injective inc := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : C → S) h)
          have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              show Nat.card P.toSubgroup = 4 from hP2_card P, hc4]⟩
          apply le_antisymm hle
          intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
          have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
        exact hne12 (Sylow.ext ((eq_C P₁ hP1_le_C).trans (eq_C P₂ hP2_le_C).symm))
      have hC_ne_top : C ≠ ⊤ := by
        intro htop
        have ht_cent : t ∈ Subgroup.center S := by
          rw [Subgroup.mem_center_iff]
          intro g
          have hgC : g ∈ C := htop ▸ Subgroup.mem_top g
          exact (hgC t rfl).symm
        have hZ_ne_bot : Subgroup.center S ≠ ⊥ := by
          intro hbot; exact ht_ne1 (Subgroup.mem_bot.mp (hbot ▸ ht_cent))
        have hZ_top : Subgroup.center S = ⊤ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
            hZ_ne_bot
        exact hnc ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top b) a⟩⟩
      have hC_dvd_60 : Nat.card C ∣ 60 := hcard ▸ C.card_subgroup_dvd_card
      have hC_lt_60 : Nat.card C < 60 := by
        by_contra hge60
        have hc60 : Nat.card C = 60 := le_antisymm (Nat.le_of_dvd (by decide) hC_dvd_60) (by omega)
        have hidx1 : C.index = 1 := by
          have hm := C.index_mul_card; rw [hc60, hcard] at hm; omega
        exact hC_ne_top (Subgroup.index_eq_one.mp hidx1)
      have hC_12_or_20 : Nat.card C = 12 ∨ Nat.card C = 20 := by
        set c := Nat.card C
        interval_cases c <;> omega
      rcases hC_12_or_20 with hc12 | hc20
      · have hidx5 : C.index = 5 := by
          have hm := C.index_mul_card; rw [hc12, hcard] at hm; omega
        exact iso_alternating_of_index_five hnc hcard C hidx5
      · exfalso
        have hidx3 : C.index = 3 := by
          have hm := C.index_mul_card; rw [hc20, hcard] at hm; omega
        have hdvd := card_dvd_index_factorial C hC_ne_top
        rw [hcard, hidx3] at hdvd
        revert hdvd; decide
    · exfalso
      have hall_triv : ∀ P₁ P₂ : Sylow 2 S, P₁ ≠ P₂ → P₁.toSubgroup ⊓ P₂.toSubgroup = ⊥ :=
        fun P₁ P₂ hne => Classical.byContradiction fun h => hex_inter ⟨P₁, P₂, hne, h⟩
      have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
      have hP5_card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P =>
        sylow_card_of_eq_pow_mul 5 1 12 (by decide) (by decide) (by decide) hcard P
      let P5₀ : Sylow 5 S := Classical.arbitrary _
      have h5_idx : P5₀.toSubgroup.index = 12 := by
        have h := P5₀.toSubgroup.index_mul_card
        change P5₀.toSubgroup.index * Nat.card P5₀ = Nat.card S at h
        rw [hP5_card P5₀, hcard] at h; omega
      have h5_dvd : Nat.card (Sylow 5 S) ∣ 12 := h5_idx ▸ Sylow.card_dvd_index P5₀
      have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
      have hn5 : Nat.card (Sylow 5 S) = 6 := by
        have hle : Nat.card (Sylow 5 S) ≤ 12 := Nat.le_of_dvd (by decide) h5_dvd
        set c5 := Nat.card (Sylow 5 S)
        interval_cases c5 <;> omega
      have hc5 := card_orderOf_prime_ge_sylow_mul (p := 5) (by decide) hP5_card
      rw [hn5] at hc5
      let _ : Fintype S := Fintype.ofFinite S
      let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
      let _ : ∀ P : Sylow 2 S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
      let Src2 := Σ P : Sylow 2 S, {x : P // x.1 ≠ 1}
      let _ : Fintype Src2 := Sigma.instFintype
      let E5 := {g : S // orderOf g = 5}
      let _ : Fintype E5 := Fintype.ofFinite E5
      have hSrc2_card : Fintype.card Src2 = 45 := by
        have hfib : ∀ P : Sylow 2 S, Fintype.card {x : P // x.1 ≠ 1} = 3 := by
          intro P
          rw [← Nat.card_eq_fintype_card]
          exact (nat_card_subtype_val_ne_one P.toSubgroup).trans
            (by rw [show Nat.card P.toSubgroup = 4 from hP2_card P])
        rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hfib P,
          Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc15, smul_eq_mul]
      let emb : E5 ⊕ Src2 → S := fun s =>
        match s with
        | Sum.inl g => g.1
        | Sum.inr ⟨_, x⟩ => x.1.1
      have hord_dvd4 : ∀ (P : Sylow 2 S) (x : P), orderOf x.1 ∣ 4 := fun P x => by
        have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
        rwa [hP2_card P, ← Subgroup.orderOf_coe x] at hd0
      have hemb_inj : Function.Injective emb := by
        rintro (a | ⟨P₁, x₁, hx₁⟩) (b | ⟨P₂, x₂, hx₂⟩) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exfalso; have hd := hord_dvd4 P₂ x₂
          rw [← show a.1 = x₂.1 from h, a.2] at hd; omega
        · exfalso; have hd := hord_dvd4 P₁ x₁
          rw [show x₁.1 = b.1 from h, b.2] at hd; omega
        · by_cases hP : P₁ = P₂
          · subst hP
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext h))))
          · exfalso
            have hmem : x₁.1 ∈ P₁.toSubgroup ⊓ P₂.toSubgroup :=
              ⟨x₁.2, (show x₁.1 = x₂.1 from h) ▸ x₂.2⟩
            rw [hall_triv P₁ P₂ hP, Subgroup.mem_bot] at hmem
            exact hx₁ hmem
      have hsum := Fintype.card_le_of_injective emb hemb_inj
      rw [Fintype.card_sum, hSrc2_card, ← Nat.card_eq_fintype_card (α := E5),
        ← Nat.card_eq_fintype_card (α := S), hcard] at hsum
      change 6 * 4 ≤ Nat.card E5 at hc5
      omega


/-- Concrete generators of `alternatingGroup (Fin 5)`. -/
def genU_perm : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def genV_perm : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

lemma eval_perm_eq {p q : Equiv.Perm (Fin 5)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) (h4 : p 4 = q 4) :
    p = q :=
  Equiv.ext fun x => by
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- `alternatingGroup (Fin 5)` is generated by two elements (`u = (0 1 2 3 4)` and `v = (0 1)(2 3)`). -/
theorem alternatingGroup_fin5_two_gen :
    ∃ u v : alternatingGroup (Fin 5),
      Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  have hu_alt : genU_perm ∈ alternatingGroup (Fin 5) := by
    dsimp [genU_perm]
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  have hv_alt : genV_perm ∈ alternatingGroup (Fin 5) := by
    dsimp [genV_perm]
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  let u : alternatingGroup (Fin 5) := ⟨genU_perm, hu_alt⟩
  let v : alternatingGroup (Fin 5) := ⟨genV_perm, hv_alt⟩
  refine ⟨u, v, ?_⟩
  let K := Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5)))
  have huK : u ∈ K := Subgroup.subset_closure (by simp)
  have hvK : v ∈ K := Subgroup.subset_closure (by simp)
  let c := u * v
  have hcK : c ∈ K := K.mul_mem huK hvK
  have hord_u : orderOf u = 5 := by
    rw [← Subgroup.orderOf_coe u]
    have hne : genU_perm ≠ 1 := fun h => by
      have h0 := Equiv.Perm.ext_iff.mp h 0
      simp [genU_perm, Equiv.swap_apply_def] at h0
    have hp5 : genU_perm ^ 5 = 1 :=
      eval_perm_eq
        (by simp [genU_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, pow_succ, Equiv.swap_apply_def])
    have hdvd := orderOf_dvd_of_pow_eq_one hp5
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd with h1 | h5
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h5
  have hord_c : orderOf c = 3 := by
    rw [← Subgroup.orderOf_coe c]
    change orderOf (genU_perm * genV_perm) = 3
    have hne : genU_perm * genV_perm ≠ 1 := fun h => by
      have h0 := Equiv.Perm.ext_iff.mp h 0
      simp [genU_perm, genV_perm, Equiv.swap_apply_def] at h0
    have hp3 : (genU_perm * genV_perm) ^ 3 = 1 :=
      eval_perm_eq
        (by simp [genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
        (by simp [genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
    have hdvd := orderOf_dvd_of_pow_eq_one hp3
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h3
  have h5_dvd : 5 ∣ Nat.card K := by
    have hdvd : orderOf (⟨u, huK⟩ : K) ∣ Nat.card K := orderOf_dvd_natCard _
    rwa [← Subgroup.orderOf_coe, hord_u] at hdvd
  have h3_dvd : 3 ∣ Nat.card K := by
    have hdvd : orderOf (⟨c, hcK⟩ : K) ∣ Nat.card K := orderOf_dvd_natCard _
    rwa [← Subgroup.orderOf_coe, hord_c] at hdvd
  -- Construct two distinct commuting involutions `a, b ∈ K` (`w1 = c * (u^2 * c * u^3)`, `w2 = c * w1 * c^2`)!
  let d := u ^ 2 * c * u ^ 3
  have hdK : d ∈ K := K.mul_mem (K.mul_mem (K.pow_mem huK 2) hcK) (K.pow_mem huK 3)
  let w1 := c * d
  have hw1K : w1 ∈ K := K.mul_mem hcK hdK
  let w2 := c * w1 * c ^ 2
  have hw2K : w2 ∈ K := K.mul_mem (K.mul_mem hcK hw1K) (K.pow_mem hcK 2)
  have hw1_eval : (w1 : Equiv.Perm (Fin 5)) = Equiv.swap 0 2 * Equiv.swap 1 4 :=
    eval_perm_eq
      (by simp [w1, d, c, u, v, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w1, d, c, u, v, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w1, d, c, u, v, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w1, d, c, u, v, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w1, d, c, u, v, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
  have hw2_eval : (w2 : Equiv.Perm (Fin 5)) = Equiv.swap 0 1 * Equiv.swap 2 4 :=
    eval_perm_eq
      (by simp [w2, c, u, v, hw1_eval, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w2, c, u, v, hw1_eval, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w2, c, u, v, hw1_eval, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w2, c, u, v, hw1_eval, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
      (by simp [w2, c, u, v, hw1_eval, genU_perm, genV_perm, pow_succ, Equiv.swap_apply_def])
  obtain ⟨a, b, ha2, hb2, hab, ha_ne1, hb_ne1, hab_ne⟩ :
      ∃ a b : K, a * a = 1 ∧ b * b = 1 ∧ a * b = b * a ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
    refine ⟨⟨w1, hw1K⟩, ⟨w2, hw2K⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Subtype.ext; apply Subtype.ext
      change (w1 : Equiv.Perm (Fin 5)) * (w1 : Equiv.Perm (Fin 5)) = 1
      rw [hw1_eval]
      exact eval_perm_eq
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def])
    · apply Subtype.ext; apply Subtype.ext
      change (w2 : Equiv.Perm (Fin 5)) * (w2 : Equiv.Perm (Fin 5)) = 1
      rw [hw2_eval]
      exact eval_perm_eq
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def])
    · apply Subtype.ext; apply Subtype.ext
      change (w1 : Equiv.Perm (Fin 5)) * (w2 : Equiv.Perm (Fin 5)) =
        (w2 : Equiv.Perm (Fin 5)) * (w1 : Equiv.Perm (Fin 5))
      rw [hw1_eval, hw2_eval]
      exact eval_perm_eq
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
        (by simp [Equiv.swap_apply_def])
    · intro h
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val h)) 0
      change (w1 : Equiv.Perm (Fin 5)) 0 = 0 at h0
      rw [hw1_eval] at h0; simp [Equiv.swap_apply_def] at h0
    · intro h
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val h)) 0
      change (w2 : Equiv.Perm (Fin 5)) 0 = 0 at h0
      rw [hw2_eval] at h0; simp [Equiv.swap_apply_def] at h0
    · intro h
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val h)) 0
      change (w1 : Equiv.Perm (Fin 5)) 0 = (w2 : Equiv.Perm (Fin 5)) 0 at h0
      rw [hw1_eval, hw2_eval] at h0; simp [Equiv.swap_apply_def] at h0
  have hab2 : (a * b) * (a * b) = 1 := by
    rw [mul_assoc, ← mul_assoc b a b, ← hab, mul_assoc a b b, hb2, mul_one, ha2]
  let V4 : Subgroup K :=
    { carrier := {x : K | x = 1 ∨ x = a ∨ x = b ∨ x = a * b}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
        · left; group
        · right; left; group
        · right; right; left; group
        · right; right; right; group
        · right; left; group
        · left; exact ha2
        · right; right; right; rfl
        · right; right; left; rw [← mul_assoc, ha2, one_mul]
        · right; right; left; group
        · right; right; right; exact hab.symm
        · left; exact hb2
        · right; left; rw [← mul_assoc, ← hab, mul_assoc, hb2, mul_one]
        · right; right; right; group
        · right; right; left; rw [hab, mul_assoc, ha2, mul_one]
        · right; left; rw [mul_assoc, hb2, mul_one]
        · left; exact hab2
      inv_mem' := by
        rintro x (rfl | rfl | rfl | rfl)
        · left; exact inv_one
        · right; left; exact inv_eq_of_mul_eq_one_right ha2
        · right; right; left; exact inv_eq_of_mul_eq_one_right hb2
        · right; right; right; exact inv_eq_of_mul_eq_one_right hab2 }
  have hV4_card : Nat.card V4 = 4 := by
    let f4 : Fin 4 → V4 := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
      | ⟨1, _⟩ => ⟨a, Or.inr (Or.inl rfl)⟩
      | ⟨2, _⟩ => ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩
      | ⟨3, _⟩ => ⟨a * b, Or.inr (Or.inr (Or.inr rfl))⟩
    have hab_ne1 : a * b ≠ 1 := fun h => by
      have h1 : a * (a * b) = a * 1 := congrArg (a * ·) h
      rw [← mul_assoc, ha2, one_mul, mul_one] at h1
      exact hab_ne h1.symm
    have ha_ne_ab : a ≠ a * b := fun h => by
      have h1 : a⁻¹ * a = a⁻¹ * (a * b) := congrArg (a⁻¹ * ·) h
      rw [inv_mul_cancel, inv_mul_cancel_left] at h1
      exact hb_ne1 h1.symm
    have hb_ne_ab : b ≠ a * b := fun h => by
      have h1 : b * b⁻¹ = (a * b) * b⁻¹ := congrArg (· * b⁻¹) h
      rw [mul_inv_cancel, mul_inv_cancel_right] at h1
      exact ha_ne1 h1.symm
    have hf4_inj : Function.Injective f4 := by
      intro i j h
      have hv : (f4 i).1 = (f4 j).1 := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> dsimp only [f4] at hv
      · rfl
      · exact absurd hv.symm ha_ne1
      · exact absurd hv.symm hb_ne1
      · exact absurd hv.symm hab_ne1
      · exact absurd hv ha_ne1
      · rfl
      · exact absurd hv hab_ne
      · exact absurd hv ha_ne_ab
      · exact absurd hv hb_ne1
      · exact absurd hv.symm hab_ne
      · rfl
      · exact absurd hv hb_ne_ab
      · exact absurd hv hab_ne1
      · exact absurd hv.symm ha_ne_ab
      · exact absurd hv.symm hb_ne_ab
      · rfl
    have hf4_surj : Function.Surjective f4 := by
      rintro ⟨x, rfl | rfl | rfl | rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f4 ⟨hf4_inj, hf4_surj⟩).symm).trans (Nat.card_fin 4)
  have h4_dvd : 4 ∣ Nat.card K := hV4_card ▸ V4.card_subgroup_dvd_card
  have h60_dvd : 60 ∣ Nat.card K := by
    have h15 : 15 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3_dvd h5_dvd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4_dvd h15
  have hcard_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hK_dvd_60 : Nat.card K ∣ 60 := hcard_A5 ▸ K.card_subgroup_dvd_card
  have hK_eq_60 : Nat.card K = 60 := Nat.dvd_antisymm hK_dvd_60 h60_dvd
  have hidx1 : K.index = 1 := by
    have hm := K.index_mul_card; rw [hK_eq_60, hcard_A5] at hm; omega
  exact Subgroup.index_eq_one.mp hidx1

end OMA.SimpleSmallOrders

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1.H2 := by
  intro S _ _ _ hnc hcard
  obtain ⟨e⟩ := OMA.SimpleSmallOrders.simple_order_60_equiv_A5 S hnc hcard
  obtain ⟨u, v, htop⟩ := OMA.SimpleSmallOrders.alternatingGroup_fin5_two_gen
  refine ⟨e.symm u, e.symm v, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : e x ∈ Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5))) := by
    rw [htop]; trivial
  have hmap : (Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5)))).map e.symm.toMonoidHom ≤
      Subgroup.closure ({e.symm u, e.symm v} : Set S) := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  exact hmap ⟨e x, hx, e.symm_apply_apply x⟩

