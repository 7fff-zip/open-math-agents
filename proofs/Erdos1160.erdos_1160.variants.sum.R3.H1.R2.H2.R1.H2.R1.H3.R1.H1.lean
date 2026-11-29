import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H1`.
-/

namespace OMA.BurnsideMinFacCube

/-- Finiteness of `Sylow p S` for finite `S`. -/
lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

/-- A finite nonabelian simple group cannot have prime-power order `p ^ k`. -/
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

/-- Helper: `x ^ (n % p) = x ^ n` when `x ^ p = 1`. -/
lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/-- Number of elements of `α` outside a predicate `Q` equals `|α| - |{x // Q x}|`. -/
lemma nat_card_compl_subtype {α : Type*} [Finite α] (Q : α → Prop) :
    Nat.card {x : α // ¬ Q x} = Nat.card α - Nat.card {x : α // Q x} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsum : Fintype.card ({x : α // Q x} ⊕ {x : α // ¬ Q x}) = Fintype.card α :=
    Fintype.card_congr (Equiv.sumCompl Q)
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hsum
  omega

/-- Evaluation homomorphism `Multiplicative (ZMod p × ZMod p) →* G` for commuting `u₁, u₂` of exponent `p`. -/
def evalPairHom {G : Type*} [Group G] (hcomm : IsMulCommutative G) {p : ℕ} [NeZero p]
    (hexp : ∀ x : G, x ^ p = 1) (u₁ u₂ : G) :
    Multiplicative (ZMod p × ZMod p) →* G where
  toFun m := u₁ ^ (Multiplicative.toAdd m).1.val * u₂ ^ (Multiplicative.toAdd m).2.val
  map_one' := by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (0 : ZMod p).val = 1
    simp
  map_mul' m n := by
    let a₁ := (Multiplicative.toAdd m).1
    let b₁ := (Multiplicative.toAdd m).2
    let a₂ := (Multiplicative.toAdd n).1
    let b₂ := (Multiplicative.toAdd n).2
    change u₁ ^ (a₁ + a₂).val * u₂ ^ (b₁ + b₂).val =
      (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_eq_pow (hexp u₁), pow_mod_eq_pow (hexp u₂),
      pow_add, pow_add]
    have hc : u₂ ^ b₁.val * u₁ ^ a₂.val = u₁ ^ a₂.val * u₂ ^ b₁.val :=
      hcomm.is_comm.comm _ _
    calc (u₁ ^ a₁.val * u₁ ^ a₂.val) * (u₂ ^ b₁.val * u₂ ^ b₂.val)
        = u₁ ^ a₁.val * (u₁ ^ a₂.val * u₂ ^ b₁.val) * u₂ ^ b₂.val := by group
      _ = u₁ ^ a₁.val * (u₂ ^ b₁.val * u₁ ^ a₂.val) * u₂ ^ b₂.val := by rw [hc]
      _ = (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val) := by group

/-- `evalPairHom` is bijective when `|G| = p ^ 2`, `u₁ ≠ 1`, and `u₂ ∉ zpowers u₁`. -/
lemma evalPairHom_bijective {G : Type*} [Group G] [Finite G] (hcomm : IsMulCommutative G)
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ x : G, x ^ p = 1) {u₁ u₂ : G} (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ∉ Subgroup.zpowers u₁) :
    Function.Bijective (evalPairHom hcomm hexp u₁ u₂) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Fintype G := Fintype.ofFinite G
  let φ := evalPairHom hcomm hexp u₁ u₂
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro m hm
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    have hprod : u₁ ^ a.val * u₂ ^ b.val = 1 := MonoidHom.mem_ker.mp hm
    have hb0 : b = 0 := by
      by_contra hb_ne
      let c : ZMod p := b⁻¹
      have hbc : b * c = 1 := mul_inv_cancel₀ hb_ne
      have hbc_val : (b.val * c.val) % p = 1 := by
        have h1 := congrArg ZMod.val hbc
        rwa [ZMod.val_mul, ZMod.val_one p] at h1
      have hpow_c : (u₁ ^ a.val * u₂ ^ b.val) ^ c.val = 1 := by rw [hprod, one_pow]
      have hcomm_ab : Commute (u₁ ^ a.val) (u₂ ^ b.val) := hcomm.is_comm.comm _ _
      rw [hcomm_ab.mul_pow, ← pow_mul, ← pow_mul, ← pow_mod_eq_pow (hexp u₂), hbc_val, pow_one] at hpow_c
      have hu₂_eq : u₂ = (u₁ ^ (a.val * c.val))⁻¹ := (inv_eq_of_mul_eq_one_right hpow_c).symm
      rw [hu₂_eq] at hu₂
      exact hu₂ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) _))
    have ha0 : a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hprod
      have hord_u₁ : orderOf u₁ = p := by
        have hd := orderOf_dvd_of_pow_eq_one (hexp u₁)
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) hu₁
        · exact hp_eq
      have hdvd_a : p ∣ a.val := by
        have hd0 := orderOf_dvd_of_pow_eq_one hprod
        rwa [hord_u₁] at hd0
      have ha_val0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a a.val_lt
      exact (ZMod.val_eq_zero a).mp ha_val0
    have hm_zero : Multiplicative.toAdd m = (0, 0) := Prod.ext ha0 hb0
    exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective hm_zero)
  have hcard_dom : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card G := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card,
      ← sq, ← Nat.card_eq_fintype_card, hcard]
  exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_dom⟩

/-- If `G` is a finite group of order `p ^ 2` (`p` prime) that is not cyclic, then
`Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p)`. -/
lemma card_mulAut_of_card_prime_sq_not_cyclic {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2) (hncyc : ¬ IsCyclic G) :
    Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hcard
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Finite (MulAut G) :=
    Finite.of_injective (fun φ : MulAut G => (φ : G → G)) DFunLike.coe_injective
  let _ : Fintype (MulAut G) := Fintype.ofFinite _
  have hexp : ∀ x : G, x ^ p = 1 := by
    intro x
    have hdvd : orderOf x ∣ p ^ 2 := hcard ▸ orderOf_dvd_natCard x
    obtain ⟨i, hi_le, hord⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases i
    · rw [pow_zero] at hord
      rw [orderOf_eq_one_iff.mp hord, one_pow]
    · rw [pow_one] at hord
      rw [← hord]; exact pow_orderOf_eq_one x
    · exfalso; apply hncyc
      have hz_card : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hord]
      have hbij : Function.Bijective (Subgroup.zpowers x).subtype :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subgroup.subtype_injective _,
            by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hcard]⟩
      refine ⟨⟨x, fun y => ?_⟩⟩
      obtain ⟨z, rfl⟩ := hbij.2 y
      exact z.2
  have hord_ne1 : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => by
    have hd := orderOf_dvd_of_pow_eq_one (hexp x)
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hx
    · exact hp_eq
  have hgt1 : 1 < Nat.card G := by
    rw [hcard]; calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨e₁, he₁_ne1⟩ := exists_ne (1 : G)
  have hex_e₂ : ∃ e₂ : G, e₂ ∉ Subgroup.zpowers e₁ := by
    by_contra! hall
    have htop : Subgroup.zpowers e₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
    have hc : Nat.card (Subgroup.zpowers e₁) = p := by rw [Nat.card_zpowers, hord_ne1 e₁ he₁_ne1]
    rw [htop, Subgroup.card_top, hcard] at hc
    have hp2 : p ^ 1 = p ^ 2 := by rw [pow_one]; exact hc.symm
    have := Nat.pow_right_injective hp.one_lt hp2
    omega
  obtain ⟨e₂, he₂_not⟩ := hex_e₂
  let Φ₀ : Multiplicative (ZMod p × ZMod p) ≃* G :=
    MulEquiv.ofBijective (evalPairHom hcomm hexp e₁ e₂)
      (evalPairHom_bijective hcomm hp hcard hexp he₁_ne1 he₂_not)
  let m₁ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (1, 0)
  let m₂ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (0, 1)
  have hval_one : (1 : ZMod p).val = 1 := ZMod.val_one p
  have heval_m₁ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₁ = u₁ := fun u₁ u₂ => by
    change u₁ ^ (1 : ZMod p).val * u₂ ^ (0 : ZMod p).val = u₁
    rw [hval_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have heval_m₂ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₂ = u₂ := fun u₁ u₂ => by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (1 : ZMod p).val = u₂
    rw [ZMod.val_zero, hval_one, pow_zero, pow_one, one_mul]
  let BasisSet := Σ u₁ : {x : G // x ≠ 1}, {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1}
  have basis_ext : ∀ s₁ s₂ : BasisSet, s₁.1.1 = s₂.1.1 → s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ rfl rfl
    rfl
  let toBasis (φ : MulAut G) : BasisSet :=
    ⟨⟨φ e₁, fun h => he₁_ne1 (φ.injective (h.trans (map_one φ).symm))⟩,
     ⟨φ e₂, fun ⟨k, hk⟩ => he₂_not ⟨k, φ.injective (by simpa [map_zpow] using hk)⟩⟩⟩
  let ofBasis (b : BasisSet) : MulAut G :=
    Φ₀.symm.trans (MulEquiv.ofBijective (evalPairHom hcomm hexp b.1.1 b.2.1)
      (evalPairHom_bijective hcomm hp hcard hexp b.1.2 b.2.2))
  have hleft : Function.LeftInverse ofBasis toBasis := by
    intro φ
    apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := Φ₀.surjective x
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    change evalPairHom hcomm hexp (φ e₁) (φ e₂) (Φ₀.symm (Φ₀ m)) = φ (Φ₀ m)
    rw [Φ₀.symm_apply_apply]
    change (φ e₁) ^ a.val * (φ e₂) ^ b.val = φ (e₁ ^ a.val * e₂ ^ b.val)
    rw [map_mul, map_pow, map_pow]
  have hright : Function.RightInverse ofBasis toBasis := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    apply basis_ext
    · have hm₁ : Φ₀ m₁ = e₁ := heval_m₁ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₁ = u₁
      rw [← hm₁]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₁)) = u₁
      rw [Φ₀.symm_apply_apply, heval_m₁]
    · have hm₂ : Φ₀ m₂ = e₂ := heval_m₂ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₂ = u₂
      rw [← hm₂]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₂)) = u₂
      rw [Φ₀.symm_apply_apply, heval_m₂]
  have hcard_u₁ : Fintype.card {x : G // x ≠ 1} = p ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x = 1)
    have hunit : Nat.card {x : G // x = 1} = 1 := Nat.card_unique
    rw [hcard, hunit] at h1
    exact h1
  have hcard_u₂ : ∀ u₁ : {x : G // x ≠ 1},
      Fintype.card {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1} = p ^ 2 - p := fun u₁ => by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x ∈ Subgroup.zpowers u₁.1)
    have hzp : Nat.card {x : G // x ∈ Subgroup.zpowers u₁.1} = p := by
      change Nat.card (Subgroup.zpowers u₁.1) = p
      rw [Nat.card_zpowers, hord_ne1 u₁.1 u₁.2]
    rw [hcard, hzp] at h1
    exact h1
  rw [Nat.card_eq_fintype_card, Fintype.card_congr ⟨toBasis, ofBasis, hleft, hright⟩,
    Fintype.card_sigma, Finset.sum_congr rfl fun u₁ _ => hcard_u₂ u₁,
    Finset.sum_const, Finset.card_univ, hcard_u₁, smul_eq_mul]

/-- **Burnside Normal `p`-Complement Cube-Divisibility Theorem for Odd-Order Simple Groups**:
If `S` is a finite nonabelian simple group of odd order, then `((Nat.card S).minFac) ^ 3 ∣ Nat.card S`. -/
theorem minFac_cubed_dvd_of_odd_simple (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S)) :
    ((Nat.card S).minFac) ^ 3 ∣ Nat.card S := by
  classical
  by_contra hndvd3
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let _ : Finite (Sylow p S) := finite_sylow S p
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  set k := (Nat.card S).factorization p
  have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
  have hP_card : Nat.card P = p ^ k := P.card_eq_multiplicity
  have hpk_dvd : p ^ k ∣ Nat.card S := by
    rw [← show Nat.card P.toSubgroup = p ^ k from hP_card]
    exact P.toSubgroup.card_subgroup_dvd_card
  have hk_le2 : k ≤ 2 := by
    by_contra hk3
    exact hndvd3 ((Nat.pow_dvd_pow p (by omega : 3 ≤ k)).trans hpk_dvd)
  have hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    by_cases hcyc : IsCyclic P
    · exact hcyc.normalizer_le_centralizer hp_def.symm
    · have hk2 : k = 2 := by
        interval_cases k
        · exfalso; apply hcyc
          rw [pow_one] at hP_card
          exact isCyclic_of_prime_card hP_card
        · rfl
      rw [hk2] at hP_card
      have hAut : Nat.card (MulAut P) = (p ^ 2 - 1) * (p ^ 2 - p) :=
        card_mulAut_of_card_prime_sq_not_cyclic hp hP_card hcyc
      have key := Subgroup.card_dvd_of_injective _
        (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
      rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut] at key
      set r := (Subgroup.centralizer (P : Set S)).relIndex (Subgroup.normalizer (P : Set S))
      suffices hr1 : r = 1 by exact Subgroup.relIndex_eq_one.mp hr1
      by_contra hr_ne1
      let q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hr_ne1
      have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
      have hr_dvd_S : r ∣ Nat.card S :=
        (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card _)
      have hq_dvd_S : q ∣ Nat.card S := hq_dvd_r.trans hr_dvd_S
      have hp_le_q : p ≤ q := by
        rw [hp_def]
        exact Nat.minFac_le_of_dvd hq.two_le hq_dvd_S
      have hq_ne2 : q ≠ 2 := by
        intro h2; rw [h2] at hq_dvd_S
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hq_dvd_S)
      have : IsMulCommutative P.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card
      have hr_dvd_idx : r ∣ P.toSubgroup.index :=
        (Subgroup.relIndex_dvd_of_le_left _ P.le_centralizer).trans
          (Subgroup.relIndex_dvd_index_of_le P.le_normalizer)
      have hp_ndvd_r : ¬ p ∣ r := fun hd => P.not_dvd_index (hd.trans hr_dvd_idx)
      have hq_ne_p : q ≠ p := fun h => hp_ndvd_r (h ▸ hq_dvd_r)
      have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hq_ne_p.symm
      have hfac_aut : (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) ^ 2 * (p + 1) := by
        have hp1 : 1 ≤ p := by omega
        have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p (by omega)
        zify [hp1, hp2_ge, show 1 ≤ p ^ 2 by omega]
        ring
      have hq_dvd_aut : q ∣ (p * (p - 1) ^ 2) * (p + 1) :=
        hq_dvd_r.trans (hfac_aut ▸ key)
      rcases hq.dvd_mul.mp hq_dvd_aut with hq_left | hq_p1
      · rcases hq.dvd_mul.mp hq_left with hq_p | hq_pm1_sq
        · have := Nat.le_of_dvd (by omega) hq_p; omega
        · have hq_pm1 : q ∣ p - 1 := hq.dvd_of_dvd_pow hq_pm1_sq
          have := Nat.le_of_dvd (by omega) hq_pm1; omega
      · have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp_ne2
        have h2_dvd_p1 : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp_odd.add_odd odd_one)
        have hcop_2q : Nat.Coprime 2 q :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun hd =>
            hq_ne2 ((hq.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        have h2q_dvd : 2 * q ∣ p + 1 := hcop_2q.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq_p1
        have h2q_le : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q_dvd
        omega
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP_le_CP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_le_CP
  have hK_idx : K.index = p ^ k := hcomp.symm.index_eq_card.trans hP_card
  have hpk_gt1 : 1 < p ^ k :=
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hS_card : Nat.card S = p ^ k := by
    have hm := K.index_mul_card
    rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
    exact hm.symm
  exact not_card_prime_pow hnc p k hp hS_card

end OMA.BurnsideMinFacCube

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1.H1 :=
  fun S _ _ _ hnc hodd => OMA.BurnsideMinFacCube.minFac_cubed_dvd_of_odd_simple S hnc hodd
