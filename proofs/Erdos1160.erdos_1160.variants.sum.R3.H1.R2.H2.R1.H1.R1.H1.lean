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


/-- Every finite nonabelian simple group has order at least `60`. -/
theorem sixty_le_card_of_simple_noncomm (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : 60 ≤ Nat.card S := by
  classical
  by_contra hlt
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set n := Nat.card S with hn_def
  have hn_eq : Nat.card S = n := rfl
  interval_cases n
  · exact not_card_prime_pow hnc 2 1 (by decide) hn_eq -- 2
  · exact not_card_prime_pow hnc 3 1 (by decide) hn_eq -- 3
  · exact not_card_prime_pow hnc 2 2 (by decide) hn_eq -- 4
  · exact not_card_prime_pow hnc 5 1 (by decide) hn_eq -- 5
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 6
  · exact not_card_prime_pow hnc 7 1 (by decide) hn_eq -- 7
  · exact not_card_prime_pow hnc 2 3 (by decide) hn_eq -- 8
  · exact not_card_prime_pow hnc 3 2 (by decide) hn_eq -- 9
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 10
  · exact not_card_prime_pow hnc 11 1 (by decide) hn_eq -- 11
  · exact not_card_eq_pow_mul_of_not_dvd_fact 2 2 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 12
  · exact not_card_prime_pow hnc 13 1 (by decide) hn_eq -- 13
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 14
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 15
  · exact not_card_prime_pow hnc 2 4 (by decide) hn_eq -- 16
  · exact not_card_prime_pow hnc 17 1 (by decide) hn_eq -- 17
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 2 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 18
  · exact not_card_prime_pow hnc 19 1 (by decide) hn_eq -- 19
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 20
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 21
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 22
  · exact not_card_prime_pow hnc 23 1 (by decide) hn_eq -- 23
  · exact not_card_eq_pow_mul_of_not_dvd_fact 2 3 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 24
  · exact not_card_prime_pow hnc 5 2 (by decide) hn_eq -- 25
  · exact not_card_eq_pow_mul_of_not_dvd_fact 13 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 26
  · exact not_card_prime_pow hnc 3 3 (by decide) hn_eq -- 27
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 28
  · exact not_card_prime_pow hnc 29 1 (by decide) hn_eq -- 29
  · -- 30 = 2 * 3 * 5
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Finite (Sylow 5 S) := finite_sylow S 5
    let _ : Finite (Sylow 3 S) := finite_sylow S 3
    have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
    have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
    have hP5_card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P =>
      sylow_card_of_eq_pow_mul 5 1 6 (by decide) (by decide) (by decide) hn_eq P
    have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P =>
      sylow_card_of_eq_pow_mul 3 1 10 (by decide) (by decide) (by decide) hn_eq P
    let P5₀ : Sylow 5 S := Classical.arbitrary _
    let P3₀ : Sylow 3 S := Classical.arbitrary _
    have h5_idx : P5₀.toSubgroup.index = 6 := by
      have h := P5₀.toSubgroup.index_mul_card
      change P5₀.toSubgroup.index * Nat.card P5₀ = Nat.card S at h
      rw [hP5_card P5₀, hn_eq] at h; omega
    have h3_idx : P3₀.toSubgroup.index = 10 := by
      have h := P3₀.toSubgroup.index_mul_card
      change P3₀.toSubgroup.index * Nat.card P3₀ = Nat.card S at h
      rw [hP3_card P3₀, hn_eq] at h; omega
    have h5_dvd : Nat.card (Sylow 5 S) ∣ 6 := h5_idx ▸ Sylow.card_dvd_index P5₀
    have h3_dvd : Nat.card (Sylow 3 S) ∣ 10 := h3_idx ▸ Sylow.card_dvd_index P3₀
    have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
    have h3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
    have hn5 : Nat.card (Sylow 5 S) = 6 := by
      have hle : Nat.card (Sylow 5 S) ≤ 6 := Nat.le_of_dvd (by decide) h5_dvd
      set c5 := Nat.card (Sylow 5 S)
      interval_cases c5 <;> omega
    have hn3 : Nat.card (Sylow 3 S) = 10 := by
      have hle : Nat.card (Sylow 3 S) ≤ 10 := Nat.le_of_dvd (by decide) h3_dvd
      set c3 := Nat.card (Sylow 3 S)
      interval_cases c3 <;> omega
    have hc5 := card_orderOf_prime_ge_sylow_mul (p := 5) (by decide) hP5_card
    have hc3 := card_orderOf_prime_ge_sylow_mul (p := 3) (by decide) hP3_card
    rw [hn5] at hc5; rw [hn3] at hc3
    let _ : Fintype S := Fintype.ofFinite S
    let E5 := {g : S // orderOf g = 5}
    let E3 := {g : S // orderOf g = 3}
    let _ : Fintype E5 := Fintype.ofFinite E5
    let _ : Fintype E3 := Fintype.ofFinite E3
    let emb : E5 ⊕ E3 → S := Sum.elim Subtype.val Subtype.val
    have hemb_inj : Function.Injective emb := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso; have h1 := a.2; rw [show a.1 = b.1 from h, b.2] at h1; omega
      · exfalso; have h1 := a.2; rw [show a.1 = b.1 from h, b.2] at h1; omega
      · exact congrArg Sum.inr (Subtype.ext h)
    have hsum := Fintype.card_le_of_injective emb hemb_inj
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hn_eq] at hsum
    change 6 * 4 ≤ Nat.card E5 at hc5
    change 10 * 2 ≤ Nat.card E3 at hc3
    omega
  · exact not_card_prime_pow hnc 31 1 (by decide) hn_eq -- 31
  · exact not_card_prime_pow hnc 2 5 (by decide) hn_eq -- 32
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 33
  · exact not_card_eq_pow_mul_of_not_dvd_fact 17 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 34
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 5 (by decide) (by decide) (by decide) (by decide) hn_eq -- 35
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 2 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 36
  · exact not_card_prime_pow hnc 37 1 (by decide) hn_eq -- 37
  · exact not_card_eq_pow_mul_of_not_dvd_fact 19 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 38
  · exact not_card_eq_pow_mul_of_not_dvd_fact 13 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 39
  · -- 40 = 2^3 * 5
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Finite (Sylow 5 S) := finite_sylow S 5
    have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
    let P5₀ : Sylow 5 S := Classical.arbitrary _
    have hP5_card : Nat.card P5₀ = 5 :=
      sylow_card_of_eq_pow_mul 5 1 8 (by decide) (by decide) (by decide) hn_eq P5₀
    have h5_idx : P5₀.toSubgroup.index = 8 := by
      have h := P5₀.toSubgroup.index_mul_card
      change P5₀.toSubgroup.index * Nat.card P5₀ = Nat.card S at h
      rw [hP5_card, hn_eq] at h; omega
    have h5_dvd : Nat.card (Sylow 5 S) ∣ 8 := h5_idx ▸ Sylow.card_dvd_index P5₀
    have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
    have hle : Nat.card (Sylow 5 S) ≤ 8 := Nat.le_of_dvd (by decide) h5_dvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  · exact not_card_prime_pow hnc 41 1 (by decide) hn_eq -- 41
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 6 (by decide) (by decide) (by decide) (by decide) hn_eq -- 42
  · exact not_card_prime_pow hnc 43 1 (by decide) hn_eq -- 43
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 44
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 2 5 (by decide) (by decide) (by decide) (by decide) hn_eq -- 45
  · exact not_card_eq_pow_mul_of_not_dvd_fact 23 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 46
  · exact not_card_prime_pow hnc 47 1 (by decide) hn_eq -- 47
  · exact not_card_eq_pow_mul_of_not_dvd_fact 2 4 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 48
  · exact not_card_prime_pow hnc 7 2 (by decide) hn_eq -- 49
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 2 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 50
  · exact not_card_eq_pow_mul_of_not_dvd_fact 17 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 51
  · exact not_card_eq_pow_mul_of_not_dvd_fact 13 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 52
  · exact not_card_prime_pow hnc 53 1 (by decide) hn_eq -- 53
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 3 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 54
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 5 (by decide) (by decide) (by decide) (by decide) hn_eq -- 55
  · -- 56 = 2^3 * 7
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : Finite (Sylow 7 S) := finite_sylow S 7
    let _ : Finite (Sylow 2 S) := finite_sylow S 2
    have h7_ge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
    have h2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
    have hP7_card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P =>
      sylow_card_of_eq_pow_mul 7 1 8 (by decide) (by decide) (by decide) hn_eq P
    have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P =>
      sylow_card_of_eq_pow_mul 2 3 7 (by decide) (by decide) (by decide) hn_eq P
    let P7₀ : Sylow 7 S := Classical.arbitrary _
    have h7_idx : P7₀.toSubgroup.index = 8 := by
      have h := P7₀.toSubgroup.index_mul_card
      change P7₀.toSubgroup.index * Nat.card P7₀ = Nat.card S at h
      rw [hP7_card P7₀, hn_eq] at h; omega
    have h7_dvd : Nat.card (Sylow 7 S) ∣ 8 := h7_idx ▸ Sylow.card_dvd_index P7₀
    have h7_mod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
    have hn7 : Nat.card (Sylow 7 S) = 8 := by
      have hle : Nat.card (Sylow 7 S) ≤ 8 := Nat.le_of_dvd (by decide) h7_dvd
      set c7 := Nat.card (Sylow 7 S)
      interval_cases c7 <;> omega
    have hc7 := card_orderOf_prime_ge_sylow_mul (p := 7) (by decide) hP7_card
    rw [hn7] at hc7
    have hnt_syl2 : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 2 S)
    have hnot_le : ¬ (P₂.toSubgroup ≤ P₁.toSubgroup) := by
      intro hle
      apply hP12; apply Sylow.ext
      let _ : Fintype P₂.toSubgroup := Fintype.ofFinite _
      let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
      let inc (x : P₂.toSubgroup) : P₁.toSubgroup := ⟨x.1, hle x.2⟩
      have hinj : Function.Injective inc := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : P₁.toSubgroup → S) h)
      have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
        ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          show Nat.card P₂.toSubgroup = 8 from hP2_card P₂,
          show Nat.card P₁.toSubgroup = 8 from hP2_card P₁]⟩
      apply le_antisymm _ hle
      intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
      have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
    obtain ⟨y₀, hy₀P₂, hy₀_notP₁⟩ : ∃ y₀ ∈ P₂.toSubgroup, y₀ ∉ P₁.toSubgroup := by
      by_contra! hall; exact hnot_le hall
    let _ : Fintype S := Fintype.ofFinite S
    let E7 := {g : S // orderOf g = 7}
    let _ : Fintype E7 := Fintype.ofFinite E7
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let emb : E7 ⊕ (Unit ⊕ P₁.toSubgroup) → S := fun s =>
      match s with
      | Sum.inl g => g.1
      | Sum.inr (Sum.inl ()) => y₀
      | Sum.inr (Sum.inr x) => x.1
    have hord_dvd8 : ∀ (P : Sylow 2 S) (z : P.toSubgroup), orderOf z.1 ∣ 8 := fun P z => by
      have hd0 : orderOf z ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard z
      rwa [show Nat.card P.toSubgroup = 8 from hP2_card P, ← Subgroup.orderOf_coe z] at hd0
    have hemb_inj : Function.Injective emb := by
      rintro (a | (⟨⟩ | a)) (b | (⟨⟩ | b)) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso; have hd := hord_dvd8 P₂ ⟨y₀, hy₀P₂⟩
        change orderOf y₀ ∣ 8 at hd; rw [← show a.1 = y₀ from h, a.2] at hd; omega
      · exfalso; have hd := hord_dvd8 P₁ b
        rw [← show a.1 = b.1 from h, a.2] at hd; omega
      · exfalso; have hd := hord_dvd8 P₂ ⟨y₀, hy₀P₂⟩
        change orderOf y₀ ∣ 8 at hd; rw [show y₀ = b.1 from h, b.2] at hd; omega
      · rfl
      · exfalso; exact hy₀_notP₁ ((show y₀ = b.1 from h) ▸ b.2)
      · exfalso; have hd := hord_dvd8 P₁ a
        rw [show a.1 = b.1 from h, b.2] at hd; omega
      · exfalso; exact hy₀_notP₁ ((show a.1 = y₀ from h) ▸ a.2)
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
    have hsum := Fintype.card_le_of_injective emb hemb_inj
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, show Nat.card P₁.toSubgroup = 8 from hP2_card P₁,
      hn_eq] at hsum
    change 8 * 6 ≤ Nat.card E7 at hc7
    omega
  · exact not_card_eq_pow_mul_of_not_dvd_fact 19 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 57
  · exact not_card_eq_pow_mul_of_not_dvd_fact 29 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 58
  · exact not_card_prime_pow hnc 59 1 (by decide) hn_eq -- 59


end OMA.SimpleSmallOrders

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1.H1 :=
  fun S _ _ _ hnc => OMA.SimpleSmallOrders.sixty_le_card_of_simple_noncomm S hnc

