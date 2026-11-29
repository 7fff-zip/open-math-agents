import OMAReductions.R_Erdos1160_erdos_1160_R1
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Reduction Erdos1160.erdos_1160.R1.H2.R1 of Even-Order Step Erdos1160.erdos_1160.R1.H2

Unconditionally proves:
1. `2 ≤ g(2^m)` for every `m ≥ 2` (`C_4 ≇ C_2 × C_2` lifted by Lovász cancellation).
2. `g(2 * p) ≤ 2` for every odd prime `p` (complete isomorphism classification of groups of order
   `2p` into `Multiplicative (ZMod (2 * p))` and `DihedralGroup p` via Sylow normality, `ZMod p`
   involution dichotomy `c^2 = 1`, and coprime element-order cyclicity).
3. Complete unconditional discharge of `m = 3` (`n = 6`), `n = 10`, `n = 14`, and every even
   semiprime `n = 2p` across all `m ≥ 3`.
4. Exact 2-adic dichotomy for every remaining even `n ∈ (2^(m-1), 2^m)` into:
   - `H1`: Deficit-2 family `n = 3 * 2^(m - 2)` (`m ≥ 4`),
   - `H2`: Deficit-3 families `n = 5 * 2^(m - 3)` and `n = 7 * 2^(m - 3)` (`m ≥ 5`),
   - `H3`: Large-deficit regime `n = 2^a * q` (`m ≥ 5`, `1 ≤ a ≤ m - 4`, `Odd q`, `9 ≤ q`,
     excluding `2 * prime`).
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → Erdos1160.g (3 * 2 ^ (m - 2)) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    Erdos1160.g (5 * 2 ^ (m - 3)) ≤ Erdos1160.g (2 ^ m) ∧
    Erdos1160.g (7 * 2 ^ (m - 3)) ≤ Erdos1160.g (2 ^ m)

def H3 : Prop :=
  ∀ a q m : ℕ, 5 ≤ m → 1 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    ¬ (a = 1 ∧ q.Prime) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    Erdos1160.g (2 ^ a * q) ≤ Erdos1160.g (2 ^ m)

lemma not_mulEquiv_zmod4_klein :
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hsq2 : ∀ u : ZMod 2 × ZMod 2, u + u = 0 := by decide
  have hex : e (x * x) = e 1 := by
    rw [map_mul, map_one]
    change Multiplicative.ofAdd (Multiplicative.toAdd (e x) + Multiplicative.toAdd (e x)) =
      Multiplicative.ofAdd 0
    rw [hsq2]
  have hx1 : x * x = 1 := e.injective hex
  have h11 : (1 : ZMod 4) + 1 = 0 := Multiplicative.ofAdd.injective hx1
  revert h11
  decide

lemma two_le_g_four : 2 ≤ Erdos1160.g 4 := by
  classical
  let G₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 4))
  let G₂ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2))
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₂
  have hc₁ : Nat.card G₁ = 4 := by
    change Nat.card (Multiplicative (ZMod 4)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hc₂ : Nat.card G₂ = 4 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hne : c₁ ≠ c₂ := by
    intro heq
    obtain ⟨iso⟩ := Quotient.exact heq
    exact not_mulEquiv_zmod4_klein (OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso)
  have hsub : ({c₁, c₂} : Set _) ⊆
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 4} := by
    intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc2
    · exact ⟨G₁, hc₁, rfl⟩
    · rw [Set.mem_singleton_iff.mp hc2]
      exact ⟨G₂, hc₂, rfl⟩
  have hpair : ({c₁, c₂} : Set _).ncard = 2 := Set.ncard_pair hne
  rw [← hpair]
  exact Set.ncard_le_ncard hsub (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order 4)

lemma two_le_g_two_pow {m : ℕ} (hm : 2 ≤ m) : 2 ≤ Erdos1160.g (2 ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simpa using two_le_g_four
  | succ k ih =>
    have hstep : Erdos1160.g (2 ^ (2 + k)) ≤ Erdos1160.g (2 * 2 ^ (2 + k)) :=
      OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (2 + k))
    have hpow : 2 * 2 ^ (2 + k) = 2 ^ (2 + (k + 1)) := by rw [← pow_succ', Nat.add_assoc]
    rw [← hpow]
    exact (ih (by omega)).trans hstep

lemma g_two_mul_odd_prime_le_two {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Erdos1160.g (2 * p) ≤ 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (2 * p)))
  let M₂ : FiniteGrp.{0} := FiniteGrp.of (DihedralGroup p)
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₂
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 * p} ⊆ {c₁, c₂} := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hcyc : IsCyclic G
    · left
      apply Quotient.sound
      have e : Multiplicative (ZMod (2 * p)) ≃* G := hG ▸ zmodCyclicMulEquiv hcyc
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e.symm
    · right
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      have hne : p ≠ 2 := by omega
      let P : Sylow p G := Classical.arbitrary (Sylow p G)
      have hcardP : Nat.card P = p := by
        rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul two_ne_zero hp.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            ((Nat.prime_two.dvd_iff_eq hp.ne_one).not.mpr hne.symm), zero_add, pow_one]
      have hindP : P.1.index = 2 := by
        have hm := Subgroup.index_mul_card P.1
        rw [hG] at hm
        change P.1.index * Nat.card P = 2 * p at hm
        rw [hcardP] at hm
        exact Nat.eq_of_mul_eq_mul_right hp.pos hm
      have hnP : Nat.card (Sylow p G) = 1 := by
        have hdvd : Nat.card (Sylow p G) ∣ 2 := hindP ▸ Sylow.card_dvd_index P
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
        · exact h1
        · have hmod := card_sylow_modEq_one p G
          rw [h2] at hmod
          have hdp : p ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
          have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdp
          omega
      letI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnP).1
      have hPN : P.1.Normal := Sylow.normal_of_subsingleton P
      obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; exact dvd_mul_right 2 p)
      have hs2 : s * s = 1 := by
        rw [← sq, ← hs, pow_orderOf_eq_one]
      have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
      have hsnotP : s ∉ P.1 := by
        intro hsP
        let sP : P.1 := ⟨s, hsP⟩
        have hoP : orderOf sP = 2 := by
          rw [← Subgroup.orderOf_coe sP]
          exact hs
        have hdvd : 2 ∣ p := by
          have h : orderOf sP ∣ Nat.card P.1 := orderOf_dvd_natCard sP
          have hc : Nat.card P.1 = p := hcardP
          rwa [hoP, hc] at h
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
      have hcardP1 : Nat.card P.1 = p := hcardP
      have zmodEq {a b : ℕ} (hab : a = b) : Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
        hab ▸ MulEquiv.refl _
      have eP : Multiplicative (ZMod p) ≃* P.1 :=
        (zmodEq hcardP1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardP1))
      let ρ : ZMod p → G := fun i => (eP (Multiplicative.ofAdd i) : G)
      have hρ0 : ρ 0 = 1 := by simp [ρ]
      have hρ_add : ∀ i j : ZMod p, ρ (i + j) = ρ i * ρ j := fun i j => by
        simp [ρ, ofAdd_add, map_mul]
      have hρ_mem : ∀ i : ZMod p, ρ i ∈ P.1 := fun i => (eP (Multiplicative.ofAdd i)).2
      have hρ_inj : Function.Injective ρ := fun i j hij =>
        Multiplicative.ofAdd.injective (eP.injective (Subtype.ext hij))
      let conjP : P.1 →* P.1 :=
        { toFun := fun x => ⟨s * x.1 * s⁻¹, hPN.conj_mem x.1 x.2 s⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
      let ψ : ZMod p →+ ZMod p :=
        { toFun := fun i => Multiplicative.toAdd (eP.symm (conjP (eP (Multiplicative.ofAdd i))))
          map_zero' := by simp
          map_add' := fun i j => by simp [ofAdd_add, map_mul, toAdd_mul] }
      have hψ_spec : ∀ i : ZMod p, ρ (ψ i) = s * ρ i * s⁻¹ := fun i => by
        dsimp [ρ, ψ]
        rw [eP.apply_symm_apply]
        rfl
      have hψ_mul : ∀ i : ZMod p, ψ i = i * ψ 1 := fun i => by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
        calc ψ (k : ZMod p) = ψ (k • (1 : ZMod p)) := by rw [zsmul_eq_mul, mul_one]
          _ = k • ψ 1 := map_zsmul ψ k 1
          _ = (k : ZMod p) * ψ 1 := zsmul_eq_mul (ψ 1) k
      have hψ_inv : ψ (ψ 1) = 1 := by
        apply hρ_inj
        rw [hψ_spec, hψ_spec, hsinv]
        calc s * (s * ρ 1 * s) * s = (s * s) * ρ 1 * (s * s) := by group
          _ = ρ 1 := by rw [hs2, one_mul, mul_one]
      have hsq1 : ψ 1 * ψ 1 = 1 := by
        have h := hψ_mul (ψ 1)
        rw [hψ_inv] at h
        exact h.symm
      have hc_neg : ψ 1 = -1 := by
        rcases mul_self_eq_one_iff.mp hsq1 with hc1 | hcm1
        · exfalso
          have hcomm_rs : Commute (ρ 1) s := by
            have h1 := hψ_spec 1
            rw [hc1, hsinv] at h1
            have h2 : s * ρ 1 = ρ 1 * s := by
              calc s * ρ 1 = (s * ρ 1 * s) * s := by rw [mul_assoc, hs2, mul_one]
                _ = ρ 1 * s := by rw [← h1]
            exact h2.symm
          have ho_r1 : orderOf (ρ 1) = p := by
            have ho_sub : orderOf (eP (Multiplicative.ofAdd (1 : ZMod p))) = p := by
              rw [MulEquiv.orderOf_eq]
              change addOrderOf (1 : ZMod p) = p
              exact ZMod.addOrderOf_one p
            dsimp only [ρ]
            rw [Subgroup.orderOf_coe]
            exact ho_sub
          have hcop : Nat.Coprime (orderOf (ρ 1)) (orderOf s) := by
            rw [ho_r1, hs]
            exact hp.coprime_iff_not_dvd.mpr (fun hd => by
              have hle := Nat.le_of_dvd (by omega) hd
              omega)
          have ho_prod : orderOf (ρ 1 * s) = Nat.card G := by
            rw [hcomm_rs.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ho_r1, hs, hG, mul_comm]
          exact hcyc (isCyclic_of_orderOf_eq_card (ρ 1 * s) ho_prod)
        · exact hcm1
      have hconj : ∀ i : ZMod p, ρ i * s = s * ρ (-i) := fun i => by
        have h1 := hψ_spec i
        rw [hψ_mul i, hc_neg, mul_neg_one] at h1
        calc ρ i * s = (s * s) * (ρ i * s) := by rw [hs2, one_mul]
          _ = s * (s * ρ i * s⁻¹) * (s * s) := by group
          _ = s * ρ (-i) := by rw [← h1, hs2, mul_one]
      let φ : DihedralGroup p →* G :=
        { toFun := fun x => match x with
            | DihedralGroup.r i => ρ i
            | DihedralGroup.sr i => s * ρ i
          map_one' := hρ0
          map_mul' := fun x y => by
            rcases x with i | i <;> rcases y with j | j
            · dsimp
              exact hρ_add i j
            · dsimp
              rw [← mul_assoc, hconj i, mul_assoc, ← hρ_add (-i) j, neg_add_eq_sub]
            · dsimp
              rw [mul_assoc, ← hρ_add i j]
            · dsimp
              symm
              calc (s * ρ i) * (s * ρ j)
                  = s * (ρ i * s) * ρ j := by group
                _ = s * (s * ρ (-i)) * ρ j := by rw [hconj i]
                _ = (s * s) * (ρ (-i) * ρ j) := by group
                _ = ρ (j - i) := by rw [hs2, one_mul, ← hρ_add (-i) j, neg_add_eq_sub] }
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro (i | i) hx
        · rw [MonoidHom.mem_ker] at hx
          have hi0 : i = 0 := hρ_inj (hx.trans hρ0.symm)
          subst hi0
          rfl
        · rw [MonoidHom.mem_ker] at hx
          exfalso
          have hseq : s = (ρ i)⁻¹ := eq_inv_of_mul_eq_one_left hx
          exact hsnotP (hseq ▸ P.1.inv_mem (hρ_mem i))
      have hbij : Function.Bijective φ := by
        letI : Fintype G := Fintype.ofFinite G
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, hG]
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite {c₁, c₂})).trans
    ((Set.ncard_insert_le c₁ {c₂}).trans (by simp))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R1.H2 := by
  intro hDef2 hDef3 hLarge n m hm3 heven hgt hlt
  have hg2m : 2 ≤ Erdos1160.g (2 ^ m) := two_le_g_two_pow (by omega)
  have hnpos : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hgt).ne'
  obtain ⟨a, q, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hnpos
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    subst h0
    simp only [pow_zero, one_mul] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hq3 : 3 ≤ q := by
    obtain ⟨k, rfl⟩ := hodd
    by_cases hk : k = 0
    · subst hk
      simp only [mul_zero, zero_add, mul_one] at hgt hlt
      have hal : m - 1 < a := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hgt
      have har : a < m := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      omega
    · omega
  have ham2 : a ≤ m - 2 := by
    by_contra habig
    have hge : m - 1 ≤ a := by omega
    have hpow : 2 ^ (m - 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hge
    have hmul : 3 * 2 ^ (m - 1) ≤ 2 ^ a * q := by nlinarith
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  by_cases ha_prim : a = 1 ∧ q.Prime
  · rcases ha_prim with ⟨rfl, hqp⟩
    rw [pow_one]
    exact (g_two_mul_odd_prime_le_two hqp hq3).trans hg2m
  by_cases ha_m2 : a = m - 2
  · subst ha_m2
    have hpow1 : 2 ^ (m - 1) = 2 ^ (m - 2) * 2 := by
      rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hpow2 : 2 ^ m = 2 ^ (m - 2) * 4 := by
      calc 2 ^ m = 2 ^ ((m - 2) + 2) := by congr 1; omega
        _ = 2 ^ (m - 2) * 4 := by rw [pow_add]; ring
    have hq_gt : 2 < q := Nat.lt_of_mul_lt_mul_left (a := 2 ^ (m - 2)) (by linarith)
    have hq_lt : q < 4 := Nat.lt_of_mul_lt_mul_left (a := 2 ^ (m - 2)) (by linarith)
    have hq_eq : q = 3 := by omega
    subst hq_eq
    by_cases hm4 : m = 3
    · subst hm4
      exact False.elim (ha_prim ⟨rfl, by decide⟩)
    · rw [mul_comm]
      exact hDef2 m (by omega)
  by_cases ha_m3 : a = m - 3
  · subst ha_m3
    have hm4 : 4 ≤ m := by omega
    have hpow1 : 2 ^ (m - 1) = 2 ^ (m - 3) * 4 := by
      calc 2 ^ (m - 1) = 2 ^ ((m - 3) + 2) := by congr 1; omega
        _ = 2 ^ (m - 3) * 4 := by rw [pow_add]; ring
    have hpow2 : 2 ^ m = 2 ^ (m - 3) * 8 := by
      calc 2 ^ m = 2 ^ ((m - 3) + 3) := by congr 1; omega
        _ = 2 ^ (m - 3) * 8 := by rw [pow_add]; ring
    have hq_gt : 4 < q := Nat.lt_of_mul_lt_mul_left (a := 2 ^ (m - 3)) (by linarith)
    have hq_lt : q < 8 := Nat.lt_of_mul_lt_mul_left (a := 2 ^ (m - 3)) (by linarith)
    obtain ⟨k, hk⟩ := hodd
    have hq57 : q = 5 ∨ q = 7 := by omega
    by_cases hm_eq4 : m = 4
    · subst hm_eq4
      rcases hq57 with rfl | rfl
      · exact False.elim (ha_prim ⟨rfl, by decide⟩)
      · exact False.elim (ha_prim ⟨rfl, by decide⟩)
    · rw [mul_comm]
      rcases hq57 with rfl | rfl
      · exact (hDef3 m (by omega)).1
      · exact (hDef3 m (by omega)).2
  · have ham4 : a ≤ m - 4 := by omega
    have hm5 : 5 ≤ m := by omega
    have hpow1 : 2 ^ (m - 1) = 2 ^ a * 2 ^ (m - 1 - a) := by
      rw [← pow_add, show a + (m - 1 - a) = m - 1 by omega]
    have hge8 : 8 ≤ 2 ^ (m - 1 - a) := by
      calc (8 : ℕ) = 2 ^ 3 := by decide
        _ ≤ 2 ^ (m - 1 - a) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq_gt8 : 8 < q := by
      have : 2 ^ a * 8 ≤ 2 ^ a * 2 ^ (m - 1 - a) := Nat.mul_le_mul_left _ hge8
      exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ a) (by linarith)
    exact hLarge a q m hm5 ha1 ham4 hodd (by omega) ha_prim hgt hlt

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1
