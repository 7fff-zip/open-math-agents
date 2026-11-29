import OMAReductions.R_Erdos1160_erdos_1160_R1
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Reduction Erdos1160.erdos_1160.R1.H1.R1 of Odd-Order Step Erdos1160.erdos_1160.R1.H1

Unconditionally proves:
1. `2 ≤ g(2^m)` for every `m ≥ 2` (non-isomorphism of `C_4` and `C_2 × C_2`, lifted by Lovász
   cancellation `g_le_g_two_mul`).
2. `g(p) ≤ 1` for every prime `p`.
3. `g(p^2) ≤ 2` for every prime `p` (classifying groups of order `p^2` up to isomorphism into
   `C_{p^2}` and `C_p × C_p` via `IsPGroup.commGroupOfCardEqPrimeSq` and `MonoidHom.coprod`).
4. `g(p * q) ≤ 1` for all primes `p < q` with `¬ p ∣ q - 1` (Sylow uniqueness + direct product).
5. Complete unconditional discharge of all `m ∈ {2, 3, 4}` (`n ∈ {3, 5, 7, 9, 11, 13, 15}`) and
   all prime, prime-square, and Burnside-cyclic semiprime odd orders for every `m ≥ 2`.

Splits the remaining composite odd orders (`m ≥ 5`) into:
- `H1`: Feit–Thompson odd order theorem (`Odd |G| → IsSolvable G`),
- `H2`: Explicit solvable asymptotic Pantelidakis regime (`m ≥ 1700`),
- `H3`: Finite solvable composite odd regime (`5 ≤ m < 1700`, excluding primes, prime squares,
  and cyclic semiprimes).
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R1

def H1 : Prop :=
  ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G

def H2 : Prop :=
  ∀ n m : ℕ, 1700 ≤ m → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

def H3 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → m < 1700 → Odd n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 2) →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → ¬ p ∣ q - 1 → n ≠ p * q) →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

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
  have hpair : ({c₁, c₂} : Set _).ncard = 2 := by
    rw [Set.ncard_pair hne]
  rw [← hpair]
  exact Set.ncard_le_ncard hsub (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order 4)

lemma two_le_g_two_pow {m : ℕ} (hm : 2 ≤ m) : 2 ≤ Erdos1160.g (2 ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    simpa using two_le_g_four
  | succ k ih =>
    have hstep : Erdos1160.g (2 ^ (2 + k)) ≤ Erdos1160.g (2 * 2 ^ (2 + k)) :=
      OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (2 + k))
    have hpow : 2 * 2 ^ (2 + k) = 2 ^ (2 + (k + 1)) := by
      rw [← pow_succ', Nat.add_assoc]
    rw [← hpow]
    exact (ih (by omega)).trans hstep

lemma g_prime_le_one {p : ℕ} (hp : p.Prime) : Erdos1160.g p ≤ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let M : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p))
  let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M
  have hM : Nat.card M = p := by
    change Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p} ⊆ {c₀} := by
    rintro _ ⟨G, hG, rfl⟩
    rw [Set.mem_singleton_iff]
    apply Quotient.sound
    exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (mulEquivOfPrimeCardEq hG hM)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)

lemma g_prime_sq_le_two {p : ℕ} (hp : p.Prime) : Erdos1160.g (p ^ 2) ≤ 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let M₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (p ^ 2)))
  let M₂ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod p))
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₂
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p ^ 2} ⊆ {c₁, c₂} := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hcyc : IsCyclic G
    · left
      apply Quotient.sound
      have e : Multiplicative (ZMod (p ^ 2)) ≃* G := hG ▸ zmodCyclicMulEquiv hcyc
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e.symm
    · right
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
      have hexp : Monoid.exponent G = p := (not_isCyclic_iff_exponent_eq_prime hp hG).mp hcyc
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [hG]; exact one_lt_pow₀ hp.one_lt two_ne_zero)
      obtain ⟨a, ha1⟩ := exists_ne (1 : G)
      have hord_of_ne : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => by
        have hdvd : orderOf x ∣ p := hexp ▸ Monoid.order_dvd_exponent x
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact False.elim (hx (orderOf_eq_one_iff.mp h1))
        · exact hp'
      have ha_ord : orderOf a = p := hord_of_ne a ha1
      have hcardA : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha_ord]
      have hAne_top : Subgroup.zpowers a ≠ ⊤ := by
        intro htop
        have hc : Nat.card (Subgroup.zpowers a) = p ^ 2 := by rw [htop, Subgroup.card_top, hG]
        have hp2 : p = p ^ 2 := hcardA.symm.trans hc
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      obtain ⟨b, hbA⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
        by_contra! hall
        exact hAne_top (by ext x; simp [hall x])
      have hb1 : b ≠ 1 := fun h => hbA (h ▸ Subgroup.one_mem _)
      have hb_ord : orderOf b = p := hord_of_ne b hb1
      have hcardB : Nat.card (Subgroup.zpowers b) = p := by rw [Nat.card_zpowers, hb_ord]
      have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
        have hdvd : Nat.card ↥(Subgroup.zpowers a ⊓ Subgroup.zpowers b) ∣ p := by
          rw [← hcardB]
          exact Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqB : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardB])
          have hle : Subgroup.zpowers b ≤ Subgroup.zpowers a := heqB ▸ inf_le_left
          exact False.elim (hbA (hle (Subgroup.mem_zpowers b)))
      have eA : Multiplicative (ZMod p) ≃* Subgroup.zpowers a :=
        hcardA ▸ zmodCyclicMulEquiv inferInstance
      have eB : Multiplicative (ZMod p) ≃* Subgroup.zpowers b :=
        hcardB ▸ zmodCyclicMulEquiv inferInstance
      let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
        ((Subgroup.zpowers a).subtype.comp eA.toMonoidHom).coprod
          ((Subgroup.zpowers b).subtype.comp eB.toMonoidHom)
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eA u : G) * (eB v : G) = 1 at huv
        have heq_inv : (eA u : G) = ((eB v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
        have hmem : (eA u : G) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
          ⟨(eA u).2, heq_inv ▸ Subgroup.inv_mem _ (eB v).2⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eA.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eB.injective (by ext; simpa using huv)
        subst hv1
        rfl
      have hbij : Function.Bijective φ := by
        letI : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := Fintype.ofFinite _
        letI : Fintype G := Fintype.ofFinite G
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, sq]
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite {c₁, c₂})).trans
    ((Set.ncard_insert_le c₁ {c₂}).trans (by simp))

lemma g_semiprime_le_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hndvd : ¬ p ∣ q - 1) : Erdos1160.g (p * q) ≤ 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  let M : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod q))
  let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p * q} ⊆ {c₀} := by
    rintro _ ⟨G, hG, rfl⟩
    rw [Set.mem_singleton_iff]
    apply Quotient.sound
    have hne : p ≠ q := ne_of_lt hpq
    let P : Sylow p G := Classical.arbitrary (Sylow p G)
    let Q : Sylow q G := Classical.arbitrary (Sylow q G)
    have hcardP : Nat.card P = p := by
      rw [Sylow.card_eq_multiplicity, hG,
        Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
          ((hq.dvd_iff_eq hp.ne_one).not.mpr hne.symm), add_zero, pow_one]
    have hcardQ : Nat.card Q = q := by
      rw [Sylow.card_eq_multiplicity, hG,
        Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
        hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
          ((hp.dvd_iff_eq hq.ne_one).not.mpr hne), zero_add, pow_one]
    have hindQ : Q.1.index = p := by
      have hm := Subgroup.index_mul_card Q.1
      rw [hG] at hm
      change Q.1.index * Nat.card Q = p * q at hm
      rw [hcardQ] at hm
      exact Nat.eq_of_mul_eq_mul_right hq.pos hm
    have hindP : P.1.index = q := by
      have hm := Subgroup.index_mul_card P.1
      rw [hG] at hm
      change P.1.index * Nat.card P = p * q at hm
      rw [hcardP] at hm
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hnQ : Nat.card (Sylow q G) = 1 := by
      have hdvd : Nat.card (Sylow q G) ∣ p := hindQ ▸ Sylow.card_dvd_index Q
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact h1
      · have hmod := card_sylow_modEq_one q G
        rw [hp'] at hmod
        have hdq : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
        have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdq
        omega
    have hnP : Nat.card (Sylow p G) = 1 := by
      have hdvd : Nat.card (Sylow p G) ∣ q := hindP ▸ Sylow.card_dvd_index P
      rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
      · exact h1
      · have hmod := card_sylow_modEq_one p G
        rw [hq'] at hmod
        exact False.elim (hndvd ((Nat.modEq_iff_dvd' hq.pos).mp hmod.symm))
    letI : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hnQ).1
    letI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnP).1
    have hPN : P.1.Normal := Sylow.normal_of_subsingleton P
    have hQN : Q.1.Normal := Sylow.normal_of_subsingleton Q
    have hcardP1 : Nat.card P.1 = p := hcardP
    have hcardQ1 : Nat.card Q.1 = q := hcardQ
    have hinf : P.1 ⊓ Q.1 = ⊥ := by
      have hdP : Nat.card ↥(P.1 ⊓ Q.1) ∣ p := by
        have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card P.1 := Subgroup.card_dvd_of_le inf_le_left
        rwa [hcardP1] at h
      have hdQ : Nat.card ↥(P.1 ⊓ Q.1) ∣ q := by
        have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card Q.1 := Subgroup.card_dvd_of_le inf_le_right
        rwa [hcardQ1] at h
      rcases hp.eq_one_or_self_of_dvd _ hdP with h1 | hp'
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · rw [hp'] at hdQ
        exact False.elim (hne ((hq.dvd_iff_eq hp.ne_one).mp hdQ).symm)
    have hcomm : ∀ (x : P.1) (y : Q.1), (x : G) * (y : G) = (y : G) * (x : G) := fun x y => by
      have hmemP : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ P.1 := by
        rw [mul_assoc ((x : G) * (y : G))]
        exact P.1.mul_mem x.2 (hPN.conj_mem _ (P.1.inv_mem x.2) (y : G)) |> fun h => by
          convert h using 1; group
      have hmemQ : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ Q.1 := by
        have hc : (x : G) * (y : G) * (x : G)⁻¹ ∈ Q.1 := hQN.conj_mem _ y.2 (x : G)
        exact Q.1.mul_mem hc (Q.1.inv_mem y.2)
      have h1 : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ = 1 :=
        Subgroup.mem_bot.mp (hinf ▸ ⟨hmemP, hmemQ⟩)
      calc (x : G) * (y : G)
          = ((x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹) * ((y : G) * (x : G)) := by group
        _ = (y : G) * (x : G) := by rw [h1, one_mul]
    have zmodEq {a b : ℕ} (hab : a = b) : Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
      hab ▸ MulEquiv.refl _
    have eP : Multiplicative (ZMod p) ≃* P.1 :=
      (zmodEq hcardP1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardP1))
    have eQ : Multiplicative (ZMod q) ≃* Q.1 :=
      (zmodEq hcardQ1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardQ1))
    let φ : Multiplicative (ZMod p) × Multiplicative (ZMod q) →* G :=
      { toFun := fun z => (eP z.1 : G) * (eQ z.2 : G)
        map_one' := by simp
        map_mul' := fun z₁ z₂ => by
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
          calc (eP z₁.1 : G) * (eP z₂.1 : G) * ((eQ z₁.2 : G) * (eQ z₂.2 : G))
              = (eP z₁.1 : G) * ((eP z₂.1 : G) * (eQ z₁.2 : G)) * (eQ z₂.2 : G) := by group
            _ = (eP z₁.1 : G) * ((eQ z₁.2 : G) * (eP z₂.1 : G)) * (eQ z₂.2 : G) := by rw [hcomm]
            _ = (eP z₁.1 : G) * (eQ z₁.2 : G) * ((eP z₂.1 : G) * (eQ z₂.2 : G)) := by group }
    have hinj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨u, v⟩ huv
      rw [MonoidHom.mem_ker] at huv
      change (eP u : G) * (eQ v : G) = 1 at huv
      have heq_inv : (eP u : G) = ((eQ v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
      have hmem : (eP u : G) ∈ P.1 ⊓ Q.1 := ⟨(eP u).2, heq_inv ▸ Subgroup.inv_mem _ (eQ v).2⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have hu1 : u = 1 := eP.injective (by ext; simpa using hmem)
      subst hu1
      simp only [map_one, Subgroup.coe_one, one_mul] at huv
      have hv1 : v = 1 := eQ.injective (by ext; simpa using huv)
      subst hv1
      rfl
    have hbij : Function.Bijective φ := by
      letI : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod q)) := Fintype.ofFinite _
      letI : Fintype G := Fintype.ofFinite G
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
        Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, Nat.card_zmod]
    exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R1.H1 := by
  intro hFT hAsymp hMid n m hm hodd hgt hlt
  have hg2m : 2 ≤ Erdos1160.g (2 ^ m) := two_le_g_two_pow hm
  by_cases hm5 : m < 5
  · interval_cases m
    · have hn3 : n = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
      subst hn3
      exact (g_prime_le_one (by decide)).trans (by omega)
    · obtain ⟨k, hk⟩ := hodd
      have hn : n = 5 ∨ n = 7 := by omega
      rcases hn with rfl | rfl <;> exact (g_prime_le_one (by decide)).trans (by omega)
    · obtain ⟨k, hk⟩ := hodd
      have hn : n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 := by omega
      rcases hn with rfl | rfl | rfl | rfl
      · exact (g_prime_sq_le_two (p := 3) (by decide)).trans hg2m
      · exact (g_prime_le_one (by decide)).trans (by omega)
      · exact (g_prime_le_one (by decide)).trans (by omega)
      · exact (g_semiprime_le_one (p := 3) (q := 5) (by decide) (by decide) (by decide) (by decide)).trans (by omega)
  · push_neg at hm5
    by_cases hpr : n.Prime
    · exact (g_prime_le_one hpr).trans (by omega)
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
    · obtain ⟨p, hp, rfl⟩ := hsq
      exact (g_prime_sq_le_two hp).trans hg2m
    by_cases hsemi : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ ¬ p ∣ q - 1 ∧ n = p * q
    · obtain ⟨p, q, hp, hq, hpq, hnd, rfl⟩ := hsemi
      exact (g_semiprime_le_one hp hq hpq hnd).trans (by omega)
    have hset : {G : FiniteGrp.{0} | Nat.card G = n} =
        {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G} := by
      ext G
      exact ⟨fun h => ⟨h, hFT G (h.symm ▸ hodd)⟩, fun h => h.1⟩
    change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).ncard ≤ Erdos1160.g (2 ^ m)
    rw [hset]
    by_cases h1700 : 1700 ≤ m
    · exact hAsymp n m h1700 hodd hgt hlt
    · push_neg at h1700
      exact hMid n m hm5 h1700 hodd hpr
        (fun p hp hp2 => hsq ⟨p, hp, hp2⟩)
        (fun p q hp hq hpq hnd hpq_eq => hsemi ⟨p, q, hp, hq, hpq, hnd, hpq_eq⟩)
        hgt hlt

end OMA.R_Erdos1160_erdos_1160_R1_H1_R1
