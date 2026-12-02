import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H2`:
Modularity (`∀ n ≥ 1, coeff n = W.LFunction n`) for all rational sextic twists `y² = x³ + b`
(`∀ b ∈ ℚ, b ≠ 0`) via denominator-clearing to 6th-power-free integers, Eisenstein CM sextic
Hecke characters (both even-at-`2` and odd-at-`2` conductors), diagonal weight-`2` cusp forms
on `Γ₀(12 m²)`, and complete `p`-adic minimal/additive/good reduction classification.

Credit: @rorcores (local Euler factor & 1D Jacobi theta / Gauss sum helpers),
@7fff-zip (Eisenstein `ℤ[ω]` arithmetic, cubic reciprocity & Jacobi-Williams supplement,
even/odd-at-`2` sextic Hecke characters, diagonal `Γ₀(12 m²)` theta cusp form, and
rational `j = 0` reduction & multiplicativity proof).
-/

namespace OMAHecke
open IsDedekindDomain NumberField ArithmeticFunction

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _
end OMAHecke

namespace OMABridge

section PrimePowers
open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
  series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h
end PrimePowers
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a DVR, an element of the fraction field has valuation `≤ 1` iff it lies in `R`. -/
lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

/-- Over a DVR, an element of `K` has valuation `1` iff it is the image of a unit in `Rˣ`. -/
lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) := hmul.symm
      _ ≤ v (algebraMap R K (u : R)) * 1 := by gcongr
      _ = v (algebraMap R K (u : R)) := mul_one _

/-- The valuation of a sum is the valuation of the dominant term. -/
lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v a < v b) :
    v (b + a) = v b :=
  v.map_add_eq_of_lt_left h

/-- A variable change between two integral Weierstrass
  equations with `v(u) = 1` has `r, s, t ∈ R`. -/
lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt
                        (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt
                        (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt
                    (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt
                      ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

/-- Two minimal Weierstrass equations for an elliptic curve over a DVR differ by a variable change
  with `u ∈ Rˣ` and `r, s, t ∈ R`. -/
lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

/-- Bijection on affine nonsingular points induced by a `VariableChange` over a field. -/
lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

/-- Two minimal Weierstrass equations of the same elliptic curve over a discrete valuation ring:
  good reduction of one is good reduction of the other, and the two reductions have the same
  number of points. This is the good reduction case of the comparison of the local polynomials of
  two minimal models in the reduction file quoted above. -/
lemma goodReduction_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    (W.HasGoodReduction R ↔ (C • W).HasGoodReduction R) ∧
      Nat.card ((C • W).reduction R).toAffine.Point =
        Nat.card (W.reduction R).toAffine.Point := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W)).baseChange K =
      (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr
      ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  exact ⟨hgood, hcard⟩

/-- An integral Weierstrass equation with unit discriminant is minimal, and the valuation of its
  discriminant is `1`. -/
lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W₀.map (algebraMap R K)).Δ = 1 := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hval : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W₀.map (algebraMap R K)).Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    exact (val_eq_one_iff_exists_unit (R := R) _).mpr ⟨hΔ.unit, rfl⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨⟨hint1, fun D _ _ => ?_⟩⟩, hval⟩
  show valuation_Δ_aux R (D • W₀.map (algebraMap R K)) ≤
    valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀.map (algebraMap R K))).2

/-- The reduction of a minimal Weierstrass equation that comes from an integral equation is the
  image of the integral equation in the residue field. -/
lemma reduction_map_eq (W₀ : WeierstrassCurve R) [IsMinimal R (W₀.map (algebraMap R K))] :
    (W₀.map (algebraMap R K)).reduction R = W₀.map (residue R) := by
  have hIM : integralModel R (W₀.map (algebraMap R K)) = W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact baseChange_integralModel_eq R (W₀.map (algebraMap R K))
  unfold reduction
  rw [hIM]

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring, computed on any integral model `W₀` with unit discriminant: it is `1 - a T + q T ^ 2`
  where `q` is the size of the residue field and `q + 1 - a` is the number of points of `W₀`
  over the residue field. -/
theorem localPolynomial_of_isUnit_disc (V : WeierstrassCurve K) [V.IsElliptic]
    (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) (D : VariableChange K)
    (h : D • V = W₀.map (algebraMap R K)) :
    V.localPolynomial R =
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₀.map (residue R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2 := by
  obtain ⟨hmin, hval⟩ := isMinimal_of_isUnit_disc (K := K) W₀ hΔ
  have hgood : (W₀.map (algebraMap R K)).HasGoodReduction R := ⟨hval⟩
  have hell : (W₀.map (algebraMap R K)).IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R =
      ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) →
      W₂.HasGoodReduction R ∧ Nat.card (W₂.reduction R).toAffine.Point =
        Nat.card ((W₀.map (algebraMap R K)).reduction R).toAffine.Point := by
    intro W₂ _ hW₂
    subst hW₂
    obtain ⟨h1, h2⟩ := goodReduction_of_isMinimal (R := R) (W := W₀.map (algebraMap R K))
      (C := (V.exists_isMinimal R).choose * D⁻¹)
    exact ⟨h1.mp hgood, h2⟩
  obtain ⟨hg, hc⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hg, hc, reduction_map_eq]
end MinimalInvariance

section Rationals
open IsDedekindDomain NumberField

/-- The residue field at the place of the rationals attached to a prime `p` is `ZMod p`. -/
lemma nonempty_residueField_equiv (P : Nat.Primes) :
    Nonempty (IsLocalRing.ResidueField
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) ≃+* ZMod (P : ℕ)) := by
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
        ZMod ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := by
    intro v
    have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    exact ⟨(IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        PadicInt.residueField⟩
  have h := key (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- A Weierstrass curve over the integers, mapped to a ring and then along a ring homomorphism:
  there is only one ring homomorphism from the integers to a ring. -/
lemma map_intCast_map {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve ℤ)
    (f : A →+* B) : (W.map (Int.castRingHom A)).map f = W.map (Int.castRingHom B) := by
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The number of points of a Weierstrass curve is invariant under a ring isomorphism. The
  construction of the bijection is adapted from the reduction file quoted above. -/
lemma card_point_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (V : WeierstrassCurve A) :
    Nat.card (V.map (e : A →+* B)).toAffine.Point = Nat.card V.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            have hx : (e : A →+* B) (e.symm x) = x := e.apply_symm_apply x
            have hy : (e : A →+* B) (e.symm y) = y := e.apply_symm_apply y
            rw [← hx, ← hy] at h
            exact (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective (e.symm x) (e.symm y)).mp h
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) <|
            (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective x y).mpr h
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

/-- The local polynomial of an elliptic curve over the rationals at a prime `p` not dividing the
  discriminant of an integral model `W`: it is `1 - a T + p T ^ 2` where `p + 1 - a` is the number
  of points of `W` modulo `p`. -/
theorem localPolynomial_at_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (h : D • E = W.map (Int.castRingHom ℚ)) (P : Nat.Primes)
    (hgood : ¬ ((P : ℕ) : ℤ) ∣ W.Δ) :
    (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm P :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      1 - Polynomial.C (((P : ℕ) : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point : ℤ)) *
            Polynomial.X +
        Polynomial.C ((P : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  obtain ⟨e⟩ := nonempty_residueField_equiv P
  have hP : Fact (Nat.Prime (P : ℕ)) := ⟨P.2⟩
  have hunit : IsUnit (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ := by
    rw [WeierstrassCurve.map_Δ, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    apply hgood
    have h1 : e (IsLocalRing.residue _
        (Int.castRingHom (v.adicCompletionIntegers ℚ) W.Δ)) = 0 := by
      rw [h0, map_zero]
    rw [eq_intCast, map_intCast, map_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have hE : (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.baseChange (v.adicCompletion ℚ) =
        (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
          (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
    change (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.map (algebraMap ℚ (v.adicCompletion ℚ)) = _
    rw [WeierstrassCurve.map_variableChange, h, map_intCast_map, map_intCast_map]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  rw [localPolynomial_of_isUnit_disc _ _ hunit _ hE]
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (P : ℕ) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hpts : Nat.card ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point =
        Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point := by
    rw [map_intCast_map, ← card_point_map_ringEquiv e, map_intCast_map]
  rw [hq, hpts]

/-- The coefficients of the L-function at the powers of a prime `p` not dividing the discriminant
  of an integral model: the coefficient at `p` is given by the point count of the model modulo `p`
  and the coefficients at the powers of `p` satisfy the usual recurrence of order two. -/
theorem LFunction_of_not_dvd_disc (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ) (h : D • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  have hpoly := localPolynomial_at_prime E W D h ⟨p, hp⟩ hgood
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E ⟨p, hp⟩ k
  have hmul : ((1 - Polynomial.C ((p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one _ _ _ hmul
  have hp1 : E.LFunction p = (p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
    have h2 := hpow 1
    rw [pow_one] at h2
    rw [h2, h1]
  refine ⟨hp1, fun k ↦ ?_⟩
  rw [hpow (k + 2), hpow (k + 1), hpow k, hp1]
  exact hrec k
end Rationals
end OMABridge

namespace OMACME
open IsDedekindDomain NumberField

/-- The maximal ideal of the completed integers at a finite place of the rationals is generated
  by the corresponding prime number: transport of the same statement for the `p`-adic integers
  of Mathlib. -/
lemma maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℕ) :
        v.adicCompletionIntegers ℚ)} := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  set e : v.adicCompletionIntegers ℚ ≃+*
      ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton,
    ← MulEquiv.isUnit_map (f := e), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← map_natCast e, map_dvd_iff]

/-- The maximal ideal of the completed integers at the place of the rationals attached to a
  prime number `p` is generated by `p`. -/
lemma maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h
end OMACME

namespace OMATW

section tw4A1_Divisibility

/-- If the cube of an element `a` of a domain is divisible by `π ^ (3 * k)`, where `π` is prime,
  then `a` is divisible by `π ^ k`. -/
lemma tw4A1_pow_dvd_of_pow_dvd_cube {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ : Prime π) (k : ℕ) (a : R) (h : π ^ (3 * k) ∣ a ^ 3) : π ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ : π ∣ a :=
      hπ.dvd_of_dvd_pow ((dvd_pow_self π (by omega)).trans h)
    obtain ⟨c, hc⟩ := h
    have hb : π ^ (3 * k) ∣ b ^ 3 := by
      refine ⟨c, mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero) ?_⟩
      rw [← mul_pow, hc]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih b hb)

/-- In a commutative ring in which the prime number `p` is not a unit, an integer that is
  divisible by `p` in the ring is divisible by `p` in the integers: otherwise it would be
  coprime to `p`, and `p` would divide `1` in the ring. -/
lemma tw4A1_dvd_of_intCast {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hπ : ¬ IsUnit ((p : ℕ) : R)) (n : ℤ) (h : ((p : ℕ) : R) ∣ (n : R)) : (p : ℤ) ∣ n := by
  by_contra hn
  obtain ⟨x, y, hxy⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn
  refine hπ (isUnit_of_dvd_one ?_)
  have e := congrArg (Int.cast : ℤ → R) hxy
  push_cast at e
  rw [← e]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
end tw4A1_Divisibility

section tw4A1_MinimalInvariance
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A generator of the maximal ideal of a discrete valuation ring is not a unit. -/
lemma tw4A1_not_isUnit {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    ¬ IsUnit π := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hπ]
  exact Ideal.mem_span_singleton_self π

/-- A generator of the maximal ideal of a discrete valuation ring is not zero. -/
lemma tw4A1_ne_zero {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : π ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [hπ, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- A generator of the maximal ideal of a discrete valuation ring is prime. -/
lemma tw4A1_prime {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : Prime π := by
  rw [← Ideal.span_singleton_prime (tw4A1_ne_zero hπ), ← hπ]
  infer_instance

/-- In a discrete valuation ring with uniformizer the prime number `p`, an integer that is
  divisible by `p ^ k` in the ring is divisible by `p ^ k` in the integers. -/
lemma tw4A1_pow_dvd_of_intCast {p : ℕ} (hp : p.Prime)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {((p : ℕ) : R)}) (k : ℕ) (n : ℤ)
    (h : ((p : ℕ) : R) ^ k ∣ (n : R)) : (p : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : (p : ℤ) ∣ n :=
      tw4A1_dvd_of_intCast hp (tw4A1_not_isUnit hπ) n
        ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
    obtain ⟨d, hd⟩ := h
    have hm : ((p : ℕ) : R) ^ k ∣ (m : R) := by
      refine ⟨d, mul_left_cancel₀ (tw4A1_ne_zero hπ) ?_⟩
      have e : ((p : ℕ) : R) * (m : R) = (((p : ℤ) * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih m hm)
end tw4A1_MinimalInvariance
end OMATW

namespace OMAThetaStep

open Complex Real

/- ## Stage 1: inversion formula with characteristic, from the Jacobi theta function -/

/-- The series of the Gaussians shifted by `a`. -/
lemma hasSum_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w) := by
  have h := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The series of the Gaussians shifted by `a`, with a linear factor. -/
lemma hasSum_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w)) := by
  have h1 := (hasSum_jacobiTheta₂'_term (a * w) hw).div_const (2 * π * I)
  have h0 := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left a
  have h := (h1.add h0).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  have e : cexp (π * I * ((n : ℂ) + a) ^ 2 * w) =
      cexp (π * I * a ^ 2 * w) * cexp (2 * π * I * n * (a * w) + π * I * n ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- The dual series. -/
lemma hasSum_Q0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂ a w) :=
  hasSum_jacobiTheta₂_term a hw

/-- The dual series with a linear factor. -/
lemma hasSum_Q1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => (k : ℂ) * cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂' a w / (2 * π * I)) := by
  have h1 := (hasSum_jacobiTheta₂'_term a hw).div_const (2 * π * I)
  refine h1.congr_fun fun k => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at hw

lemma im_neg_one_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr (ne_zero_of_im_pos hw))

/-- Functional equation, without linear factor. -/
lemma fe_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w =
      1 / (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ a (-1 / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  rw [jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Functional equation, with linear factor. -/
lemma fe_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w) =
      1 / (-I * w) ^ (1 / 2 : ℂ) * (1 / w) * (jacobiTheta₂' a (-1 / w) / (2 * π * I)) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_functional_equation (a * w) w, jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma sqrt_mul_sqrt {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * w) ^ (1 / 2 : ℂ) = -I * w := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  rw [← Complex.cpow_add _ _ h]
  norm_num

/-- The dual side of the inversion formula. -/
lemma inversion_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w))
      (jacobiTheta₂' a₁ w / (2 * π * I) * jacobiTheta₂ a₂ w +
          I * (jacobiTheta₂ a₁ w * (jacobiTheta₂' a₂ w / (2 * π * I)))) := by
  have q0₁ := hasSum_Q0 a₁ hw
  have q0₂ := hasSum_Q0 a₂ hw
  have q1₁ := hasSum_Q1 a₁ hw
  have q1₂ := hasSum_Q1 a₂ hw
  have n0₁ := q0₁.summable.norm
  have n0₂ := q0₂.summable.norm
  have n1₁ := q1₁.summable.norm
  have n1₂ := q1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hR1 := q1₁.mul q0₂ s1
  have hR2 := (q0₁.mul q1₂ s2).mul_left I
  have hR := hR1.add hR2
  refine hR.congr_fun fun p => ?_
  have e : cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w) =
      cexp (2 * π * I * p.1 * a₁ + π * I * (p.1 : ℂ) ^ 2 * w) *
        cexp (2 * π * I * p.2 * a₂ + π * I * (p.2 : ℂ) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The direct side of the inversion formula. -/
lemma inversion_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w))
      (cexp (π * I * a₁ ^ 2 * w) *
            (jacobiTheta₂' (a₁ * w) w / (2 * π * I) + a₁ * jacobiTheta₂ (a₁ * w) w) *
          (cexp (π * I * a₂ ^ 2 * w) * jacobiTheta₂ (a₂ * w) w) +
        I * (cexp (π * I * a₁ ^ 2 * w) * jacobiTheta₂ (a₁ * w) w *
          (cexp (π * I * a₂ ^ 2 * w) *
            (jacobiTheta₂' (a₂ * w) w / (2 * π * I) + a₂ * jacobiTheta₂ (a₂ * w) w)))) := by
  have p0₁ := hasSum_P0 a₁ hw
  have p0₂ := hasSum_P0 a₂ hw
  have p1₁ := hasSum_P1 a₁ hw
  have p1₂ := hasSum_P1 a₂ hw
  have n0₁ := p0₁.summable.norm
  have n0₂ := p0₂.summable.norm
  have n1₁ := p1₁.summable.norm
  have n1₂ := p1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hL1 := p1₁.mul p0₂ s1
  have hL2 := (p0₁.mul p1₂ s2).mul_left I
  have hL := hL1.add hL2
  refine hL.congr_fun fun p => ?_
  have e : cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w) * cexp (π * I * ((p.2 : ℂ) + a₂) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The algebraic identity between the two sides. -/
lemma inversion_key (A₁ A₂ B₁ B₂ s w : ℂ) (hs : s * s = -I * w) (hw0 : w ≠ 0) :
    (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂)) =
      I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hs.symm
  have e : 1 / s * (1 / s) = I / w := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hw0]
    linear_combination w * Complex.I_sq
  calc (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂))
      = (1 / s * (1 / s)) * (1 / w) * (B₁ * A₂ + I * (A₁ * B₂)) := by ring
    _ = I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
        rw [e]
        field_simp

/-- **Inversion formula with characteristic**, two-dimensional, weight one. -/
theorem inversion_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / w))) R ∧
      HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w)) (I / w ^ 2 * R) := by
  have hw' := im_neg_one_div_pos hw
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  refine ⟨_, inversion_R a₁ a₂ hw', ?_⟩
  have h := inversion_L a₁ a₂ hw
  rw [fe_P0 a₁ hw, fe_P0 a₂ hw, fe_P1 a₁ hw, fe_P1 a₂ hw] at h
  rw [inversion_key _ _ _ _ _ _ (sqrt_mul_sqrt hw) hw0] at h
  exact h

/- ## Stage 2: theta series with periodic weights -/

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def ee (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- The additive character `j ↦ exp (2 π i j / M)` of the integers. -/
noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := cexp (2 * π * I * j / M)

/-- The term of the weight one theta series. -/
noncomputable def tt (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + I * (p.2 : ℂ)) * ee (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

/-- The weight one theta series with weights `w`. -/
noncomputable def Th (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ := ∑' p : ℤ × ℤ, w p.1 p.2 * tt σ p

/-- The finite Fourier transform of a weight on `(ℤ/M)²`. -/
noncomputable def FT (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

/-- Weights that are periodic of period `M` in each variable. -/
def Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  ring

lemma norm_ee (x : ℂ) : ‖ee x‖ = Real.exp (-2 * π * x.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  have e : 2 * (π : ℂ) * I * x = ((2 * π : ℝ) : ℂ) * (I * x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  simp

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : eM M ((M : ℤ) * q) = 1 := by
  unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add, eM_mul_self hM, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma norm_eM (M : ℕ) (j : ℤ) : ‖eM M j‖ = 1 := by
  unfold eM
  have e : 2 * (π : ℂ) * I * (j : ℂ) / M = ((2 * π * j / M : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma eM_eq_ee (M : ℕ) (j : ℤ) : eM M j = ee ((j : ℂ) / M) := by
  unfold eM ee
  congr 1
  ring

/-- The norm of the term of the theta series. -/
lemma norm_tt (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt σ p‖ = ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ = (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]

/-- The norm of the term decreases with the imaginary part. -/
lemma norm_tt_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) : ‖tt σ' p‖ ≤ ‖tt σ p‖ := by
  rw [norm_tt, norm_tt]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

/-- One residue class: the sum over `g + M ℤ²` and its dual sum. -/
lemma class_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ => eM M (g₁ * k.1 + g₂ * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ => tt σ (g₁ + M * n.1, g₂ + M * n.2))
        (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k => ?_, ?_⟩
  · unfold tt eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (I / (2 * (M : ℂ) ^ 2 * σ) ^ 2 * R) = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp
      ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M + I * ((n.2 : ℂ) + (g₂ : ℂ) / M)) =
        ((g₁ + M * n.1 : ℤ) : ℂ) + I * ((g₂ + M * n.2 : ℤ) : ℂ) := by
      push_cast
      field_simp
      ring
    have e2 : (π : ℂ) * I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 + ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) *
          (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 + ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast
      field_simp
      ring
    unfold tt ee
    simp only
    rw [← e1, ← e2]
    exact mul_assoc _ _ _

/-- The terms of the theta series are summable. -/
lemma summable_tt {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt σ) := by
  obtain ⟨R, -, hL⟩ := class_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n => ?_
  simp

/-- A periodic weight is bounded. -/
lemma Per.bounded {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) :
    ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun x y => ?_⟩
  have e : w x y = w (x % M) (y % M) := by
    have h1 := (hw (x % M) y (x / M)).1
    have h2 := (hw (x % M) (y % M) (y / M)).2
    rw [Int.emod_add_mul_ediv] at h1 h2
    exact h1.trans h2
  rw [e]
  have hx : x % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : y % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  calc ‖w (x % M) (y % M)‖ ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w (x % M) s‖ :=
        Finset.single_le_sum (f := fun s => ‖w (x % M) s‖) (fun _ _ => norm_nonneg _) hy
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖ :=
        Finset.single_le_sum (f := fun r => ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx

/-- The Fourier transform of a weight is bounded. -/
lemma FT_bounded (M : ℕ) (w : ℤ → ℤ → ℂ) : ∃ C : ℝ, ∀ k l : ℤ, ‖FT M w k l‖ ≤ C := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun k l => ?_⟩
  unfold FT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_eM, mul_one]

/-- The theta series of a bounded weight converges. -/
lemma summable_Th {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt hσ).norm.mul_left C) fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- The term of the theta series restricted to a residue class. -/
noncomputable def mask (M : ℕ) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if (M : ℤ) ∣ p.1 - g.1 ∧ (M : ℤ) ∣ p.2 - g.2 then F p else 0

lemma hasSum_mask {M : ℕ} (hM : 0 < M) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) {S : ℂ}
    (h : HasSum (fun n : ℤ × ℤ => F (g.1 + M * n.1, g.2 + M * n.2)) S) :
    HasSum (mask M g F) S := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinj : Function.Injective (fun n : ℤ × ℤ => ((g.1 + M * n.1, g.2 + M * n.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (mul_left_cancel₀ hM' hab.1) (mul_left_cancel₀ hM' hab.2)
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro p hp
    unfold mask
    rw [if_neg]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hp ⟨(a, b), Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · refine h.congr_fun fun n => ?_
    simp [mask]

lemma sum_mask {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) (F : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    ∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * mask M g F p =
      w p.1 p.2 * F p := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hx : p.1 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : p.2 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  rw [Finset.sum_eq_single (p.1 % M, p.2 % M)]
  · have e : w (p.1 % M) (p.2 % M) = w p.1 p.2 := by
      have h1 := (hw (p.1 % M) p.2 (p.1 / M)).1
      have h2 := (hw (p.1 % M) (p.2 % M) (p.2 / M)).2
      rw [Int.emod_add_mul_ediv] at h1 h2
      exact (h1.trans h2).symm
    unfold mask
    rw [if_pos ⟨Int.dvd_self_sub_of_emod_eq rfl, Int.dvd_self_sub_of_emod_eq rfl⟩, e]
  · intro g hg hne
    unfold mask
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hg
    apply hne
    have e1 : p.1 % M = g.1 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1),
        Int.emod_eq_of_lt hg.1.1 hg.1.2]
    have e2 : p.2 % M = g.2 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2),
        Int.emod_eq_of_lt hg.2.1 hg.2.2]
    exact Prod.ext e1.symm e2.symm
  · intro h
    exact absurd (Finset.mem_product.mpr ⟨hx, hy⟩) h

/-- **The inversion formula** of the theta series of a periodic weight. -/
theorem Th_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th w σ = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * Th (FT M w) (-1 / (4 * (M : ℂ) ^ 2 * σ)) := by
  classical
  -- the dual sums of the classes
  choose R hR hL using fun g : ℤ × ℤ => class_inversion hM g.1 g.2 hσ
  -- the direct side
  have h1 : HasSum (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) => w g.1 g.2 * mask M g (tt σ) p)
      (a := fun g => w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ => (hasSum_mask hM g (tt σ) (hL g)).mul_left (w g.1 g.2))
    refine h.congr_fun fun p => ?_
    exact (sum_mask hM hw (tt σ) p).symm
  -- the dual side
  have h2 : HasSum (fun k : ℤ × ℤ => FT M w k.1 k.2 * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) =>
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g => w g.1 g.2 * R g)
      (fun g _ => (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k => ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  unfold Th
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/- ## Stage 3: finite Fourier analysis on `(ℤ/M)²` -/

/-- The Chinese remainder theorem for sums: for coprime `m` and `n`, a sum over the residues modulo
`m * n` of a function of period `m * n` is the double sum over `a` modulo `m` and `c` modulo `n` of
its values at `n * a + m * c`. -/
lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

/-- The Fourier transform modulo `m * n` of a product of a weight of period `m` and a weight of
period `n`, for coprime `m` and `n`, is a product of Fourier transforms modulo `m` and modulo
`n`. -/
lemma FT_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per m f) (hg : Per n g) (k l : ℤ) :
    FT (m * n) (fun a b ↦ f a b * g a b) k l =
      FT m (fun a b ↦ f (n * a) (n * b)) k l *
        FT n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold FT
  rw [hcast]
  -- the Chinese remainder theorem in the first variable
  rw [crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * eM (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, eM_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  -- the Chinese remainder theorem in the second variable
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        eM (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) *
          (g (m * c) (m * c') * eM n (c * k + c' * l)) := by
    intro a c
    rw [crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      eM (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, eM_add, eM_scale_right hm hn, eM_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, eM_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  -- the sum of products is the product of the sums
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

/-- A sum over the residues `0 ≤ r < N` of a function of `r` modulo `N` is a sum over `ZMod N`. -/
lemma sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

/-- A periodic function of the integers as a function on `ZMod d`. -/
lemma periodic_eq_zmod {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (r : ℤ) : haveI : NeZero d := ⟨hd.ne'⟩
    F r = F (((r : ZMod d).val : ℕ) : ℤ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_intCast]
  have h := hF (r % d) (r / d)
  rw [Int.emod_add_mul_ediv] at h
  exact h

/-- A sum of a periodic function over a full system of residues is invariant under shifts. -/
lemma sum_Ico_shift {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (s : ℤ) : ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s) = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r := by
  have : NeZero d := ⟨hd.ne'⟩
  calc ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s)
      = ∑ r ∈ Finset.Ico (0 : ℤ) d,
          (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ)) (r : ZMod d) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [periodic_eq_zmod hd F hF (r + s)]
        push_cast
        rfl
    _ = ∑ x : ZMod d, F (((x + (s : ZMod d)).val : ℕ) : ℤ) :=
        sum_Ico_zmod d (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ))
    _ = ∑ x : ZMod d, F ((x.val : ℕ) : ℤ) :=
        Equiv.sum_comp (Equiv.addRight (s : ZMod d)) (fun x : ZMod d => F ((x.val : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, (fun x : ZMod d => F ((x.val : ℕ) : ℤ)) (r : ZMod d) :=
        (sum_Ico_zmod d (fun x : ZMod d => F ((x.val : ℕ) : ℤ))).symm
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r :=
        Finset.sum_congr rfl fun r _ => (periodic_eq_zmod hd F hF r).symm

/-- The quadratic Gauss sum modulo `d` with multiplier `k`. -/
noncomputable def GS (d : ℕ) (k : ℤ) : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2)

/-- Completing the square in a quadratic Gauss sum with a linear term. -/
lemma quad_shift {d : ℕ} (hd : 0 < d) (k c u : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2 + r * u) = eM d (c * u ^ 2) * GS d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r : ℤ, eM d (k * r ^ 2 + r * u) =
      eM d (c * u ^ 2) * eM d (k * (r + (-(2 * c * u))) ^ 2) := by
    intro r
    have e : k * r ^ 2 + r * u =
        (c * u ^ 2 + k * (r + (-(2 * c * u))) ^ 2) + (d : ℤ) * (t * (r * u - c * u ^ 2)) := by
      linear_combination (r * u - c * u ^ 2) * ht
    rw [e, eM_add_mul hd, eM_add]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  congr 1
  refine sum_Ico_shift hd (fun r => eM d (k * r ^ 2)) (fun x q => ?_) _
  have e : k * (x + (d : ℤ) * q) ^ 2 = k * x ^ 2 + (d : ℤ) * (k * (2 * x * q + d * q ^ 2)) := by
    ring
  show eM d (k * (x + (d : ℤ) * q) ^ 2) = eM d (k * x ^ 2)
  rw [e, eM_add_mul hd]

/-- The Fourier transform of a Gaussian weight. -/
lemma FT_gauss {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) (u v : ℤ) :
    FT d (fun x y => eM d (k * (x ^ 2 + y ^ 2))) u v =
      eM d (c * (u ^ 2 + v ^ 2)) * GS d k ^ 2 := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d (k * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k c u h, quad_shift hd k c v h]
  have e : c * (u ^ 2 + v ^ 2) = c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]
  ring

/-- The Fourier transform of the weight twisted by a Gaussian of coprime modulus. -/
lemma FT_twist {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) ^ 2 = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y => φ x y * eM d (b * (x ^ 2 + y ^ 2))) u v *
        eM d (-(c * (u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y => eM d (b * (x ^ 2 + y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + y ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * y * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b => φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]
    ring
  have e2 : (fun a b' : ℤ => eM d (b * (((m : ℤ) * a) ^ 2 + ((m : ℤ) * b') ^ 2))) =
      fun x y => eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + y ^ 2)) := by
    funext x y
    congr 1
    ring
  rw [e1, e2, FT_gauss hd _ c h, hG]
  have e3 : eM d (c * (u ^ 2 + v ^ 2)) * eM d (-(c * (u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]
    simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

/- ## Stage 4: the quadratic Gauss sum modulo an odd number -/

/-- The sign `(-1 | d)` of an odd `d`. -/
noncomputable def eps (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -1

lemma eps_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) : eps (a * b) = eps a * eps b := by
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by
    obtain ⟨j, rfl⟩ := hb
    omega
  unfold eps
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps_mul_self (d : ℤ) : eps d * eps d = 1 := by
  unfold eps
  split_ifs <;> norm_num

/-- The Gauss sum is multiplicative in the modulus. -/
lemma GS_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) (k : ℤ) :
    GS (a * b) k = GS a (k * b) * GS b (k * a) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hcast : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
  unfold GS
  rw [hcast, crt_sum ha hb h (fun r => eM (a * b) (k * r ^ 2)), Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : k * ((b : ℤ) * x + a * y) ^ 2 =
        (b : ℤ) * (k * b * x ^ 2) + (a : ℤ) * (k * a * y ^ 2) +
          ((a * b : ℕ) : ℤ) * (2 * k * x * y) := by
      push_cast
      ring
    rw [e, eM_add_mul hab, eM_add, eM_scale_right ha hb, eM_scale_left ha hb]
  · intro x q
    have e : k * (x + (a : ℤ) * b * q) ^ 2 =
        k * x ^ 2 + ((a * b : ℕ) : ℤ) * (k * (2 * x * q + a * b * q ^ 2)) := by
      push_cast
      ring
    show eM (a * b) (k * (x + (a : ℤ) * b * q) ^ 2) = eM (a * b) (k * x ^ 2)
    rw [e, eM_add_mul hab]

/-- The sum of an additive character over a full system of residues. -/
lemma sum_eM_mul {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t) = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  calc ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t)
      = ∑ t ∈ Finset.Ico (0 : ℤ) p,
          (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ)) (t : ZMod p) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        show eM p (j * t) = ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p))
        rw [← Int.cast_mul, ZMod.stdAddChar_coe]
        unfold eM
        congr 2
        push_cast
        ring
    _ = ∑ x : ZMod p, (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ) :=
        sum_Ico_zmod p (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ))
    _ = ((if (j : ZMod p) = 0 then Fintype.card (ZMod p) else 0 : ℕ) : ℂ) :=
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)
    _ = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
        rw [ZMod.card]
        simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
        split_ifs <;> simp

/-- Splitting the residues modulo `A * B` as `x + A * t`. -/
lemma sum_Ico_mul (A B : ℕ) (hA : 0 < A) (F : ℤ → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((A : ℤ) * B), F r =
      ∑ x ∈ Finset.Ico (0 : ℤ) A, ∑ t ∈ Finset.Ico (0 : ℤ) B, F (x + A * t) := by
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 + A * p.2) (fun r : ℤ => (r % A, r / A))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]
    constructor
    · nlinarith [hp.1.1, hp.2.1]
    · nlinarith [hp.1.2, hp.2.2]
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ hA'.ne', Int.emod_lt_of_pos _ hA'⟩,
      Int.ediv_nonneg hr.1 hA'.le, ?_⟩
    exact Int.ediv_lt_of_lt_mul hA' (by linarith [hr.2, mul_comm (A : ℤ) (B : ℤ)])
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    refine Prod.ext ?_ ?_
    · show (p.1 + A * p.2) % A = p.1
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp.1.1 hp.1.2]
    · show (p.1 + A * p.2) / A = p.2
      rw [Int.add_mul_ediv_left _ _ hA'.ne', Int.ediv_eq_zero_of_lt hp.1.1 hp.1.2, zero_add]
  · intro r _
    exact Int.emod_add_mul_ediv r A
  · intro p _
    rfl

/-- A sum over the multiples of `p` among the residues modulo `p * B`. -/
lemma sum_Ico_multiples (p B : ℕ) (hp : 0 < p) (H : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * B), (if (p : ℤ) ∣ x then H x else 0) =
      ∑ y ∈ Finset.Ico (0 : ℤ) B, H (p * y) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [sum_Ico_mul p B hp, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [zero_add, if_pos (dvd_mul_right _ _)]
  · intro x hx hx0
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro hdiv
    have h1 : (p : ℤ) ∣ x := (Int.dvd_add_left (dvd_mul_right _ _)).mp hdiv
    rw [Finset.mem_Ico] at hx
    exact hx0 (Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 hx.2 h1)
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hp'⟩) h

/-- Reduction of the Gauss sum modulo `p ^ (n + 2)` to the Gauss sum modulo `p ^ n`. -/
lemma GS_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ)
    (hk : ¬ (p : ℤ) ∣ k) : GS (p ^ (n + 2)) k = p * GS (p ^ n) k := by
  have hp0 : 0 < p := hp.pos
  have hA : 0 < p ^ (n + 1) := pow_pos hp0 _
  have hpn : 0 < p ^ n := pow_pos hp0 _
  have hd : 0 < p ^ (n + 2) := pow_pos hp0 _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hiff : ∀ x : ℤ, (p : ℤ) ∣ 2 * k * x ↔ (p : ℤ) ∣ x := by
    intro x
    constructor
    · intro h
      rcases hpp.dvd_or_dvd h with h1 | h1
      · rcases hpp.dvd_or_dvd h1 with h2 | h2
        · exfalso
          have h3 : p ∣ 2 := by exact_mod_cast h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
        · exact absurd h2 hk
      · exact h1
    · intro h
      exact Dvd.dvd.mul_left h _
  have hinner : ∀ x : ℤ, ∑ t ∈ Finset.Ico (0 : ℤ) p,
      eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        if (p : ℤ) ∣ x then (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2) else 0 := by
    intro x
    have hterm : ∀ t : ℤ, eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        eM (p ^ (n + 2)) (k * x ^ 2) * eM p (2 * k * x * t) := by
      intro t
      have e : k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2 =
          (k * x ^ 2 + ((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) +
            ((p ^ (n + 2) : ℕ) : ℤ) * (k * p ^ n * t ^ 2) := by
        push_cast
        ring
      rw [e, eM_add_mul hd, eM_add]
      congr 1
      have e2 : eM (p ^ (n + 2)) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) =
          eM (p ^ (n + 1) * p) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) := by
        congr 1
      rw [e2, eM_scale_left hA hp0]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, sum_eM_mul hp0]
    simp only [hiff]
    split_ifs <;> ring
  have hcast : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ) := by
    push_cast
    ring
  have hcast2 : ((p ^ (n + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    push_cast
    ring
  calc GS (p ^ (n + 2)) k
      = ∑ r ∈ Finset.Ico (0 : ℤ) (((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ)),
          eM (p ^ (n + 2)) (k * r ^ 2) := by
        unfold GS
        rw [hcast]
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ), ∑ t ∈ Finset.Ico (0 : ℤ) (p : ℕ),
          eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) :=
        sum_Ico_mul (p ^ (n + 1)) p hA (fun r => eM (p ^ (n + 2)) (k * r ^ 2))
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)),
          (if (p : ℤ) ∣ x then (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) x else 0) := by
        have hset : Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) =
            Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ) := by rw [hcast2]
        rw [hset]
        exact Finset.sum_congr rfl fun x _ => hinner x
    _ = ∑ y ∈ Finset.Ico (0 : ℤ) ((p ^ n : ℕ) : ℤ),
          (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) ((p : ℤ) * y) :=
        sum_Ico_multiples p (p ^ n) hp0 (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2))
    _ = p * GS (p ^ n) k := by
        unfold GS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        show (p : ℂ) * eM (p ^ (n + 2)) (k * ((p : ℤ) * y) ^ 2) = p * eM (p ^ n) (k * y ^ 2)
        congr 1
        have e : k * ((p : ℤ) * y) ^ 2 = ((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2) := by
          push_cast
          ring
        have e2 : eM (p ^ (n + 2)) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) =
            eM (p ^ 2 * p ^ n) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) := by
          congr 1
          ring
        rw [e, e2, eM_scale_left (pow_pos hp0 2) hpn]

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with complex values. -/
noncomputable def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiP_quad : (chiP p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma chiP_ne_one (hp2 : p ≠ 2) : chiP p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

lemma chiP_zero : chiP p 0 = 0 := MulChar.map_zero _

lemma chiP_sq {x : ZMod p} (hx : x ≠ 0) : chiP p x * chiP p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold chiP
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

/-- The Gauss sum of the quadratic character. -/
noncomputable def GP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiP p) ZMod.stdAddChar

lemma GP_sq (hp2 : p ≠ 2) : GP p ^ 2 = chiP p (-1) * p := by
  have h := gaussSum_sq (chiP_ne_one hp2) chiP_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

/-- The expansion of the quadratic character in additive characters. -/
lemma chiP_mul_GP (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) = chiP p x * GP p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, chiP_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiP_ne_one hp2)
  · have h := gaussSum_mulShift (chiP p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiP p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, GP, ← h, ← mul_assoc, chiP_sq hx, one_mul]

/-- The quadratic Gauss sum `∑ ψ (t a²)`. -/
lemma sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiP p t * GP p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        chiP p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (ringChar_ne_two hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        chiP p x + 1 := by
      unfold chiP
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, chiP_mul_GP hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

/-- The square of the Gauss sum modulo an odd prime. -/
lemma GS_prime_sq (hp2 : p ≠ 2) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k ^ 2 = eps (p : ℤ) * (p : ℂ) := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p => (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ => ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have e2 : chiP p (-1) = eps (p : ℤ) := by
    unfold chiP eps
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one (ringChar_ne_two hp2), ZMod.card,
      ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
    have h4 : ((p : ℤ) % 4 = 1) ↔ (p % 4 = 1) := by omega
    simp only [h4]
    split_ifs <;> simp
  rw [e, mul_pow, GP_sq hp2, pow_two, chiP_sq hk0, one_mul, e2]

end Prime

/-- The square of the Gauss sum modulo a power of an odd prime. -/
lemma GS_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k ^ 2 = eps ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hodd : Odd (p : ℤ) := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    exact ⟨(p / 2 : ℕ), by omega⟩
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps, eM]
  | one =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_sq hp2 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, mul_pow, ih0]
    have he : eps ((p ^ (n + 2) : ℕ) : ℤ) = eps ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast
        ring
      have ho : Odd (((p ^ n : ℕ) : ℤ)) := by
        push_cast
        exact hodd.pow
      rw [e, eps_mul ho (hodd.mul hodd), eps_mul hodd hodd, eps_mul_self, mul_one]
    rw [he]
    push_cast
    ring

/-- **The quadratic Gauss sum**: for odd `d` and `k` prime to `d`, the square of
`∑ e(k r² / d)` is `(-1 | d) d`. -/
theorem GS_sq (d : ℕ) (hodd : Odd d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k ^ 2 = eps (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow.mpr ⟨even_two, hn.ne'⟩))
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow hp hp2 n k hpk
  | zero => exact absurd hodd (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [e]
    simp [eps, eM]
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    have hoa' : Odd (a : ℤ) := by exact_mod_cast hoa
    have hob' : Odd (b : ℤ) := by exact_mod_cast hob
    rw [GS_mul (by omega) (by omega) hab, mul_pow, iha hoa (k * b) h1, ihb hob (k * a) h2]
    push_cast
    rw [eps_mul hoa' hob']
    ring

/- ## Stage 5: transformation of the theta series under the modular group -/

/-- A weight of period `m` has period `m * n`. -/
lemma Per.mul_right {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) (n : ℕ) : Per (m * n) w := by
  intro a b q
  have e : ((m * n : ℕ) : ℤ) * q = (m : ℤ) * (n * q) := by push_cast; ring
  rw [e]
  exact hw a b (n * q)


open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

lemma isZero_of_exp_bound (g : ℍ → ℂ) (K A κ κ₀ : ℝ) (hκ : 0 < κ)
    (h : ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀)) : IsZeroAtImInfty g := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨max A ((κ₀ - Real.log (ε / (|K| + 1))) / κ), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 : (κ₀ - Real.log (ε / (|K| + 1))) / κ ≤ z.im := (le_max_right _ _).trans hz
  have h3 : -κ * z.im + κ₀ ≤ Real.log (ε / (|K| + 1)) := by
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h4 : Real.exp (-κ * z.im + κ₀) ≤ ε / (|K| + 1) := by
    calc Real.exp (-κ * z.im + κ₀) ≤ Real.exp (Real.log (ε / (|K| + 1))) :=
          Real.exp_le_exp.mpr h3
      _ = ε / (|K| + 1) := Real.exp_log (by positivity)
  calc ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀) := h1
    _ ≤ (|K| + 1) * Real.exp (-κ * z.im + κ₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h4 hK.le
    _ = ε := by field_simp


lemma det_SL2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two] at h1
  exact h1

lemma smul_rel (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have e : ((γ • z : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [e, div_mul_cancel₀ _ hden]


end OMAThetaStep

namespace DirectWeakBSD_EisensteinArith

open scoped BigOperators
open WeierstrassCurve

/- ### 1. Eisenstein Integers `ℤ[ω]` (`ω² = -1 - ω`) -/

structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisensteinInt

lemma ext {z w : EisensteinInt} (ha : z.a = w.a) (hb : z.b = w.b) : z = w := by
  cases z; cases w; simp_all

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Neg EisensteinInt := ⟨fun z ↦ ⟨-z.a, -z.b⟩⟩
instance : Add EisensteinInt := ⟨fun z w ↦ ⟨z.a + w.a, z.b + w.b⟩⟩
instance : Sub EisensteinInt := ⟨fun z w ↦ ⟨z.a - w.a, z.b - w.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun z w ↦ ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩⟩
instance : SMul ℕ EisensteinInt := ⟨fun n z ↦ ⟨(n : ℤ) * z.a, (n : ℤ) * z.b⟩⟩
instance : SMul ℤ EisensteinInt := ⟨fun n z ↦ ⟨n * z.a, n * z.b⟩⟩
instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨(n : ℤ), 0⟩⟩
instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp] lemma zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] lemma one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] lemma one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] lemma neg_a (z : EisensteinInt) : (-z).a = -z.a := rfl
@[simp] lemma neg_b (z : EisensteinInt) : (-z).b = -z.b := rfl
@[simp] lemma add_a (z w : EisensteinInt) : (z + w).a = z.a + w.a := rfl
@[simp] lemma add_b (z w : EisensteinInt) : (z + w).b = z.b + w.b := rfl
@[simp] lemma sub_a (z w : EisensteinInt) : (z - w).a = z.a - w.a := rfl
@[simp] lemma sub_b (z w : EisensteinInt) : (z - w).b = z.b - w.b := rfl
@[simp] lemma mul_a (z w : EisensteinInt) : (z * w).a = z.a * w.a - z.b * w.b := rfl
@[simp] lemma mul_b (z w : EisensteinInt) : (z * w).b = z.a * w.b + z.b * w.a - z.b * w.b := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : EisensteinInt).b = 0 := rfl
@[simp] lemma intCast_a (n : ℤ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : (n : EisensteinInt).b = 0 := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zero := 0
  zero_add _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  add_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  nsmul n z := n • z
  nsmul_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [HSMul.hSMul, SMul.smul]
  nsmul_succ n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul]; ring)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zsmul n z := n • z
  zsmul_zero' _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul]; ring)
  zsmul_neg' n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul, Int.negSucc_eq]; ring)
  neg_add_cancel _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  add_comm _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  mul := (· * ·)
  left_distrib _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  right_distrib _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zero_mul _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_assoc _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  one := 1
  one_mul _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_one _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  natCast := Nat.cast
  natCast_zero := by refine EisensteinInt.ext ?_ ?_ <;> simp
  natCast_succ _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  intCast := Int.cast
  intCast_ofNat _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  intCast_negSucc _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [Int.negSucc_eq]
  mul_comm _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)

@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : EisensteinInt).a = OfNat.ofNat n := rfl
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : EisensteinInt).b = 0 := rfl

lemma sum_a {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_a, ih]

lemma sum_b {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_b, ih]

/-- Galois conjugation `a + b ω ↦ a + b ω² = (a - b) - b ω`. -/
def conj (z : EisensteinInt) : EisensteinInt := ⟨z.a - z.b, -z.b⟩

@[simp] lemma conj_a (z : EisensteinInt) : z.conj.a = z.a - z.b := rfl
@[simp] lemma conj_b (z : EisensteinInt) : z.conj.b = -z.b := rfl
@[simp] lemma conj_conj (z : EisensteinInt) : z.conj.conj = z := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_zero : (0 : EisensteinInt).conj = 0 := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_one : (1 : EisensteinInt).conj = 1 := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_neg (z : EisensteinInt) : (-z).conj = -z.conj := by
  refine EisensteinInt.ext ?_ ?_
  · simp; ring
  · simp
@[simp] lemma conj_add (z w : EisensteinInt) : (z + w).conj = z.conj + w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_sub (z w : EisensteinInt) : (z - w).conj = z.conj - w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_mul (z w : EisensteinInt) : (z * w).conj = z.conj * w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_pow (z : EisensteinInt) (k : ℕ) : (z ^ k).conj = z.conj ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]
@[simp] lemma conj_intCast (n : ℤ) : (n : EisensteinInt).conj = n := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_natCast (n : ℕ) : (n : EisensteinInt).conj = n := by refine EisensteinInt.ext ?_ ?_ <;> simp

lemma conj_sum {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).conj = ∑ i ∈ s, (f i).conj := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, conj_add, ih]

/-- Algebraic norm `N(a + b ω) = a² - a b + b²`. -/
def norm (z : EisensteinInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

lemma four_mul_norm (z : EisensteinInt) :
    4 * z.norm = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
  unfold norm; ring

lemma four_mul_norm' (z : EisensteinInt) :
    4 * z.norm = 3 * z.a ^ 2 + (2 * z.b - z.a) ^ 2 := by
  unfold norm; ring

lemma two_mul_norm (z : EisensteinInt) :
    2 * z.norm = z.a ^ 2 + z.b ^ 2 + (z.a - z.b) ^ 2 := by
  unfold norm; ring

lemma norm_nonneg (z : EisensteinInt) : 0 ≤ z.norm := by
  have h := four_mul_norm z
  have : 0 ≤ (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by positivity
  linarith

@[simp] lemma norm_zero : (0 : EisensteinInt).norm = 0 := rfl
@[simp] lemma norm_one : (1 : EisensteinInt).norm = 1 := rfl
@[simp] lemma norm_neg (z : EisensteinInt) : (-z).norm = z.norm := by
  unfold EisensteinInt.norm; simp
@[simp] lemma norm_conj (z : EisensteinInt) : z.conj.norm = z.norm := by
  unfold EisensteinInt.norm; simp; ring
@[simp] lemma norm_intCast (n : ℤ) : (n : EisensteinInt).norm = n * n := by
  unfold EisensteinInt.norm; simp; ring
@[simp] lemma norm_natCast (n : ℕ) : (n : EisensteinInt).norm = (n : ℤ) * n := by
  unfold EisensteinInt.norm; simp; ring

lemma norm_mul (z w : EisensteinInt) : (z * w).norm = z.norm * w.norm := by
  unfold EisensteinInt.norm; simp; ring

lemma norm_pow (z : EisensteinInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, norm_mul, ih]

lemma mul_conj (z : EisensteinInt) : z * z.conj = (z.norm : EisensteinInt) := by
  unfold EisensteinInt.norm
  refine EisensteinInt.ext ?_ ?_ <;> (simp [pow_two]; ring)

lemma norm_eq_zero {z : EisensteinInt} : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h, mul_zero] at h4
    have hb2 : z.b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
    have hb : z.b = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * z.a - 0) ^ 2 = 0 := by rw [hb] at h4; linarith
    have ha : z.a = 0 := by
      have := sq_eq_zero_iff.mp ha2
      omega
    exact EisensteinInt.ext ha hb
  · rintro rfl; exact norm_zero

lemma norm_pos {z : EisensteinInt} (hz : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (norm_nonneg z) (fun h ↦ hz (norm_eq_zero.mp h.symm))

instance : Nontrivial EisensteinInt := ⟨⟨0, 1, fun h ↦ by simpa using congrArg EisensteinInt.a h⟩⟩

instance : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} h := by
    have hn : z.norm * w.norm = 0 := by rw [← norm_mul, h, norm_zero]
    rcases mul_eq_zero.mp hn with h1 | h1
    · exact Or.inl (norm_eq_zero.mp h1)
    · exact Or.inr (norm_eq_zero.mp h1)

instance : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain EisensteinInt

lemma intCast_dvd_intCast {m n : ℤ} : ((m : EisensteinInt) ∣ (n : EisensteinInt)) ↔ m ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.a, by simpa using congrArg EisensteinInt.a hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(c : EisensteinInt), by refine EisensteinInt.ext ?_ ?_ <;> simp⟩

lemma intCast_dvd (m : ℤ) (z : EisensteinInt) :
    (m : EisensteinInt) ∣ z ↔ m ∣ z.a ∧ m ∣ z.b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.a, by simp⟩, ⟨c.b, by simp⟩⟩
  · rintro ⟨⟨ca, ha⟩, ⟨cb, hb⟩⟩
    exact ⟨⟨ca, cb⟩, by refine EisensteinInt.ext ?_ ?_ <;> simp [ha, hb]⟩

/-- Nearest-integer Euclidean division on `EisensteinInt`. -/
def ediv (x y : EisensteinInt) : EisensteinInt :=
  if y = 0 then 0
  else
    let N := y.norm
    let z := x * y.conj
    ⟨(2 * z.a + N) / (2 * N), (2 * z.b + N) / (2 * N)⟩

def emod (x y : EisensteinInt) : EisensteinInt := x - y * ediv x y

lemma emod_norm_lt (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    (emod x y).norm < y.norm := by
  have hN : 0 < y.norm := norm_pos hy
  have h2N : 0 < 2 * y.norm := by linarith
  set N := y.norm
  set z := x * y.conj
  set qa := (2 * z.a + N) / (2 * N)
  set qb := (2 * z.b + N) / (2 * N)
  have hdiv : ediv x y = ⟨qa, qb⟩ := by simp [ediv, hy, N, z, qa, qb]
  have hrem_eq : emod x y * y.conj = ⟨z.a - N * qa, z.b - N * qb⟩ := by
    calc emod x y * y.conj
        = x * y.conj - (y * y.conj) * ediv x y := by unfold emod; ring
      _ = z - (N : EisensteinInt) * ⟨qa, qb⟩ := by rw [mul_conj, hdiv]
      _ = ⟨z.a - N * qa, z.b - N * qb⟩ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  set u := 2 * (z.a - N * qa)
  set v := 2 * (z.b - N * qb)
  have hu_eq : u = (2 * z.a + N) % (2 * N) - N := by
    have h1 := Int.emod_add_mul_ediv (2 * z.a + N) (2 * N)
    change (2 * z.a + N) % (2 * N) + 2 * N * qa = 2 * z.a + N at h1
    dsimp [u]
    linarith
  have hv_eq : v = (2 * z.b + N) % (2 * N) - N := by
    have h1 := Int.emod_add_mul_ediv (2 * z.b + N) (2 * N)
    change (2 * z.b + N) % (2 * N) + 2 * N * qb = 2 * z.b + N at h1
    dsimp [v]
    linarith
  have hu_lo : -N ≤ u := by
    rw [hu_eq]; linarith [Int.emod_nonneg (2 * z.a + N) h2N.ne']
  have hu_hi : u < N := by
    rw [hu_eq]; linarith [Int.emod_lt_of_pos (2 * z.a + N) h2N]
  have hv_lo : -N ≤ v := by
    rw [hv_eq]; linarith [Int.emod_nonneg (2 * z.b + N) h2N.ne']
  have hv_hi : v < N := by
    rw [hv_eq]; linarith [Int.emod_lt_of_pos (2 * z.b + N) h2N]
  have hu2 : u ^ 2 ≤ N ^ 2 := by nlinarith
  have hv2 : v ^ 2 ≤ N ^ 2 := by nlinarith
  have hquad : u ^ 2 - u * v + v ^ 2 ≤ 3 * N ^ 2 := by
    have : 0 ≤ 3 * (N ^ 2 - u ^ 2) + 3 * (N ^ 2 - v ^ 2) + (u + v) ^ 2 := by positivity
    linarith
  have hlt4 : 4 * ((emod x y).norm * N) < 4 * (N * N) := by
    have hnorm_prod : (emod x y).norm * N = (z.a - N * qa) ^ 2 -
        (z.a - N * qa) * (z.b - N * qb) + (z.b - N * qb) ^ 2 := by
      have h1 := congrArg EisensteinInt.norm hrem_eq
      rw [norm_mul, norm_conj] at h1
      simpa [norm, N] using h1
    have h4 : 4 * ((emod x y).norm * N) = u ^ 2 - u * v + v ^ 2 := by
      rw [hnorm_prod]; dsimp [u, v]; ring
    rw [h4]
    nlinarith
  nlinarith

instance : EuclideanDomain EisensteinInt where
  quotient := ediv
  quotient_zero _ := by simp [ediv]
  remainder := emod
  quotient_mul_add_remainder_eq x y := by unfold emod; ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : EisensteinInt ↦ z.norm.natAbs) wellFounded_lt
  remainder_lt x {y} hy := by
    have hlt := emod_norm_lt x hy
    exact (Int.ofNat_lt).mp (by
      rw [Int.natAbs_of_nonneg (norm_nonneg _), Int.natAbs_of_nonneg (norm_nonneg _)]
      exact hlt)
  mul_left_not_lt a {b} hb := by
    rw [not_lt]
    have hb1 : 1 ≤ b.norm := norm_pos hb
    have hle : a.norm ≤ (a * b).norm := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg a) hb1
    exact (Int.ofNat_le).mp (by
      rw [Int.natAbs_of_nonneg (norm_nonneg _), Int.natAbs_of_nonneg (norm_nonneg _)]
      exact hle)

lemma norm_eq_one_iff_isUnit (u : EisensteinInt) : u.norm = 1 ↔ IsUnit u := by
  constructor
  · intro h
    refine IsUnit.of_mul_eq_one u.conj ?_
    rw [mul_conj, h, Int.cast_one]
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    change u.norm = 1
    have hn : u.norm * v.norm = 1 := by rw [← norm_mul, huv, norm_one]
    have hv1 : 1 ≤ v.norm := by
      by_contra hv0
      have h0 : v.norm = 0 := by linarith [norm_nonneg v]
      rw [h0, mul_zero] at hn
      omega
    nlinarith [norm_nonneg u]

/-- The 6 units of `ℤ[ω]`: `±1, ±ω, ±(1 + ω)`. -/
lemma unit_cases {u : EisensteinInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  have h := (norm_eq_one_iff_isUnit u).mpr hu
  have h4 := four_mul_norm u
  have h4' := four_mul_norm' u
  rw [h] at h4 h4'
  obtain ⟨a, b⟩ := u
  simp only at h4 h4'
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
    omega
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
    have : -1 ≤ a ∧ a ≤ 1 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
    omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inl rfl)
  · exact absurd h4 (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd h4 (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h4 (by norm_num)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

end EisensteinInt

/- ### 2. Primary Index Set `eisSet` and Arithmetic Function `c27` -/

open EisensteinInt

lemma eis_mod_mul {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (hc : c % 3 = 1) (hd : d % 3 = 0) :
    (a * c - b * d) % 3 = 1 ∧ (a * d + b * c - b * d) % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 3 * k + 1 := ⟨c / 3, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have e1 : (3 * a' + 1) * (3 * c' + 1) - (3 * b') * (3 * d') =
      3 * (3 * a' * c' + a' + c' - 3 * b' * d') + 1 := by ring
  have e2 : (3 * a' + 1) * (3 * d') + (3 * b') * (3 * c' + 1) - (3 * b') * (3 * d') =
      3 * (3 * a' * d' + d' + 3 * b' * c' + b' - 3 * b' * d') := by ring
  rw [e1, e2]
  constructor <;> omega

lemma eis_mod_cancel {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (h1 : (a * c - b * d) % 3 = 1) (h2 : (a * d + b * c - b * d) % 3 = 0) :
    c % 3 = 1 ∧ d % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e2 : (3 * a' + 1) * d + (3 * b') * c - (3 * b') * d =
      3 * (a' * d + b' * c - b' * d) + d := by ring
  rw [e2] at h2
  have hd : d % 3 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have e1 : (3 * a' + 1) * c - (3 * b') * (3 * d') = 3 * (a' * c - 3 * b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

lemma eis_mod_norm {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) :
    (a ^ 2 - a * b + b ^ 2) % 3 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e : (3 * a' + 1) ^ 2 - (3 * a' + 1) * (3 * b') + (3 * b') ^ 2 =
      3 * (3 * a' ^ 2 + 2 * a' - 3 * a' * b' - b' + 3 * b' ^ 2) + 1 := by ring
  rw [e]
  omega

/-- Primary Eisenstein integers of norm `n`: `a ≡ 1 (mod 3)` and `b ≡ 0 (mod 3)`. -/
def eisSet (n : ℕ) : Finset EisensteinInt :=
  (((Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ))) ×ˢ
    (Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ)))).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = n ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : EisensteinInt))

lemma eis_mem_set {n : ℕ} {α : EisensteinInt} :
    α ∈ eisSet n ↔ α.norm = n ∧ α.a % 3 = 1 ∧ α.b % 3 = 0 := by
  unfold eisSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hn_le : (n : ℤ) ≤ (n : ℤ) ^ 2 := Int.le_self_sq (n : ℤ)
    have h4 := four_mul_norm α
    have h4' := four_mul_norm' α
    rw [h1] at h4 h4'
    have ha_sq : α.a ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * α.b - α.a)]
    have hb_sq : α.b ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * α.a - α.b)]
    have ha_bd := abs_le_of_sq_le_sq' ha_sq (by positivity)
    have hb_bd := abs_le_of_sq_le_sq' hb_sq (by positivity)
    exact ⟨α.a, α.b, ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h1, h2, h3⟩, rfl⟩

/-- Sum of primary Eisenstein integers of norm `n`. -/
def eisSum (n : ℕ) : EisensteinInt := ∑ α ∈ eisSet n, α

/-- The `q`-series / L-series coefficients `c27 n` of `η(3τ)² η(9τ)²`. -/
def c27 (n : ℕ) : ℤ := (eisSum n).a

lemma eis_conj_mem {n : ℕ} {α : EisensteinInt} (h : α ∈ eisSet n) : α.conj ∈ eisSet n := by
  rw [eis_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [norm_conj]; exact h1, ?_, ?_⟩ <;> simp <;> omega

lemma eisSum_b_eq_zero (n : ℕ) : (eisSum n).b = 0 := by
  have hconj : (eisSum n).conj = eisSum n := by
    unfold eisSum
    rw [conj_sum]
    refine Finset.sum_nbij' (fun α ↦ α.conj) (fun α ↦ α.conj)
      (fun α hα ↦ eis_conj_mem hα) (fun α hα ↦ eis_conj_mem hα)
      (fun α _ ↦ conj_conj α) (fun α _ ↦ conj_conj α) (fun _ _ ↦ rfl)
  have hb := congrArg EisensteinInt.b hconj
  simp only [conj_b] at hb
  omega

lemma eisSum_eq_intCast (n : ℕ) : eisSum n = ((c27 n : ℤ) : EisensteinInt) := by
  refine EisensteinInt.ext ?_ ?_
  · rfl
  · exact eisSum_b_eq_zero n

lemma eisSet_eq_empty {n : ℕ} (h : n % 3 ≠ 1) : eisSet n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [eis_mem_set] at hα
  have hmod := eis_mod_norm hα.2.1 hα.2.2
  change α.norm % 3 = 1 at hmod
  rw [hα.1] at hmod
  omega

lemma c27_eq_zero_of_mod_three {n : ℕ} (h : n % 3 ≠ 1) : c27 n = 0 := by
  unfold c27 eisSum
  rw [eisSet_eq_empty h, Finset.sum_empty, zero_a]

@[simp] lemma c27_zero : c27 0 = 0 := c27_eq_zero_of_mod_three (by decide)

lemma eis_eq_of_associated {α β : EisensteinInt} (h : Associated α β)
    (ha1 : α.a % 3 = 1) (ha2 : α.b % 3 = 0) (hb1 : β.a % 3 = 1) (hb2 : β.b % 3 = 0) :
    α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases unit_cases u.isUnit with hu | hu | hu | hu | hu | hu
  · rw [hu]; refine EisensteinInt.ext ?_ ?_ <;> simp
  · exfalso; rw [hu] at hb1; simp at hb1; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega

lemma eis_exists_unit {α : EisensteinInt} (h3 : ¬ (3 : ℤ) ∣ α.norm) :
    ∃ u : EisensteinInt, IsUnit u ∧ (u * α).a % 3 = 1 ∧ (u * α).b % 3 = 0 := by
  have hnorm : ¬ (3 : ℤ) ∣ (α.a ^ 2 - α.a * α.b + α.b ^ 2) := h3
  have hcases : (α.a % 3 = 1 ∧ α.b % 3 = 0) ∨ (α.a % 3 = 2 ∧ α.b % 3 = 0) ∨
      (α.a % 3 = 0 ∧ α.b % 3 = 1) ∨ (α.a % 3 = 0 ∧ α.b % 3 = 2) ∨
      (α.a % 3 = 1 ∧ α.b % 3 = 1) ∨ (α.a % 3 = 2 ∧ α.b % 3 = 2) := by
    have ha : α.a % 3 = 0 ∨ α.a % 3 = 1 ∨ α.a % 3 = 2 := by omega
    have hb : α.b % 3 = 0 ∨ α.b % 3 = 1 ∨ α.b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exfalso; apply hnorm
      obtain ⟨ka, hka⟩ : ∃ k, α.a = 3 * k := ⟨α.a / 3, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ k, α.b = 3 * k := ⟨α.b / 3, by omega⟩
      exact ⟨3 * ka ^ 2 - 3 * ka * kb + 3 * kb ^ 2, by rw [hka, hkb]; ring⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))
    · exfalso; apply hnorm
      obtain ⟨ka, hka⟩ : ∃ k, α.a = 3 * k + 1 := ⟨α.a / 3, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ k, α.b = 3 * k + 2 := ⟨α.b / 3, by omega⟩
      exact ⟨3 * ka ^ 2 - 3 * ka * kb + 3 * kb ^ 2 + 3 * kb + 1, by rw [hka, hkb]; ring⟩
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exfalso; apply hnorm
      obtain ⟨ka, hka⟩ : ∃ k, α.a = 3 * k + 2 := ⟨α.a / 3, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ k, α.b = 3 * k + 1 := ⟨α.b / 3, by omega⟩
      exact ⟨3 * ka ^ 2 + 3 * ka - 3 * ka * kb + 3 * kb ^ 2 + 1, by rw [hka, hkb]; ring⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨⟨1, 0⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨-1, 0⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨-1, -1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨1, 1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨0, -1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩
  · exact ⟨⟨0, 1⟩, (norm_eq_one_iff_isUnit _).mp (by decide), by simp; omega, by simp; omega⟩

lemma eisSet_one : eisSet 1 = {1} := by
  ext α
  rw [eis_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (norm_eq_one_iff_isUnit α).mp (by simpa using h1)
    exact eis_eq_of_associated (associated_one_iff_isUnit.mpr hu) h2 h3 rfl rfl
  · rintro rfl
    exact ⟨by simp, rfl, rfl⟩

@[simp] lemma eisSum_one : eisSum 1 = 1 := by rw [eisSum, eisSet_one, Finset.sum_singleton]
@[simp] lemma c27_one : c27 1 = 1 := by unfold c27; rw [eisSum_one, one_a]

lemma eis_mul_mem {m n : ℕ} {β γ : EisensteinInt} (hβ : β ∈ eisSet m) (hγ : γ ∈ eisSet n) :
    β * γ ∈ eisSet (m * n) := by
  rw [eis_mem_set] at hβ hγ ⊢
  have hm := eis_mod_mul hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2
  refine ⟨by rw [norm_mul, hβ.1, hγ.1, Nat.cast_mul], hm.1, hm.2⟩

lemma eis_mem_of_mul_mem {k m : ℕ} {β γ : EisensteinInt}
    (hβ : β ∈ eisSet k) (h : β * γ ∈ eisSet (k * m)) : γ ∈ eisSet m := by
  rw [eis_mem_set] at hβ h ⊢
  have hk3 : (k : ℤ) % 3 = 1 := by rw [← hβ.1]; exact eis_mod_norm hβ.2.1 hβ.2.2
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hm := eis_mod_cancel hβ.2.1 hβ.2.2 h.2.1 h.2.2
  refine ⟨?_, hm.1, hm.2⟩
  have hn := h.1
  rw [norm_mul, hβ.1, Nat.cast_mul] at hn
  exact mul_left_cancel₀ hk0 hn

lemma eis_pow_mem {n : ℕ} {β : EisensteinInt} (hβ : β ∈ eisSet n) (k : ℕ) :
    β ^ k ∈ eisSet (n ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, eisSet_one]; exact Finset.mem_singleton_self 1
  | succ k ih => rw [pow_succ, pow_succ]; exact eis_mul_mem ih hβ

lemma eis_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : EisensteinInt}
    (hα : α.norm = (m : ℤ) * n) : (EuclideanDomain.gcd α (m : EisensteinInt)).norm = m := by
  have h1 : EuclideanDomain.gcd α (m : EisensteinInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : EisensteinInt) ∣ (m : EisensteinInt) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : EisensteinInt)
  generalize EuclideanDomain.gcdA α (m : EisensteinInt) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : EisensteinInt) = y at hgxy
  generalize EuclideanDomain.gcd α (m : EisensteinInt) = g at h1 h2 hgxy ⊢
  have h3 : g.norm ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, norm_mul]
    exact ⟨c.norm, rfl⟩
  have h4 : g.norm ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : (m : EisensteinInt).norm = (m : ℤ) * m := norm_natCast m
    rw [← hm, hc, norm_mul]
    exact ⟨c.norm, rfl⟩
  have h5 : g.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ g.norm := by
    rw [← intCast_dvd_intCast, ← mul_conj]
    have hαα : α * α.conj = (m : EisensteinInt) * n := by
      rw [mul_conj, hα]
      push_cast; ring
    have e : ((m : ℤ) : EisensteinInt) = (m : EisensteinInt) := Int.cast_natCast m
    rw [e]
    refine ⟨(n : EisensteinInt) * (x * x.conj) + α * x * y.conj + y * α.conj * x.conj +
      (m : EisensteinInt) * (y * y.conj), ?_⟩
    rw [hgxy, conj_add, conj_mul, conj_mul, conj_natCast]
    linear_combination (x * x.conj) * hαα
  exact Int.dvd_antisymm (norm_nonneg g) (Int.natCast_nonneg m) h5 h6

lemma eis_exists_factor {m n : ℕ} (h : m.Coprime n) {α : EisensteinInt}
    (hα : α ∈ eisSet (m * n)) : ∃ β ∈ eisSet m, ∃ γ ∈ eisSet n, β * γ = α := by
  obtain ⟨h1, h2, h3⟩ := eis_mem_set.mp hα
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm3 : α.norm % 3 = 1 := eis_mod_norm h2 h3
  have hg := eis_norm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : EisensteinInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : EisensteinInt) = g at hg hgdvd
  have hm_not3 : ¬ (3 : ℤ) ∣ g.norm := by
    rw [hg]
    rintro ⟨k, hk⟩
    have : ((m : ℤ) * n) % 3 = 0 := by rw [hk]; ring_nf; omega
    rw [← h1'] at this
    omega
  obtain ⟨u, hu, hu1, hu2⟩ := eis_exists_unit hm_not3
  have hβ : u * g ∈ eisSet m := by
    rw [eis_mem_set]
    refine ⟨by rw [norm_mul, hg, (norm_eq_one_iff_isUnit u).mpr hu, one_mul], hu1, hu2⟩
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, eis_mem_of_mul_mem hβ hα, hγ.symm⟩

lemma eis_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : EisensteinInt}
    (hβ : β.norm = m) (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : EisensteinInt) * β.conj, (v : EisensteinInt) * γ.conj, ?_⟩
  have h1 : β * β.conj = ((m : ℤ) : EisensteinInt) := by rw [mul_conj, hβ]
  have h2 : γ * γ.conj = ((n : ℤ) : EisensteinInt) := by rw [mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : EisensteinInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : EisensteinInt) * h1 + (v : EisensteinInt) * h2 + h3

lemma eis_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : EisensteinInt}
    (hβ : β ∈ eisSet m) (hβ' : β' ∈ eisSet m) (hγ : γ ∈ eisSet n) (hγ' : γ' ∈ eisSet n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [eis_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (eis_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (eis_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' := eis_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  exact mul_left_cancel₀ hβ0 he

lemma eisSum_mul {m n : ℕ} (h : m.Coprime n) : eisSum (m * n) = eisSum m * eisSum n := by
  have himg : eisSet (m * n) = (eisSet m ×ˢ eisSet n).image
      (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := eis_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact eis_mul_mem hβ hγ
  have hinj : Set.InjOn (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2)
      ((eisSet m ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := eis_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold eisSum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]

lemma c27_mul {m n : ℕ} (h : m.Coprime n) : c27 (m * n) = c27 m * c27 n := by
  have heq := eisSum_mul h
  rw [eisSum_eq_intCast, eisSum_eq_intCast, eisSum_eq_intCast] at heq
  simpa using congrArg EisensteinInt.a heq

/-- Prime-power recurrences of `c27` for ramified (`p = 3`), inert (`p ≡ 2 mod 3`, including `2`),
and split (`p ≡ 1 mod 3`) primes. -/
lemma c27_three_pow (j : ℕ) : c27 (3 ^ (j + 1)) = 0 :=
  c27_eq_zero_of_mod_three (by rw [pow_succ]; omega)

lemma eis_norm_ne_of_mod_three_eq_two {p : ℕ} (h2 : p % 3 = 2) (z : EisensteinInt) :
    z.norm ≠ p := by
  intro hn
  have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 = 2 := by
    change z.norm % 3 = 2
    rw [hn]
    omega
  have ha : z.a % 3 = 0 ∨ z.a % 3 = 1 ∨ z.a % 3 = 2 := by omega
  have hb : z.b % 3 = 0 ∨ z.b % 3 = 1 ∨ z.b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals
    obtain ⟨ka, hka⟩ : ∃ k, z.a = 3 * k + z.a % 3 := ⟨z.a / 3, by omega⟩
    obtain ⟨kb, hkb⟩ : ∃ k, z.b = 3 * k + z.b % 3 := ⟨z.b / 3, by omega⟩
    rw [hka, hkb, ha, hb] at hmod
    ring_nf at hmod
    omega

lemma eis_prime_natCast_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) :
    Prime (p : EisensteinInt) := by
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (norm_eq_one_iff_isUnit (p : EisensteinInt)).mpr hu
    rw [norm_natCast] at h1
    have hp2 := hp.two_le
    nlinarith
  · intro u v huv
    have hn : u.norm * v.norm = (p : ℤ) ^ 2 := by
      have h1 := congrArg EisensteinInt.norm huv
      rw [norm_natCast, norm_mul] at h1
      linarith
    have hn_nat : u.norm.natAbs * v.norm.natAbs = p ^ 2 := by
      have h1 := congrArg Int.natAbs hn
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    obtain ⟨k, hk, hku⟩ := (Nat.dvd_prime_pow hp).mp ⟨v.norm.natAbs, hn_nat.symm⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · left
      rw [pow_zero] at hku
      exact (norm_eq_one_iff_isUnit u).mp (by
        have := norm_nonneg u; omega)
    · exfalso
      rw [pow_one] at hku
      have hu_norm : u.norm = p := by have := norm_nonneg u; omega
      exact eis_norm_ne_of_mod_three_eq_two h2 u hu_norm
    · right
      rw [hku] at hn_nat
      have hv1 : v.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hn_nat, mul_one])
      exact (norm_eq_one_iff_isUnit v).mp (by have := norm_nonneg v; omega)

lemma eisSum_inert_succ_succ {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    eisSum (p ^ (j + 2)) = -(p : EisensteinInt) * eisSum (p ^ j) := by
  have hprime := eis_prime_natCast_of_mod_three_eq_two hp h2
  have hpp : -(p : EisensteinInt) ∈ eisSet (p * p) := by
    rw [eis_mem_set]
    refine ⟨by rw [EisensteinInt.norm_neg, norm_natCast, Nat.cast_mul], ?_, ?_⟩
    · simp; omega
    · simp
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : eisSet (p ^ (j + 2)) =
      (eisSet (p ^ j)).image (fun β ↦ -(p : EisensteinInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := eis_mem_set.mp hα
      have hdvd : (p : EisensteinInt) ∣ α * α.conj := by
        rw [mul_conj, hα'.1]
        push_cast
        exact ⟨(p : EisensteinInt) ^ (j + 1), by ring⟩
      have hdvd' : (p : EisensteinInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : EisensteinInt) = (p : EisensteinInt) := Int.cast_natCast p
          rw [← e, intCast_dvd] at hd ⊢
          simp only [conj_a, conj_b, dvd_neg] at hd
          exact ⟨by obtain ⟨hd1, hd2⟩ := hd; simpa using dvd_add hd1 hd2, hd.2⟩
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : EisensteinInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact eis_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact eis_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β ↦ -(p : EisensteinInt) * β)
      (eisSet (p ^ j) : Set EisensteinInt) := by
    intro x _ y _ hxy
    have hp0 : -(p : EisensteinInt) ≠ 0 := by
      intro h0
      have := congrArg EisensteinInt.a h0
      simp at this
      exact hp.ne_zero this
    exact mul_left_cancel₀ hp0 hxy
  unfold eisSum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]

lemma c27_inert_prime {p : ℕ} (h2 : p % 3 = 2) : c27 p = 0 :=
  c27_eq_zero_of_mod_three (by omega)

lemma c27_inert_succ_succ {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    c27 (p ^ (j + 2)) = -(p : ℤ) * c27 (p ^ j) := by
  have heq := eisSum_inert_succ_succ hp h2 j
  rw [eisSum_eq_intCast, eisSum_eq_intCast] at heq
  simpa using congrArg EisensteinInt.a heq

lemma eis_prime_of_norm {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (norm_eq_one_iff_isUnit w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro u v huv
    have hn : u.norm * v.norm = p := by rw [← norm_mul, ← huv, h]
    have hn' : u.norm.natAbs * v.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases hp.eq_one_or_self_of_dvd _ ⟨v.norm.natAbs, hn'.symm⟩ with h1 | h1
    · exact Or.inl ((norm_eq_one_iff_isUnit u).mp (by have := norm_nonneg u; omega))
    · right
      rw [h1] at hn'
      have hv1 : v.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact (norm_eq_one_iff_isUnit v).mp (by have := norm_nonneg v; omega)

lemma eis_not_conj_dvd {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    ¬ w.conj ∣ w := by
  intro ⟨c, hc⟩
  have hw' := eis_conj_mem hw
  rw [eis_mem_set] at hw hw'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : w.conj.norm * c.norm = (p : ℤ) * 1 := by
    rw [← norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (norm_eq_one_iff_isUnit c).mp hc1
  have hassoc : Associated w.conj w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := eis_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have hb0 : w.b = 0 := by
    have e := congrArg EisensteinInt.b heq
    simp at e
    omega
  have hnorm := hw.1
  unfold EisensteinInt.norm at hnorm
  rw [hb0] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.a, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

lemma eisSet_split_succ {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisSet (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((eisSet (p ^ k)).image (fun β ↦ w.conj * β)) := by
  have hs : w.conj ∈ eisSet p := eis_conj_mem hw
  have hsprime : Prime w.conj := eis_prime_of_norm hp (eis_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ eisSet (p ^ (k + 1)) := eis_pow_mem hw (k + 1)
  have hws : w * w.conj = (p : EisensteinInt) := by
    rw [mul_conj, (eis_mem_set.mp hw).1, Int.cast_natCast]
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : w.conj ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, eis_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := eis_mem_set.mp hα
      have hpow : w.conj ^ (k + 1) ∣ α * α.conj := by
        rw [mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact ⟨w ^ (k + 1), by ring⟩
      have h1 : w.conj ^ (k + 1) ∣ α.conj := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * c.conj := by
        have e := congrArg EisensteinInt.conj hc
        rwa [conj_conj, conj_mul, conj_pow, conj_conj] at e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := eis_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * c.conj.norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← norm_mul, ← h2, hα'.1]
        push_cast; ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : c.conj.norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit c.conj := (norm_eq_one_iff_isUnit _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (eis_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact eis_mul_mem hs hβ

lemma eisSum_split_succ {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisSum (p ^ (k + 1)) = w ^ (k + 1) + w.conj * eisSum (p ^ k) := by
  have hs : w.conj ∈ eisSet p := eis_conj_mem hw
  have hsprime : Prime w.conj := eis_prime_of_norm hp (eis_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (eisSet (p ^ k)).image (fun β ↦ w.conj * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact eis_not_conj_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β ↦ w.conj * β) (eisSet (p ^ k) : Set EisensteinInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold eisSum
  rw [eisSet_split_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum]

lemma eisSum_split_prime {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    eisSum p = w + w.conj := by
  simpa using eisSum_split_succ hp hw 0

lemma c27_split_prime {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    c27 p = 2 * w.a - w.b := by
  unfold c27
  rw [eisSum_split_prime hp hw]
  simp; ring

lemma c27_split_succ_succ {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    c27 (p ^ (k + 2)) = c27 p * c27 (p ^ (k + 1)) - (p : ℤ) * c27 (p ^ k) := by
  have h1 := eisSum_split_succ hp hw (k + 1)
  have h2 := eisSum_split_succ hp hw k
  have hws : w * w.conj = (p : EisensteinInt) := by
    rw [mul_conj, (eis_mem_set.mp hw).1, Int.cast_natCast]
  have hrec : eisSum (p ^ (k + 2)) =
      (w + w.conj) * eisSum (p ^ (k + 1)) - (p : EisensteinInt) * eisSum (p ^ k) := by
    rw [← hws]
    linear_combination h1 + (-w) * h2
  rw [← eisSum_split_prime hp hw, eisSum_eq_intCast, eisSum_eq_intCast, eisSum_eq_intCast,
    eisSum_eq_intCast] at hrec
  simpa using congrArg EisensteinInt.a hrec

/- ### 3. Cubic Jacobi Sum `J(χ₃, χ₃)` over `ZMod p` for `p ≡ 1 (mod 3)` -/

/-- General 3-cycle divisibility lemma: if `σ` is a fixed-point-free involution-free cube-root
permutation (`σ³ = id`, `σ x ≠ x`) on a finite set `A`, and `f (σ x) = f x`, then `3 ∣ ∑ x ∈ A, f x`. -/
lemma three_dvd_sum_of_order_three {α : Type*} [DecidableEq α] (σ : α → α) (f : α → EisensteinInt)
    (A : Finset α)
    (hmem : ∀ x ∈ A, σ x ∈ A)
    (h3 : ∀ x ∈ A, σ (σ (σ x)) = x)
    (hfp : ∀ x ∈ A, σ x ≠ x)
    (hinv : ∀ x ∈ A, f (σ x) = f x) :
    (3 : EisensteinInt) ∣ ∑ x ∈ A, f x := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := σ x
      set z := σ y
      have hyA : y ∈ A := hmem x hx
      have hzA : z ∈ A := hmem y hyA
      have hzx : σ z = x := h3 x hx
      have hxy : x ≠ y := (hfp x hx).symm
      have hyz : y ≠ z := (hfp y hyA).symm
      have hxz : x ≠ z := by
        intro h
        apply hfp x hx
        calc σ x = σ z := by rw [← h]
          _ = x := hzx
      let B : Finset α := {x, y, z}
      have hBsub : B ⊆ A := by
        intro t ht
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      let A' : Finset α := A \ B
      have hcardlt : A'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hBsub ⟨x, Finset.mem_insert_self _ _⟩)
      have hmem' : ∀ t ∈ A', σ t ∈ A' := by
        intro t ht
        rw [Finset.mem_sdiff] at ht ⊢
        refine ⟨hmem t ht.1, fun hσt ↦ ht.2 ?_⟩
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hσt ⊢
        rcases hσt with h1 | h1 | h1
        · right; right
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ x) := by rw [h1]
            _ = z := rfl
        · left
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ y) := by rw [h1]
            _ = x := hzx
        · right; left
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ z) := by rw [h1]
            _ = y := by rw [hzx]
      have hdvd' := ih A'.card hcardlt A'
        hmem'
        (fun t ht ↦ h3 t (Finset.sdiff_subset ht))
        (fun t ht ↦ hfp t (Finset.sdiff_subset ht))
        (fun t ht ↦ hinv t (Finset.sdiff_subset ht))
        rfl
      have hsplit : ∑ t ∈ A, f t = ∑ t ∈ A', f t + ∑ t ∈ B, f t := by
        rw [← Finset.sum_sdiff hBsub]
      have hBsum : ∑ t ∈ B, f t = (3 : EisensteinInt) * f x := by
        have hnot1 : x ∉ ({y, z} : Finset α) := by simp [hxy, hxz]
        have hnot2 : y ∉ ({z} : Finset α) := by simp [hyz]
        dsimp [B]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
        have fy : f y = f x := hinv x hx
        have fz : f z = f x := (hinv y hyA).trans fy
        rw [fy, fz]
        refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
      rw [hsplit, hBsum]
      exact dvd_add hdvd' (dvd_mul_right _ _)

section CubicField

variable {p : ℕ} [Fact p.Prime]

/-- Existence of a primitive cube root of unity `ζ ∈ ZMod p` when `p ≡ 1 (mod 3)`. -/
lemma exists_zeta3 (h1 : p % 3 = 1) : ∃ ζ : ZMod p, ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 3 ∣ p - 1 := by omega
  obtain ⟨m, hm⟩ := hp1
  have hm_pos : 0 < m := by
    have hp2 := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let ζu : (ZMod p)ˣ := g ^ m
  have hζ3 : ζu ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, ← hm, ← hord, pow_orderOf_eq_one]
  have hζ1 : ζu ≠ 1 := by
    intro h1'
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr h1'
    rw [hord, hm] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  refine ⟨(ζu : ZMod p), fun h ↦ hζ1 (Units.ext h), ?_⟩
  have h3Z : ((ζu : ZMod p)) ^ 3 - 1 = 0 := by
    have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hζ3
    simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mpr this
  have hfac : ((ζu : ZMod p) - 1) * ((ζu : ZMod p) ^ 2 + (ζu : ZMod p) + 1) = 0 := by
    linear_combination h3Z
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr fun h ↦ hζ1 (Units.ext h))

/-- Explicit cubic multiplicative character `chi3F p ζ : ZMod p → EisensteinInt`. -/
def chi3F (p : ℕ) (ζ : ZMod p) (u : ZMod p) : EisensteinInt :=
  if u = 0 then 0
  else if u ^ ((p - 1) / 3) = 1 then ⟨1, 0⟩
  else if u ^ ((p - 1) / 3) = ζ then ⟨0, 1⟩
  else ⟨-1, -1⟩

lemma zeta3_props {ζ : ZMod p} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 3 = 1 ∧ ζ ≠ 0 ∧ (2 * ζ + 1) ^ 2 = -3 := by
  refine ⟨by linear_combination (ζ - 1) * hζ, ?_, by linear_combination 4 * hζ⟩
  rintro rfl
  simp at hζ

lemma pow_third_cases (h1 : p % 3 = 1) {ζ : ZMod p} (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) :
    u ^ ((p - 1) / 3) = 1 ∨ u ^ ((p - 1) / 3) = ζ ∨ u ^ ((p - 1) / 3) = ζ ^ 2 := by
  have hm : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hζ3 := (zeta3_props hζ).1
  set w := u ^ ((p - 1) / 3)
  have hw3 : w ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, hm]
    exact ZMod.pow_card_sub_one_eq_one hu
  have hfac : (w - 1) * (w - ζ) * (w - ζ ^ 2) = 0 := by
    linear_combination hw3 - w ^ 2 * hζ + w * (hζ + hζ3) - hζ3
  rcases mul_eq_zero.mp hfac with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))

lemma zeta3_distinct {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 2 ≠ 1 ∧ ζ ^ 2 ≠ ζ := by
  have hζ0 := (zeta3_props hζ).2.1
  have hζ3 := (zeta3_props hζ).1
  refine ⟨fun h ↦ hζ1 ?_, fun h ↦ hζ1 ?_⟩
  · calc ζ = ζ ^ 4 := by rw [pow_succ, hζ3, one_mul]
      _ = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  · exact mul_left_cancel₀ hζ0 (by rw [mul_one, ← sq, h])

lemma chi3F_zero (ζ : ZMod p) : chi3F p ζ 0 = 0 := by simp [chi3F]
lemma chi3F_one (ζ : ZMod p) : chi3F p ζ 1 = 1 := by simp [chi3F]; rfl

lemma chi3F_zeta (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ u : ZMod p, chi3F p ζ u = ⟨0, 1⟩ := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set m := (p - 1) / 3
  have hm : 3 * m = p - 1 := by omega
  have hm_pos : 0 < m := by have := hp.two_le; omega
  let w0 : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
  have hw0_1 : w0 ≠ 1 := by
    intro h
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext h)
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  have hw0_m : ((g : ZMod p)) ^ m = w0 := by simp [w0, Units.val_pow_eq_pow_val]
  have hg0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
  rcases pow_third_cases h1 hζ hg0 with hc | hc | hc
  · exact absurd (hw0_m.symm.trans hc) hw0_1
  · refine ⟨(g : ZMod p), ?_⟩
    unfold chi3F
    rw [if_neg hg0, if_neg (hc ▸ hζ1), if_pos hc]
  · refine ⟨((g : ZMod p)) ^ 2, ?_⟩
    have hg2 : ((g : ZMod p)) ^ 2 ≠ 0 := pow_ne_zero 2 hg0
    have hgm2 : (((g : ZMod p)) ^ 2) ^ m = ζ := by
      calc (((g : ZMod p)) ^ 2) ^ m = (((g : ZMod p)) ^ m) ^ 2 := by ring
        _ = (ζ ^ 2) ^ 2 := by rw [hc]
        _ = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [(zeta3_props hζ).1, one_mul]
    unfold chi3F
    rw [if_neg hg2, if_neg (hgm2 ▸ hζ1), if_pos hgm2]

lemma chi3F_mul (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (u v : ZMod p) : chi3F p ζ (u * v) = chi3F p ζ u * chi3F p ζ v := by
  by_cases hu : u = 0
  · subst hu; simp [chi3F]
  by_cases hv : v = 0
  · subst hv; simp [chi3F]
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  have hζ3 := (zeta3_props hζ).1
  set m := (p - 1) / 3
  have hmul_pow : (u * v) ^ m = u ^ m * v ^ m := mul_pow u v m
  unfold chi3F
  change (if u * v = 0 then (0 : EisensteinInt) else if (u * v) ^ m = 1 then ⟨1, 0⟩ else if (u * v) ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩) =
    (if u = 0 then (0 : EisensteinInt) else if u ^ m = 1 then ⟨1, 0⟩ else if u ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩) *
    (if v = 0 then (0 : EisensteinInt) else if v ^ m = 1 then ⟨1, 0⟩ else if v ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩)
  rw [if_neg hu, if_neg hv, if_neg huv, hmul_pow]
  rcases pow_third_cases h1 hζ hu with cu | cu | cu <;>
    rcases pow_third_cases h1 hζ hv with cv | cv | cv
  · rw [cu, cv, mul_one, if_pos rfl]; decide
  · rw [cu, cv, one_mul, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · rw [cu, cv, one_mul, if_pos rfl, if_neg hd1, if_neg hd2]; decide
  · rw [cu, cv, mul_one, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · have e : ζ * ζ = ζ ^ 2 := by ring
    rw [cu, cv, e, if_neg hζ1, if_pos rfl, if_neg hd1, if_neg hd2]; decide
  · have e : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    rw [cu, cv, e, if_neg hζ1, if_pos rfl, if_neg hd1, if_neg hd2, if_pos rfl]; decide
  · rw [cu, cv, mul_one, if_neg hd1, if_neg hd2, if_pos rfl]; decide
  · have e : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ3]
    rw [cu, cv, e, if_neg hd1, if_neg hd2, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · have e : ζ ^ 2 * ζ ^ 2 = ζ := by calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ3, one_mul]
    rw [cu, cv, e, if_neg hd1, if_neg hd2, if_neg hζ1, if_pos rfl]; decide

lemma chi3F_cube {ζ : ZMod p} (h1 : p % 3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    chi3F p ζ (x ^ 3) = 1 := by
  have hm : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hpow : (x ^ 3) ^ ((p - 1) / 3) = 1 := by
    rw [← pow_mul, hm]
    exact ZMod.pow_card_sub_one_eq_one hx
  unfold chi3F
  rw [if_neg hx3, if_pos hpow]
  rfl

lemma chi3F_norm_eq_one {ζ : ZMod p} (h1 : p % 3 = 1) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) : chi3F p ζ u * (chi3F p ζ u).conj = 1 := by
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  unfold chi3F
  rw [if_neg hu]
  rcases pow_third_cases h1 hζ hu with cu | cu | cu
  · rw [cu, if_pos rfl]; decide
  · rw [cu, if_neg hζ1, if_pos rfl]; decide
  · rw [cu, if_neg hd1, if_neg hd2]; decide

lemma chi3F_conj_eq_inv (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) : (chi3F p ζ u).conj = chi3F p ζ u⁻¹ := by
  have hinv0 : u⁻¹ ≠ 0 := inv_ne_zero hu
  have hprod1 : chi3F p ζ u * chi3F p ζ u⁻¹ = 1 := by
    rw [← chi3F_mul h1 hζ1 hζ, mul_inv_cancel₀ hu, chi3F_one]
  have hprod2 := chi3F_norm_eq_one h1 hζ1 hζ hu
  have hne : chi3F p ζ u ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod2; exact zero_ne_one hprod2
  exact mul_left_cancel₀ hne (hprod2.trans hprod1.symm)

lemma sum_chi3F_eq_zero (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∑ u : ZMod p, chi3F p ζ u = 0 := by
  obtain ⟨u₀, hu₀⟩ := chi3F_zeta h1 hζ1 hζ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, chi3F_zero] at hu₀; exact absurd hu₀ (by decide)
  have hshift : (⟨0, 1⟩ : EisensteinInt) * ∑ u : ZMod p, chi3F p ζ u =
      ∑ u : ZMod p, chi3F p ζ u := by
    calc (⟨0, 1⟩ : EisensteinInt) * ∑ u : ZMod p, chi3F p ζ u
        = ∑ u : ZMod p, chi3F p ζ (u₀ * u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [chi3F_mul h1 hζ1 hζ, hu₀]
      _ = ∑ u : ZMod p, chi3F p ζ u :=
            Equiv.sum_comp (Equiv.mulLeft₀ u₀ hu₀_ne) (chi3F p ζ)
  have hdiff : ((⟨0, 1⟩ : EisensteinInt) - 1) * ∑ u : ZMod p, chi3F p ζ u = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hdiff).resolve_left (by decide)

/-- Number of cube roots in `ZMod p` via `1 + χ(z) + conj(χ(z))`. -/
lemma card_cube_roots_eq_chi3F (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (z : ZMod p) :
    (((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z)).card : ℤ) : EisensteinInt) =
      1 + chi3F p ζ z + (chi3F p ζ z).conj := by
  by_cases hz : z = 0
  · subst hz
    have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 0) = {0} := by
      ext x; simp [pow_eq_zero_iff]
    rw [hset, Finset.card_singleton, chi3F_zero]
    simp
  · obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
    have hζ0 := (zeta3_props hζ).2.1
    have hζ3 := (zeta3_props hζ).1
    by_cases hcube : ∃ x₀ : ZMod p, x₀ ^ 3 = z
    · obtain ⟨x₀, hx₀⟩ := hcube
      have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hz (by rw [← hx₀, h0]; ring)
      have hchi : chi3F p ζ z = 1 := by rw [← hx₀]; exact chi3F_cube h1 hx₀0
      have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z) =
          {x₀, ζ * x₀, ζ ^ 2 * x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hq : (x * x₀⁻¹) ^ 3 = 1 := by
            rw [mul_pow, inv_pow, hx, hx₀, mul_inv_cancel₀ hz]
          have hfac : (x * x₀⁻¹ - 1) * (x * x₀⁻¹ - ζ) * (x * x₀⁻¹ - ζ ^ 2) = 0 := by
            linear_combination hq - (x * x₀⁻¹) ^ 2 * hζ + (x * x₀⁻¹) * (hζ + hζ3) - hζ3
          rcases mul_eq_zero.mp hfac with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · left; exact (mul_inv_eq_one₀ hx₀0).mp (sub_eq_zero.mp h1')
            · right; left
              have := sub_eq_zero.mp h2'
              calc x = (x * x₀⁻¹) * x₀ := by rw [mul_assoc, inv_mul_cancel₀ hx₀0, mul_one]
                _ = ζ * x₀ := by rw [this]
          · right; right
            have := sub_eq_zero.mp h3'
            calc x = (x * x₀⁻¹) * x₀ := by rw [mul_assoc, inv_mul_cancel₀ hx₀0, mul_one]
              _ = ζ ^ 2 * x₀ := by rw [this]
        · rintro (rfl | rfl | rfl)
          · exact hx₀
          · rw [mul_pow, hζ3, one_mul, hx₀]
          · calc (ζ ^ 2 * x₀) ^ 3 = (ζ ^ 3) ^ 2 * x₀ ^ 3 := by ring
              _ = z := by rw [hζ3, one_pow, one_mul, hx₀]
      have hne1 : x₀ ≠ ζ * x₀ := fun h ↦ hζ1 (mul_right_cancel₀ hx₀0 (by simpa using h.symm))
      have hne2 : x₀ ≠ ζ ^ 2 * x₀ := fun h ↦ hd1 (mul_right_cancel₀ hx₀0 (by simpa using h.symm))
      have hne3 : ζ * x₀ ≠ ζ ^ 2 * x₀ := fun h ↦ hd2 (mul_right_cancel₀ hx₀0 h).symm
      have hcard : ({x₀, ζ * x₀, ζ ^ 2 * x₀} : Finset (ZMod p)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      rw [hset, hcard, hchi]
      refine EisensteinInt.ext ?_ ?_ <;> simp
    · have hpow_ne_one : z ^ ((p - 1) / 3) ≠ 1 := by
        intro h1'
        have hp : p.Prime := Fact.out
        obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
        have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
          obtain ⟨k, rfl⟩ := hg x
          exact ⟨(k : ℤ), zpow_natCast g k⟩
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
        obtain ⟨k, hk⟩ := hg (Units.mk0 z hz)
        have hgk : (g : ZMod p) ^ k = z := by
          have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hk
          simpa [Units.val_pow_eq_pow_val] using this
        have h1u : g ^ (k * ((p - 1) / 3)) = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, pow_mul, hgk, h1', Units.val_one]
        have hdvd : orderOf g ∣ k * ((p - 1) / 3) := orderOf_dvd_iff_pow_eq_one.mpr h1u
        have hm : orderOf g = 3 * ((p - 1) / 3) := by rw [hord]; omega
        rw [hm] at hdvd
        have hm0 : (p - 1) / 3 ≠ 0 := by have := hp.two_le; omega
        have h3k : 3 ∣ k := (mul_dvd_mul_iff_right hm0).mp hdvd
        obtain ⟨r, rfl⟩ := h3k
        exact hcube ⟨(g : ZMod p) ^ r, by rw [← pow_mul, mul_comm, hgk]⟩
      have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hx ↦ hcube ⟨x, hx⟩
      rw [hset, Finset.card_empty]
      unfold chi3F
      rw [if_neg hz, if_neg hpow_ne_one]
      rcases pow_third_cases h1 hζ hz with cz | cz | cz
      · exact absurd cz hpow_ne_one
      · rw [cz, if_pos rfl]; decide
      · rw [cz, if_neg hd2]; decide

/-- The cubic Jacobi sum `J = ∑ u : ZMod p, chi3F p ζ (u * (1 - u))`. -/
def jacobi3 (p : ℕ) [NeZero p] (ζ : ZMod p) : EisensteinInt :=
  ∑ u : ZMod p, chi3F p ζ (u * (1 - u))

/-- Norm identity `|J(χ₃, χ₃)|² = p` via the elementary double-sum convolution `S(c) = ∑ χ(u) χ(c - u)`. -/
lemma jacobi3_norm_eq_prime (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (jacobi3 p ζ).norm = p := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have hp2 := hp.two_le
    by_contra! hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)
  let S : ZMod p → EisensteinInt := fun c ↦ ∑ u : ZMod p, chi3F p ζ u * chi3F p ζ (c - u)
  have hS0 : S 0 = 0 := by
    dsimp [S]
    have hterm : ∀ u : ZMod p, chi3F p ζ u * chi3F p ζ (0 - u) = (chi3F p ζ u).conj := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [chi3F_zero]
      · have hneg1 : chi3F p ζ (-1) = 1 := by
          have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
          rw [e]; exact chi3F_cube h1 (by
            intro h0
            have : (1 : ZMod p) = 0 := by linear_combination -h0
            exact one_ne_zero this)
        have heq : 0 - u = (-1) * u := by ring
        rw [heq, chi3F_mul h1 hζ1 hζ, hneg1, one_mul, chi3F_conj_eq_inv h1 hζ1 hζ hu]
        have hu3 : chi3F p ζ (u ^ 3) = 1 := chi3F_cube h1 hu
        calc chi3F p ζ u * chi3F p ζ u
            = chi3F p ζ (u * u) := (chi3F_mul h1 hζ1 hζ u u).symm
          _ = chi3F p ζ (u ^ 3 * u⁻¹) := congrArg (chi3F p ζ) (by field_simp)
          _ = chi3F p ζ u⁻¹ := by rw [chi3F_mul h1 hζ1 hζ, hu3, one_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← conj_sum, sum_chi3F_eq_zero h1 hζ1 hζ, conj_zero]
  have hSc : ∀ {c : ZMod p}, c ≠ 0 → S c = (chi3F p ζ c) ^ 2 * jacobi3 p ζ := by
    intro c hc
    dsimp [S, jacobi3]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u ↦ chi3F p ζ u * chi3F p ζ (c - u))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have e : c - (Equiv.mulLeft₀ c hc) w = c * (1 - w) := by simp [Equiv.mulLeft₀_apply]; ring
    simp only [Equiv.mulLeft₀_apply] at e ⊢
    rw [e, chi3F_mul h1 hζ1 hζ, chi3F_mul h1 hζ1 hζ, chi3F_mul h1 hζ1 hζ]
    ring
  have hWay1 : ∑ c : ZMod p, S c * (S c).conj =
      (((p : ℤ) - 1 : ℤ) : EisensteinInt) * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by
    have hterm : ∀ c : ZMod p, S c * (S c).conj =
        (if c = 0 then (0 : EisensteinInt) else 1) * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by
      intro c
      by_cases hc : c = 0
      · rw [hc, if_pos rfl, hS0, conj_zero, mul_zero, zero_mul]
      · rw [if_neg hc, one_mul, hSc hc, EisensteinInt.conj_mul, EisensteinInt.conj_pow]
        have hnorm1 := chi3F_norm_eq_one h1 hζ1 hζ hc
        calc (chi3F p ζ c ^ 2 * jacobi3 p ζ) * ((chi3F p ζ c).conj ^ 2 * (jacobi3 p ζ).conj)
            = (chi3F p ζ c * (chi3F p ζ c).conj) ^ 2 * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by ring
          _ = jacobi3 p ζ * (jacobi3 p ζ).conj := by rw [hnorm1, one_pow, one_mul]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_mul]
    congr 1
    have hsum_ind : ∑ c : ZMod p, (if c = 0 then (0 : EisensteinInt) else 1) =
        ∑ c : ZMod p, (1 - if c = 0 then (1 : EisensteinInt) else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    rw [hsum_ind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, if_true]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have hInner : ∀ a : ZMod p, ∑ d : ZMod p, chi3F p ζ (d + a) * (chi3F p ζ d).conj =
      (if a = 0 then (p : EisensteinInt) else 0) - 1 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl]
      have hterm : ∀ d : ZMod p, chi3F p ζ (d + 0) * (chi3F p ζ d).conj =
          1 - if d = 0 then (1 : EisensteinInt) else 0 := by
        intro d
        by_cases hd : d = 0
        · subst hd; simp [chi3F_zero]
        · rw [if_neg hd, add_zero, sub_zero, chi3F_norm_eq_one h1 hζ1 hζ hd]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
      simp only [Finset.mem_univ, if_true]
    · rw [if_neg ha, zero_sub]
      have hterm : ∀ d : ZMod p, chi3F p ζ (d + a) * (chi3F p ζ d).conj =
          chi3F p ζ (1 + a * d⁻¹) - if d = 0 then 1 else 0 := by
        intro d
        by_cases hd : d = 0
        · subst hd; simp [chi3F_zero, chi3F_one]
        · rw [if_neg hd, sub_zero, chi3F_conj_eq_inv h1 hζ1 hζ hd, ← chi3F_mul h1 hζ1 hζ]
          congr 1; field_simp
      have hbij : ∑ d : ZMod p, chi3F p ζ (1 + a * d⁻¹) = 0 := by
        rw [← sum_chi3F_eq_zero h1 hζ1 hζ]
        exact Equiv.sum_comp ((Equiv.inv (ZMod p)).trans
          ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft 1))) (chi3F p ζ)
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib, hbij, zero_sub,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
  have hWay2 : ∑ c : ZMod p, S c * (S c).conj =
      (((p : ℤ) - 1 : ℤ) : EisensteinInt) * (p : EisensteinInt) := by
    have hexp : ∀ c : ZMod p, S c * (S c).conj =
        ∑ u : ZMod p, ∑ v : ZMod p,
          chi3F p ζ u * (chi3F p ζ v).conj *
            (chi3F p ζ (c - u) * (chi3F p ζ (c - v)).conj) := by
      intro c
      dsimp [S]
      rw [conj_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [EisensteinInt.conj_mul]; ring
    rw [Finset.sum_congr rfl fun c _ ↦ hexp c, Finset.sum_comm]
    have hswap : ∀ u : ZMod p,
        ∑ c : ZMod p, ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            (chi3F p ζ (c - u) * (chi3F p ζ (c - v)).conj) =
        ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← hInner (v - u), ← Equiv.sum_comp (Equiv.subRight v)
        (fun d ↦ chi3F p ζ (d + (v - u)) * (chi3F p ζ d).conj)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [Equiv.subRight]
      have e1 : c - v + (v - u) = c - u := by ring
      rw [e1]
    rw [Finset.sum_congr rfl fun u _ ↦ hswap u]
    have hsplit : ∀ u : ZMod p,
        ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) =
        chi3F p ζ u * (chi3F p ζ u).conj * (p : EisensteinInt) -
          chi3F p ζ u * (∑ v : ZMod p, chi3F p ζ v).conj := by
      intro u
      have hterm : ∀ v : ZMod p,
          chi3F p ζ u * (chi3F p ζ v).conj *
              ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) =
          (if v = u then chi3F p ζ u * (chi3F p ζ u).conj * (p : EisensteinInt) else 0) -
            chi3F p ζ u * (chi3F p ζ v).conj := by
        intro v
        by_cases hvu : v = u
        · subst hvu; rw [sub_self, if_pos rfl, if_pos rfl]; ring
        · rw [if_neg (sub_ne_zero.mpr hvu), if_neg hvu]; ring
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum, conj_sum]
      simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, sum_chi3F_eq_zero h1 hζ1 hζ, conj_zero]
    simp only [mul_zero, sub_zero, ← Finset.sum_mul]
    congr 1
    have hterm2 : ∀ u : ZMod p, chi3F p ζ u * (chi3F p ζ u).conj =
        1 - if u = 0 then (1 : EisensteinInt) else 0 := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [chi3F_zero]
      · rw [if_neg hu, sub_zero, chi3F_norm_eq_one h1 hζ1 hζ hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm2 u, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, if_true]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have heq := hWay1.symm.trans hWay2
  have hp1_ne : (((p : ℤ) - 1 : ℤ) : EisensteinInt) ≠ 0 := by
    intro h0
    have := congrArg EisensteinInt.a h0
    simp at this
    omega
  have hJJ := mul_left_cancel₀ hp1_ne heq
  rw [mul_conj] at hJJ
  simpa using congrArg EisensteinInt.a hJJ

/-- `-J(χ₃, χ₃) ∈ eisSet p` via the 3-cycle `σ(u) = (1 - u)⁻¹` on `ZMod p \ {0, 1, -ζ, -ζ²}`. -/
lemma neg_jacobi3_mem_eisSet (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : -jacobi3 p ζ ∈ eisSet p := by
  have hp : p.Prime := Fact.out
  obtain ⟨hζ3, hζ0, _⟩ := zeta3_props hζ
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  let u₁ : ZMod p := -ζ
  let u₂ : ZMod p := -(ζ ^ 2)
  have hu₁0 : u₁ ≠ 0 := neg_ne_zero.mpr hζ0
  have hu₂0 : u₂ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ0)
  have hu₁1 : u₁ ≠ 1 := by
    intro h
    have h1' : ζ + 1 = 0 := by dsimp [u₁] at h; linear_combination -h
    have h01 : (1 : ZMod p) = 0 := by linear_combination hζ - ζ * h1'
    exact one_ne_zero h01
  have hu₂1 : u₂ ≠ 1 := by
    intro h
    have h1' : ζ ^ 2 = -1 := by linear_combination -h
    have : ζ = 0 := by linear_combination hζ - h1'
    exact hζ0 this
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hd2 (neg_inj.mp h).symm
  let σ : ZMod p → ZMod p := fun u ↦ (1 - u)⁻¹
  have hσ_cube : ∀ {u : ZMod p}, u ≠ 0 → u ≠ 1 → σ (σ (σ u)) = u := by
    intro u hu0 hu1
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hσ2 : σ (σ u) = 1 - u⁻¹ := by
      dsimp [σ]
      apply inv_eq_of_mul_eq_one_right
      field_simp
      ring
    dsimp [σ] at hσ2 ⊢
    rw [hσ2]
    ring_nf
    exact inv_inv u
  have hσ_u₁ : σ u₁ = u₁ := by
    dsimp [σ, u₁]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hζ
  have hσ_u₂ : σ u₂ = u₂ := by
    dsimp [σ, u₂]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -ζ * hζ3 - hζ
  have hσ_fp_iff : ∀ {u : ZMod p}, u ≠ 0 → u ≠ 1 → σ u = u → u = u₁ ∨ u = u₂ := by
    intro u _ hu1 hfp
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hmul : (1 - u) * u = 1 := by
      calc (1 - u) * u = (1 - u) * σ u := by rw [hfp]
        _ = 1 := mul_inv_cancel₀ h1u
    have hfac : (u - u₁) * (u - u₂) = 0 := by
      dsimp [u₁, u₂]
      linear_combination -hmul + u * hζ + hζ3
    rcases mul_eq_zero.mp hfac with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (sub_eq_zero.mp h2')
  let A : Finset (ZMod p) :=
    Finset.univ.filter (fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ u₁ ∧ u ≠ u₂)
  have hA_mem : ∀ u ∈ A, σ u ∈ A := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨hu0, hu1, huu₁, huu₂⟩ := hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    refine ⟨inv_ne_zero h1u, ?_, ?_, ?_⟩
    · intro h
      have : 1 - u = 1 := inv_eq_one.mp h
      exact hu0 (by linear_combination -this)
    · intro h
      apply huu₁
      calc u = σ (σ (σ u)) := (hσ_cube hu0 hu1).symm
        _ = σ (σ u₁) := by rw [h]
        _ = u₁ := by rw [hσ_u₁, hσ_u₁]
    · intro h
      apply huu₂
      calc u = σ (σ (σ u)) := (hσ_cube hu0 hu1).symm
        _ = σ (σ u₂) := by rw [h]
        _ = u₂ := by rw [hσ_u₂, hσ_u₂]
  have hA_inv : ∀ u ∈ A, chi3F p ζ (σ u * (1 - σ u)) = chi3F p ζ (u * (1 - u)) := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.1.symm
    have hrel : σ u * (1 - σ u) = (-(1 - u)⁻¹) ^ 3 * (u * (1 - u)) := by
      dsimp [σ]
      field_simp
      ring
    have hnz : -(1 - u)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h1u)
    rw [hrel, chi3F_mul h1 hζ1 hζ, chi3F_cube h1 hnz, one_mul]
  have h3dvd := three_dvd_sum_of_order_three σ (fun u ↦ chi3F p ζ (u * (1 - u))) A
    hA_mem
    (fun u hu ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hσ_cube hu.1 hu.2.1)
    (fun u hu hfp ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hσ_fp_iff hu.1 hu.2.1 hfp with rfl | rfl
      · exact hu.2.2.1 rfl
      · exact hu.2.2.2 rfl)
    hA_inv
  obtain ⟨K, hK⟩ := h3dvd
  let B : Finset (ZMod p) := {0, 1, u₁, u₂}
  have hcompl : A = Finset.univ \ B := by
    ext u
    simp [A, B, not_or]
  have hBsum : ∑ u ∈ B, chi3F p ζ (u * (1 - u)) = 2 := by
    have hn0 : (0 : ZMod p) ∉ ({1, u₁, u₂} : Finset (ZMod p)) :=
      by simp [zero_ne_one, hu₁0.symm, hu₂0.symm]
    have hn1 : (1 : ZMod p) ∉ ({u₁, u₂} : Finset (ZMod p)) :=
      by simp [hu₁1.symm, hu₂1.symm]
    have hn2 : u₁ ∉ ({u₂} : Finset (ZMod p)) := by simp [hu₁₂]
    dsimp [B]
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    have val1 : u₁ * (1 - u₁) = 1 := by dsimp [u₁]; linear_combination -hζ
    have val2 : u₂ * (1 - u₂) = 1 := by dsimp [u₂]; linear_combination -ζ * hζ3 - hζ
    rw [zero_mul, sub_self, mul_zero, val1, val2, chi3F_zero, chi3F_one]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have hJ_eq : jacobi3 p ζ = 2 + (3 : EisensteinInt) * K := by
    unfold jacobi3
    rw [← Finset.sum_sdiff (Finset.subset_univ B), ← hcompl, hK, hBsum]
    ring
  rw [eis_mem_set]
  refine ⟨by rw [EisensteinInt.norm_neg]; exact jacobi3_norm_eq_prime h1 hζ1 hζ, ?_, ?_⟩
  · rw [hJ_eq]; simp; omega
  · rw [hJ_eq]; simp

end CubicField

/-- Point count at `p = 2` for `y² + y = x³ + c` (`c ∈ {0, -7}`): always `3`. -/
lemma card_point_zmod_two_min (c : ℤ) :
    Nat.card ((⟨0, 0, 1, 0, c⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod 2))).toAffine.Point = 3 := by
  let W2 := ((⟨0, 0, 1, 0, c⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod 2))).toAffine
  have hns : ∀ x y : ZMod 2, W2.Nonsingular x y ↔ y ^ 2 + y = x ^ 3 + (c : ZMod 2) := by
    intro x y
    have e1 : W2.a₁ = 0 := by simp [W2, WeierstrassCurve.map]
    have e2 : W2.a₂ = 0 := by simp [W2, WeierstrassCurve.map]
    have e3 : W2.a₃ = 1 := by simp [W2, WeierstrassCurve.map]
    have e4 : W2.a₄ = 0 := by simp [W2, WeierstrassCurve.map]
    have e6 : W2.a₆ = (c : ZMod 2) := by simp [W2, WeierstrassCurve.map]
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff,
      e1, e2, e3, e4, e6]
    constructor
    · rintro ⟨h, -⟩; linear_combination h
    · intro h
      refine ⟨by linear_combination h, Or.inr ?_⟩
      have h2y : (2 : ZMod 2) * y = 0 := by
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
      simp [h2y]
  have e : W2.Point ≃ Option {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + (c : ZMod 2)} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy ↦ hns xy.1 xy.2))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc2 : (c : ZMod 2) = 0 ∨ (c : ZMod 2) = 1 :=
    (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c : ZMod 2)
  rcases hc2 with hc0 | hc1
  · rw [hc0]; decide
  · rw [hc1]; decide

/-- Nonsingularity of `y² = x³ + B` over `ZMod p` for `p ≥ 5` when `p ∤ B`. -/
lemma nonsingular_short_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) (x y : ZMod p) :
    (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + (B : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have hB0 : (B : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let Wp := ((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine
  have e1 : Wp.a₁ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e2 : Wp.a₂ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e3 : Wp.a₃ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e4 : Wp.a₄ = 0 := by simp [Wp, WeierstrassCurve.map]
  have e6 : Wp.a₆ = (B : ZMod p) := by simp [Wp, WeierstrassCurve.map]
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff,
    e1, e2, e3, e4, e6]
  constructor
  · rintro ⟨h, -⟩; linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hx0, hy0⟩ := hcon
    have hy : y = 0 := (mul_eq_zero.mp (by linear_combination hy0 : (2 : ZMod p) * y = 0)).resolve_left h2
    have hx2 : x ^ 2 = 0 := (mul_eq_zero.mp (by linear_combination -hx0 : (3 : ZMod p) * x ^ 2 = 0)).resolve_left h3
    have hx : x = 0 := sq_eq_zero_iff.mp hx2
    rw [hx, hy] at h
    exact hB0 (by linear_combination -h)

lemma card_point_short_eq_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) :
    (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) =
      1 + ∑ y : ZMod p,
        ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) := by
  have e : (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (B : ZMod p)} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy ↦
        nonsingular_short_zmod hp2 hp3 hpB xy.1 xy.2))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ y : ZMod p,
      ∑ x : ZMod p, (if y ^ 2 = x ^ 3 + (B : ZMod p) then (1 : ℤ) else 0) =
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) := by
    intro y
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y]
  ring

/-- Inert primes `p ≡ 2 (mod 3)` (`p ≥ 5`): `x ↦ x³` is a bijection on `ZMod p`, so `#E(𝔽_p) = p + 1`. -/
lemma card_point_short_inert {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hmod2 : p % 3 = 2) {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) :
    (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) = (p : ℤ) + 1 := by
  have hp : p.Prime := Fact.out
  rw [card_point_short_eq_sum hp2 hp3 hpB]
  set e := (2 * p - 1) / 3
  have he : 3 * e = 2 * (p - 1) + 1 := by
    have := hp.two_le; omega
  have hcube_bij : ∀ z : ZMod p,
      (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z)) = {z ^ e} := by
    intro z
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        have he_pos : 0 < e := by have := hp.two_le; omega
        have hz0 : z = 0 := by simpa using hx.symm
        rw [hz0, zero_pow he_pos.ne']
      · calc x = (1 : ZMod p) ^ 2 * x := by ring
          _ = (x ^ (p - 1)) ^ 2 * x := by rw [ZMod.pow_card_sub_one_eq_one hx0]
          _ = x ^ (2 * (p - 1) + 1) := by ring
          _ = x ^ (3 * e) := by rw [← he]
          _ = (x ^ 3) ^ e := by ring
          _ = z ^ e := by rw [hx]
    · rintro rfl
      by_cases hz0 : z = 0
      · subst hz0
        have he_pos : 0 < e := by have := hp.two_le; omega
        rw [zero_pow he_pos.ne', zero_pow (by norm_num)]
      · calc (z ^ e) ^ 3 = z ^ (3 * e) := by ring
          _ = z ^ (2 * (p - 1) + 1) := by rw [he]
          _ = (z ^ (p - 1)) ^ 2 * z := by ring
          _ = z := by rw [ZMod.pow_card_sub_one_eq_one hz0, one_pow, one_mul]
  have h1 : ∀ y : ZMod p,
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) = 1 := by
    intro y; rw [hcube_bij, Finset.card_singleton]; rfl
  rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, add_comm]


end DirectWeakBSD_EisensteinArith

namespace OMAThetaStep3

open scoped BigOperators
open Complex Real
open OMAThetaStep (ee eM FT Per GS mask ee_add norm_ee eM_add eM_mul_self eM_add_mul
  eM_scale_right eM_scale_left norm_eM eM_eq_ee ne_zero_of_im_pos im_neg_one_div_pos
  hasSum_P0 hasSum_P1 hasSum_Q0 hasSum_Q1 fe_P0 fe_P1 sqrt_mul_sqrt
  hasSum_mask sum_mask FT_bounded crt_sum FT_mul sum_Ico_zmod sum_Ico_shift quad_shift
  GS_mul GS_pow_succ_succ chiP chiP_sq GP GP_sq sum_sq ringChar_ne_two
  isZero_of_exp_bound det_SL2 smul_rel)

/- ### Stage 1: Anisotropic 2D Poisson Inversion for `x² + 3 y²` and `3 x² + y²` -/

noncomputable def tt3 (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * ee (((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * σ)

noncomputable def tt3Dual (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * ee ((3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

noncomputable def Th3 (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, w p.1 p.2 * tt3 σ p

noncomputable def Th3Dual (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, w p.1 p.2 * tt3Dual σ p

lemma norm_tt3 (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt3 σ p‖ = ‖(p.1 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt3
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * σ =
      (((p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast; ring
  rw [e, Complex.im_ofReal_mul]

lemma norm_tt3Dual (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt3Dual σ p‖ = ‖(p.1 : ℂ)‖ *
      Real.exp (-2 * π * ((3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt3Dual
  rw [norm_mul, norm_ee]
  congr 3
  have e : (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ =
      ((3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast; ring
  rw [e, Complex.im_ofReal_mul]

lemma norm_tt3_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) :
    ‖tt3 σ' p‖ ≤ ‖tt3 σ p‖ := by
  rw [norm_tt3, norm_tt3]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

lemma sqrt_three_cpow : ((3 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
  have h3 : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
  rw [← h3, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  norm_num

lemma sqrt_mul_sqrt_three {w : ℂ} (hw : 0 < w.im) :
    (-Complex.I * w) ^ (1 / 2 : ℂ) * (-Complex.I * (3 * w)) ^ (1 / 2 : ℂ) =
      (Real.sqrt 3 : ℂ) * (-Complex.I * w) := by
  have hz : -Complex.I * w ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (ne_zero_of_im_pos hw)
  have h30 : ((3 : ℝ) : ℂ) ≠ 0 := by norm_num
  have he : -Complex.I * (3 * w) = ((3 : ℝ) : ℂ) * (-Complex.I * w) := by push_cast; ring
  have hmul : (((3 : ℝ) : ℂ) * (-Complex.I * w)) ^ (1 / 2 : ℂ) =
      ((3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (-Complex.I * w) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h30 hz),
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 3) hz,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3), add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero h30, ← Complex.cpow_def_of_ne_zero hz]
  have h3 : ((3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
    simpa using sqrt_three_cpow
  rw [he, hmul, h3]
  calc (-Complex.I * w) ^ (1 / 2 : ℂ) * ((Real.sqrt 3 : ℂ) * (-Complex.I * w) ^ (1 / 2 : ℂ))
      = (Real.sqrt 3 : ℂ) * ((-Complex.I * w) ^ (1 / 2 : ℂ) * (-Complex.I * w) ^ (1 / 2 : ℂ)) := by
          ring
    _ = (Real.sqrt 3 : ℂ) * (-Complex.I * w) := by rw [sqrt_mul_sqrt hw]

lemma inversion3_key (A B s₁ s₂ w : ℂ) (hs : s₁ * s₂ = (Real.sqrt 3 : ℂ) * (-Complex.I * w))
    (hw0 : w ≠ 0) :
    (1 / s₁ * (1 / w) * A) * (1 / s₂ * B) =
      Complex.I / ((Real.sqrt 3 : ℂ) * w ^ 2) * (A * B) := by
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinv : 1 / s₁ * (1 / s₂) = Complex.I / ((Real.sqrt 3 : ℂ) * w) := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero hsqrt0 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw0))
        (mul_ne_zero hsqrt0 hw0)]
    linear_combination (Real.sqrt 3 : ℂ) * w * Complex.I_sq
  calc (1 / s₁ * (1 / w) * A) * (1 / s₂ * B)
      = (1 / s₁ * (1 / s₂)) * (1 / w) * (A * B) := by ring
    _ = Complex.I / ((Real.sqrt 3 : ℂ) * w ^ 2) * (A * B) := by
        rw [hinv]; field_simp

lemma inversion3_R_exp (a₁ a₂ w : ℂ) (hw0 : w ≠ 0) (p : ℤ × ℤ) :
    2 * (π : ℂ) * Complex.I * (p.1 : ℂ) * a₁ + π * Complex.I * (p.1 : ℂ) ^ 2 * (-1 / w) +
      (2 * π * Complex.I * (p.2 : ℂ) * a₂ + π * Complex.I * (p.2 : ℂ) ^ 2 * (-1 / (3 * w))) =
      2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w)) := by
  field_simp; ring

lemma inversion3_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ ↦ (p.1 : ℂ) *
        cexp (2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w))))
      ((jacobiTheta₂' a₁ (-1 / w) / (2 * π * Complex.I)) * jacobiTheta₂ a₂ (-1 / (3 * w))) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have h3w : 0 < (3 * w).im := by
    have e : 3 * w = ((3 : ℝ) : ℂ) * w := by norm_num
    rw [e, Complex.im_ofReal_mul]; positivity
  have q1 := hasSum_Q1 a₁ (im_neg_one_div_pos hw)
  have q0 := hasSum_Q0 a₂ (im_neg_one_div_pos h3w)
  have n1 := q1.summable.norm
  have n0 := q0.summable.norm
  have s := summable_mul_of_summable_norm n1 n0
  have hR_prod := q1.mul q0 s
  refine hR_prod.congr_fun fun p ↦ ?_
  have e : cexp (2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w))) =
      cexp (2 * π * Complex.I * (p.1 : ℂ) * a₁ + π * Complex.I * (p.1 : ℂ) ^ 2 * (-1 / w)) *
        cexp (2 * π * Complex.I * (p.2 : ℂ) * a₂ +
          π * Complex.I * (p.2 : ℂ) ^ 2 * (-1 / (3 * w))) := by
    rw [← Complex.exp_add, inversion3_R_exp a₁ a₂ w hw0 p]
  rw [e]
  ring

lemma inversion3_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ ↦ ((p.1 : ℂ) + a₁) *
        cexp (π * Complex.I * (((p.1 : ℂ) + a₁) ^ 2 + 3 * ((p.2 : ℂ) + a₂) ^ 2) * w))
      ((cexp (π * Complex.I * a₁ ^ 2 * w) *
          (jacobiTheta₂' (a₁ * w) w / (2 * π * Complex.I) + a₁ * jacobiTheta₂ (a₁ * w) w)) *
        (cexp (π * Complex.I * a₂ ^ 2 * (3 * w)) * jacobiTheta₂ (a₂ * (3 * w)) (3 * w))) := by
  have h3w : 0 < (3 * w).im := by
    have e : 3 * w = ((3 : ℝ) : ℂ) * w := by norm_num
    rw [e, Complex.im_ofReal_mul]; positivity
  have p1 := hasSum_P1 a₁ hw
  have p0 := hasSum_P0 a₂ h3w
  have n1 := p1.summable.norm
  have n0 := p0.summable.norm
  have s := summable_mul_of_summable_norm n1 n0
  have hL_prod := p1.mul p0 s
  refine hL_prod.congr_fun fun p ↦ ?_
  have e : cexp (π * Complex.I * (((p.1 : ℂ) + a₁) ^ 2 + 3 * ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * Complex.I * ((p.1 : ℂ) + a₁) ^ 2 * w) *
        cexp (π * Complex.I * ((p.2 : ℂ) + a₂) ^ 2 * (3 * w)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

lemma inversion3_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ ↦ (p.1 : ℂ) *
        cexp (2 * π * Complex.I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * Complex.I * (3 * (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / (3 * w)))) R ∧
      HasSum (fun p : ℤ × ℤ ↦ ((p.1 : ℂ) + a₁) *
        cexp (π * Complex.I * (((p.1 : ℂ) + a₁) ^ 2 + 3 * ((p.2 : ℂ) + a₂) ^ 2) * w))
        (Complex.I / ((Real.sqrt 3 : ℂ) * w ^ 2) * R) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have h3w : 0 < (3 * w).im := by
    have e : 3 * w = ((3 : ℝ) : ℂ) * w := by norm_num
    rw [e, Complex.im_ofReal_mul]; positivity
  refine ⟨_, inversion3_R a₁ a₂ hw, ?_⟩
  have hL := inversion3_L a₁ a₂ hw
  rw [fe_P1 a₁ hw, fe_P0 a₂ h3w] at hL
  rwa [inversion3_key _ _ _ _ _ (sqrt_mul_sqrt_three hw) hw0] at hL

lemma class3_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ ↦ eM M (g₁ * k.1 + g₂ * k.2) *
        tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ ↦ tt3 σ (g₁ + M * n.1, g₂ + M * n.2))
        (Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion3_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k ↦ ?_, ?_⟩
  · unfold tt3Dual eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; field_simp; ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (Complex.I / ((Real.sqrt 3 : ℂ) * (2 * (M : ℂ) ^ 2 * σ) ^ 2) * R) =
        Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp; ring
    rw [e] at h
    refine h.congr_fun fun n ↦ ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M) = ((g₁ + M * n.1 : ℤ) : ℂ) := by
      push_cast; field_simp; ring
    have e2 : (π : ℂ) * Complex.I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 +
          3 * ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) * (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * Complex.I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 +
          3 * ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast; field_simp; ring
    unfold tt3 ee
    simp only
    rw [← e2, ← e1]
    ring

lemma summable_tt3 {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt3 σ) := by
  obtain ⟨R, -, hL⟩ := class3_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n ↦ by simp

lemma summable_tt3Dual {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt3Dual σ) := by
  have hσ' : 0 < (-1 / (12 * σ)).im := by
    have h12 : 0 < (12 * σ).im := by
      have e : 12 * σ = ((12 : ℝ) : ℂ) * σ := by norm_num
      rw [e, Complex.im_ofReal_mul]; positivity
    exact im_neg_one_div_pos h12
  obtain ⟨R, hR, -⟩ := class3_inversion (M := 1) one_pos 0 0 hσ'
  refine hR.summable.congr fun k ↦ ?_
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have he1 : eM 1 (0 * k.1 + 0 * k.2) = 1 := by simp [eM]
  have he2 : -1 / (12 * ((1 : ℕ) : ℂ) ^ 2 * (-1 / (12 * σ))) = σ := by push_cast; field_simp
  rw [he1, he2, one_mul]

lemma summable_Th3 {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ ↦ w p.1 p.2 * tt3 σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt3 hσ).norm.mul_left C) fun p ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

lemma summable_Th3Dual {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ ↦ w p.1 p.2 * tt3Dual σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt3Dual hσ).norm.mul_left C) fun p ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- **Anisotropic 2D Theta Inversion Formula** connecting `Th3` and `Th3Dual`. -/
theorem Th3_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th3 w σ = Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) *
      Th3Dual (FT M w) (-1 / (12 * (M : ℂ) ^ 2 * σ)) := by
  classical
  choose R hR hL using fun g : ℤ × ℤ ↦ class3_inversion hM g.1 g.2 hσ
  have h1 : HasSum (fun p : ℤ × ℤ ↦ w p.1 p.2 * tt3 σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) ↦ w g.1 g.2 * mask M g (tt3 σ) p)
      (a := fun g ↦ w g.1 g.2 * (Complex.I / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ ↦ (hasSum_mask hM g (tt3 σ) (hL g)).mul_left (w g.1 g.2))
    exact h.congr_fun fun p ↦ (sum_mask hM hw (tt3 σ) p).symm
  have h2 : HasSum (fun k : ℤ × ℤ ↦ FT M w k.1 k.2 * tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) ↦
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g ↦ w g.1 g.2 * R g)
      (fun g _ ↦ (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k ↦ ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  unfold Th3 Th3Dual
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

/- ### Stage 2: Gauss Sum `GS d k * GS d (3 * k) = eps3 d * d` & Modularity on `Γ₀(432)` -/

noncomputable def eps3 (d : ℤ) : ℂ := if d % 3 = 1 then 1 else -1

lemma eps3_mul {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    eps3 (a * b) = eps3 a * eps3 b := by
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold eps3
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps3_mul_self (d : ℤ) : eps3 d * eps3 d = 1 := by
  unfold eps3; split_ifs <;> norm_num

/-- Quadratic reciprocity for `(-3 / p)` proved directly via `(2 ζ + 1)² = -3`. -/
lemma chiP_neg_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    chiP p (-3) = eps3 (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hF : ringChar (ZMod p) ≠ 2 := ringChar_ne_two hp2
  have h30 : (-3 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : (3 : ZMod p) = 0 := by linear_combination -h0
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0 | h1 | h2
    · exact absurd ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
        (by decide)).symm hp3
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hmod with h1 | h2
  · obtain ⟨ζ, -, hζ⟩ := DirectWeakBSD_EisensteinArith.exists_zeta3 (p := p) h1
    have hsq : IsSquare (-3 : ZMod p) :=
      ⟨2 * ζ + 1, by linear_combination -4 * hζ⟩
    have hq1 : quadraticChar (ZMod p) (-3) = 1 :=
      (quadraticChar_one_iff_isSquare h30).mpr hsq
    unfold chiP eps3
    rw [MulChar.ringHomComp_apply, hq1, if_pos (by omega)]
    simp
  · have hnsq : ¬ IsSquare (-3 : ZMod p) := by
      rintro ⟨s, hs⟩
      have h20 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      let ζ : ZMod p := (s - 1) * (2 : ZMod p)⁻¹
      have h2ζ : 2 * ζ + 1 = s := by dsimp [ζ]; field_simp; ring
      have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by
        have h4 : (2 : ZMod p) ^ 2 * (ζ ^ 2 + ζ + 1) = 0 := by
          calc (2 : ZMod p) ^ 2 * (ζ ^ 2 + ζ + 1)
              = (2 * ζ + 1) ^ 2 + 3 := by ring
            _ = s ^ 2 + 3 := by rw [h2ζ]
            _ = 0 := by linear_combination -hs
        exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 h20)
      have hζ1 : ζ ≠ 1 := by
        intro h1'
        rw [h1'] at hζ_quad
        exact h30 (by linear_combination -hζ_quad)
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0] at hζ_quad
        simp at hζ_quad
      let u : (ZMod p)ˣ := Units.mk0 ζ hζ0
      have hu3 : u ^ 3 = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        linear_combination (ζ - 1) * hζ_quad
      have hu1 : u ≠ 1 := fun h ↦ hζ1 (congrArg Units.val h)
      have hord3 : orderOf u = 3 := by
        have hd3 : orderOf u ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hu3
        rcases Nat.prime_three.eq_one_or_self_of_dvd _ hd3 with ho1 | ho3
        · exact absurd (orderOf_eq_one_iff.mp ho1) hu1
        · exact ho3
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
      rw [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
      omega
    have hq_neg1 : quadraticChar (ZMod p) (-3) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    unfold eps3 chiP
    rw [MulChar.ringHomComp_apply, hq_neg1, if_neg (by omega)]
    simp

lemma GS_prime_mul_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k * GS p (3 * k) = eps3 (p : ℤ) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hk0 : (k : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h3k0 : ((3 * k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    refine mul_ne_zero ?_ hk0
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have e1 : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p ↦ (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have e2 : GS p (3 * k) = chiP p ((3 * k : ℤ) : ZMod p) * GP p := by
    rw [← sum_sq hp2 h3k0,
      ← sum_Ico_zmod p (fun a : ZMod p ↦ (ZMod.stdAddChar (((3 * k : ℤ) : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    show eM p (3 * k * r ^ 2) = ZMod.stdAddChar (((3 * k : ℤ) : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hchi3k : chiP p ((3 * k : ℤ) : ZMod p) = chiP p 3 * chiP p (k : ZMod p) := by
    rw [Int.cast_mul, Int.cast_ofNat, map_mul]
  calc GS p k * GS p (3 * k)
      = chiP p 3 * (chiP p (k : ZMod p) * chiP p (k : ZMod p)) * GP p ^ 2 := by
          rw [e1, e2, hchi3k]; ring
    _ = (chiP p 3 * chiP p (-1)) * (p : ℂ) := by
          rw [chiP_sq hk0, GP_sq hp2]; ring
    _ = chiP p (-3) * (p : ℂ) := by
          rw [← map_mul]; congr 2; ring
    _ = eps3 (p : ℤ) * (p : ℂ) := by rw [chiP_neg_three hp2 hp3]

lemma GS_prime_pow_mul_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k * GS (p ^ n) (3 * k) = eps3 ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp3Z : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro hd
    have hd' : 3 ∣ p := Int.natCast_dvd_natCast.mp hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd').symm
  have h3k : ¬ (p : ℤ) ∣ 3 * k := by
    intro hd
    rcases hpZ.dvd_or_dvd hd with hd3 | hdk
    · have hd' : p ∣ 3 := Int.natCast_dvd_natCast.mp hd3
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd')
    · exact hk hdk
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps3, eM]
  | one =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_mul_three hp2 hp3 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, GS_pow_succ_succ hp hp2 n (3 * k) h3k]
    have hpn3 : ¬ (3 : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
      intro hd
      have hp3_prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
      rw [Nat.cast_pow] at hd
      exact hp3Z (hp3_prime.dvd_of_dvd_pow hd)
    have he : eps3 ((p ^ (n + 2) : ℕ) : ℤ) = eps3 ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast; ring
      have hp2_3 : ¬ (3 : ℤ) ∣ (p : ℤ) * (p : ℤ) := by
        intro hd
        have hp3_prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
        exact hp3Z ((hp3_prime.dvd_or_dvd hd).elim id id)
      rw [e, eps3_mul hpn3 hp2_3, eps3_mul hp3Z hp3Z, eps3_mul_self, mul_one]
    calc ((p : ℂ) * GS (p ^ n) k) * ((p : ℂ) * GS (p ^ n) (3 * k))
        = (p : ℂ) ^ 2 * (GS (p ^ n) k * GS (p ^ n) (3 * k)) := by ring
      _ = eps3 ((p ^ (n + 2) : ℕ) : ℤ) * ((p ^ (n + 2) : ℕ) : ℂ) := by
          rw [ih0, he]; push_cast; ring

/-- Product of Gauss sums `GS d k * GS d (3 * k) = (d | 3) * d` for `gcd(6, d) = 1`. -/
theorem GS_mul_three (d : ℕ) (hcop6 : Nat.Coprime 6 d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k * GS d (3 * k) = eps3 (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hcop6 (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS; rw [e]; simp [eps3, eM]
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ Nat.gcd 6 (2 ^ n) := Nat.dvd_gcd (by decide) (dvd_pow_self 2 hn.ne')
      rw [hcop6] at h2; omega
    have hp3 : p ≠ 3 := by
      rintro rfl
      have h3 : 3 ∣ Nat.gcd 6 (3 ^ n) := Nat.dvd_gcd (by decide) (dvd_pow_self 3 hn.ne')
      rw [hcop6] at h3; omega
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by push_cast; exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow_mul_three hp hp2 hp3 n k hpk
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hca6 : Nat.Coprime 6 a := hcop6.coprime_dvd_right (dvd_mul_right a b)
    have hcb6 : Nat.Coprime 6 b := hcop6.coprime_dvd_right (dvd_mul_left b a)
    have ha3 : ¬ (3 : ℤ) ∣ (a : ℤ) := by
      intro hd
      have hd' : 3 ∣ Nat.gcd 6 a := Nat.dvd_gcd (by decide) (Int.natCast_dvd_natCast.mp hd)
      rw [hca6] at hd'; omega
    have hb3 : ¬ (3 : ℤ) ∣ (b : ℤ) := by
      intro hd
      have hd' : 3 ∣ Nat.gcd 6 b := Nat.dvd_gcd (by decide) (Int.natCast_dvd_natCast.mp hd)
      rw [hcb6] at hd'; omega
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    rw [GS_mul (by omega) (by omega) hab k, GS_mul (by omega) (by omega) hab (3 * k)]
    have e3b : 3 * k * (b : ℤ) = 3 * (k * b) := by ring
    have e3a : 3 * k * (a : ℤ) = 3 * (k * a) := by ring
    rw [e3b, e3a]
    calc (GS a (k * b) * GS b (k * a)) * (GS a (3 * (k * b)) * GS b (3 * (k * a)))
        = (GS a (k * b) * GS a (3 * (k * b))) * (GS b (k * a) * GS b (3 * (k * a))) := by ring
      _ = (eps3 (a : ℤ) * (a : ℂ)) * (eps3 (b : ℤ) * (b : ℂ)) := by rw [iha hca6 _ h1, ihb hcb6 _ h2]
      _ = eps3 ((a * b : ℕ) : ℤ) * ((a * b : ℕ) : ℂ) := by
          push_cast; rw [eps3_mul ha3 hb3]; ring

lemma FT_gauss3 {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 12 * k * c + 1) (u v : ℤ) :
    FT d (fun x y ↦ eM d (k * (x ^ 2 + 3 * y ^ 2))) u v =
      eM d (c * (3 * u ^ 2 + v ^ 2)) * (GS d k * GS d (3 * k)) := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + 3 * s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d ((3 * k) * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]; congr 1; ring
  have h1 : (d : ℤ) ∣ 4 * k * (3 * c) + 1 := by convert h using 1; ring
  have h2 : (d : ℤ) ∣ 4 * (3 * k) * c + 1 := by convert h using 1; ring
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k (3 * c) u h1, quad_shift hd (3 * k) c v h2]
  have e : c * (3 * u ^ 2 + v ^ 2) = 3 * c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]; ring

lemma FT_twist3 {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 12 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) * GS d (3 * (b * (m : ℤ) ^ 2)) = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y ↦ φ x y * eM d (b * (x ^ 2 + 3 * y ^ 2))) u v *
        eM d (-(c * (3 * u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y ↦ eM d (b * (x ^ 2 + 3 * y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + 3 * y ^ 2) =
          b * (x ^ 2 + 3 * y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only; rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + 3 * (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + 3 * y ^ 2) + (d : ℤ) * (3 * b * (2 * y * q + d * q ^ 2)) := by ring
      simp only; rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b ↦ φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]; ring
  have e2 : (fun a b' : ℤ ↦ eM d (b * (((m : ℤ) * a) ^ 2 + 3 * ((m : ℤ) * b') ^ 2))) =
      fun x y ↦ eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + 3 * y ^ 2)) := by
    funext x y; congr 1; ring
  rw [e1, e2, FT_gauss3 hd _ c h, hG]
  have e3 : eM d (c * (3 * u ^ 2 + v ^ 2)) * eM d (-(c * (3 * u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]; simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

lemma Per.twist3 {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) {n : ℕ} (hn : 0 < n) (b : ℤ) :
    Per (m * n) (fun x y ↦ w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))) := by
  intro x y q
  have h := hw.mul_right n x y q
  constructor
  · have e : b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + 3 * y ^ 2) =
        b * (x ^ 2 + 3 * y ^ 2) + (n : ℤ) * (b * m * q * (2 * x + m * n * q)) := by
      push_cast; ring
    show w (x + ((m * n : ℕ) : ℤ) * q) y * eM n (b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + 3 * y ^ 2)) =
      w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))
    rw [h.1, e, eM_add_mul hn]
  · have e : b * (x ^ 2 + 3 * (y + ((m * n : ℕ) : ℤ) * q) ^ 2) =
        b * (x ^ 2 + 3 * y ^ 2) + (n : ℤ) * (3 * b * m * q * (2 * y + m * n * q)) := by
      push_cast; ring
    show w x (y + ((m * n : ℕ) : ℤ) * q) * eM n (b * (x ^ 2 + 3 * (y + ((m * n : ℕ) : ℤ) * q) ^ 2)) =
      w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))
    rw [h.2, e, eM_add_mul hn]

lemma tt3_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt3 τ' p = eM n (b * (p.1 ^ 2 + 3 * p.2 ^ 2)) * tt3 σ p := by
  unfold tt3
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2; push_cast; ring

lemma tt3Dual_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt3Dual τ' p = eM n (b * (3 * p.1 ^ 2 + p.2 ^ 2)) * tt3Dual σ p := by
  unfold tt3Dual
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2; push_cast; ring

lemma Th3_add_rat {n : ℕ} (w : ℤ → ℤ → ℂ) (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) :
    Th3 w τ' = Th3 (fun x y ↦ w x y * eM n (b * (x ^ 2 + 3 * y ^ 2))) σ := by
  unfold Th3
  refine tsum_congr fun p ↦ ?_
  rw [tt3_add_rat b σ τ' h p]; ring

lemma Th3_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th3 W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (Complex.I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ ↦ C * ‖tt3 Complex.I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt3 hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p ↦ ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt3, norm_tt3]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]; simp
  · rw [mul_assoc ‖(p.1 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (p.1 : ℂ))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ p.1 ^ 2 + 3 * p.2 ^ 2 := by
      rcases not_and_or.mp hp with h | h
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.2; linarith
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.1; linarith
    have h1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [Complex.I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ ((p.1 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma Th3Dual_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th3Dual W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (Complex.I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ ↦ C * ‖tt3Dual Complex.I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt3Dual hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p ↦ ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt3Dual, norm_tt3Dual]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]; simp
  · rw [mul_assoc ‖(p.1 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (p.1 : ℂ))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ 3 * p.1 ^ 2 + p.2 ^ 2 := by
      rcases not_and_or.mp hp with h | h
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.2; linarith
      · have := sq_pos_iff.mpr h; have := sq_nonneg p.1; linarith
    have h1' : (1 : ℝ) ≤ 3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [Complex.I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ (3 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith


lemma four_dvd_of_even_sum {x y : ℤ} (h : (x + y) % 2 = 0) :
    (4 : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, x + y = 2 * r := ⟨(x + y) / 2, by omega⟩
  refine ⟨r ^ 2 - r * y + y ^ 2, ?_⟩
  have hx : x = 2 * r - y := by linarith
  rw [hx]; ring


lemma differentiableOn_Th3 {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    DifferentiableOn ℂ (Th3 φ) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC⟩ := hb
  intro z hz
  have hz' : 0 < z.im := hz
  have hT : 0 < z.im / 2 := by positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by show z.im / 2 < z.im; linarith
  have hIim : (Complex.I * ((z.im / 2 : ℝ) : ℂ)).im = z.im / 2 := by simp
  have hI : 0 < (Complex.I * ((z.im / 2 : ℝ) : ℂ)).im := by rw [hIim]; exact hT
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' p : ℤ × ℤ, φ p.1 p.2 * tt3 w p)
      {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ × ℤ ↦ C * ‖tt3 (Complex.I * ((z.im / 2 : ℝ) : ℂ)) p‖)
      ((summable_tt3 hI).norm.mul_left C) (fun p ↦ ?_) hU (fun p w hw ↦ ?_)
    · unfold tt3 ee; fun_prop
    · rw [norm_mul]
      refine mul_le_mul (hC _ _) (norm_tt3_le ?_ p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0 0))
      rw [hIim]; exact le_of_lt hw
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt


end OMAThetaStep3

namespace DirectWeakBSD_CubicRecip

open scoped BigOperators
open Polynomial
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_EisensteinArith.EisensteinInt

/- ### 1. Cube-Root-of-Unity Map `eisUnit3` (`k ↦ ω ^ (k % 3)`) -/

def eisUnit3 (k : ℤ) : EisensteinInt :=
  if k % 3 = 0 then ⟨1, 0⟩ else if k % 3 = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

lemma eisUnit3_congr {k l : ℤ} (h : k % 3 = l % 3) : eisUnit3 k = eisUnit3 l := by
  unfold eisUnit3
  rw [h]

@[simp] lemma eisUnit3_zero : eisUnit3 0 = 1 := rfl

lemma eisUnit3_cases (k : ℤ) :
    eisUnit3 k = ⟨1, 0⟩ ∨ eisUnit3 k = ⟨0, 1⟩ ∨ eisUnit3 k = ⟨-1, -1⟩ := by
  unfold eisUnit3
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma eisUnit3_add (k l : ℤ) : eisUnit3 (k + l) = eisUnit3 k * eisUnit3 l := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hl : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl
  · rw [if_pos (by omega), if_pos hk, if_pos hl]; decide
  · rw [if_neg (by omega), if_pos (by omega), if_pos hk, if_neg (by omega), if_pos hl]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_pos hk, if_neg (by omega), if_neg (by omega)]
    decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos hk, if_pos hl]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk, if_neg (by omega),
      if_pos hl]
    decide
  · rw [if_pos (by omega), if_neg (by omega), if_pos hk, if_neg (by omega), if_neg (by omega)]
    decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hl]
    decide
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hl]
    decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    decide

lemma eisUnit3_neg (k : ℤ) : eisUnit3 (-k) = (eisUnit3 k).conj := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk
  · rw [if_pos (by omega), if_pos hk]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk]; decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; decide

lemma eisUnit3_mul_conj (k : ℤ) : eisUnit3 k * (eisUnit3 k).conj = 1 := by
  rcases eisUnit3_cases k with h | h | h <;> rw [h] <;> decide

lemma eisUnit3_pow (k : ℤ) (n : ℕ) : eisUnit3 k ^ n = eisUnit3 (k * (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← eisUnit3_add]
    exact eisUnit3_congr (by push_cast; ring_nf)

/- ### 2. Ring Homomorphism `eisHom : EisensteinInt →+* F` and Root Lift `eisLift` -/

def eisHom {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) : EisensteinInt →+* F where
  toFun z := (z.a : F) + (z.b : F) * W
  map_one' := by simp
  map_mul' z w := by
    simp only [EisensteinInt.mul_a, EisensteinInt.mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(z.b : F) * (w.b : F) * hW
  map_zero' := by simp
  map_add' z w := by
    simp only [EisensteinInt.add_a, EisensteinInt.add_b, Int.cast_add]
    ring

lemma eisHom_apply {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (z : EisensteinInt) :
    eisHom W hW z = (z.a : F) + (z.b : F) * W := rfl

lemma eisHom_conj {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (z : EisensteinInt) :
    eisHom W hW z.conj = (z.a : F) - (z.b : F) - (z.b : F) * W := by
  rw [eisHom_apply, conj_a, conj_b]
  push_cast
  ring

lemma eisHom_intCast {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (n : ℤ) :
    eisHom W hW (n : EisensteinInt) = (n : F) := by
  rw [eisHom_apply, intCast_a, intCast_b, Int.cast_zero, zero_mul, add_zero]

lemma eisHom_natCast {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (n : ℕ) :
    eisHom W hW (n : EisensteinInt) = (n : F) :=
  map_natCast (eisHom W hW) n

lemma eisHom_mul_conj {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0)
    (z : EisensteinInt) :
    eisHom W hW z * eisHom W hW z.conj = ((z.norm : ℤ) : F) := by
  rw [← map_mul, mul_conj, eisHom_intCast]

lemma eisHom_unit3 {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (k : ℤ) :
    eisHom W hW (eisUnit3 k) = W ^ ((k % 3).toNat) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk
  · rw [hk, if_pos rfl]
    simp [eisHom_apply]
  · rw [hk, if_neg (by decide), if_pos rfl]
    simp [eisHom_apply]
  · rw [hk, if_neg (by decide), if_neg (by decide)]
    change ((-1 : ℤ) : F) + ((-1 : ℤ) : F) * W = W ^ 2
    push_cast
    linear_combination -hW

def eisIsRoot {F : Type*} [Field F] (W : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = W ∨ t = W ^ 2

lemma eis_W_pow_three {F : Type*} [CommRing F] {W : F} (hW : W ^ 2 + W + 1 = 0) :
    W ^ 3 = 1 := by
  linear_combination (W - 1) * hW

lemma eisIsRoot_zero {F : Type*} [Field F] (W : F) : eisIsRoot W 0 := Or.inl rfl

lemma eisIsRoot_of_pow_three {F : Type*} [Field F] {W : F} (hW : W ^ 2 + W + 1 = 0) {t : F}
    (ht : t ^ 3 = 1) : eisIsRoot W t := by
  have hW3 := eis_W_pow_three hW
  have h : (t - 1) * (t - W) * (t - W ^ 2) = 0 := by
    linear_combination ht - t ^ 2 * hW + t * (hW + hW3) - hW3
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h2)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h3)))

lemma eisIsRoot_of {F : Type*} [Field F] {W : F} (hW : W ^ 2 + W + 1 = 0) {t : F}
    (ht : t = 0 ∨ t ^ 3 = 1) : eisIsRoot W t := by
  rcases ht with rfl | ht
  · exact eisIsRoot_zero W
  · exact eisIsRoot_of_pow_three hW ht

noncomputable def eisLift {F : Type*} [Field F] (W : F) (t : F) : EisensteinInt := by
  classical
  exact if t = 1 then ⟨1, 0⟩ else if t = W then ⟨0, 1⟩ else if t = W ^ 2 then ⟨-1, -1⟩ else 0

section Lift
variable {F : Type*} [Field F] {W : F}

lemma eis_W_ne_zero (hW : W ^ 2 + W + 1 = 0) : W ≠ 0 := by
  rintro rfl
  simp at hW

lemma eis_W_ne_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ≠ 1 := by
  rintro rfl
  apply h3
  linear_combination hW

lemma eis_W_sq_ne_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ^ 2 ≠ 1 := by
  intro h1
  apply h3
  linear_combination -(W - 2) * hW + (W - 1) * h1

lemma eis_W_sq_ne_W (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ^ 2 ≠ W := by
  intro h
  exact eis_W_ne_one hW h3 (mul_left_cancel₀ (eis_W_ne_zero hW) (by rw [mul_one, ← sq, h]))

lemma eisLift_one : eisLift W 1 = 1 := by
  unfold eisLift
  rw [if_pos rfl]
  rfl

lemma eisLift_W (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : eisLift W W = ⟨0, 1⟩ := by
  unfold eisLift
  rw [if_neg (eis_W_ne_one hW h3), if_pos rfl]

lemma eisLift_W_sq (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) :
    eisLift W (W ^ 2) = ⟨-1, -1⟩ := by
  unfold eisLift
  rw [if_neg (eis_W_sq_ne_one hW h3), if_neg (eis_W_sq_ne_W hW h3), if_pos rfl]

lemma eisLift_zero (hW : W ^ 2 + W + 1 = 0) : eisLift W 0 = 0 := by
  have hW0 := eis_W_ne_zero hW
  unfold eisLift
  rw [if_neg zero_ne_one, if_neg hW0.symm, if_neg (pow_ne_zero 2 hW0).symm]

lemma eisLift_mul (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : eisIsRoot W s) (ht : eisIsRoot W t) :
    eisLift W (s * t) = eisLift W s * eisLift W t := by
  have hW3 := eis_W_pow_three hW
  have eWW : W * W = W ^ 2 := (sq W).symm
  have eWW2 : W * W ^ 2 = 1 := by rw [← pow_succ', hW3]
  have eW2W : W ^ 2 * W = 1 := by rw [← pow_succ, hW3]
  have eW2W2 : W ^ 2 * W ^ 2 = W := by
    calc W ^ 2 * W ^ 2 = W ^ 3 * W := by ring
      _ = W := by rw [hW3, one_mul]
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [one_mul, eisLift_one, one_mul]
  · rw [one_mul, eisLift_one, one_mul]
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [eWW, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · rw [eWW2, eisLift_one, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [eW2W, eisLift_one, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · rw [eW2W2, eisLift_W hW h3, eisLift_W_sq hW h3]; decide

lemma eisHom_lift (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {t : F} (ht : eisIsRoot W t) :
    eisHom W hW (eisLift W t) = t := by
  rcases ht with rfl | rfl | rfl | rfl
  · rw [eisLift_zero hW, map_zero]
  · rw [eisLift_one, map_one]
  · rw [eisLift_W hW h3, eisHom_apply]; simp
  · rw [eisLift_W_sq hW h3, eisHom_apply]
    push_cast
    linear_combination -hW

lemma eisLift_cases (W t : F) :
    eisLift W t = 0 ∨ eisLift W t = ⟨1, 0⟩ ∨ eisLift W t = ⟨0, 1⟩ ∨
      eisLift W t = ⟨-1, -1⟩ := by
  unfold eisLift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl

lemma eisLift_hom (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {u : EisensteinInt}
    (hu : u = 0 ∨ u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩) :
    eisLift W (eisHom W hW u) = u := by
  rcases hu with rfl | rfl | rfl | rfl
  · rw [map_zero, eisLift_zero hW]
  · rw [show (⟨1, 0⟩ : EisensteinInt) = 1 from rfl, map_one, eisLift_one]
  · have e : eisHom W hW ⟨0, 1⟩ = W := by rw [eisHom_apply]; simp
    rw [e, eisLift_W hW h3]
  · have e : eisHom W hW ⟨-1, -1⟩ = W ^ 2 := by
      rw [eisHom_apply]; push_cast; linear_combination -hW
    rw [e, eisLift_W_sq hW h3]

lemma eisLift_conj_of_mul_eq_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : s ^ 3 = 1) (ht : t ^ 3 = 1) (hst : s * t = 1) :
    eisLift W s = (eisLift W t).conj := by
  have h1 := eisLift_mul hW h3 (eisIsRoot_of_pow_three hW hs) (eisIsRoot_of_pow_three hW ht)
  rw [hst, eisLift_one] at h1
  have ht_norm : eisLift W t * (eisLift W t).conj = 1 := by
    rcases eisIsRoot_of_pow_three hW ht with rfl | rfl | rfl | rfl
    · rw [zero_pow (by norm_num)] at ht; exact absurd ht zero_ne_one
    · rw [eisLift_one]; decide
    · rw [eisLift_W hW h3]; decide
    · rw [eisLift_W_sq hW h3]; decide
  calc eisLift W s = eisLift W s * (eisLift W t * (eisLift W t).conj) := by rw [ht_norm, mul_one]
    _ = (eisLift W s * eisLift W t) * (eisLift W t).conj := by ring
    _ = (eisLift W t).conj := by rw [← h1, one_mul]

end Lift

/- ### 3. `MulChar` Wrapper `eisChi` Around `chi3F` and Exact Jacobi Sum `-jacobi3 p ζ = ⟨A, C⟩` -/

lemma eis_seven_le_of_mod_three_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : 7 ≤ p := by
  have hprime : p.Prime := Fact.out
  have hp2 := hprime.two_le
  by_contra! hlt
  have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact absurd hprime (by decide)
  · omega
  · exact absurd hprime (by decide)

def eisChi (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : MulChar (ZMod p) EisensteinInt where
  toFun := chi3F p ζ
  map_one' := chi3F_one ζ
  map_mul' := chi3F_mul hp hζ1 hζ
  map_nonunit' x hx := by
    have hx0 : x = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hx
    rw [hx0, chi3F_zero]

lemma chi3F_cases (p : ℕ) (ζ : ZMod p) (x : ZMod p) :
    chi3F p ζ x = 0 ∨ chi3F p ζ x = ⟨1, 0⟩ ∨ chi3F p ζ x = ⟨0, 1⟩ ∨
      chi3F p ζ x = ⟨-1, -1⟩ := by
  unfold chi3F
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma eisHom_chi3F (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (x : ZMod p) :
    eisHom ζ hζ (chi3F p ζ x) = x ^ ((p - 1) / 3) := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  by_cases hx : x = 0
  · subst hx
    rw [chi3F_zero, map_zero, zero_pow (by omega)]
  · obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
    unfold chi3F
    rw [if_neg hx]
    rcases pow_third_cases hp hζ hx with cx | cx | cx
    · rw [cx, if_pos rfl]; simp [eisHom_apply]
    · rw [cx, if_neg hζ1, if_pos rfl]; simp [eisHom_apply]
    · rw [cx, if_neg hd1, if_neg hd2, eisHom_apply]
      push_cast
      linear_combination -hζ

lemma eisChi_pow_three (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : eisChi p hp ζ hζ1 hζ ^ 3 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  change chi3F p ζ a ^ 3 = 1
  have epow : chi3F p ζ a ^ 3 = chi3F p ζ a * chi3F p ζ a * chi3F p ζ a := by ring
  rw [epow, ← chi3F_mul hp hζ1 hζ, ← chi3F_mul hp hζ1 hζ]
  have e : (a : ZMod p) * a * a = (a : ZMod p) ^ 3 := by ring
  rw [e]
  exact chi3F_cube hp a.ne_zero

lemma eisChi_neg_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) :
    chi3F p ζ (-1) = 1 := by
  have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
  rw [e]
  exact chi3F_cube hp (neg_ne_zero.mpr one_ne_zero)

lemma chi3F_neg (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (x : ZMod p) :
    chi3F p ζ (-x) = chi3F p ζ x := by
  rw [show (-x : ZMod p) = (-1) * x by ring, chi3F_mul hp hζ1 hζ, eisChi_neg_one p hp ζ, one_mul]

lemma chi3F_zeta_eq_unit3 (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    chi3F p ζ ζ = eisUnit3 (((p - 1) / 3 : ℕ) : ℤ) := by
  obtain ⟨hζ3, hζ0, _⟩ := zeta3_props hζ
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  set e := (p - 1) / 3
  have he_mod : ζ ^ e = ζ ^ (e % 3) := by
    have he : e = 3 * (e / 3) + e % 3 := (Nat.div_add_mod e 3).symm
    conv_lhs => rw [he]
    rw [pow_add, pow_mul, hζ3, one_pow, one_mul]
  have hmod : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
  unfold chi3F eisUnit3
  rw [if_neg hζ0, he_mod]
  rcases hmod with hm | hm | hm
  · rw [hm, pow_zero, if_pos rfl, if_pos (by omega)]
  · rw [hm, pow_one, if_neg hζ1, if_pos rfl, if_neg (by omega), if_pos (by omega)]
  · rw [hm, if_neg hd1, if_neg hd2, if_neg (by omega), if_neg (by omega)]

lemma sum_pow_mul_pow_eq_zero (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
    ∑ x : ZMod p, x ^ e * (1 - x) ^ e = 0 := by
  have h1 : ∀ x : ZMod p, x ^ e * (1 - x) ^ e =
      ∑ m ∈ Finset.range (e + 1), ((-1) ^ m * (e.choose m : ZMod p)) * x ^ (e + m) := by
    intro x
    have e1 : (1 - x) = (-x + 1) := by ring
    rw [e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) (e + m) (by
    rw [ZMod.card]; omega), mul_zero]

lemma jacobiSum_eisChi_eq (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    jacobiSum (eisChi p hp ζ hζ1 hζ) (eisChi p hp ζ hζ1 hζ) = jacobi3 p ζ := by
  unfold jacobiSum jacobi3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (chi3F_mul hp hζ1 hζ x (1 - x)).symm

lemma eis_ac_zmod_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    (A : ZMod p) ≠ 0 ∧ (C : ZMod p) ≠ 0 := by
  have hprime : p.Prime := Fact.out
  have hp7 := eis_seven_le_of_mod_three_one p hp
  have hpZ : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hnorm0 := (eis_mem_set.mp hmem).1
  unfold EisensteinInt.norm at hnorm0
  simp only at hnorm0
  have hA3 : A % 3 = 1 := (eis_mem_set.mp hmem).2.1
  constructor
  · intro hA0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
    have hk0 : k ≠ 0 := by rintro rfl; simp at hA3
    have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
    have h4 : 4 * (p : ℤ) = 3 * (p : ℤ) ^ 2 * k ^ 2 + (2 * C - (p : ℤ) * k) ^ 2 := by
      linear_combination -4 * hnorm0
    have hp2_le : 3 * (p : ℤ) ^ 2 ≤ 3 * (p : ℤ) ^ 2 * k ^ 2 :=
      le_mul_of_one_le_right (by positivity) hk2
    nlinarith [sq_nonneg (2 * C - (p : ℤ) * k)]
  · intro hC0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hC0
    by_cases hk0 : k = 0
    · subst hk0
      have hsq : A * A = (p : ℤ) := by linarith
      exact (Nat.prime_iff_prime_int.mp hprime).not_isSquare ⟨A, hsq.symm⟩
    · have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
      have h4 : 4 * (p : ℤ) = (2 * A - (p : ℤ) * k) ^ 2 + 3 * (p : ℤ) ^ 2 * k ^ 2 := by
        linear_combination -4 * hnorm0
      have hp2_le : 3 * (p : ℤ) ^ 2 ≤ 3 * (p : ℤ) ^ 2 * k ^ 2 :=
        le_mul_of_one_le_right (by positivity) hk2
      nlinarith [sq_nonneg (2 * A - (p : ℤ) * k)]

lemma eis_exists_zeta_of_mem_eisSet (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    ∃ ζ : ZMod p, ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 ∧ (A : ZMod p) + (C : ZMod p) * ζ = 0 := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  obtain ⟨_, hC0⟩ := eis_ac_zmod_ne_zero p hp hmem
  have hnorm : A ^ 2 - A * C + C ^ 2 = p := (eis_mem_set.mp hmem).1
  have hnormZ : (A : ZMod p) ^ 2 - (A : ZMod p) * (C : ZMod p) + (C : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hnorm
    simpa using h
  let ζ : ZMod p := -(A : ZMod p) * (C : ZMod p)⁻¹
  have hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0 := by
    dsimp [ζ]
    rw [mul_comm (C : ZMod p), mul_assoc, inv_mul_cancel₀ hC0, mul_one, add_comm, neg_add_cancel]
  have hζ_sq : ζ ^ 2 + ζ + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hC0)
    rw [mul_zero]
    linear_combination ((C : ZMod p) * ζ - (A : ZMod p) + (C : ZMod p)) * hACζ + hnormZ
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_sq
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by linear_combination hζ_sq
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp h30
    have hprime : p.Prime := Fact.out
    have hp3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hdvd
    omega
  exact ⟨ζ, hζ1, hζ_sq, hACζ⟩

lemma eis_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {z : EisensteinInt} (hz : eisHom ζ hζ z = 0) :
    (⟨A, C⟩ : EisensteinInt) ∣ z := by
  obtain ⟨_, hC0⟩ := eis_ac_zmod_ne_zero p hp hmem
  have hnorm : A ^ 2 - A * C + C ^ 2 = p := (eis_mem_set.mp hmem).1
  have hnormZ : (A : ZMod p) ^ 2 - (A : ZMod p) * (C : ZMod p) + (C : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hnorm
    simpa using h
  rw [eisHom_apply] at hz
  have hbZ : ((z.b * A - z.a * C : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (z.b : ZMod p) * hACζ - (C : ZMod p) * hz
  have haZ : ((z.a * (A - C) + z.b * C : ℤ) : ZMod p) = 0 := by
    push_cast
    apply mul_left_cancel₀ hC0
    rw [mul_zero]
    linear_combination ((A : ZMod p) - (C : ZMod p)) * (C : ZMod p) * hz -
      ((A : ZMod p) - (C : ZMod p)) * (z.b : ZMod p) * hACζ + (z.b : ZMod p) * hnormZ
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hbZ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp haZ
  have hconj0 : (⟨A, C⟩ : EisensteinInt).conj ≠ 0 := by
    intro h0
    have h1 := congrArg EisensteinInt.b h0
    simp only [conj_b, zero_b, neg_eq_zero] at h1
    rw [h1, Int.cast_zero] at hC0
    exact hC0 rfl
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hconj0
  have hprod : z * (⟨A, C⟩ : EisensteinInt).conj =
      (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj := by
    have hπ : (⟨A, C⟩ : EisensteinInt) * (⟨A, C⟩ : EisensteinInt).conj = (p : EisensteinInt) := by
      rw [mul_conj, (eis_mem_set.mp hmem).1, Int.cast_natCast]
    have e : (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj =
        (p : EisensteinInt) * ⟨c, d⟩ := by
      calc (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj
          = ((⟨A, C⟩ : EisensteinInt) * (⟨A, C⟩ : EisensteinInt).conj) * ⟨c, d⟩ := by ring
        _ = (p : EisensteinInt) * ⟨c, d⟩ := by rw [hπ]
    rw [e]
    refine EisensteinInt.ext ?_ ?_
    · simp only [mul_a, conj_a, conj_b, natCast_a, natCast_b]
      linarith
    · simp only [mul_b, conj_a, conj_b, natCast_a, natCast_b]
      linarith
  exact hprod

/-- Exact determination of the cubic Jacobi sum: if `⟨A, C⟩ ∈ eisSet p` and `A + C ζ = 0` in
`ZMod p`, then `-jacobi3 p ζ = ⟨A, C⟩` (no sign or unit ambiguity). -/
theorem neg_jacobi3_eq_of_mem_eisSet (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    -jacobi3 p ζ = ⟨A, C⟩ := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  have hprime : p.Prime := Fact.out
  have hhomJ : eisHom ζ hζ (-jacobi3 p ζ) = 0 := by
    rw [map_neg, ← jacobiSum_eisChi_eq p hp ζ hζ1 hζ, ← jacobiSum_ringHomComp]
    unfold jacobiSum
    have hcongr : ∑ x : ZMod p,
        ((eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom ζ hζ)) x *
          ((eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom ζ hζ)) (1 - x) =
        ∑ x : ZMod p, x ^ ((p - 1) / 3) * (1 - x) ^ ((p - 1) / 3) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [MulChar.ringHomComp_apply]
      change eisHom ζ hζ (chi3F p ζ x) * eisHom ζ hζ (chi3F p ζ (1 - x)) = _
      rw [eisHom_chi3F p hp ζ hζ1 hζ, eisHom_chi3F p hp ζ hζ1 hζ]
    rw [hcongr, sum_pow_mul_pow_eq_zero p ((p - 1) / 3) (by omega), neg_zero]
  obtain ⟨u, hu⟩ := eis_dvd_of_hom_eq_zero p hp hmem hζ hACζ hhomJ
  have hJmem := neg_jacobi3_mem_eisSet hp hζ1 hζ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hunorm : u.norm = 1 := by
    have hn : (-jacobi3 p ζ).norm = (⟨A, C⟩ : EisensteinInt).norm * u.norm := by
      rw [hu, EisensteinInt.norm_mul]
    rw [(eis_mem_set.mp hJmem).1, (eis_mem_set.mp hmem).1] at hn
    exact mul_left_cancel₀ hp0 (by linarith)
  have hisu : IsUnit u := (norm_eq_one_iff_isUnit u).mp hunorm
  have hassoc : Associated (-jacobi3 p ζ) ⟨A, C⟩ :=
    ⟨hisu.unit⁻¹, by
      apply mul_right_cancel₀ (Units.ne_zero hisu.unit)
      rw [mul_assoc, Units.inv_mul, mul_one, IsUnit.unit_spec, ← hu]⟩
  exact eis_eq_of_associated hassoc
    (eis_mem_set.mp hJmem).2.1 (eis_mem_set.mp hJmem).2.2
    (eis_mem_set.mp hmem).2.1 (eis_mem_set.mp hmem).2.2

/- ### 4. Cubic Gauss Sum & Frobenius in Characteristic `q ≠ 3` -/

section Gauss
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

lemma eis_natCast_ne_zero (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

lemma eis_isUnit_natCast (hpq : p ≠ q) : IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- Cube of a cubic Gauss sum: `gaussSum χ ψ ^ 3 = p * jacobiSum χ χ`. -/
theorem eis_gaussSum_pow_three (χ : MulChar (ZMod p) K) (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = (p : K) * jacobiSum χ χ := by
  have hχ1 : χ ≠ 1 := by
    intro h; apply hχ2; rw [h, one_pow]
  have hχinv : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ3
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  rw [← pow_two, hχinv] at h1
  have hneg1 : χ (-1) = 1 := by
    have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
    rw [e, map_pow, ← MulChar.pow_apply' _ (by norm_num), hχ3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg_inv : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply', inv_neg_one, hneg1]
  rw [hneg_inv, one_mul] at hinv
  linear_combination -(gaussSum χ ψ * h1) + jacobiSum χ χ * hprod -
    jacobiSum χ χ * gaussSum χ ψ * hinv

theorem eis_gaussSum_frob (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := eis_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

theorem eis_gauss_one (hpq : p ≠ q) (hq : q % 3 = 1) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * (-(p : K) * (-jacobiSum χ χ)) ^ ((q - 1) / 3) = 1 := by
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by rw [h, one_pow])
  have hχq : χ ^ q = χ := by
    have e : q = 3 * (q / 3) + 1 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ3, one_pow, one_mul]
  have hfrob := eis_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]; exact eis_natCast_ne_zero hpq) hχ1 hψ
  have heq : -(p : K) * (-jacobiSum χ χ) = (p : K) * jacobiSum χ χ := by ring
  rw [heq, ← eis_gaussSum_pow_three χ hχ3 hχ2 ψ hψ, ← pow_mul]
  have e : 3 * ((q - 1) / 3) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]; congr 1; omega
  rw [e2] at hfrob
  linear_combination hfrob

theorem eis_gauss_two (hpq : p ≠ q) (hq : q % 3 = 2) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ) ^ ((q + 1) / 3) = χ ((q : ℕ) : ZMod p) * (p : K) := by
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by rw [h, one_pow])
  have hχinv : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact hχ3
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 3 * (q / 3) + 2 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 2) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ3, one_pow, one_mul, hχinv]
  have hfrob := eis_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hneg1 : χ (-1) = 1 := by
    have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
    rw [e, map_pow, ← MulChar.pow_apply' _ (by norm_num), hχ3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg_inv : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply', inv_neg_one, hneg1]
  rw [hneg_inv, one_mul] at hinv
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (eis_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  rw [← eis_gaussSum_pow_three χ hχ3 hχ2 ψ hψ, ← pow_mul]
  have e : 3 * ((q + 1) / 3) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination -(gaussSum χ ψ ^ q * gaussSum χ ψ) * hab +
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hfrob -
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hinv + χ ((q : ℕ) : ZMod p) * hprod

end Gauss

/- ### 5. Cubic Residue Symbol `eisLam` / `eisEpsQ` Modulo Primes `q ≠ 3` -/

def eisLam (q : ℕ) {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (α : EisensteinInt) : K :=
  if q % 3 = 1 then (eisHom W hW α.conj ^ 2 * eisHom W hW α) ^ ((q - 1) / 3)
  else eisHom W hW α ^ ((q - 1) * ((q + 1) / 3))

lemma eis_mod_three {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) : q % 3 = 1 ∨ q % 3 = 2 := by
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h0 | h1 | h2
  · exact absurd ((hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
      (by decide)).symm hq3
  · exact Or.inl h1
  · exact Or.inr h2

lemma eis_exp_two {q : ℕ} (hq : q % 3 = 2) :
    (q - 1) * ((q + 1) / 3) * 3 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
  have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
  have e2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
  rw [e1, e2]
  ring

lemma eis_W_pow_one {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (hq : q % 3 = 1) : W ^ q = W := by
  have e : q = 3 * (q / 3) + 1 := by omega
  calc W ^ q = W ^ (3 * (q / 3) + 1) := by rw [← e]
    _ = W := by rw [pow_succ, pow_mul, eis_W_pow_three hW, one_pow, one_mul]

lemma eis_W_pow_two {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (hq : q % 3 = 2) : W ^ q = -1 - W := by
  have e : q = 3 * (q / 3) + 2 := by omega
  calc W ^ q = W ^ (3 * (q / 3) + 2) := by rw [← e]
    _ = W ^ 2 := by rw [pow_add, pow_mul, eis_W_pow_three hW, one_pow, one_mul]
    _ = -1 - W := by linear_combination hW

lemma eisLam_one {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0) :
    eisLam q W hW 1 = 1 := by
  unfold eisLam
  split_ifs <;> simp

lemma eisLam_mul {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (α β : EisensteinInt) :
    eisLam q W hW (α * β) = eisLam q W hW α * eisLam q W hW β := by
  unfold eisLam
  split_ifs
  · rw [conj_mul, map_mul, map_mul]; ring
  · rw [map_mul]; ring

lemma eisLam_congr {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    {α β : EisensteinInt}
    (h1 : eisHom W hW α = eisHom W hW β)
    (h2 : eisHom W hW α.conj = eisHom W hW β.conj) :
    eisLam q W hW α = eisLam q W hW β := by
  unfold eisLam
  rw [h1, h2]

section QSide
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (W : K) (hW : W ^ 2 + W + 1 = 0)

lemma eis_three_ne_zero (hq3 : q ≠ 3) : (3 : K) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K q 3] at h'
  exact hq3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_three).mp h')

lemma eis_intCast_pow (n : ℤ) : ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

lemma eis_intCast_pow_sub_one {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := fun h ↦ hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact eis_intCast_pow n

lemma eisHom_pow (z : EisensteinInt) :
    eisHom W hW z ^ q = (z.a : K) + (z.b : K) * W ^ q := by
  rw [eisHom_apply, add_pow_char, mul_pow, eis_intCast_pow, eis_intCast_pow]

lemma eisHom_pow_one (hq : q % 3 = 1) (z : EisensteinInt) :
    eisHom W hW z ^ q = eisHom W hW z := by
  rw [eisHom_pow, eis_W_pow_one W hW hq, eisHom_apply]

lemma eisHom_pow_two (hq : q % 3 = 2) (z : EisensteinInt) :
    eisHom W hW z ^ q = eisHom W hW z.conj := by
  rw [eisHom_pow, eis_W_pow_two W hW hq, eisHom_conj]
  ring

lemma eisHom_pow_sub_one (hq : q % 3 = 1) {z : EisensteinInt} (hz : eisHom W hW z ≠ 0) :
    eisHom W hW z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact eisHom_pow_one W hW hq z

lemma eisHom_pow_sq_sub_one (hq : q % 3 = 2) {z : EisensteinInt} (hz : eisHom W hW z ≠ 0) :
    eisHom W hW z ^ ((q - 1) * ((q + 1) / 3) * 3) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, eis_exp_two hq, pow_mul, eisHom_pow_two W hW hq,
    eisHom_pow_two W hW hq, conj_conj]

omit [Fact q.Prime] in
lemma eisLam_periodic (u v k : ℤ) :
    eisLam q W hW ⟨u + q * k, v⟩ = eisLam q W hW ⟨u, v⟩ ∧
      eisLam q W hW ⟨u, v + q * k⟩ = eisLam q W hW ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply eisLam_congr W hW
    · rw [eisHom_apply, eisHom_apply]; push_cast; rw [hq0]; ring
    · rw [eisHom_conj, eisHom_conj]; push_cast; rw [hq0]; ring
  · apply eisLam_congr W hW
    · rw [eisHom_apply, eisHom_apply]; push_cast; rw [hq0]; ring
    · rw [eisHom_conj, eisHom_conj]; push_cast; rw [hq0]; ring

lemma eisLam_intCast (hq3 : q ≠ 3) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    eisLam q W hW (n : EisensteinInt) = 1 := by
  unfold eisLam
  rw [conj_intCast, eisHom_intCast]
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq, ← pow_succ, ← pow_mul]
    have e : (2 + 1) * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact eis_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, eis_intCast_pow_sub_one hn, one_pow]

lemma eisLam_root (hq3 : q ≠ 3) (α : EisensteinInt) :
    eisLam q W hW α = 0 ∨ eisLam q W hW α ^ 3 = 1 := by
  have hq2 := (Fact.out : q.Prime).two_le
  unfold eisLam
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by omega
    by_cases hT : eisHom W hW α = 0
    · left; rw [hT, mul_zero, zero_pow hm]
    by_cases hT' : eisHom W hW α.conj = 0
    · left; rw [hT', zero_pow (by norm_num), zero_mul, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 3 * 3 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 2 (q - 1), pow_mul,
      eisHom_pow_sub_one W hW hq hT', eisHom_pow_sub_one W hW hq hT, one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 :=
      (Nat.mul_pos (by omega) (by omega)).ne'
    by_cases hT : eisHom W hW α = 0
    · left; rw [hT, zero_pow hm]
    right
    rw [← pow_mul]
    exact eisHom_pow_sq_sub_one W hW hq hT

lemma eisLam_conj_mul (hq3 : q ≠ 3) {α : EisensteinInt} (hα : ¬ (q : ℤ) ∣ α.norm) :
    eisLam q W hW α.conj * eisLam q W hW α = 1 := by
  have hN := eisHom_mul_conj W hW α
  unfold eisLam
  rw [conj_conj]
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : eisHom W hW α ^ 2 * eisHom W hW α.conj *
        (eisHom W hW α.conj ^ 2 * eisHom W hW α) =
        (eisHom W hW α * eisHom W hW α.conj) ^ 3 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 3 * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact eis_intCast_pow_sub_one hα
  · simp only [if_neg (by omega : ¬ q % 3 = 1)]
    rw [← mul_pow, mul_comm (eisHom W hW α.conj), hN, pow_mul, eis_intCast_pow_sub_one hα,
      one_pow]

lemma eisLam_eq_zero (hq3 : q ≠ 3) {α : EisensteinInt} (hα : (q : ℤ) ∣ α.norm) :
    eisLam q W hW α = 0 := by
  have hq2 := (Fact.out : q.Prime).two_le
  have hN := eisHom_mul_conj W hW α
  rw [(CharP.intCast_eq_zero_iff K q α.norm).mpr hα] at hN
  unfold eisLam
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by omega
    have e : eisHom W hW α.conj ^ 2 * eisHom W hW α =
        eisHom W hW α.conj * (eisHom W hW α * eisHom W hW α.conj) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
    have hT : eisHom W hW α = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · exact h
      · have h2 := eisHom_pow_two W hW hq α.conj
        rw [conj_conj, h, zero_pow (by omega)] at h2
        exact h2.symm
    rw [hT, zero_pow hm]

end QSide

/- ### 6. Cubic Reciprocity Law for Primes `q ≠ 3` (`eisEpsQ`, `eisCubGood_prime`) -/

lemma eis_neg_pow_one {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] (hq : q % 3 = 1)
    (x : K) : (-x) ^ ((q - 1) / 3) = x ^ ((q - 1) / 3) := by
  have hprime : q.Prime := Fact.out
  have hodd : q % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
  have heven : Even ((q - 1) / 3) := ⟨(q - 1) / 6, by omega⟩
  exact heven.neg_pow x

lemma eis_neg_pow_two {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] [CharP K q]
    (hq : q % 3 = 2) (x : K) : (-x) ^ ((q + 1) / 3) = x ^ ((q + 1) / 3) := by
  have hprime : q.Prime := Fact.out
  rcases hprime.eq_two_or_odd with rfl | hodd
  · have h20 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    have hneg : -x = x := by linear_combination -x * h20
    rw [hneg]
  · have heven : Even ((q + 1) / 3) := ⟨(q + 1) / 6, by omega⟩
    exact heven.neg_pow x

theorem eis_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hq3 : q ≠ 3)
    (hpq : p ≠ q) {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    (ζ : ZMod p) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {K : Type*} [Field K] [CharP K q] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    eisHom W hW (chi3F p ζ ((q : ℕ) : ZMod p)) = eisLam q W hW ⟨A, C⟩ := by
  have h3K : (3 : K) ≠ 0 := eis_three_ne_zero hq3
  let χK : MulChar (ZMod p) K := (eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom W hW)
  have hχ3 : χK ^ 3 = 1 := by
    dsimp [χK]
    rw [MulChar.ringHomComp_pow, eisChi_pow_three p hp ζ hζ1 hζ, MulChar.ringHomComp_one]
  have hχ2 : χK ^ 2 ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := chi3F_zeta hp hζ1 hζ
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, chi3F_zero] at hu; exact absurd hu (by decide)
    have h1 : (χK ^ 2) u = 1 := by
      rw [h]; exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hu0)
    rw [MulChar.pow_apply' _ two_ne_zero] at h1
    dsimp [χK] at h1
    rw [MulChar.ringHomComp_apply] at h1
    change (eisHom W hW (chi3F p ζ u)) ^ 2 = 1 at h1
    rw [hu, eisHom_apply] at h1
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h1
    exact eis_W_sq_ne_one hW h3K h1
  have hJ : jacobiSum χK χK = -eisHom W hW ⟨A, C⟩ := by
    dsimp [χK]
    rw [jacobiSum_ringHomComp, jacobiSum_eisChi_eq p hp ζ hζ1 hζ,
      ← neg_jacobi3_eq_of_mem_eisSet p hp hmem hζ1 hζ hACζ, map_neg, neg_neg]
  have hpK : (p : K) = eisHom W hW ⟨A, C⟩ * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj := by
    rw [eisHom_mul_conj, (eis_mem_set.mp hmem).1, Int.cast_natCast]
  have hp0K : (p : K) ≠ 0 := eis_natCast_ne_zero hpq
  have hpq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp
      (Int.natCast_dvd_natCast.mp hd)).symm
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · have hg := eis_gauss_one hpq hq χK hχ3 hχ2 ψ hψ
    rw [hJ, neg_neg] at hg
    have hsign : (-(p : K) * eisHom W hW ⟨A, C⟩) ^ ((q - 1) / 3) =
        (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ ((q - 1) / 3) := by
      have e1 : -(p : K) * eisHom W hW ⟨A, C⟩ = -((p : K) * eisHom W hW ⟨A, C⟩) := by ring
      rw [e1, eis_neg_pow_one hq, hpK]
      congr 1; ring
    rw [hsign] at hg
    have hprod : (eisHom W hW (⟨A, C⟩ : EisensteinInt).conj ^ 2 * eisHom W hW ⟨A, C⟩) ^
          ((q - 1) / 3) *
        (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ ((q - 1) / 3) =
        1 := by
      rw [← mul_pow]
      have e : eisHom W hW (⟨A, C⟩ : EisensteinInt).conj ^ 2 * eisHom W hW ⟨A, C⟩ *
          (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) =
          (eisHom W hW ⟨A, C⟩ * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ 3 := by ring
      rw [e, ← hpK, ← pow_mul]
      have e2 : 3 * ((q - 1) / 3) = q - 1 := by omega
      rw [e2]
      exact_mod_cast eis_intCast_pow_sub_one (K := K) hpq_ndvd
    have hX0 : (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^
        ((q - 1) / 3) ≠ 0 := right_ne_zero_of_mul_eq_one hg
    unfold eisLam
    rw [if_pos hq]
    apply mul_right_cancel₀ hX0
    exact hg.trans hprod.symm
  · have hg := eis_gauss_two hpq hq χK hχ3 hχ2 ψ hψ
    rw [hJ] at hg
    have hsign : ((p : K) * -eisHom W hW ⟨A, C⟩) ^ ((q + 1) / 3) =
        ((p : K) * eisHom W hW ⟨A, C⟩) ^ ((q + 1) / 3) := by
      have e1 : (p : K) * -eisHom W hW ⟨A, C⟩ = -((p : K) * eisHom W hW ⟨A, C⟩) := by ring
      rw [e1, eis_neg_pow_two hq]
    rw [hsign, hpK] at hg
    have hTq := eisHom_pow_two W hW hq ⟨A, C⟩
    rw [← hTq] at hg
    have hT0 : eisHom W hW ⟨A, C⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpK
      exact hp0K hpK
    have eL : (eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩) ^
          ((q + 1) / 3) =
        eisHom W hW ⟨A, C⟩ ^ ((q - 1) * ((q + 1) / 3)) * eisHom W hW ⟨A, C⟩ ^ (q + 1) := by
      have e1 : eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩ =
          eisHom W hW ⟨A, C⟩ ^ (q + 2) := by
        calc eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩
            = eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩ ^ 2 := by ring
          _ = eisHom W hW ⟨A, C⟩ ^ (q + 2) := (pow_add _ q 2).symm
      rw [e1, ← pow_mul, ← pow_add]
      congr 1
      have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
      have hm : 3 * ((q + 1) / 3) = q + 1 := by omega
      have e2 : q + 2 = (q - 1) + 3 := by omega
      rw [e2, add_mul, hm]
    have eR : eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q =
        eisHom W hW ⟨A, C⟩ ^ (q + 1) := by
      rw [mul_comm, ← pow_succ]
    rw [eL, eR] at hg
    unfold eisLam
    rw [if_neg (by omega)]
    apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT0)
    exact hg.symm

lemma eis_exists_W (q : ℕ) [Fact q.Prime] :
    ∃ W : AlgebraicClosure (ZMod q), W ^ 2 + W + 1 = 0 := by
  let P : (AlgebraicClosure (ZMod q))[X] := X ^ 2 + X + 1
  have hdeg2 : P.degree = 2 := by
    dsimp [P]
    compute_degree!
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_root P (by rw [hdeg2]; decide)
  exact ⟨W, by simpa [P, Polynomial.IsRoot] using hW⟩

noncomputable def eisW (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (eis_exists_W q)

lemma eisW_spec (q : ℕ) [Fact q.Prime] : eisW q ^ 2 + eisW q + 1 = 0 :=
  Classical.choose_spec (eis_exists_W q)

lemma eis_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  have : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩

noncomputable def eisEpsQ (q : ℕ) [Fact q.Prime] (α : EisensteinInt) : EisensteinInt :=
  eisLift (eisW q) (eisLam q (eisW q) (eisW_spec q) α)

theorem eisEpsQ_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hq3 : q ≠ 3)
    (hpq : p ≠ q) {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    (ζ : ZMod p) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    eisEpsQ q ⟨A, C⟩ = chi3F p ζ ((q : ℕ) : ZMod p) := by
  have hW := eisW_spec q
  have h3 := eis_three_ne_zero (K := AlgebraicClosure (ZMod q)) hq3
  obtain ⟨ψ, hψ⟩ := eis_exists_primitiveChar p q hpq
  have hrec := eis_recip_K p q hp hq3 hpq hmem ζ hζ1 hζ hACζ (eisW q) hW ψ hψ
  unfold eisEpsQ
  rw [← hrec]
  exact eisLift_hom hW h3 (chi3F_cases p ζ _)

/-- Structure of a cubic Hecke character attached to `D : ℤ` on primary Eisenstein integers. -/
structure eisCubGood (D : ℤ) (ε : EisensteinInt → EisensteinInt) : Prop where
  one : ε 1 = 1
  mul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
    ε (α * β) = ε α * ε β
  conj : ∀ α : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → ε α.conj = (ε α).conj
  inert : ∀ p : ℕ, p.Prime → p % 3 = 2 →
    ((p : ℤ) ∣ D → ε (-(p : EisensteinInt)) = 0) ∧
    (¬ (p : ℤ) ∣ D → ε (-(p : EisensteinInt)) = 1)
  split : ∀ p : ℕ, [Fact p.Prime] → p % 3 = 1 → ∀ A C : ℤ,
    (⟨A, C⟩ : EisensteinInt) ∈ eisSet p →
    ∀ ζ : ZMod p, ζ ≠ 1 → ζ ^ 2 + ζ + 1 = 0 → (A : ZMod p) + (C : ZMod p) * ζ = 0 →
    ((p : ℤ) ∣ D → ε ⟨A, C⟩ = 0) ∧
    (¬ (p : ℤ) ∣ D → ε ⟨A, C⟩ = chi3F p ζ (D : ZMod p))

lemma eis_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by exact_mod_cast h)))

theorem eisCubGood_one : eisCubGood 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ conj_one.symm,
    fun p hp _ ↦ ⟨fun h ↦ absurd h (eis_not_dvd_one hp), fun _ ↦ rfl⟩,
    fun p _ _ A C _ ζ _ _ _ ↦ ⟨fun h ↦ absurd h (eis_not_dvd_one (Fact.out : p.Prime)),
      fun _ ↦ ?_⟩⟩
  rw [Int.cast_one, chi3F_one]

theorem eisCubGood_neg_one : eisCubGood (-1) (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ conj_one.symm,
    fun p hp _ ↦ ⟨fun h ↦ absurd (dvd_neg.mp h) (eis_not_dvd_one hp), fun _ ↦ rfl⟩,
    fun p _ hp1 A C _ ζ _ _ _ ↦ ⟨fun h ↦ absurd (dvd_neg.mp h)
      (eis_not_dvd_one (Fact.out : p.Prime)), fun _ ↦ ?_⟩⟩
  rw [Int.cast_neg, Int.cast_one, eisChi_neg_one p hp1 ζ]

theorem eisCubGood_mul {D₁ D₂ : ℤ} {ε₁ ε₂ : EisensteinInt → EisensteinInt}
    (h₁ : eisCubGood D₁ ε₁) (h₂ : eisCubGood D₂ ε₂) :
    eisCubGood (D₁ * D₂) (fun α ↦ ε₁ α * ε₂ α) := by
  refine ⟨by show ε₁ 1 * ε₂ 1 = 1; rw [h₁.one, h₂.one, one_mul],
    fun α β ha hb hc hd ↦ by
      show ε₁ (α * β) * ε₂ (α * β) = ε₁ α * ε₂ α * (ε₁ β * ε₂ β)
      rw [h₁.mul α β ha hb hc hd, h₂.mul α β ha hb hc hd]; ring,
    fun α ha hb ↦ by
      show ε₁ α.conj * ε₂ α.conj = (ε₁ α * ε₂ α).conj
      rw [h₁.conj α ha hb, h₂.conj α ha hb, conj_mul],
    fun p hp h2 ↦ ?_,
    fun p _ h1 A C hmem ζ hζ1 hζ hACζ ↦ ?_⟩
  · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
    · show ε₁ _ * ε₂ _ = 0
      rcases hpZ.dvd_or_dvd hdvd with hd | hd
      · rw [(h₁.inert p hp h2).1 hd, zero_mul]
      · rw [(h₂.inert p hp h2).1 hd, mul_zero]
    · show ε₁ _ * ε₂ _ = 1
      rw [(h₁.inert p hp h2).2 (fun hd ↦ hdvd (Dvd.dvd.mul_right hd D₂)),
        (h₂.inert p hp h2).2 (fun hd ↦ hdvd (Dvd.dvd.mul_left hd D₁)), one_mul]
  · have hp : p.Prime := Fact.out
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
    · show ε₁ _ * ε₂ _ = 0
      rcases hpZ.dvd_or_dvd hdvd with hd | hd
      · rw [(h₁.split p h1 A C hmem ζ hζ1 hζ hACζ).1 hd, zero_mul]
      · rw [(h₂.split p h1 A C hmem ζ hζ1 hζ hACζ).1 hd, mul_zero]
    · show ε₁ _ * ε₂ _ = _
      rw [(h₁.split p h1 A C hmem ζ hζ1 hζ hACζ).2 (fun hd ↦ hdvd (Dvd.dvd.mul_right hd D₂)),
        (h₂.split p h1 A C hmem ζ hζ1 hζ hACζ).2 (fun hd ↦ hdvd (Dvd.dvd.mul_left hd D₁)),
        Int.cast_mul, chi3F_mul h1 hζ1 hζ]

theorem eisCubGood_prime (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) :
    eisCubGood (q : ℤ) (eisEpsQ q) := by
  have hq : q.Prime := Fact.out
  have hW := eisW_spec q
  have h3 := eis_three_ne_zero (K := AlgebraicClosure (ZMod q)) hq3
  have hdvd : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ (q : ℤ) ↔ p = q) := fun p hp ↦ by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  have hndvd : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (q : ℤ) ∣ (p : ℤ) := fun p hp hpq h ↦
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eisEpsQ; rw [eisLam_one, eisLift_one]
  · intro α β _ _ _ _
    unfold eisEpsQ
    rw [eisLam_mul]
    exact eisLift_mul hW h3 (eisIsRoot_of hW (eisLam_root _ hW hq3 α))
      (eisIsRoot_of hW (eisLam_root _ hW hq3 β))
  · intro α _ _
    unfold eisEpsQ
    by_cases hα : (q : ℤ) ∣ α.norm
    · rw [eisLam_eq_zero _ hW hq3 hα,
        eisLam_eq_zero _ hW hq3 (α := α.conj) (by rwa [norm_conj]),
        eisLift_zero hW, conj_zero]
    · have h1 := eisLam_conj_mul _ hW hq3 hα
      have ha : eisLam q (eisW q) hW α ^ 3 = 1 :=
        (eisLam_root _ hW hq3 α).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1; exact zero_ne_one h1)
      have hb : eisLam q (eisW q) hW α.conj ^ 3 = 1 :=
        (eisLam_root _ hW hq3 α.conj).resolve_left (fun h0 ↦ by
          rw [h0, zero_mul] at h1; exact zero_ne_one h1)
      exact eisLift_conj_of_mul_eq_one hW h3 hb ha h1
  · intro p hp _
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold eisEpsQ
      rw [eisLam_eq_zero _ hW hq3 (α := -(p : EisensteinInt)) (by
        rw [norm_neg, norm_natCast, hpq]; exact ⟨q, rfl⟩), eisLift_zero hW]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      have e : -(p : EisensteinInt) = ((-(p : ℤ) : ℤ) : EisensteinInt) := by refine EisensteinInt.ext ?_ ?_ <;> simp
      unfold eisEpsQ
      rw [e, eisLam_intCast _ hW hq3 (n := -(p : ℤ)) (by
        rw [dvd_neg]; exact hndvd p hp hpq), eisLift_one]
  · intro p _ h1 A C hmem ζ hζ1 hζ hACζ
    have hp : p.Prime := Fact.out
    have hnorm : (⟨A, C⟩ : EisensteinInt).norm = p := (eis_mem_set.mp hmem).1
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold eisEpsQ
      rw [eisLam_eq_zero _ hW hq3 (α := ⟨A, C⟩) (by rw [hnorm, hpq]), eisLift_zero hW]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      rw [Int.cast_natCast]
      exact eisEpsQ_eq p q h1 hq3 hpq hmem ζ hζ1 hζ hACζ

/- ### 7. Cubic Supplement `(3 / π)₃ = ω^(C / 3)` via Jacobi–Williams Congruence -/

lemma eisEpsQ_of_dvd_a (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) {A n : ℤ}
    (hqA : (q : ℤ) ∣ A) (hqn : ¬ (q : ℤ) ∣ n) :
    eisEpsQ q ⟨A, 3 * n⟩ = eisUnit3 (((q : ℤ) ^ 2 - 1) / 3) := by
  have hq : q.Prime := Fact.out
  have hW := eisW_spec q
  have h3 := eis_three_ne_zero (K := AlgebraicClosure (ZMod q)) hq3
  have hW3 := eis_W_pow_three hW
  have hAK : ((A : ℤ) : AlgebraicClosure (ZMod q)) = 0 :=
    (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q A).mpr hqA
  have h3n_ndvd : ¬ (q : ℤ) ∣ 3 * n := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd with hq3' | hqn'
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        (Int.natCast_dvd_natCast.mp hq3'))
    · exact hqn hqn'
  have h3n_pow : (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) ^ (q - 1) = 1 :=
    eis_intCast_pow_sub_one h3n_ndvd
  have hhom1 : eisHom (eisW q) hW ⟨A, 3 * n⟩ =
      (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q := by
    rw [eisHom_apply, hAK, zero_add]
  have hhom2 : eisHom (eisW q) hW (⟨A, 3 * n⟩ : EisensteinInt).conj =
      (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q ^ 2 := by
    rw [eisHom_conj, hAK, zero_sub]
    linear_combination -(((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * hW
  have hW_pow_mod : ∀ e : ℕ, eisW q ^ e = eisHom (eisW q) hW (eisUnit3 (e : ℤ)) := by
    intro e
    rw [eisHom_unit3]
    have he : e = 3 * (e / 3) + e % 3 := (Nat.div_add_mod e 3).symm
    conv_lhs => rw [he]
    rw [pow_add, pow_mul, hW3, one_pow, one_mul]
    congr 1
  unfold eisEpsQ
  have hlam : eisLam q (eisW q) hW ⟨A, 3 * n⟩ =
      eisHom (eisW q) hW (eisUnit3 (((q : ℤ) ^ 2 - 1) / 3)) := by
    unfold eisLam
    rcases eis_mod_three hq hq3 with hq1 | hq2
    · rw [if_pos hq1, hhom1, hhom2]
      have e1 : ((((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q ^ 2) ^ 2 *
          ((((3 * n : ℤ) : AlgebraicClosure (ZMod q))) * eisW q) =
          (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) ^ 3 * (eisW q ^ 3 * eisW q ^ 2) := by ring
      rw [e1, hW3, one_mul, mul_pow, ← pow_mul, ← pow_mul]
      have e2 : 3 * ((q - 1) / 3) = q - 1 := by omega
      rw [e2, h3n_pow, one_mul, hW_pow_mod]
      congr 1
      apply eisUnit3_congr
      obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
      have eq1 : ((2 * ((3 * k + 1 - 1) / 3) : ℕ) : ℤ) = 2 * (k : ℤ) := by
        have : (3 * k + 1 - 1) / 3 = k := by omega
        rw [this]; push_cast; ring
      have eq2 : (((3 * k + 1 : ℕ) : ℤ) ^ 2 - 1) / 3 = 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
        push_cast
        have : (3 * (k : ℤ) + 1) ^ 2 - 1 = 3 * (3 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [eq1, eq2]
      have : (3 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) = 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := rfl
      have h3k2 : (3 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) % 3 = (2 * (k : ℤ)) % 3 := by
        have e : 3 * (k : ℤ) ^ 2 + 2 * (k : ℤ) = 2 * (k : ℤ) + 3 * ((k : ℤ) ^ 2) := by ring
        rw [e, Int.add_mul_emod_self_left]
      exact h3k2.symm
    · rw [if_neg (by omega), hhom1, mul_pow, pow_mul, h3n_pow, one_pow, one_mul, hW_pow_mod]
      congr 1
      apply eisUnit3_congr
      obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
      have eq1 : (((3 * k + 2 - 1) * ((3 * k + 2 + 1) / 3) : ℕ) : ℤ) =
          (3 * (k : ℤ) + 1) * ((k : ℤ) + 1) := by
        have d1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
        have d2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
        rw [d1, d2]; push_cast; ring
      have eq2 : (((3 * k + 2 : ℕ) : ℤ) ^ 2 - 1) / 3 = (3 * (k : ℤ) + 1) * ((k : ℤ) + 1) := by
        push_cast
        have : (3 * (k : ℤ) + 2) ^ 2 - 1 = 3 * ((3 * (k : ℤ) + 1) * ((k : ℤ) + 1)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [eq1, eq2]
  rw [hlam]
  exact eisLift_hom hW h3 (by
    rcases eisUnit3_cases (((q : ℤ) ^ 2 - 1) / 3) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))

lemma eisEpsQ_of_dvd_b (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) {A n : ℤ}
    (hqA : ¬ (q : ℤ) ∣ A) (hqn : (q : ℤ) ∣ n) :
    eisEpsQ q ⟨A, 3 * n⟩ = 1 := by
  have hW := eisW_spec q
  have h3nK : (((3 * n : ℤ) : AlgebraicClosure (ZMod q))) = 0 :=
    (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q (3 * n)).mpr (dvd_mul_of_dvd_right hqn 3)
  have hcongr : eisLam q (eisW q) hW ⟨A, 3 * n⟩ = eisLam q (eisW q) hW (A : EisensteinInt) := by
    apply eisLam_congr (eisW q) hW
    · rw [eisHom_apply, eisHom_intCast, h3nK, zero_mul, add_zero]
    · rw [eisHom_conj, conj_intCast, eisHom_intCast, h3nK]; ring
  unfold eisEpsQ
  rw [hcongr, eisLam_intCast _ hW hq3 hqA, eisLift_one]

noncomputable def eisProdCoprime3 (k : ℕ) (α : EisensteinInt) : EisensteinInt :=
  k.factorization.prod fun q e ↦ (if h : q.Prime then @eisEpsQ q ⟨h⟩ α else 1) ^ e

lemma eisProdCoprime3_one (α : EisensteinInt) : eisProdCoprime3 1 α = 1 := by
  unfold eisProdCoprime3
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma eisProdCoprime3_prime_mul {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0) (α : EisensteinInt) :
    eisProdCoprime3 (q * k) α = @eisEpsQ q ⟨hq⟩ α * eisProdCoprime3 k α := by
  unfold eisProdCoprime3
  have h1 : (Finsupp.single q 1 + k.factorization).prod
        (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) =
      (Finsupp.single q 1).prod (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) *
        k.factorization.prod (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single q 1).prod
      (fun r e ↦ (if h : r.Prime then @eisEpsQ r ⟨h⟩ α else 1) ^ e) =
      (if h : q.Prime then @eisEpsQ q ⟨h⟩ α else 1) ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hq.ne_zero hk, hq.factorization, h1, h2, dif_pos hq, pow_one]

lemma eisProdCoprime3_mul_primary {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k)
    {α β : EisensteinInt} (ha : α.a % 3 = 1) (hb : α.b % 3 = 0)
    (hc : β.a % 3 = 1) (hd : β.b % 3 = 0) :
    eisProdCoprime3 k (α * β) = eisProdCoprime3 k α * eisProdCoprime3 k β := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => simp [eisProdCoprime3_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisProdCoprime3_prime_mul hq hm0,
      eisProdCoprime3_prime_mul hq hm0, (eisCubGood_prime q hq3).mul α β ha hb hc hd,
      ih hm0 hm3]
    ring

lemma eisProdCoprime3_eq_chi3F {p : ℕ} [Fact p.Prime] (hp1 : p % 3 = 1)
    {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k) (hpk : ¬ p ∣ k) :
    eisProdCoprime3 k ⟨A, C⟩ = chi3F p ζ ((k : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => rw [eisProdCoprime3_one, Nat.cast_one, chi3F_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have hpq : p ≠ q := fun hpq ↦ hpk (hpq ▸ dvd_mul_right p m)
    have hpm : ¬ p ∣ m := fun hdvd ↦ hpk (dvd_mul_of_dvd_right hdvd q)
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisEpsQ_eq p q hp1 hq3 hpq hmem ζ hζ1 hζ hACζ,
      ih hm0 hm3 hpm, Nat.cast_mul, chi3F_mul hp1 hζ1 hζ]

lemma sq_sub_one_div_three_mul {x y : ℤ} (hx : ¬ (3 : ℤ) ∣ x) (hy : ¬ (3 : ℤ) ∣ y) :
    (((x * y) ^ 2 - 1) / 3) % 3 = ((x ^ 2 - 1) / 3 + (y ^ 2 - 1) / 3) % 3 := by
  have hx2 : x ^ 2 % 3 = 1 := by
    have : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  have hy2 : y ^ 2 % 3 = 1 := by
    have : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  obtain ⟨a, ha⟩ : ∃ a, x ^ 2 = 3 * a + 1 := ⟨(x ^ 2 - 1) / 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, y ^ 2 = 3 * b + 1 := ⟨(y ^ 2 - 1) / 3, by omega⟩
  have e1 : (x ^ 2 - 1) / 3 = a := by omega
  have e2 : (y ^ 2 - 1) / 3 = b := by omega
  have e3 : ((x * y) ^ 2 - 1) / 3 = (a + b) + 3 * (a * b) := by
    have : (x * y) ^ 2 - 1 = 3 * ((a + b) + 3 * (a * b)) := by
      calc (x * y) ^ 2 - 1 = x ^ 2 * y ^ 2 - 1 := by ring
        _ = (3 * a + 1) * (3 * b + 1) - 1 := by rw [ha, hb]
        _ = 3 * ((a + b) + 3 * (a * b)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [e1, e2, e3, Int.add_mul_emod_self_left]

lemma eisProdCoprime3_of_dvd_a {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k) {A n : ℤ}
    (hkA : (k : ℤ) ∣ A) (hcop : IsCoprime (k : ℤ) n) :
    eisProdCoprime3 k ⟨A, 3 * n⟩ = eisUnit3 (((k : ℤ) ^ 2 - 1) / 3) := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => simp [eisProdCoprime3_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have hq3_ndvd : ¬ 3 ∣ q := fun hdvd ↦ hq3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdvd).symm
    have hqA : (q : ℤ) ∣ A := (Int.natCast_dvd_natCast.mpr (dvd_mul_right q m)).trans hkA
    have hmA : (m : ℤ) ∣ A := (Int.natCast_dvd_natCast.mpr (dvd_mul_left m q)).trans hkA
    have hcop' : IsCoprime ((q : ℤ) * (m : ℤ)) n := by rwa [Nat.cast_mul] at hcop
    have hqn : ¬ (q : ℤ) ∣ n := fun hd ↦ by
      have hu : IsUnit (q : ℤ) := hcop'.of_mul_left_left.isUnit_of_dvd' dvd_rfl hd
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisEpsQ_of_dvd_a q hq3 hqA hqn,
      ih hm0 hm3 hmA hcop'.of_mul_left_right, ← eisUnit3_add]
    apply eisUnit3_congr
    rw [Nat.cast_mul]
    exact (sq_sub_one_div_three_mul
      (Int.natCast_dvd_natCast.not.mpr hq3_ndvd)
      (Int.natCast_dvd_natCast.not.mpr hm3)).symm

lemma eisProdCoprime3_of_dvd_b {k : ℕ} (hk0 : k ≠ 0) (hk3 : ¬ 3 ∣ k) {A n : ℤ}
    (hcop : IsCoprime A (k : ℤ)) (hkn : (k : ℤ) ∣ n) :
    eisProdCoprime3 k ⟨A, 3 * n⟩ = 1 := by
  induction k using induction_on_primes with
  | zero => exact absurd rfl hk0
  | one => simp [eisProdCoprime3_one]
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0, mul_zero])
    have hq3 : q ≠ 3 := fun hq3 ↦ hk3 (hq3 ▸ dvd_mul_right 3 m)
    have hm3 : ¬ 3 ∣ m := fun hdvd ↦ hk3 (dvd_mul_of_dvd_right hdvd q)
    have hcop' : IsCoprime A ((q : ℤ) * (m : ℤ)) := by rwa [Nat.cast_mul] at hcop
    have hqA : ¬ (q : ℤ) ∣ A := fun hd ↦ by
      have hu : IsUnit (q : ℤ) := hcop'.of_mul_right_left.isUnit_of_dvd' hd dvd_rfl
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hqn : (q : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr (dvd_mul_right q m)).trans hkn
    have hmn : (m : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr (dvd_mul_left m q)).trans hkn
    have : Fact q.Prime := ⟨hq⟩
    rw [eisProdCoprime3_prime_mul hq hm0, eisEpsQ_of_dvd_b q hq3 hqA hqn,
      ih hm0 hm3 hcop'.of_mul_right_right hmn, one_mul]

/-- The cubic supplement character of `3` on primary `α = A + C ω`: `ω ^ (C / 3)`. -/
def eisEpsThree (α : EisensteinInt) : EisensteinInt := eisUnit3 (α.b / 3)

lemma chi3F_intCast_eq_natAbs (p : ℕ) [Fact p.Prime] (hp1 : p % 3 = 1) {ζ : ZMod p}
    (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) (z : ℤ) :
    chi3F p ζ (z : ZMod p) = chi3F p ζ ((z.natAbs : ℕ) : ZMod p) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, chi3F_neg p hp1 hζ1 hζ]

/-- **Jacobi–Williams Cubic Supplement Theorem**: for any prime `p ≡ 1 (mod 3)` and
`⟨A, C⟩ ∈ eisSet p` with `A + C ζ = 0` in `ZMod p`, `chi3F p ζ 3 = ω ^ (C / 3)`. -/
theorem chi3F_three_eq_eisEpsThree (p : ℕ) [Fact p.Prime] (hp1 : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    chi3F p ζ 3 = eisEpsThree ⟨A, C⟩ := by
  have hp : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp7 := eis_seven_le_of_mod_three_one p hp1
  obtain ⟨hnorm0, hA3, hC3⟩ := eis_mem_set.mp hmem
  unfold EisensteinInt.norm at hnorm0
  simp only at hnorm0 hA3 hC3
  have hnorm : A ^ 2 - A * C + C ^ 2 = (p : ℤ) := hnorm0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, A = 3 * m + 1 := ⟨A / 3, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, C = 3 * n := ⟨C / 3, by omega⟩
  have hn_div : C / 3 = n := by rw [hn]; omega
  unfold eisEpsThree
  simp only [hn_div]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hn, mul_zero] at hnorm
    have hsq : A * A = (p : ℤ) := by linarith
    exact hpZ.not_isSquare ⟨A, hsq.symm⟩
  have hp_div_mod : (((p - 1) / 3 : ℕ) : ℤ) % 3 = (2 * m - n) % 3 := by
    set K : ℤ := m ^ 2 - m * n + n ^ 2
    have hp_eq : (p : ℤ) - 1 = 3 * (2 * m - n + 3 * K) := by
      have h1 : (3 * m + 1) ^ 2 - (3 * m + 1) * (3 * n) + (3 * n) ^ 2 = (p : ℤ) := by
        rw [← hm, ← hn]; exact hnorm
      dsimp [K]; linarith
    have hdiv : (((p - 1) / 3 : ℕ) : ℤ) = 2 * m - n + 3 * K := by omega
    rw [hdiv]
    omega
  have hζ_val : chi3F p ζ ζ = eisUnit3 (2 * m - n) := by
    rw [chi3F_zeta_eq_unit3 p hp1 hζ1 hζ]
    exact eisUnit3_congr hp_div_mod
  by_cases hn3 : ¬ (3 : ℤ) ∣ n
  · -- Case 1: `3 ∤ n` — direct congruence `3 * n * ζ = -A` in `ZMod p`
    have hA0 : A ≠ 0 := by omega
    have hcopAn : IsCoprime A n := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqA : (q : ℤ) ∣ A := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left A n)
      have hqn : (q : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right A n)
      obtain ⟨a₀, ha₀⟩ := hqA
      obtain ⟨n₀, hn₀⟩ := hqn
      have hq2p : (q : ℤ) ^ 2 ∣ (p : ℤ) :=
        ⟨a₀ ^ 2 - 3 * a₀ * n₀ + 9 * n₀ ^ 2, by rw [← hnorm, hn, ha₀, hn₀]; ring⟩
      have hqp : q ∣ p := Int.natCast_dvd_natCast.mp ((dvd_pow_self (q : ℤ) (by norm_num)).trans hq2p)
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      rw [hqeq] at hq2p
      have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp (by exact_mod_cast hq2p))
      nlinarith
    obtain ⟨hAZ0, hCZ0⟩ := eis_ac_zmod_ne_zero p hp1 hmem
    have hpA : ¬ p ∣ A.natAbs := fun hd ↦ hAZ0
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr (Int.natCast_dvd.mpr hd))
    have hpn : ¬ p ∣ n.natAbs := fun hd ↦ by
      have hpn' : (p : ℤ) ∣ n := Int.natCast_dvd.mpr hd
      exact hCZ0 ((ZMod.intCast_zmod_eq_zero_iff_dvd C p).mpr (by rw [hn]; exact dvd_mul_of_dvd_right hpn' 3))
    have hkA0 : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA0
    have hkn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
    have hkA3 : ¬ 3 ∣ A.natAbs := fun hd ↦ by
      have : (3 : ℤ) ∣ A := Int.natCast_dvd.mpr hd
      omega
    have hkn3 : ¬ 3 ∣ n.natAbs := fun hd ↦ hn3 (Int.natCast_dvd.mpr hd)
    have hcopA_abs : IsCoprime (A.natAbs : ℤ) n := by
      rcases Int.natAbs_eq A with h | h
      · rwa [h] at hcopAn
      · rw [h] at hcopAn; exact (IsCoprime.neg_left_iff _ _).mp hcopAn
    have hcopn_abs : IsCoprime A (n.natAbs : ℤ) := by
      rcases Int.natAbs_eq n with h | h
      · rwa [h] at hcopAn
      · rw [h] at hcopAn; exact (IsCoprime.neg_right_iff _ _).mp hcopAn
    have hchiA : chi3F p ζ (A : ZMod p) = eisUnit3 (2 * m) := by
      rw [chi3F_intCast_eq_natAbs p hp1 hζ1 hζ A,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkA0 hkA3 hpA,
        hn, eisProdCoprime3_of_dvd_a hkA0 hkA3 (Int.natCast_dvd.mpr dvd_rfl) hcopA_abs]
      apply eisUnit3_congr
      have hsq : (A.natAbs : ℤ) ^ 2 = A ^ 2 := Int.natCast_natAbs A ▸ sq_abs A
      have hdiv : (A ^ 2 - 1) / 3 = 2 * m + 3 * m ^ 2 := by
        have : A ^ 2 - 1 = 3 * (2 * m + 3 * m ^ 2) := by rw [hm]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [hsq, hdiv, Int.add_mul_emod_self_left]
    have hchin : chi3F p ζ (n : ZMod p) = 1 := by
      rw [chi3F_intCast_eq_natAbs p hp1 hζ1 hζ n,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkn0 hkn3 hpn,
        hn, eisProdCoprime3_of_dvd_b hkn0 hkn3 hcopn_abs (Int.natCast_dvd.mpr dvd_rfl)]
    have hcong : (3 : ZMod p) * (n : ZMod p) * ζ = -(A : ZMod p) := by
      have hC_cast : (C : ZMod p) = 3 * (n : ZMod p) := by rw [hn]; push_cast; ring
      linear_combination hACζ - ζ * hC_cast
    have hmul_chi := congrArg (chi3F p ζ) hcong
    rw [chi3F_mul hp1 hζ1 hζ, chi3F_mul hp1 hζ1 hζ, chi3F_neg p hp1 hζ1 hζ,
      hchin, mul_one, hζ_val, hchiA] at hmul_chi
    calc chi3F p ζ 3
        = chi3F p ζ 3 * (eisUnit3 (2 * m - n) * (eisUnit3 (2 * m - n)).conj) := by
            rw [eisUnit3_mul_conj, mul_one]
      _ = (chi3F p ζ 3 * eisUnit3 (2 * m - n)) * (eisUnit3 (2 * m - n)).conj := by ring
      _ = eisUnit3 (2 * m) * eisUnit3 (-(2 * m - n)) := by rw [hmul_chi, eisUnit3_neg]
      _ = eisUnit3 (2 * m + -(2 * m - n)) := (eisUnit3_add _ _).symm
      _ = eisUnit3 n := eisUnit3_congr (by ring_nf)
  · -- Case 2: `3 ∣ n` — multiply `π` by `τ = ⟨1, 3⟩ ∈ eisSet 7` (`p ≥ 61 > 7`)
    push Not at hn3
    obtain ⟨k, hk⟩ := hn3
    have hk0 : k ≠ 0 := by rintro rfl; exact hn0 (by rw [hk, mul_zero])
    have hp_gt7 : 7 < p := by
      have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> nlinarith
      have h4 : 4 * (p : ℤ) = (2 * A - 9 * k) ^ 2 + 243 * k ^ 2 := by
        rw [← hnorm, hn, hk]; ring
      have : (243 : ℤ) ≤ 4 * (p : ℤ) := by nlinarith [sq_nonneg (2 * A - 9 * k)]
      omega
    have hp7_ne : p ≠ 7 := hp_gt7.ne'
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hτ_mem : (⟨1, 3⟩ : EisensteinInt) ∈ eisSet 7 := by
      rw [eis_mem_set]; decide +revert
    have hζ7_1 : (2 : ZMod 7) ≠ 1 := by decide +revert
    have hζ7_sq : (2 : ZMod 7) ^ 2 + (2 : ZMod 7) + 1 = 0 := by decide +revert
    have hτ_ζ7 : ((1 : ℤ) : ZMod 7) + ((3 : ℤ) : ZMod 7) * (2 : ZMod 7) = 0 := by decide +revert
    let A₁ : ℤ := A - 9 * n
    let n₁ : ℤ := A - 2 * n
    have hπ₁_eq : (⟨1, 3⟩ : EisensteinInt) * ⟨A, C⟩ = ⟨A₁, 3 * n₁⟩ := by
      refine EisensteinInt.ext ?_ ?_
      · simp [A₁, hn]; ring
      · simp [n₁, hn]; ring
    have hnorm₁ : A₁ ^ 2 - 3 * A₁ * n₁ + 9 * n₁ ^ 2 = 7 * (p : ℤ) := by
      have h1 := congrArg EisensteinInt.norm hπ₁_eq
      rw [EisensteinInt.norm_mul, (eis_mem_set.mp hτ_mem).1, (eis_mem_set.mp hmem).1] at h1
      unfold EisensteinInt.norm at h1
      push_cast at h1
      linear_combination -h1
    have hA₁_3 : A₁ % 3 = 1 := by dsimp [A₁]; omega
    have hn₁_3 : n₁ % 3 = 1 := by dsimp [n₁]; rw [hk]; omega
    have hA₁0 : A₁ ≠ 0 := by omega
    have hn₁0 : n₁ ≠ 0 := by omega
    have h7p_sqfree : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 2 ∣ 7 * (p : ℤ) := by
      intro q hq hq2
      have hq2_nat : q ^ 2 ∣ 7 * p := Int.natCast_dvd_natCast.mp (by exact_mod_cast hq2)
      have hqdvd : q ∣ 7 * p := (dvd_pow_self q (by norm_num)).trans hq2_nat
      rcases (Nat.Prime.dvd_mul hq).mp hqdvd with hq7 | hqp
      · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : Nat.Prime 7)).mp hq7
        rw [hqeq, sq] at hq2_nat
        have hp7_dvd : 7 ∣ p := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 7) hq2_nat
        exact hp7_ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime 7) hp).mp hp7_dvd).symm
      · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        rw [hqeq, sq, mul_comm 7 p] at hq2_nat
        have hp_dvd7 : p ∣ 7 := Nat.dvd_of_mul_dvd_mul_left hp.pos hq2_nat
        have hple7 : p ≤ 7 := Nat.le_of_dvd (by norm_num) hp_dvd7
        omega
    have hcop₁ : IsCoprime A₁ n₁ := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨a₀, ha₀⟩ := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left A₁ n₁)
      obtain ⟨b₀, hb₀⟩ := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right A₁ n₁)
      exact h7p_sqfree q hq ⟨a₀ ^ 2 - 3 * a₀ * b₀ + 9 * b₀ ^ 2, by rw [← hnorm₁, ha₀, hb₀]; ring⟩
    have h7_ndvd_A₁ : ¬ 7 ∣ A₁.natAbs := fun hd ↦ by
      obtain ⟨a₀, ha₀⟩ := Int.natCast_dvd.mpr hd
      have h7n₁ : (7 : ℤ) ∣ 9 * n₁ ^ 2 :=
        ⟨p - 7 * a₀ ^ 2 + 3 * a₀ * n₁, by
          rw [ha₀] at hnorm₁; push_cast at hnorm₁; linear_combination hnorm₁⟩
      have h7p' : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime 7)
      have h7n₁' : (7 : ℤ) ∣ n₁ := by
        rcases h7p'.dvd_or_dvd h7n₁ with h9 | hn2
        · exact absurd h9 (by decide)
        · exact h7p'.dvd_of_dvd_pow hn2
      have hu := hcop₁.isUnit_of_dvd' ⟨a₀, ha₀⟩ h7n₁'
      exact absurd hu (by decide)
    have h7_ndvd_n₁ : ¬ 7 ∣ n₁.natAbs := fun hd ↦ by
      obtain ⟨b₀, hb₀⟩ := Int.natCast_dvd.mpr hd
      have h7A₁ : (7 : ℤ) ∣ A₁ ^ 2 :=
        ⟨p + 3 * A₁ * b₀ - 63 * b₀ ^ 2, by
          rw [hb₀] at hnorm₁; push_cast at hnorm₁; linear_combination hnorm₁⟩
      have h7A₁' : (7 : ℤ) ∣ A₁ :=
        (Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime 7)).dvd_of_dvd_pow h7A₁
      have hu := hcop₁.isUnit_of_dvd' h7A₁' ⟨b₀, hb₀⟩
      exact absurd hu (by decide)
    have hp_ndvd_A₁ : ¬ p ∣ A₁.natAbs := fun hd ↦ by
      obtain ⟨a₀, ha₀⟩ := Int.natCast_dvd.mpr hd
      have hpn₁ : (p : ℤ) ∣ 9 * n₁ ^ 2 :=
        ⟨7 - (p : ℤ) * a₀ ^ 2 + 3 * a₀ * n₁, by
          rw [ha₀] at hnorm₁; linear_combination hnorm₁⟩
      have hpn₁' : (p : ℤ) ∣ n₁ := by
        rcases hpZ.dvd_or_dvd hpn₁ with h9 | hn2
        · have h9' : p ∣ 3 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h9)
          have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9')
          omega
        · exact hpZ.dvd_of_dvd_pow hn2
      have hu := hcop₁.isUnit_of_dvd' ⟨a₀, ha₀⟩ hpn₁'
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hp_ndvd_n₁ : ¬ p ∣ n₁.natAbs := fun hd ↦ by
      obtain ⟨b₀, hb₀⟩ := Int.natCast_dvd.mpr hd
      have hpA₁ : (p : ℤ) ∣ A₁ ^ 2 :=
        ⟨7 + 3 * A₁ * b₀ - 9 * (p : ℤ) * b₀ ^ 2, by
          rw [hb₀] at hnorm₁; linear_combination hnorm₁⟩
      have hpA₁' : (p : ℤ) ∣ A₁ := hpZ.dvd_of_dvd_pow hpA₁
      have hu := hcop₁.isUnit_of_dvd' hpA₁' ⟨b₀, hb₀⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hkA₁0 : A₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA₁0
    have hkn₁0 : n₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn₁0
    have hkA₁3 : ¬ 3 ∣ A₁.natAbs := fun hd ↦ by
      have : (3 : ℤ) ∣ A₁ := Int.natCast_dvd.mpr hd; omega
    have hkn₁3 : ¬ 3 ∣ n₁.natAbs := fun hd ↦ by
      have : (3 : ℤ) ∣ n₁ := Int.natCast_dvd.mpr hd; omega
    have hcopA₁_abs : IsCoprime (A₁.natAbs : ℤ) n₁ := by
      rcases Int.natAbs_eq A₁ with h | h
      · rwa [h] at hcop₁
      · rw [h] at hcop₁; exact (IsCoprime.neg_left_iff _ _).mp hcop₁
    have hcopn₁_abs : IsCoprime A₁ (n₁.natAbs : ℤ) := by
      rcases Int.natAbs_eq n₁ with h | h
      · rwa [h] at hcop₁
      · rw [h] at hcop₁; exact (IsCoprime.neg_right_iff _ _).mp hcop₁
    have hprod_A₁ : chi3F 7 (2 : ZMod 7) (A₁ : ZMod 7) * chi3F p ζ (A₁ : ZMod p) =
        eisUnit3 (2 * m) := by
      rw [chi3F_intCast_eq_natAbs 7 (by decide) hζ7_1 hζ7_sq A₁,
        chi3F_intCast_eq_natAbs p hp1 hζ1 hζ A₁,
        ← eisProdCoprime3_eq_chi3F (by decide) hτ_mem hζ7_1 hζ7_sq hτ_ζ7 hkA₁0 hkA₁3 h7_ndvd_A₁,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkA₁0 hkA₁3 hp_ndvd_A₁,
        ← eisProdCoprime3_mul_primary hkA₁0 hkA₁3 (by decide) (by decide) hA3 hC3,
        hπ₁_eq, eisProdCoprime3_of_dvd_a hkA₁0 hkA₁3 (Int.natCast_dvd.mpr dvd_rfl) hcopA₁_abs]
      apply eisUnit3_congr
      have hsq : (A₁.natAbs : ℤ) ^ 2 = A₁ ^ 2 := Int.natCast_natAbs A₁ ▸ sq_abs A₁
      have hA₁_m : A₁ = 3 * (m - 3 * n) + 1 := by dsimp [A₁]; linarith
      have hdiv : (A₁ ^ 2 - 1) / 3 = 2 * m + 3 * ((m - 3 * n) ^ 2 - 2 * n) := by
        have : A₁ ^ 2 - 1 = 3 * (2 * m + 3 * ((m - 3 * n) ^ 2 - 2 * n)) := by rw [hA₁_m]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [hsq, hdiv, Int.add_mul_emod_self_left]
    have hprod_n₁ : chi3F 7 (2 : ZMod 7) (n₁ : ZMod 7) * chi3F p ζ (n₁ : ZMod p) = 1 := by
      rw [chi3F_intCast_eq_natAbs 7 (by decide) hζ7_1 hζ7_sq n₁,
        chi3F_intCast_eq_natAbs p hp1 hζ1 hζ n₁,
        ← eisProdCoprime3_eq_chi3F (by decide) hτ_mem hζ7_1 hζ7_sq hτ_ζ7 hkn₁0 hkn₁3 h7_ndvd_n₁,
        ← eisProdCoprime3_eq_chi3F hp1 hmem hζ1 hζ hACζ hkn₁0 hkn₁3 hp_ndvd_n₁,
        ← eisProdCoprime3_mul_primary hkn₁0 hkn₁3 (by decide) (by decide) hA3 hC3,
        hπ₁_eq, eisProdCoprime3_of_dvd_b hkn₁0 hkn₁3 hcopn₁_abs (Int.natCast_dvd.mpr dvd_rfl)]
    have h7_eq : (A₁ : ZMod 7) = (n₁ : ZMod 7) := by
      apply sub_eq_zero.mp
      have hd : (7 : ℤ) ∣ A₁ - n₁ := ⟨-n, by dsimp [A₁, n₁]; ring⟩
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (A₁ - n₁) 7).mpr hd
    have hcong₁ : (3 : ZMod p) * (n₁ : ZMod p) * ζ = -(A₁ : ZMod p) := by
      have hC_cast : (C : ZMod p) = 3 * (n : ZMod p) := by rw [hn]; push_cast; ring
      have hA₁_cast : (A₁ : ZMod p) = (A : ZMod p) - 9 * (n : ZMod p) := by
        dsimp [A₁]; push_cast; ring
      have hn₁_cast : (n₁ : ZMod p) = (A : ZMod p) - 2 * (n : ZMod p) := by
        dsimp [n₁]; push_cast; ring
      rw [hA₁_cast, hn₁_cast]
      linear_combination (1 + 3 * ζ) * (hACζ - ζ * hC_cast) - 9 * (n : ZMod p) * hζ
    have hmul_chi := congrArg (chi3F p ζ) hcong₁
    rw [chi3F_mul hp1 hζ1 hζ, chi3F_mul hp1 hζ1 hζ, chi3F_neg p hp1 hζ1 hζ, hζ_val] at hmul_chi
    have hζ_m : eisUnit3 (2 * m - n) = eisUnit3 (2 * m) := by
      rw [hk]; exact eisUnit3_congr (by omega)
    rw [hζ_m] at hmul_chi
    have hkey : chi3F p ζ 3 * eisUnit3 (2 * m) = eisUnit3 (2 * m) := by
      calc chi3F p ζ 3 * eisUnit3 (2 * m)
          = chi3F p ζ 3 * (chi3F 7 (2 : ZMod 7) (n₁ : ZMod 7) * chi3F p ζ (n₁ : ZMod p)) *
              eisUnit3 (2 * m) := by rw [hprod_n₁, mul_one]
        _ = chi3F 7 (2 : ZMod 7) (n₁ : ZMod 7) *
              (chi3F p ζ 3 * chi3F p ζ (n₁ : ZMod p) * eisUnit3 (2 * m)) := by ring
        _ = chi3F 7 (2 : ZMod 7) (A₁ : ZMod 7) * chi3F p ζ (A₁ : ZMod p) := by rw [hmul_chi, h7_eq]
        _ = eisUnit3 (2 * m) := hprod_A₁
    have heis_n : eisUnit3 n = 1 := by rw [hk, ← eisUnit3_zero]; exact eisUnit3_congr (by omega)
    rw [heis_n]
    calc chi3F p ζ 3
        = chi3F p ζ 3 * (eisUnit3 (2 * m) * (eisUnit3 (2 * m)).conj) := by
            rw [eisUnit3_mul_conj, mul_one]
      _ = (chi3F p ζ 3 * eisUnit3 (2 * m)) * (eisUnit3 (2 * m)).conj := by ring
      _ = eisUnit3 (2 * m) * (eisUnit3 (2 * m)).conj := by rw [hkey]
      _ = 1 := eisUnit3_mul_conj (2 * m)

theorem eisCubGood_three : eisCubGood 3 eisEpsThree := by
  have hdvd3 : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ 3 ↔ p = 3) := fun p hp ↦ by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eisEpsThree; simp
  · intro α β ha hb hc hd
    obtain ⟨m₁, hm₁⟩ : ∃ k, α.a = 3 * k + 1 := ⟨α.a / 3, by omega⟩
    obtain ⟨n₁, hn₁⟩ : ∃ k, α.b = 3 * k := ⟨α.b / 3, by omega⟩
    obtain ⟨m₂, hm₂⟩ : ∃ k, β.a = 3 * k + 1 := ⟨β.a / 3, by omega⟩
    obtain ⟨n₂, hn₂⟩ : ∃ k, β.b = 3 * k := ⟨β.b / 3, by omega⟩
    unfold eisEpsThree
    have hb_mul : (α * β).b / 3 = (n₁ + n₂) + 3 * (m₁ * n₂ + n₁ * m₂ - n₁ * n₂) := by
      have : (α * β).b = 3 * ((n₁ + n₂) + 3 * (m₁ * n₂ + n₁ * m₂ - n₁ * n₂)) := by
        rw [mul_b, hm₁, hn₁, hm₂, hn₂]; ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hb₁ : α.b / 3 = n₁ := by rw [hn₁]; omega
    have hb₂ : β.b / 3 = n₂ := by rw [hn₂]; omega
    rw [hb_mul, hb₁, hb₂, ← eisUnit3_add]
    exact eisUnit3_congr (Int.add_mul_emod_self_left _ _ _)
  · intro α _ hb
    obtain ⟨n, hn⟩ : ∃ k, α.b = 3 * k := ⟨α.b / 3, by omega⟩
    unfold eisEpsThree
    have h1 : α.conj.b / 3 = -n := by rw [conj_b, hn]; omega
    have h2 : α.b / 3 = n := by rw [hn]; omega
    rw [h1, h2, eisUnit3_neg]
  · intro p hp h2
    refine ⟨fun hd ↦ by have := (hdvd3 p hp).mp hd; omega, fun _ ↦ ?_⟩
    unfold eisEpsThree
    simp
  · intro p _ h1 A C hmem ζ hζ1 hζ hACζ
    have hp : p.Prime := Fact.out
    refine ⟨fun hd ↦ by have := (hdvd3 p hp).mp hd; omega, fun _ ↦ ?_⟩
    rw [Int.cast_ofNat]
    exact (chi3F_three_eq_eisEpsThree p h1 hmem hζ1 hζ hACζ).symm

/- ### 8. Full Cubic Hecke Character `eisCub D` for Any `D ≠ 0` and Periodicity Modulo `9 * |D|` -/

noncomputable def eisEpsPrime (q : ℕ) (α : EisensteinInt) : EisensteinInt :=
  if h : q.Prime then
    if q = 3 then eisEpsThree α else @eisEpsQ q ⟨h⟩ α
  else 1

theorem eisCubGood_epsPrime (q : ℕ) (hq : q.Prime) :
    eisCubGood (q : ℤ) (eisEpsPrime q) := by
  by_cases hq3 : q = 3
  · have e : eisEpsPrime q = eisEpsThree := by
      funext α; unfold eisEpsPrime; rw [dif_pos hq, if_pos hq3]
    rw [e, hq3]
    exact eisCubGood_three
  · have : Fact q.Prime := ⟨hq⟩
    have e : eisEpsPrime q = eisEpsQ q := by
      funext α; unfold eisEpsPrime; rw [dif_pos hq, if_neg hq3]
    rw [e]
    exact eisCubGood_prime q hq3

noncomputable def eisCubNat (n : ℕ) (α : EisensteinInt) : EisensteinInt :=
  n.factorization.prod fun q e ↦ eisEpsPrime q α ^ e

lemma eisCubNat_one (α : EisensteinInt) : eisCubNat 1 α = 1 := by
  unfold eisCubNat
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma eisCubNat_prime_mul {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (α : EisensteinInt) :
    eisCubNat (q * n) α = eisEpsPrime q α * eisCubNat n α := by
  unfold eisCubNat
  have h1 : (Finsupp.single q 1 + n.factorization).prod (fun r e ↦ eisEpsPrime r α ^ e) =
      (Finsupp.single q 1).prod (fun r e ↦ eisEpsPrime r α ^ e) *
        n.factorization.prod (fun r e ↦ eisEpsPrime r α ^ e) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single q 1).prod (fun r e ↦ eisEpsPrime r α ^ e) = eisEpsPrime q α ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hq.ne_zero hn, hq.factorization, h1, h2, pow_one]

theorem eisCubGood_nat (n : ℕ) (hn : n ≠ 0) : eisCubGood (n : ℤ) (eisCubNat n) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have e : eisCubNat 1 = fun _ ↦ 1 := funext eisCubNat_one
    rw [e]
    exact eisCubGood_one
  | prime_mul q m hq ih =>
    have hm0 : m ≠ 0 := fun h0 ↦ hn (by rw [h0, mul_zero])
    have e : eisCubNat (q * m) = fun α ↦ eisEpsPrime q α * eisCubNat m α :=
      funext (eisCubNat_prime_mul hq hm0)
    rw [e, Nat.cast_mul]
    exact eisCubGood_mul (eisCubGood_epsPrime q hq) (ih hm0)

noncomputable def eisCub (D : ℤ) (α : EisensteinInt) : EisensteinInt :=
  eisCubNat D.natAbs α

theorem eisCubGood_cub (D : ℤ) (hD : D ≠ 0) : eisCubGood D (eisCub D) := by
  have hnat := eisCubGood_nat D.natAbs (Int.natAbs_ne_zero.mpr hD)
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have h2 := eisCubGood_mul eisCubGood_neg_one hnat
    have eD : (-1 : ℤ) * (D.natAbs : ℤ) = D := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]; ring
    have ef : (fun α ↦ (1 : EisensteinInt) * eisCubNat D.natAbs α) = eisCub D := by
      funext α; simp [eisCub]
    rw [eD, ef] at h2
    exact h2
  · have eD : (D.natAbs : ℤ) = D := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [eD] at hnat
    exact hnat

lemma eisEpsThree_periodic (u v N : ℤ) (hN : (9 : ℤ) ∣ N) :
    eisEpsThree ⟨u + N, v⟩ = eisEpsThree ⟨u, v⟩ ∧
      eisEpsThree ⟨u, v + N⟩ = eisEpsThree ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold eisEpsThree
  refine ⟨rfl, ?_⟩
  apply eisUnit3_congr
  show (v + 9 * c) / 3 % 3 = v / 3 % 3
  omega

lemma eisEpsQ_periodic (q : ℕ) [Fact q.Prime] (u v N : ℤ) (hN : (q : ℤ) ∣ N) :
    eisEpsQ q ⟨u + N, v⟩ = eisEpsQ q ⟨u, v⟩ ∧
      eisEpsQ q ⟨u, v + N⟩ = eisEpsQ q ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold eisEpsQ
  rw [(eisLam_periodic (eisW q) (eisW_spec q) u v c).1,
    (eisLam_periodic (eisW q) (eisW_spec q) u v c).2]
  exact ⟨rfl, rfl⟩

lemma eisEpsPrime_periodic (q : ℕ) (u v N : ℤ) (hN : (9 * (q : ℤ)) ∣ N) :
    eisEpsPrime q ⟨u + N, v⟩ = eisEpsPrime q ⟨u, v⟩ ∧
      eisEpsPrime q ⟨u, v + N⟩ = eisEpsPrime q ⟨u, v⟩ := by
  have h9 : (9 : ℤ) ∣ N := (Dvd.intro _ rfl).trans hN
  have hq : (q : ℤ) ∣ N := (Dvd.intro_left _ rfl).trans hN
  unfold eisEpsPrime
  by_cases h : q.Prime
  · rw [dif_pos h, dif_pos h, dif_pos h]
    by_cases hq3 : q = 3
    · rw [if_pos hq3, if_pos hq3, if_pos hq3]
      exact eisEpsThree_periodic u v N h9
    · rw [if_neg hq3, if_neg hq3, if_neg hq3]
      exact @eisEpsQ_periodic q ⟨h⟩ u v N hq
  · rw [dif_neg h, dif_neg h, dif_neg h]
    exact ⟨rfl, rfl⟩

theorem eisCub_periodic (D : ℤ) (u v N : ℤ) (hN : (9 * (D.natAbs : ℤ)) ∣ N) :
    eisCub D ⟨u + N, v⟩ = eisCub D ⟨u, v⟩ ∧
      eisCub D ⟨u, v + N⟩ = eisCub D ⟨u, v⟩ := by
  have hq : ∀ q ∈ D.natAbs.factorization.support, (9 * (q : ℤ)) ∣ N := fun q hq ↦ by
    rw [Nat.support_factorization] at hq
    exact (mul_dvd_mul_left 9 (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors hq))).trans hN
  unfold eisCub eisCubNat
  exact ⟨Finsupp.prod_congr fun q hqs ↦ by rw [(eisEpsPrime_periodic q u v N (hq q hqs)).1],
    Finsupp.prod_congr fun q hqs ↦ by rw [(eisEpsPrime_periodic q u v N (hq q hqs)).2]⟩

lemma eisCub_intCast (D : ℤ) {n : ℤ}
    (hn : ∀ q : ℕ, q.Prime → q ≠ 3 → (q : ℤ) ∣ D → ¬ (q : ℤ) ∣ n) :
    eisCub D (n : EisensteinInt) = 1 := by
  unfold eisCub eisCubNat
  refine Finset.prod_eq_one fun q hq ↦ ?_
  rw [Nat.support_factorization] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqD : (q : ℤ) ∣ D := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
  show eisEpsPrime q (n : EisensteinInt) ^ (D.natAbs.factorization q) = 1
  have h1 : eisEpsPrime q (n : EisensteinInt) = 1 := by
    unfold eisEpsPrime
    rw [dif_pos hqp]
    by_cases hq3 : q = 3
    · rw [if_pos hq3]; unfold eisEpsThree; simp
    · rw [if_neg hq3]
      have : Fact q.Prime := ⟨hqp⟩
      unfold eisEpsQ
      rw [eisLam_intCast _ (eisW_spec q) hq3 (hn q hqp hq3 hqD), eisLift_one]
  rw [h1, one_pow]

end DirectWeakBSD_CubicRecip


namespace DirectWeakBSD_SexticHecke

open scoped BigOperators
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_EisensteinArith.EisensteinInt
open DirectWeakBSD_CubicRecip

/- ### 1. Twisted Primary Sums on `eisSet` -/

structure eisIsTwist (ψ : EisensteinInt → EisensteinInt) : Prop where
  one : ψ 1 = 1
  mul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
    ψ (α * β) = ψ α * ψ β
  conj : ∀ α : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → ψ α.conj = (ψ α).conj

def eisTwistSum (ψ : EisensteinInt → EisensteinInt) (n : ℕ) : EisensteinInt :=
  ∑ α ∈ eisSet n, ψ α

lemma eisTwist_mul_mem {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {m n : ℕ}
    {β γ : EisensteinInt} (hβ : β ∈ eisSet m) (hγ : γ ∈ eisSet n) :
    ψ (β * γ) = ψ β * ψ γ := by
  rw [eis_mem_set] at hβ hγ
  exact hψ.mul β γ hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

lemma eisTwist_pow {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {n : ℕ}
    {β : EisensteinInt} (hβ : β ∈ eisSet n) (k : ℕ) : ψ (β ^ k) = ψ β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hψ.one]
  | succ k ih => rw [pow_succ, pow_succ, eisTwist_mul_mem hψ (eis_pow_mem hβ k) hβ, ih]

lemma eisTwistSum_b {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) (n : ℕ) :
    (eisTwistSum ψ n).b = 0 := by
  have hconj : (eisTwistSum ψ n).conj = eisTwistSum ψ n := by
    unfold eisTwistSum
    rw [conj_sum]
    have h1 : ∑ α ∈ eisSet n, (ψ α).conj = ∑ α ∈ eisSet n, ψ α.conj := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hm := eis_mem_set.mp hα
      exact (hψ.conj α hm.2.1 hm.2.2).symm
    rw [h1]
    exact Finset.sum_nbij' (fun α ↦ α.conj) (fun α ↦ α.conj)
      (fun α hα ↦ eis_conj_mem hα) (fun α hα ↦ eis_conj_mem hα)
      (fun α _ ↦ conj_conj α) (fun α _ ↦ conj_conj α) (fun _ _ ↦ rfl)
  have hb := congrArg EisensteinInt.b hconj
  simp only [conj_b] at hb
  omega

lemma eisTwistSum_eq_intCast {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) (n : ℕ) :
    eisTwistSum ψ n = (((eisTwistSum ψ n).a : ℤ) : EisensteinInt) := by
  refine EisensteinInt.ext ?_ ?_
  · rfl
  · exact eisTwistSum_b hψ n

lemma eisTwistSum_eq_zero (ψ : EisensteinInt → EisensteinInt) {n : ℕ} (h : n % 3 ≠ 1) :
    eisTwistSum ψ n = 0 := by
  rw [eisTwistSum, eisSet_eq_empty h, Finset.sum_empty]

lemma eisTwistSum_one {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) :
    eisTwistSum ψ 1 = 1 := by
  rw [eisTwistSum, eisSet_one, Finset.sum_singleton, hψ.one]

lemma eisTwistSum_mul {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {m n : ℕ}
    (h : m.Coprime n) : eisTwistSum ψ (m * n) = eisTwistSum ψ m * eisTwistSum ψ n := by
  have himg : eisSet (m * n) = (eisSet m ×ˢ eisSet n).image
      (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun hα ↦ by
      obtain ⟨β, hβ, γ, hγ, e⟩ := eis_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩,
      fun ⟨β, γ, ⟨hβ, hγ⟩, e⟩ ↦ e ▸ eis_mul_mem hβ hγ⟩
  have hinj : Set.InjOn (fun q : EisensteinInt × EisensteinInt ↦ q.1 * q.2)
      ((eisSet m ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := eis_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold eisTwistSum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun γ hγ ↦
    eisTwist_mul_mem hψ hβ hγ

lemma eisTwistSum_inert {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    eisTwistSum ψ (p ^ (j + 2)) = ψ (-(p : EisensteinInt)) * eisTwistSum ψ (p ^ j) := by
  have hprime := eis_prime_natCast_of_mod_three_eq_two hp h2
  have hpp : -(p : EisensteinInt) ∈ eisSet (p * p) := by
    rw [eis_mem_set]
    refine ⟨by rw [EisensteinInt.norm_neg, norm_natCast, Nat.cast_mul], ?_, ?_⟩
    · simp; omega
    · simp
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : eisSet (p ^ (j + 2)) =
      (eisSet (p ^ j)).image (fun β ↦ -(p : EisensteinInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := eis_mem_set.mp hα
      have hdvd : (p : EisensteinInt) ∣ α * α.conj := by
        rw [mul_conj, hα'.1]; push_cast; exact ⟨(p : EisensteinInt) ^ (j + 1), by ring⟩
      have hdvd' : (p : EisensteinInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : EisensteinInt) = (p : EisensteinInt) := Int.cast_natCast p
          rw [← e, intCast_dvd] at hd ⊢
          simp only [conj_a, conj_b, dvd_neg] at hd
          exact ⟨by obtain ⟨hd1, hd2⟩ := hd; simpa using dvd_add hd1 hd2, hd.2⟩
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : EisensteinInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact eis_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact eis_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β ↦ -(p : EisensteinInt) * β)
      (eisSet (p ^ j) : Set EisensteinInt) := by
    intro x _ y _ hxy
    have hp0 : -(p : EisensteinInt) ≠ 0 := fun h0 ↦ by
      have := congrArg EisensteinInt.a h0; simp at this; exact hp.ne_zero this
    exact mul_left_cancel₀ hp0 hxy
  unfold eisTwistSum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β hβ ↦ eisTwist_mul_mem hψ hpp hβ

lemma eisTwistSum_split_succ {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisTwistSum ψ (p ^ (k + 1)) = ψ w ^ (k + 1) + (ψ w).conj * eisTwistSum ψ (p ^ k) := by
  have hs : w.conj ∈ eisSet p := eis_conj_mem hw
  have hsprime : Prime w.conj := eis_prime_of_norm hp (eis_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (eisSet (p ^ k)).image (fun β ↦ w.conj * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact eis_not_conj_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β ↦ w.conj * β) (eisSet (p ^ k) : Set EisensteinInt) :=
    fun _ _ _ _ hxy ↦ mul_left_cancel₀ hsprime.ne_zero hxy
  unfold eisTwistSum
  rw [eisSet_split_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    eisTwist_pow hψ hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [eisTwist_mul_mem hψ hs hβ, hψ.conj w (eis_mem_set.mp hw).2.1 (eis_mem_set.mp hw).2.2]

lemma eisTwistSum_split_prime {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    eisTwistSum ψ p = ψ w + (ψ w).conj := by
  have hs := eisTwistSum_split_succ hψ hp hw 0
  rwa [zero_add, pow_one, pow_one, pow_zero, eisTwistSum_one hψ, mul_one] at hs

lemma eisTwistSum_split_rec {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (k : ℕ) :
    eisTwistSum ψ (p ^ (k + 2)) =
      (ψ w + (ψ w).conj) * eisTwistSum ψ (p ^ (k + 1)) -
        (ψ w * (ψ w).conj) * eisTwistSum ψ (p ^ k) := by
  have h1 := eisTwistSum_split_succ hψ hp hw (k + 1)
  have h2 := eisTwistSum_split_succ hψ hp hw k
  linear_combination h1 + (-ψ w) * h2

lemma eisTwistSum_split_pow_eq_zero {ψ : EisensteinInt → EisensteinInt} (hψ : eisIsTwist ψ)
    {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (hw : w ∈ eisSet p) (h0 : ψ w = 0) (k : ℕ) :
    eisTwistSum ψ (p ^ (k + 1)) = 0 := by
  rw [eisTwistSum_split_succ hψ hp hw k, h0, conj_zero, zero_mul, add_zero,
    zero_pow (Nat.succ_ne_zero k)]

/- ### 2. General `j = 0` Split-Prime Point Count `card_point_short_split_gen` -/

theorem card_point_short_split_gen {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h1 : p % 3 = 1) {B : ℤ} (hpB : ¬ (p : ℤ) ∣ B) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (p : ℤ) + 1 - (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) =
      (((legendreSym p B : EisensteinInt) * chi3F p ζ ((4 * B : ℤ) : ZMod p) * (-jacobi3 p ζ)) +
       ((legendreSym p B : EisensteinInt) * chi3F p ζ ((4 * B : ℤ) : ZMod p) *
         (-jacobi3 p ζ)).conj).a := by
  classical
  have hp : p.Prime := Fact.out
  have hchar2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2Z : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  have h4Z : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2Z h2Z
  have h8Z : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2Z h4Z
  have h4neg : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4Z
  have h16Z : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4Z h4Z
  have hBZ : (B : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let T : EisensteinInt :=
    ∑ v : ZMod p, (quadraticChar (ZMod p) v : EisensteinInt) * chi3F p ζ (v - 1)
  have hS_scale : ∀ {c : ZMod p}, c ≠ 0 →
      ∑ y : ZMod p, chi3F p ζ (y ^ 2 - c) =
        (quadraticChar (ZMod p) c : EisensteinInt) * chi3F p ζ c * T := by
    intro c hc
    have hfib : ∑ y : ZMod p, chi3F p ζ (y ^ 2 - c) =
        ∑ u : ZMod p, ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u),
          chi3F p ζ (y ^ 2 - c) :=
      (Finset.sum_fiberwise Finset.univ (fun y : ZMod p ↦ y ^ 2)
        (fun y ↦ chi3F p ζ (y ^ 2 - c))).symm
    have hinner : ∀ u : ZMod p,
        ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u), chi3F p ζ (y ^ 2 - c) =
          (quadraticChar (ZMod p) u : EisensteinInt) * chi3F p ζ (u - c) +
            chi3F p ζ (u - c) := by
      intro u
      have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u),
          chi3F p ζ (y ^ 2 - c) = chi3F p ζ (u - c) := fun y hy ↦ by
        rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hsq := quadraticChar_card_sqrts hchar2 u
      have hset : ({y : ZMod p | y ^ 2 = u}.toFinset) =
          Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u) := by ext y; simp
      rw [hset] at hsq
      have hcardE : (((Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = u)).card : ℕ) :
          EisensteinInt) = (quadraticChar (ZMod p) u : EisensteinInt) + 1 := by
        have := congrArg (Int.cast : ℤ → EisensteinInt) hsq
        simpa using this
      rw [hcardE]
      ring
    have hsum_zero : ∑ u : ZMod p, chi3F p ζ (u - c) = 0 := by
      rw [← sum_chi3F_eq_zero h1 hζ1 hζ]
      exact Equiv.sum_comp (Equiv.subRight c) (chi3F p ζ)
    rw [hfib, Finset.sum_congr rfl fun u _ ↦ hinner u, Finset.sum_add_distrib, hsum_zero, add_zero]
    dsimp [T]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u ↦ (quadraticChar (ZMod p) u : EisensteinInt) * chi3F p ζ (u - c))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Equiv.mulLeft₀_apply]
    have e : c * v - c = c * (v - 1) := by ring
    rw [e, map_mul, Int.cast_mul, chi3F_mul h1 hζ1 hζ]
    ring
  have hS16 : ∑ y : ZMod p, chi3F p ζ (y ^ 2 - (16 : ZMod p)) = jacobi3 p ζ := by
    rw [← Equiv.sum_comp ((Equiv.mulLeft₀ (8 : ZMod p) h8Z).trans (Equiv.addRight (-4 : ZMod p)))
      (fun y ↦ chi3F p ζ (y ^ 2 - (16 : ZMod p)))]
    unfold jacobi3
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight]
    have e : (8 * u + -4) ^ 2 - (16 : ZMod p) = (-4 : ZMod p) ^ 3 * (u * (1 - u)) := by ring
    rw [e, chi3F_mul h1 hζ1 hζ, chi3F_cube h1 h4neg, one_mul]
  have hT_eq : T = chi3F p ζ 4 * jacobi3 p ζ := by
    have h16_eq := (hS_scale h16Z).symm.trans hS16
    have hq16 : quadraticChar (ZMod p) (16 : ZMod p) = 1 := by
      rw [show (16 : ZMod p) = (4 : ZMod p) ^ 2 by norm_num, quadraticChar_sq_one' h4Z]
    have hc64 : chi3F p ζ 4 * chi3F p ζ 16 = 1 := by
      rw [← chi3F_mul h1 hζ1 hζ, show (4 : ZMod p) * 16 = (4 : ZMod p) ^ 3 by norm_num,
        chi3F_cube h1 h4Z]
    rw [hq16, Int.cast_one, one_mul] at h16_eq
    calc T = (chi3F p ζ 4 * chi3F p ζ 16) * T := by rw [hc64, one_mul]
      _ = chi3F p ζ 4 * (chi3F p ζ 16 * T) := by ring
      _ = chi3F p ζ 4 * jacobi3 p ζ := by rw [h16_eq]
  have hSB : ∑ y : ZMod p, chi3F p ζ (y ^ 2 - (B : ZMod p)) =
      -((legendreSym p B : EisensteinInt) * chi3F p ζ ((4 * B : ℤ) : ZMod p) * (-jacobi3 p ζ)) := by
    rw [hS_scale hBZ, hT_eq]
    have hleg : quadraticChar (ZMod p) (B : ZMod p) = legendreSym p B := rfl
    have h4B : ((4 * B : ℤ) : ZMod p) = 4 * (B : ZMod p) := by push_cast; rfl
    rw [hleg, h4B, chi3F_mul h1 hζ1 hζ]
    ring
  have hsumEis : (((∑ y : ZMod p,
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ)) : ℤ) :
        EisensteinInt) =
      (p : EisensteinInt) + (∑ y : ZMod p, chi3F p ζ (y ^ 2 - (B : ZMod p))) +
        (∑ y : ZMod p, chi3F p ζ (y ^ 2 - (B : ZMod p))).conj := by
    have hcast : (((∑ y : ZMod p,
        ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ)) : ℤ) :
          EisensteinInt) =
        ∑ y : ZMod p,
          (((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 2 - (B : ZMod p))).card : ℤ) :
            EisensteinInt) := by
      refine EisensteinInt.ext ?_ ?_ <;> simp [sum_a, sum_b]
    rw [hcast]
    have hterm := fun y : ZMod p ↦ card_cube_roots_eq_chi3F h1 hζ1 hζ (y ^ 2 - (B : ZMod p))
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ← conj_sum]
  rw [hSB] at hsumEis
  have ha_eq := congrArg EisensteinInt.a hsumEis
  simp only [intCast_a, add_a, natCast_a, conj_neg, neg_a] at ha_eq
  rw [card_point_short_eq_sum hp2 hp3 hpB, ha_eq, add_a]
  ring

/- ### 3. Quadratic Factor `quadZ B` and Full Sextic Character `epsSextic B` -/

def quadZ (B : ℤ) (z : EisensteinInt) : EisensteinInt :=
  if z.norm % 2 = 1 then (jacobiSym B z.norm.natAbs : EisensteinInt) else 0

lemma quadZ_one (B : ℤ) : quadZ B 1 = 1 := by
  unfold quadZ
  simp [jacobiSym.one_right]

lemma quadZ_mul (B : ℤ) (z w : EisensteinInt) :
    quadZ B (z * w) = quadZ B z * quadZ B w := by
  unfold quadZ
  rw [EisensteinInt.norm_mul]
  rcases Int.emod_two_eq_zero_or_one z.norm with hz | hz
  · have hzw : (z.norm * w.norm) % 2 = 0 := by rw [Int.mul_emod, hz]; norm_num
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  rcases Int.emod_two_eq_zero_or_one w.norm with hw | hw
  · have hzw : (z.norm * w.norm) % 2 = 0 := by rw [Int.mul_emod, hw]; norm_num
    rw [if_neg (by omega), if_pos hz, if_neg (by omega), mul_zero]
  have hzw : (z.norm * w.norm) % 2 = 1 := by rw [Int.mul_emod, hz, hw]; norm_num
  rw [if_pos hzw, if_pos hz, if_pos hw, Int.natAbs_mul]
  have hzn0 : z.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hwn0 : w.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have : NeZero z.norm.natAbs := ⟨hzn0⟩
  have : NeZero w.norm.natAbs := ⟨hwn0⟩
  rw [jacobiSym.mul_right B z.norm.natAbs w.norm.natAbs, Int.cast_mul]

lemma quadZ_conj (B : ℤ) (z : EisensteinInt) : quadZ B z.conj = (quadZ B z).conj := by
  unfold quadZ
  rw [norm_conj]
  split_ifs
  · exact (conj_intCast _).symm
  · exact conj_zero.symm

lemma quadZ_periodic (B u v N : ℤ) (hN : (4 * (B.natAbs : ℤ)) ∣ N) :
    quadZ B ⟨u + N, v⟩ = quadZ B ⟨u, v⟩ ∧
      quadZ B ⟨u, v + N⟩ = quadZ B ⟨u, v⟩ := by
  have h_eq : ∀ z' z : EisensteinInt, (4 * (B.natAbs : ℤ)) ∣ z'.norm - z.norm →
      quadZ B z' = quadZ B z := by
    intro z' z hdvd
    obtain ⟨c, hc⟩ := hdvd
    have h2 : z'.norm % 2 = z.norm % 2 := by
      have : z'.norm = z.norm + 2 * (2 * (B.natAbs : ℤ) * c) := by linarith
      rw [this]; omega
    unfold quadZ
    by_cases hodd : z.norm % 2 = 1
    · rw [if_pos (h2.trans hodd), if_pos hodd]
      congr 1
      have hnn' : (z'.norm.natAbs : ℤ) = z'.norm := Int.natAbs_of_nonneg (norm_nonneg z')
      have hnn : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg (norm_nonneg z)
      have ho' : Odd z'.norm.natAbs := Nat.odd_iff.mpr (by omega)
      have ho : Odd z.norm.natAbs := Nat.odd_iff.mpr (by omega)
      have hmod : z'.norm.natAbs % (4 * B.natAbs) = z.norm.natAbs % (4 * B.natAbs) := by
        have hcast : ((z'.norm.natAbs % (4 * B.natAbs) : ℕ) : ℤ) =
            ((z.norm.natAbs % (4 * B.natAbs) : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod, hnn', hnn]
          have heq : z'.norm = z.norm + ((4 * B.natAbs : ℕ) : ℤ) * c := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
          rw [heq, Int.add_mul_emod_self_left]
        exact Int.ofNat.inj hcast
      rw [jacobiSym.mod_right B ho', jacobiSym.mod_right B ho, hmod]
    · rw [if_neg (by omega), if_neg hodd]
  obtain ⟨c, rfl⟩ := hN
  refine ⟨h_eq _ _ ?_, h_eq _ _ ?_⟩
  · refine ⟨c * (2 * u + 4 * (B.natAbs : ℤ) * c - v), ?_⟩
    unfold EisensteinInt.norm; simp only; ring
  · refine ⟨c * (2 * v + 4 * (B.natAbs : ℤ) * c - u), ?_⟩
    unfold EisensteinInt.norm; simp only; ring

lemma quadZ_intCast {B k : ℤ} (hk2 : k % 2 = 1) (hcop : IsCoprime B k) :
    quadZ B (k : EisensteinInt) = 1 := by
  unfold quadZ
  have hnorm : (k : EisensteinInt).norm = k * k := norm_intCast k
  have hmod2 : (k : EisensteinInt).norm % 2 = 1 := by
    rw [hnorm, Int.mul_emod, hk2]; norm_num
  rw [if_pos hmod2, hnorm, Int.natAbs_mul]
  have hk0 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have : NeZero k.natAbs := ⟨hk0⟩
  have hgcd : B.gcd (k.natAbs : ℤ) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    rcases Int.natAbs_eq k with h | h
    · rwa [h] at hcop
    · rw [h] at hcop; exact (IsCoprime.neg_right_iff _ _).mp hcop
  rw [jacobiSym.mul_right B k.natAbs k.natAbs, ← sq, jacobiSym.sq_one hgcd, Int.cast_one]

lemma quadZ_inert (B : ℤ) {p : ℕ} (hp : p.Prime) :
    ((p = 2 ∨ (p : ℤ) ∣ B) → quadZ B (-(p : EisensteinInt)) = 0) ∧
      (p ≠ 2 → ¬ (p : ℤ) ∣ B → quadZ B (-(p : EisensteinInt)) = 1) := by
  constructor
  · rintro (rfl | hdvd)
    · unfold quadZ
      have hm : ¬ (-((2 : ℕ) : EisensteinInt)).norm % 2 = 1 := by decide
      rw [if_neg hm]
    · by_cases hp2 : p = 2
      · subst hp2
        unfold quadZ
        have hm : ¬ (-((2 : ℕ) : EisensteinInt)).norm % 2 = 1 := by decide
        rw [if_neg hm]
      · have : Fact p.Prime := ⟨hp⟩
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hoddZ : (p : ℤ) % 2 = 1 := by omega
        unfold quadZ
        have hn : (-(p : EisensteinInt)).norm = (p : ℤ) * p := by
          rw [EisensteinInt.norm_neg, EisensteinInt.norm_natCast]
        have hm2 : (-(p : EisensteinInt)).norm % 2 = 1 := by
          rw [hn, Int.mul_emod, hoddZ]; norm_num
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [if_pos hm2, hn, Int.natAbs_mul, Int.natAbs_natCast,
          jacobiSym.mul_right B p p, ← jacobiSym.legendreSym.to_jacobiSym p B,
          (legendreSym.eq_zero_iff p B).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hdvd),
          mul_zero, Int.cast_zero]
  · intro hp2 hndvd
    have : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hoddZ : (p : ℤ) % 2 = 1 := by omega
    have : NeZero p := ⟨hp.ne_zero⟩
    unfold quadZ
    have hn : (-(p : EisensteinInt)).norm = (p : ℤ) * p := by
      rw [EisensteinInt.norm_neg, EisensteinInt.norm_natCast]
    have hm2 : (-(p : EisensteinInt)).norm % 2 = 1 := by
      rw [hn, Int.mul_emod, hoddZ]; norm_num
    have hBZ : (B : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [if_pos hm2, hn, Int.natAbs_mul, Int.natAbs_natCast,
      jacobiSym.mul_right B p p, ← jacobiSym.legendreSym.to_jacobiSym p B,
      ← sq, legendreSym.sq_one p hBZ, Int.cast_one]

lemma quadZ_split (B : ℤ) {p : ℕ} [Fact p.Prime] (hp1 : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    quadZ B ⟨A, C⟩ = (legendreSym p B : EisensteinInt) := by
  have hp : p.Prime := Fact.out
  have hp7 := eis_seven_le_of_mod_three_one p hp1
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  unfold quadZ
  rw [(eis_mem_set.mp hmem).1, Int.natAbs_natCast,
    if_pos (by omega : (p : ℤ) % 2 = 1), jacobiSym.legendreSym.to_jacobiSym p B]

lemma quadZ_ne_zero {B : ℤ} {z : EisensteinInt} (h : quadZ B z ≠ 0) :
    z.norm % 2 = 1 ∧ B.gcd (z.norm.natAbs : ℤ) = 1 := by
  unfold quadZ at h
  by_cases hm : z.norm % 2 = 1
  · rw [if_pos hm] at h
    refine ⟨hm, ?_⟩
    by_contra hgcd
    have hz0 : z.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hj0 : jacobiSym B z.norm.natAbs = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨hz0, hgcd⟩
    rw [hj0, Int.cast_zero] at h
    exact h rfl
  · rw [if_neg hm] at h
    exact absurd rfl h

/-- Full sextic primary character `ε_B(α) = quadZ B α * eisCub (4 * B) α` for `y² = x³ + B`. -/
noncomputable def epsSextic (B : ℤ) (α : EisensteinInt) : EisensteinInt :=
  quadZ B α * eisCub (4 * B) α

def eisPsi (ε : EisensteinInt → EisensteinInt) (α : EisensteinInt) : EisensteinInt :=
  ε α * α

noncomputable def eisCoeff (ε : EisensteinInt → EisensteinInt) (n : ℕ) : ℤ :=
  (eisTwistSum (eisPsi ε) n).a

lemma eisIsTwist_epsSextic {B : ℤ} (hB : B ≠ 0) : eisIsTwist (eisPsi (epsSextic B)) := by
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  refine ⟨?_, ?_, ?_⟩
  · unfold eisPsi epsSextic
    rw [quadZ_one, hcub.one, mul_one, mul_one]
  · intro α β ha hb hc hd
    unfold eisPsi epsSextic
    rw [quadZ_mul, hcub.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    unfold eisPsi epsSextic
    rw [quadZ_conj, hcub.conj α ha hb, conj_mul, conj_mul]

lemma epsSextic_periodic (B u v k : ℤ) :
    epsSextic B ⟨u + ((36 * B.natAbs : ℕ) : ℤ) * k, v⟩ = epsSextic B ⟨u, v⟩ ∧
      epsSextic B ⟨u, v + ((36 * B.natAbs : ℕ) : ℤ) * k⟩ = epsSextic B ⟨u, v⟩ := by
  have h4 : (4 * (B.natAbs : ℤ)) ∣ ((36 * B.natAbs : ℕ) : ℤ) * k :=
    ⟨9 * k, by push_cast; ring⟩
  have h9 : (9 * ((4 * B).natAbs : ℤ)) ∣ ((36 * B.natAbs : ℕ) : ℤ) * k := by
    have h4abs : (4 * B).natAbs = 4 * B.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [h4abs]
    exact ⟨k, by push_cast; ring⟩
  obtain ⟨q1, q2⟩ := quadZ_periodic B u v _ h4
  obtain ⟨c1, c2⟩ := eisCub_periodic (4 * B) u v _ h9
  unfold epsSextic
  exact ⟨by rw [q1, c1], by rw [q2, c2]⟩

lemma eisCoeff_one {B : ℤ} (hB : B ≠ 0) : eisCoeff (epsSextic B) 1 = 1 := by
  unfold eisCoeff
  rw [eisTwistSum_one (eisIsTwist_epsSextic hB), one_a]

lemma eisCoeff_eq_zero_of_mod_three (B : ℤ) {n : ℕ} (h : n % 3 ≠ 1) :
    eisCoeff (epsSextic B) n = 0 := by
  unfold eisCoeff
  rw [eisTwistSum_eq_zero _ h, zero_a]

lemma eisCoeff_mul {B : ℤ} (hB : B ≠ 0) {m n : ℕ} (h : m.Coprime n) :
    eisCoeff (epsSextic B) (m * n) = eisCoeff (epsSextic B) m * eisCoeff (epsSextic B) n := by
  have hψ := eisIsTwist_epsSextic hB
  unfold eisCoeff
  rw [eisTwistSum_mul hψ h, mul_a, eisTwistSum_b hψ m, eisTwistSum_b hψ n]
  ring

lemma eisCoeff_bad_prime_pow {B : ℤ} (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (hbad : p = 2 ∨ p = 3 ∨ (p : ℤ) ∣ B) (r : ℕ) :
    eisCoeff (epsSextic B) (p ^ (r + 1)) = 0 := by
  have hψ := eisIsTwist_epsSextic hB
  by_cases hp3 : p = 3
  · subst hp3
    apply eisCoeff_eq_zero_of_mod_three
    rw [pow_succ]
    omega
  rcases eis_mod_three hp hp3 with hp1 | hp2
  · have hp2_ne : p ≠ 2 := by omega
    have hpB : (p : ℤ) ∣ B := by
      rcases hbad with rfl | rfl | hd
      · omega
      · omega
      · exact hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ, hζ1, hζ⟩ := exists_zeta3 hp1
    have hw := neg_jacobi3_mem_eisSet hp1 hζ1 hζ
    have hq0 : quadZ B (-jacobi3 p ζ) = 0 := by
      have hmem : (⟨(-jacobi3 p ζ).a, (-jacobi3 p ζ).b⟩ : EisensteinInt) ∈ eisSet p := hw
      have h := quadZ_split B hp1 hmem
      rwa [(legendreSym.eq_zero_iff p B).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hpB), Int.cast_zero] at h
    have hpsi0 : eisPsi (epsSextic B) (-jacobi3 p ζ) = 0 := by
      unfold eisPsi epsSextic
      rw [hq0, zero_mul, zero_mul]
    unfold eisCoeff
    rw [eisTwistSum_split_pow_eq_zero hψ hp hw hpsi0 r, zero_a]
  · have h2_or_B : p = 2 ∨ (p : ℤ) ∣ B := by
      rcases hbad with rfl | rfl | hd
      · exact Or.inl rfl
      · exact absurd rfl hp3
      · exact Or.inr hd
    have hq0 : quadZ B (-(p : EisensteinInt)) = 0 := (quadZ_inert B hp).1 h2_or_B
    have hpsi0 : eisPsi (epsSextic B) (-(p : EisensteinInt)) = 0 := by
      unfold eisPsi epsSextic; rw [hq0, zero_mul, zero_mul]
    have hall : ∀ k : ℕ, eisTwistSum (eisPsi (epsSextic B)) (p ^ (k + 1)) = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => rw [zero_add, pow_one]; exact eisTwistSum_eq_zero _ (by omega)
      | one => rw [eisTwistSum_inert hψ hp hp2 0, hpsi0, zero_mul]
      | more k _ _ => rw [eisTwistSum_inert hψ hp hp2 (k + 1), hpsi0, zero_mul]
    unfold eisCoeff
    rw [hall r, zero_a]

lemma eisCoeff_good_prime_pow {B : ℤ} (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : ¬ (p : ℤ) ∣ B) (r : ℕ) :
    eisCoeff (epsSextic B) (p ^ (r + 2)) =
      eisCoeff (epsSextic B) p * eisCoeff (epsSextic B) (p ^ (r + 1)) -
        (p : ℤ) * eisCoeff (epsSextic B) (p ^ r) := by
  have hψ := eisIsTwist_epsSextic hB
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  have hp4B : ¬ (p : ℤ) ∣ 4 * B := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h4 | hB'
    · have h4' : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h4)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
    · exact hpB hB'
  rcases eis_mod_three hp hp3 with hp1 | hpmod2
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := exists_zeta3 hp1
    let w := -jacobi3 p ζ₀
    have hw : w ∈ eisSet p := neg_jacobi3_mem_eisSet hp1 hζ₀1 hζ₀
    have hmem : (⟨w.a, w.b⟩ : EisensteinInt) ∈ eisSet p := hw
    obtain ⟨ζ, hζ1, hζ, hACζ⟩ := eis_exists_zeta_of_mem_eisSet p hp1 hmem
    have hBZ : (B : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4BZ : ((4 * B : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hq_norm : quadZ B w * (quadZ B w).conj = 1 := by
      have hqw : quadZ B w = (legendreSym p B : EisensteinInt) := quadZ_split B hp1 hmem
      rw [hqw, conj_intCast, ← Int.cast_mul, ← sq, legendreSym.sq_one p hBZ, Int.cast_one]
    have hc_norm : eisCub (4 * B) w * (eisCub (4 * B) w).conj = 1 := by
      have hcw : eisCub (4 * B) w = chi3F p ζ ((4 * B : ℤ) : ZMod p) :=
        (hcub.split p hp1 w.a w.b hmem ζ hζ1 hζ hACζ).2 hp4B
      rw [hcw]
      exact chi3F_norm_eq_one hp1 hζ1 hζ h4BZ
    have hw_norm : w * w.conj = (p : EisensteinInt) := by
      rw [mul_conj, (eis_mem_set.mp hw).1, Int.cast_natCast]
    have hpsi_norm : eisPsi (epsSextic B) w * (eisPsi (epsSextic B) w).conj =
        (p : EisensteinInt) := by
      unfold eisPsi epsSextic
      rw [conj_mul, conj_mul]
      calc (quadZ B w * eisCub (4 * B) w * w) *
            ((quadZ B w).conj * (eisCub (4 * B) w).conj * w.conj)
          = (quadZ B w * (quadZ B w).conj) *
              (eisCub (4 * B) w * (eisCub (4 * B) w).conj) * (w * w.conj) := by ring
        _ = (p : EisensteinInt) := by rw [hq_norm, hc_norm, hw_norm, one_mul, one_mul]
    have hrec := eisTwistSum_split_rec hψ hp hw r
    rw [hpsi_norm, ← eisTwistSum_split_prime hψ hp hw,
      eisTwistSum_eq_intCast hψ (p ^ (r + 2)),
      eisTwistSum_eq_intCast hψ p,
      eisTwistSum_eq_intCast hψ (p ^ (r + 1)),
      eisTwistSum_eq_intCast hψ (p ^ r)] at hrec
    have ha := congrArg EisensteinInt.a hrec
    simp only [intCast_a, sub_a, mul_a, intCast_b, natCast_a, natCast_b] at ha
    unfold eisCoeff
    linarith
  · have h0 : eisCoeff (epsSextic B) p = 0 := eisCoeff_eq_zero_of_mod_three B (by omega)
    have h1 : eisPsi (epsSextic B) (-(p : EisensteinInt)) = -(p : EisensteinInt) := by
      unfold eisPsi epsSextic
      rw [(quadZ_inert B hp).2 hp2 hpB, (hcub.inert p hp hpmod2).2 hp4B, one_mul, one_mul]
    rw [h0, zero_mul, zero_sub]
    have hinert := eisTwistSum_inert hψ hp hpmod2 r
    rw [h1, eisTwistSum_eq_intCast hψ (p ^ (r + 2)), eisTwistSum_eq_intCast hψ (p ^ r)] at hinert
    have ha := congrArg EisensteinInt.a hinert
    simp only [intCast_a, mul_a, neg_a, neg_b, natCast_a, natCast_b, intCast_b] at ha
    unfold eisCoeff
    linarith

lemma eisCoeff_good_prime_trace {B : ℤ} (hB : B ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : ¬ (p : ℤ) ∣ B) :
    (p : ℤ) + 1 - (Nat.card (((⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine).Point : ℤ) =
      eisCoeff (epsSextic B) p := by
  have hp : p.Prime := Fact.out
  have hψ := eisIsTwist_epsSextic hB
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  have hp4B : ¬ (p : ℤ) ∣ 4 * B := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h4 | hB'
    · have h4' : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h4)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
    · exact hpB hB'
  rcases eis_mod_three hp hp3 with hp1 | hpmod2
  · obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := exists_zeta3 hp1
    let w := -jacobi3 p ζ₀
    have hw : w ∈ eisSet p := neg_jacobi3_mem_eisSet hp1 hζ₀1 hζ₀
    have hmem : (⟨w.a, w.b⟩ : EisensteinInt) ∈ eisSet p := hw
    obtain ⟨ζ, hζ1, hζ, hACζ⟩ := eis_exists_zeta_of_mem_eisSet p hp1 hmem
    have hw_eq : -jacobi3 p ζ = w := neg_jacobi3_eq_of_mem_eisSet p hp1 hmem hζ1 hζ hACζ
    rw [card_point_short_split_gen hp2 hp3 hp1 hpB hζ1 hζ, hw_eq]
    unfold eisCoeff
    rw [eisTwistSum_split_prime hψ hp hw]
    unfold eisPsi epsSextic
    have hqw : quadZ B w = (legendreSym p B : EisensteinInt) := quadZ_split B hp1 hmem
    have hcw : eisCub (4 * B) w = chi3F p ζ ((4 * B : ℤ) : ZMod p) :=
      (hcub.split p hp1 w.a w.b hmem ζ hζ1 hζ hACζ).2 hp4B
    rw [hqw, hcw]
  · rw [card_point_short_inert hp2 hp3 hpmod2 hpB,
      eisCoeff_eq_zero_of_mod_three B (by omega)]
    ring

/- ### 4. 6-Unit Decomposition, Quotient `MulChar`, and `main_of_theta3` -/

def IsU6 (u : EisensteinInt) : Prop :=
  u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩

lemma isU6_mul {u v : EisensteinInt} (hu : IsU6 u) (hv : IsU6 v) : IsU6 (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold IsU6 <;> decide

lemma isU6_conj_mul {u : EisensteinInt} (hu : IsU6 u) : u.conj * u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma isU6_mul_conj {u : EisensteinInt} (hu : IsU6 u) : u * u.conj = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma isU6_norm {u : EisensteinInt} (hu : IsU6 u) : u.norm = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def unitPart3 (z : EisensteinInt) : EisensteinInt :=
  if z.a % 3 = 1 ∧ z.b % 3 = 0 then ⟨1, 0⟩
  else if z.a % 3 = 2 ∧ z.b % 3 = 0 then ⟨-1, 0⟩
  else if z.a % 3 = 0 ∧ z.b % 3 = 1 then ⟨0, 1⟩
  else if z.a % 3 = 0 ∧ z.b % 3 = 2 then ⟨0, -1⟩
  else if z.a % 3 = 1 ∧ z.b % 3 = 1 then ⟨1, 1⟩
  else if z.a % 3 = 2 ∧ z.b % 3 = 2 then ⟨-1, -1⟩
  else 0

lemma unitPart3_ramified {z : EisensteinInt} (h : (z.a + z.b) % 3 = 0) : unitPart3 z = 0 := by
  unfold unitPart3
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

lemma unitPart3_unit_mul {u α : EisensteinInt} (hu : IsU6 u) (h1 : α.a % 3 = 1)
    (h2 : α.b % 3 = 0) : unitPart3 (u * α) = u := by
  unfold unitPart3
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mul_a, mul_b]; rw [if_pos (by omega)]
  · simp only [mul_a, mul_b]; rw [if_neg (by omega), if_pos (by omega)]
  · simp only [mul_a, mul_b]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [mul_a, mul_b]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [mul_a, mul_b]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  · simp only [mul_a, mul_b]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]

lemma unitPart3_unramified {z : EisensteinInt} (h : (z.a + z.b) % 3 ≠ 0) :
    IsU6 (unitPart3 z) ∧ ((unitPart3 z).conj * z).a % 3 = 1 ∧
      ((unitPart3 z).conj * z).b % 3 = 0 := by
  unfold unitPart3
  by_cases h1 : z.a % 3 = 1 ∧ z.b % 3 = 0
  · rw [if_pos h1]
    exact ⟨Or.inl rfl, by simp; omega, by simp; omega⟩
  rw [if_neg h1]
  by_cases h2 : z.a % 3 = 2 ∧ z.b % 3 = 0
  · rw [if_pos h2]
    exact ⟨Or.inr (Or.inl rfl), by simp; omega, by simp; omega⟩
  rw [if_neg h2]
  by_cases h3 : z.a % 3 = 0 ∧ z.b % 3 = 1
  · rw [if_pos h3]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp; omega, by simp; omega⟩
  rw [if_neg h3]
  by_cases h4 : z.a % 3 = 0 ∧ z.b % 3 = 2
  · rw [if_pos h4]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp; omega, by simp; omega⟩
  rw [if_neg h4]
  by_cases h5 : z.a % 3 = 1 ∧ z.b % 3 = 1
  · rw [if_pos h5]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp; omega, by simp; omega⟩
  rw [if_neg h5]
  by_cases h6 : z.a % 3 = 2 ∧ z.b % 3 = 2
  · rw [if_pos h6]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp; omega, by simp; omega⟩
  exfalso
  omega

lemma exists_unit6_mul {z : EisensteinInt} (h : (z.a + z.b) % 3 ≠ 0) :
    ∃ u α : EisensteinInt, IsU6 u ∧ α.a % 3 = 1 ∧ α.b % 3 = 0 ∧ z = u * α := by
  obtain ⟨hu, h1, h2⟩ := unitPart3_unramified h
  refine ⟨unitPart3 z, (unitPart3 z).conj * z, hu, h1, h2, ?_⟩
  rw [← mul_assoc, isU6_mul_conj hu, one_mul]

lemma ramified_mul_left {z w : EisensteinInt} (h : (z.a + z.b) % 3 = 0) :
    ((z * w).a + (z * w).b) % 3 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, z.a + z.b = 3 * t := ⟨(z.a + z.b) / 3, by omega⟩
  have e : (z * w).a + (z * w).b = 3 * (t * (w.a + w.b) - z.b * w.b) := by
    simp only [mul_a, mul_b]
    linear_combination (w.a + w.b) * ht
  rw [e]
  exact Int.mul_emod_right 3 _

def chiZ3 (ε : EisensteinInt → EisensteinInt) (z : EisensteinInt) : EisensteinInt :=
  (unitPart3 z).conj * ε ((unitPart3 z).conj * z)

lemma chiZ3_ramified (ε : EisensteinInt → EisensteinInt) {z : EisensteinInt}
    (h : (z.a + z.b) % 3 = 0) : chiZ3 ε z = 0 := by
  unfold chiZ3
  rw [unitPart3_ramified h, conj_zero, zero_mul]

lemma chiZ3_unit_mul (ε : EisensteinInt → EisensteinInt) {u α : EisensteinInt}
    (hu : IsU6 u) (h1 : α.a % 3 = 1) (h2 : α.b % 3 = 0) :
    chiZ3 ε (u * α) = u.conj * ε α := by
  unfold chiZ3
  rw [unitPart3_unit_mul hu h1 h2, ← mul_assoc, isU6_conj_mul hu, one_mul]

lemma chiZ3_one {ε : EisensteinInt → EisensteinInt} (hone : ε 1 = 1) : chiZ3 ε 1 = 1 := by
  have h := chiZ3_unit_mul ε (u := 1) (α := 1) (Or.inl rfl) rfl rfl
  rw [one_mul, conj_one, one_mul, hone] at h
  exact h

lemma chiZ3_mul {ε : EisensteinInt → EisensteinInt}
    (hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      ε (α * β) = ε α * ε β)
    (z w : EisensteinInt) : chiZ3 ε (z * w) = chiZ3 ε z * chiZ3 ε w := by
  by_cases hz : (z.a + z.b) % 3 = 0
  · rw [chiZ3_ramified ε hz, chiZ3_ramified ε (ramified_mul_left hz), zero_mul]
  by_cases hw : (w.a + w.b) % 3 = 0
  · rw [chiZ3_ramified ε hw, mul_comm z w, chiZ3_ramified ε (ramified_mul_left hw), mul_zero]
  obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hz
  obtain ⟨v, β, hv, k1, k2, rfl⟩ := exists_unit6_mul hw
  have hprod := eis_mod_mul h1 h2 k1 k2
  have e : u * α * (v * β) = (u * v) * (α * β) := by ring
  rw [e, chiZ3_unit_mul ε (isU6_mul hu hv) (by rw [mul_a]; exact hprod.1)
    (by rw [mul_b]; exact hprod.2), chiZ3_unit_mul ε hu h1 h2, chiZ3_unit_mul ε hv k1 k2,
    hmul α β h1 h2 k1 k2, conj_mul]
  ring

lemma chiZ3_congr {ε : EisensteinInt → EisensteinInt} {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    {z z' : EisensteinInt} (h : (m : EisensteinInt) ∣ z - z') : chiZ3 ε z = chiZ3 ε z' := by
  obtain ⟨w, hw⟩ := h
  have ha : z.a = z'.a + (m : ℤ) * w.a := by
    have h1 := congrArg EisensteinInt.a hw
    simp only [sub_a, mul_a, natCast_a, natCast_b] at h1
    linarith
  have hb : z.b = z'.b + (m : ℤ) * w.b := by
    have h1 := congrArg EisensteinInt.b hw
    simp only [sub_b, mul_b, natCast_a, natCast_b] at h1
    linarith
  have key : ∀ x y s t : ℤ, ε ⟨x + (m : ℤ) * s, y + (m : ℤ) * t⟩ = ε ⟨x, y⟩ := fun x y s t ↦ by
    rw [(hper _ _ s).1, (hper _ _ t).2]
  obtain ⟨c, hc⟩ := h3
  have hmc : (m : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc
  have hu : unitPart3 z = unitPart3 z' := by
    unfold unitPart3
    have e1 : z.a % 3 = z'.a % 3 := by rw [ha, hmc, mul_assoc]; omega
    have e2 : z.b % 3 = z'.b % 3 := by rw [hb, hmc, mul_assoc]; omega
    rw [e1, e2]
  unfold chiZ3
  rw [hu]
  congr 1
  generalize (unitPart3 z').conj = v
  have hz : v * z = ⟨(v * z').a + (m : ℤ) * (v * w).a, (v * z').b + (m : ℤ) * (v * w).b⟩ := by
    refine EisensteinInt.ext ?_ ?_
    · simp only [mul_a]; rw [ha, hb]; ring
    · simp only [mul_b]; rw [ha, hb]; ring
  rw [hz, key]

noncomputable def eisOmegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

lemma eisOmegaC_sq : eisOmegaC ^ 2 + eisOmegaC + 1 = 0 := by
  unfold eisOmegaC
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4 : ℂ) * hI

noncomputable def eisToComplex : EisensteinInt →+* ℂ := eisHom eisOmegaC eisOmegaC_sq

lemma eisToComplex_inj : Function.Injective eisToComplex := by
  intro z w h
  have hsub : eisToComplex (z - w) = 0 := by rw [map_sub, h, sub_self]
  unfold eisToComplex eisHom eisOmegaC at hsub
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hsub
  have him : (0 : ℂ).im = 0 := Complex.zero_im
  rw [← hsub] at him
  have heq : (((z - w).a : ℂ) + ((z - w).b : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) =
      ((((z - w).a : ℝ) - ((z - w).b : ℝ) / 2 : ℝ) : ℂ) +
        Complex.I * ((((z - w).b : ℝ) * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add] at him
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hbR : ((z - w).b : ℝ) = 0 := by
    have : ((z - w).b : ℝ) * Real.sqrt 3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hsqrt
  have hb : (z - w).b = 0 := Int.cast_eq_zero.mp hbR
  have hre : (0 : ℂ).re = 0 := Complex.zero_re
  rw [← hsub, heq, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, add_zero, hbR] at hre
  have haR : ((z - w).a : ℝ) = 0 := by linarith
  have ha : (z - w).a = 0 := Int.cast_eq_zero.mp haR
  exact sub_eq_zero.mp (EisensteinInt.ext ha hb)

lemma isUnit_mk3 {m : ℕ} {z : EisensteinInt} (h : IsCoprime z.norm (m : ℤ)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
  obtain ⟨s, t, hst⟩ := h
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
      ((s : EisensteinInt) * z.conj)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} :
    Set EisensteinInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(t : EisensteinInt), ?_⟩
  have hn : z * z.conj = ((z.norm : ℤ) : EisensteinInt) := mul_conj z
  have hst' : (s : EisensteinInt) * ((z.norm : ℤ) : EisensteinInt) +
      (t : EisensteinInt) * (m : EisensteinInt) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → EisensteinInt) hst
  linear_combination (s : EisensteinInt) * hn + hst'

lemma not_dvd_of_isUnit_mk3 {m : ℕ} {k : ℤ}
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
      (k : EisensteinInt))) (d : ℤ) (hdm : d ∣ (m : ℤ)) (hdk : d ∣ k) : IsUnit d := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} :
    Set EisensteinInt))), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  have h1 := congrArg EisensteinInt.a hc
  simp only [sub_a, mul_a, natCast_a, natCast_b, intCast_a, intCast_b, one_a] at h1
  obtain ⟨d1, rfl⟩ := hdk
  obtain ⟨d2, hd2⟩ := hdm
  rw [hd2] at h1
  exact isUnit_of_dvd_one ⟨d1 * w.a - d2 * c.a, by linarith⟩

noncomputable def chi3Fun (ε : EisensteinInt → EisensteinInt) (m : ℕ)
    (x : EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) : ℂ :=
  eisToComplex (chiZ3 ε (Quotient.out x))

lemma chi3Fun_mk {ε : EisensteinInt → EisensteinInt} {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (z : EisensteinInt) :
    chi3Fun ε m (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) =
      eisToComplex (chiZ3 ε z) := by
  unfold chi3Fun
  congr 1
  apply chiZ3_congr h3 hper
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]

noncomputable def chi3Mod {ε : EisensteinInt → EisensteinInt} (hone : ε 1 = 1)
    (hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      ε (α * β) = ε α * ε β)
    {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (hnon : ∀ z : EisensteinInt, chiZ3 ε z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z)) :
    MulChar (EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) ℂ where
  toFun := chi3Fun ε m
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))),
      chi3Fun_mk h3 hper, chiZ3_one hone, map_one]
  map_mul' x y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, chi3Fun_mk h3 hper, chi3Fun_mk h3 hper, chi3Fun_mk h3 hper,
      chiZ3_mul hmul, map_mul]
  map_nonunit' x hx := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    show chi3Fun ε m _ = 0
    rw [chi3Fun_mk h3 hper]
    by_contra h0
    exact hx (hnon z (fun h ↦ h0 (by rw [h, map_zero])))

/-- Six-unit projection identity: `∑_{u ∈ μ₆} ū * (2 (u α).a - (u α).b) = 6 * α` in `ℤ[ω]`. -/
lemma sum_units_proj_eq_six_mul (α : EisensteinInt) :
    (({⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt).sum
      fun u ↦ u.conj * ((2 * (u * α).a - (u * α).b : ℤ) : EisensteinInt)) =
      (6 : EisensteinInt) * α := by
  have hn1 : (⟨1, 0⟩ : EisensteinInt) ∉
      ({⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn2 : (⟨-1, 0⟩ : EisensteinInt) ∉
      ({⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn3 : (⟨0, 1⟩ : EisensteinInt) ∉
      ({⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn4 : (⟨0, -1⟩ : EisensteinInt) ∉
      ({⟨1, 1⟩, ⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  have hn5 : (⟨1, 1⟩ : EisensteinInt) ∉ ({⟨-1, -1⟩} : Finset EisensteinInt) := by decide
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
    Finset.sum_insert hn4, Finset.sum_insert hn5, Finset.sum_singleton]
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)

lemma tsum_chiZ3_div_six {B : ℤ} (hB : B ≠ 0) (n : ℕ) :
    (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
      eisToComplex (chiZ3 (epsSextic B) z) * ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6 =
      ((eisCoeff (epsSextic B) n : ℤ) : ℂ) := by
  classical
  let U : Finset EisensteinInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}
  have hUmem : ∀ u, u ∈ U ↔ IsU6 u := fun u ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, IsU6]
  have hsupp : ∀ z ∉ (U ×ˢ eisSet n).image (fun p : EisensteinInt × EisensteinInt ↦ p.1 * p.2),
      (if z.norm = (n : ℤ) then
        eisToComplex (chiZ3 (epsSextic B) z) * ((2 * z.a - z.b : ℤ) : ℂ) else 0) = 0 := by
    intro z hz
    by_cases hn : z.norm = (n : ℤ)
    · rw [if_pos hn]
      by_cases hram : (z.a + z.b) % 3 = 0
      · rw [chiZ3_ramified _ hram, map_zero, zero_mul]
      · exfalso
        obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hram
        apply hz
        rw [Finset.mem_image]
        refine ⟨(u, α), Finset.mem_product.mpr ⟨(hUmem u).mpr hu,
          eis_mem_set.mpr ⟨?_, h1, h2⟩⟩, rfl⟩
        rw [EisensteinInt.norm_mul, isU6_norm hu, one_mul] at hn
        exact hn
    · rw [if_neg hn]
  have hinj : Set.InjOn (fun p : EisensteinInt × EisensteinInt ↦ p.1 * p.2)
      ((U ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨u, α⟩ hp ⟨u', α'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hα := eis_mem_set.mp hp.2
    have hα' := eis_mem_set.mp hp'.2
    have hu := (hUmem u).mp hp.1
    have hu' := (hUmem u').mp hp'.1
    have he' : u * α = u' * α' := he
    have e1 : u = u' := by
      rw [← unitPart3_unit_mul hu hα.2.1 hα.2.2, he', unitPart3_unit_mul hu' hα'.2.1 hα'.2.2]
    subst e1
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have := isU6_norm hu; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact Prod.ext rfl (mul_left_cancel₀ hu0 he')
  have hinner : ∀ α ∈ eisSet n, ∑ u ∈ U,
      (if (u * α).norm = (n : ℤ) then
        eisToComplex (chiZ3 (epsSextic B) (u * α)) *
          ((2 * (u * α).a - (u * α).b : ℤ) : ℂ) else 0) =
      6 * eisToComplex (eisPsi (epsSextic B) α) := by
    intro α hα
    have hα' := eis_mem_set.mp hα
    have hterm : ∀ u ∈ U,
        (if (u * α).norm = (n : ℤ) then
          eisToComplex (chiZ3 (epsSextic B) (u * α)) *
            ((2 * (u * α).a - (u * α).b : ℤ) : ℂ) else 0) =
        eisToComplex (epsSextic B α *
          (u.conj * ((2 * (u * α).a - (u * α).b : ℤ) : EisensteinInt))) := by
      intro u hu
      have hu' := (hUmem u).mp hu
      rw [if_pos (by rw [EisensteinInt.norm_mul, isU6_norm hu', one_mul]; exact hα'.1),
        chiZ3_unit_mul (epsSextic B) hu' hα'.2.1 hα'.2.2,
        ← map_intCast eisToComplex (2 * (u * α).a - (u * α).b), ← map_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum]
    dsimp only [U]
    rw [sum_units_proj_eq_six_mul α]
    have e : epsSextic B α * ((6 : EisensteinInt) * α) =
        (6 : EisensteinInt) * eisPsi (epsSextic B) α := by unfold eisPsi; ring
    rw [e, map_mul, map_ofNat]
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product_right,
    Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← map_sum,
    mul_div_cancel_left₀ _ (by norm_num : (6 : ℂ) ≠ 0)]
  change eisToComplex (eisTwistSum (eisPsi (epsSextic B)) n) = _
  rw [eisTwistSum_eq_intCast (eisIsTwist_epsSextic hB) n, map_intCast]
  rfl

end DirectWeakBSD_SexticHecke

namespace DirectWeakBSD_Theta3Level

open scoped BigOperators
open Complex Real
open DirectWeakBSD_EisensteinArith
open OMAThetaStep (ee eM FT Per GS ee_add norm_ee eM_add eM_add_mul
  ne_zero_of_im_pos FT_bounded isZero_of_exp_bound det_SL2 smul_rel)
open OMAThetaStep3 (tt3 tt3Dual Th3 Th3Dual norm_tt3 norm_tt3Dual norm_tt3_le
  summable_tt3 summable_tt3Dual summable_Th3 summable_Th3Dual Th3_inversion
  eps3 eps3_mul_self GS_mul_three FT_twist3 Per.twist3 tt3_add_rat tt3Dual_add_rat
  Th3_add_rat Th3_decay Th3Dual_decay four_dvd_of_even_sum differentiableOn_Th3)

/- ### 1. Transformation Under `Γ₀(12 M²)` (`6 ∣ M`) and Cusp Decay at All Cusps -/

theorem Th3_transform_level {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y)
    (a b c d : ℤ) (hdet : a * d - b * (12 * (M : ℤ) ^ 2 * c) = 1) (hd : 0 < d) {τ τ' : ℂ}
    (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (h : τ' * ((12 * (M : ℂ) ^ 2 * c) * τ + d) = a * τ + b) :
    Th3 φ τ' = ((12 * (M : ℂ) ^ 2 * c) * τ + d) ^ 2 * Th3 φ τ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hd
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hdetC : (a : ℂ) * n - b * (12 * (M : ℂ) ^ 2 * c) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1; exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (12 * (M : ℂ) ^ 2 * c) * τ + ((n : ℤ) : ℂ) := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - (12 * (M : ℂ) ^ 2 * c) * (a * τ + b) = 1 := by
      rw [hD]; linear_combination hdetC
    rw [h0, ← h] at h1; simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (b : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (b : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]; exact hτ'
  have hσ : σ * (n * D) = τ := by
    have h1 : (τ' - (b : ℂ) / n) * (n * D) = (τ' * D) * n - b * D := by field_simp
    rw [hσdef, h1, h, hD]; linear_combination τ * hdetC
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσim
  have hcopZ : IsCoprime (n : ℤ) (M : ℤ) := ⟨a, -(12 * (M : ℤ) * b * c), by linear_combination hdet⟩
  have hcop : Nat.Coprime M n := Nat.isCoprime_iff_coprime.mp hcopZ.symm
  have hcop6 : Nat.Coprime 6 n := hcop.coprime_dvd_left h6
  have hk : IsCoprime (b * (M : ℤ) ^ 2) (n : ℤ) := ⟨-(12 * c), a, by linear_combination hdet⟩
  have hdvd : (n : ℤ) ∣ 12 * (b * (M : ℤ) ^ 2) * c + 1 := ⟨a, by linear_combination -hdet⟩
  have hG := GS_mul_three n hcop6 (b * (M : ℤ) ^ 2) hk
  have hεn : ∀ x y : ℤ, φ ((n : ℤ) * x) ((n : ℤ) * y) = eps3 (n : ℤ) * φ x y := hε n hcopZ
  have s1 : Th3 φ τ' = Th3 (fun x y ↦ φ x y * eM n (b * (x ^ 2 + 3 * y ^ 2))) σ :=
    Th3_add_rat φ b σ τ' (by rw [hσdef]; ring)
  have s2 := Th3_inversion (Nat.mul_pos hM hn) (Per.twist3 hφ hn b) hσim
  have e1 : -1 / (12 * ((M * n : ℕ) : ℂ) ^ 2 * σ) =
      ((-c : ℤ) : ℂ) / n + -1 / (12 * (M : ℂ) ^ 2 * τ) := by
    have hσ' : σ = τ / (n * D) := (eq_div_iff (mul_ne_zero hnC hD0)).mpr hσ
    rw [hσ']; push_cast; field_simp; rw [hD]; ring
  have s3 : Th3Dual (FT (M * n) (fun x y ↦ φ x y * eM n (b * (x ^ 2 + 3 * y ^ 2))))
      (-1 / (12 * ((M * n : ℕ) : ℂ) ^ 2 * σ)) =
        n * Th3Dual (FT M φ) (-1 / (12 * (M : ℂ) ^ 2 * τ)) := by
    unfold Th3Dual
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [tt3Dual_add_rat (-c) _ _ e1 p]
    have h1 := FT_twist3 hM hn hcop hφ (eps3 (n : ℤ)) hεn (eps3_mul_self _) b c hdvd hG p.1 p.2
    rw [neg_mul]
    linear_combination tt3Dual (-1 / (12 * (M : ℂ) ^ 2 * τ)) p * h1
  have s4 := Th3_inversion hM hφ hτ
  rw [s1, s2, s3, s4]
  have hτ2 : τ ^ 2 = σ ^ 2 * (n * D) ^ 2 := by rw [← hσ]; ring
  rw [hτ2]
  push_cast
  field_simp

theorem Th3_quarter_cusp_pos_level {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 48 * (M : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th3 φ (τ' / 4)‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1)) := by
  obtain ⟨cNat, rfl⟩ : ∃ cNat : ℕ, c = (cNat : ℤ) := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  have hcNat : 0 < cNat := by exact_mod_cast hc
  set n : ℕ := 4 * cNat
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨C, hC⟩ := FT_bounded (M * n) (fun x y ↦ φ x y * eM n (a * (x ^ 2 + 3 * y ^ 2)))
  refine ⟨1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) *
      (C * ∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖),
    fun τ τ' hτ hτ' h ↦ ?_⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcC : (cNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcNat.ne'
  have hsqrt0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hdetC : (a : ℂ) * d - b * cNat = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1; exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (cNat : ℂ) * τ + d := ⟨_, rfl⟩
  have hD' : (((cNat : ℤ) : ℂ) * τ + d) = D := by rw [hD]; push_cast; rfl
  rw [hD'] at h ⊢
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - cNat * (a * τ + b) = 1 := by rw [hD]; linear_combination hdetC
    rw [h0, ← h] at h1; simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' / 4 - (a : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e1 : τ' / 4 = ((1 / 4 : ℝ) : ℂ) * τ' := by push_cast; ring
    have e2 : (a : ℂ) / n = (((a : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e1, Complex.im_ofReal_mul, e2, Complex.ofReal_im, sub_zero]
    positivity
  have hσ : σ = -1 / ((n : ℂ) * D) := by
    apply (eq_div_iff (mul_ne_zero hnC hD0)).mpr
    have hn_eq : (n : ℂ) = 4 * (cNat : ℂ) := by dsimp [n]; push_cast; ring
    have h1 : (τ' / 4 - (a : ℂ) / (4 * (cNat : ℂ))) * (4 * (cNat : ℂ) * D) =
        (τ' * D) * cNat - a * D := by field_simp
    rw [hσdef, hn_eq, h1, h, hD]
    linear_combination -hdetC
  have s1 : Th3 φ (τ' / 4) = Th3 (fun x y ↦ φ x y * eM n (a * (x ^ 2 + 3 * y ^ 2))) σ :=
    Th3_add_rat φ a σ (τ' / 4) (by rw [hσdef]; ring)
  have s2 := Th3_inversion (Nat.mul_pos hM hn) (Per.twist3 hφ hn a) hσim
  have e1 : -1 / (12 * ((M * n : ℕ) : ℂ) ^ 2 * σ) = D / (12 * (M : ℂ) ^ 2 * (n : ℂ)) := by
    rw [hσ]; push_cast; field_simp
  have him : (D / (12 * (M : ℂ) ^ 2 * (n : ℂ))).im = τ.im / (48 * (M : ℝ) ^ 2) := by
    have hn_eq : (n : ℂ) = 4 * (cNat : ℂ) := by dsimp [n]; push_cast; ring
    have hcR : (cNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcNat.ne'
    have e : D / (12 * (M : ℂ) ^ 2 * (n : ℂ)) =
        ((1 / (48 * (M : ℝ) ^ 2) : ℝ) : ℂ) * τ +
          (((d : ℝ) / (48 * (M : ℝ) ^ 2 * cNat) : ℝ) : ℂ) := by
      rw [hD, hn_eq]; push_cast; field_simp; ring
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; ring
  have hge : 1 ≤ (D / (12 * (M : ℂ) ^ 2 * (n : ℂ))).im := by
    rw [him, le_div_iff₀ (by positivity)]
    linarith
  have s3 := Th3Dual_decay hC hge
  have e2 : ‖Complex.I / (4 * (Real.sqrt 3 : ℂ) * ((M * n : ℕ) : ℂ) ^ 3 * σ ^ 2)‖ =
      1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) * ‖D‖ ^ 2 := by
    have h1 : Complex.I / (4 * (Real.sqrt 3 : ℂ) * ((M * n : ℕ) : ℂ) ^ 3 * σ ^ 2) =
        Complex.I * D ^ 2 / (4 * (Real.sqrt 3 : ℂ) * (M : ℂ) ^ 3 * (n : ℂ)) := by
      rw [hσ]; push_cast; field_simp
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [h1, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul, norm_mul, norm_mul,
      norm_pow, Complex.norm_of_nonneg hsqrt_pos.le, Complex.norm_natCast, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    ring
  rw [him] at s3
  rw [s1, s2, e1, norm_mul, e2]
  calc 1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) * ‖D‖ ^ 2 *
        ‖Th3Dual (FT (M * n) fun x y ↦ φ x y * eM n (a * (x ^ 2 + 3 * y ^ 2)))
          (D / (12 * (M : ℂ) ^ 2 * (n : ℂ)))‖
      ≤ 1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) * ‖D‖ ^ 2 *
          (C * (∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) *
            Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1))) :=
        mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = 1 / (4 * Real.sqrt 3 * (M : ℝ) ^ 3 * (n : ℝ)) *
          (C * ∑' p : ℤ × ℤ, ‖tt3Dual Complex.I p‖) * ‖D‖ ^ 2 *
          Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1)) := by ring

theorem Th3_quarter_cusp_level {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 48 * (M : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th3 φ (τ' / 4)‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (48 * (M : ℝ) ^ 2) - 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨K, hK⟩ := Th3_quarter_cusp_pos_level hM hφ (-a) (-b) (-c) (-d)
      (by rw [neg_mul_neg, neg_mul_neg]; exact hdet) (by linarith)
    refine ⟨K, fun τ τ' hτ hτ' h ↦ ?_⟩
    have h' : τ' * (((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) := by push_cast; linear_combination -h
    have h1 := hK τ τ' hτ hτ' h'
    have e : ‖((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)‖ = ‖(c : ℂ) * τ + d‖ := by
      rw [← norm_neg ((c : ℂ) * τ + d)]; congr 1; push_cast; ring
    rwa [e] at h1
  · exact Th3_quarter_cusp_pos_level hM hφ a b c d hdet hpos

lemma Th3_even_add_quarter {φ : ℤ → ℤ → ℂ} (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0)
    (σ : ℂ) (k : ℤ) :
    Th3 φ (σ + (k : ℂ) / 4) = Th3 φ σ := by
  unfold Th3
  refine tsum_congr fun p ↦ ?_
  by_cases hp : (p.1 + p.2) % 2 = 0
  · obtain ⟨m, hm⟩ := four_dvd_of_even_sum hp
    unfold tt3
    have e : ((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * (σ + (k : ℂ) / 4) =
        ((p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2) * σ + ((m * k : ℤ) : ℂ) := by
      have hmC : (p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2 = 4 * (m : ℂ) := by exact_mod_cast hm
      rw [hmC]; push_cast; field_simp
    have hee : ee (((m * k : ℤ) : ℂ)) = 1 := by
      unfold ee
      have e2 : 2 * (π : ℂ) * Complex.I * ((m * k : ℤ) : ℂ) =
          ((m * k : ℤ) : ℂ) * (2 * π * Complex.I) := by ring
      rw [e2, Complex.exp_int_mul_two_pi_mul_I]
    rw [e, ee_add, hee, mul_one]
  · rw [heven p.1 p.2 hp, zero_mul, zero_mul]

/- ### 2. Weight-2 Cusp Form `cuspTh3` on `Γ₀(3 M²)` (`6 ∣ M`) -/

section CuspFormLevel

open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

noncomputable def fTh3 (φ : ℤ → ℤ → ℂ) (τ : ℍ) : ℂ := 1 / 6 * Th3 φ ((τ : ℂ) / 4)

lemma mdiff_fTh3 {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fTh3 φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ z / 4) {z : ℂ | 0 < z.im} := by fun_prop
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z / 4) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := by
    intro z hz
    show 0 < (z / 4).im
    have e : z / 4 = ((1 / 4 : ℝ) : ℂ) * z := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have hz' : 0 < z.im := hz
    positivity
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / 6 * Th3 φ (z / 4)) {z : ℂ | 0 < z.im} :=
    ((differentiableOn_Th3 hb).comp h1 hmaps).const_mul _
  refine h2.congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, fTh3]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz']

lemma fTh3_zero {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    IsZeroAtImInfty (fTh3 φ) := by
  obtain ⟨C, hC⟩ := hb
  refine isZero_of_exp_bound (fTh3 φ) (1 / 6 * (C * ∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖))
    4 (π / 2) (2 * π) (by positivity) fun z hz ↦ ?_
  have him : ((z : ℂ) / 4).im = z.im / 4 := by
    have e : (z : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * (z : ℂ) := by push_cast; ring
    rw [e, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]; ring
  have hge : 1 ≤ ((z : ℂ) / 4).im := by rw [him]; linarith
  have h := Th3_decay hC hge
  have e : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  have e2 : -(π / 2) * z.im + 2 * π = -2 * π * (((z : ℂ) / 4).im - 1) := by rw [him]; ring
  unfold fTh3
  rw [norm_mul, e, e2]
  calc 1 / 6 * ‖Th3 φ ((z : ℂ) / 4)‖
      ≤ 1 / 6 * (C * (∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) *
          Real.exp (-2 * π * (((z : ℂ) / 4).im - 1))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1 / 6 * (C * ∑' p : ℤ × ℤ, ‖tt3 Complex.I p‖) *
          Real.exp (-2 * π * (((z : ℂ) / 4).im - 1)) := by ring

lemma slash_fTh3_apply (φ : ℤ → ℤ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fTh3 φ) ∣[(2 : ℤ)] γ) z = 1 / 6 * Th3 φ (((γ • z : ℍ) : ℂ) / 4) *
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  simp [denom, fTh3]

lemma fTh3_slash_zero {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fTh3 φ) ∣[(2 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    refine UpperHalfPlane.IsZeroAtImInfty.slash 2 ?_ (fTh3_zero (hφ.bounded hM))
    simp [hc]
  · obtain ⟨K, hK⟩ := Th3_quarter_cusp_level hM hφ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_SL2 γ) hc
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    refine isZero_of_exp_bound _ (1 / 6 * K) (48 * (M : ℝ) ^ 2)
      (2 * π / (48 * (M : ℝ) ^ 2)) (2 * π) (by positivity) fun z hz ↦ ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [denom] using h1
    have h1 := hK (z : ℂ) ((γ • z : ℍ) : ℂ) hz (γ • z).im_pos (smul_rel γ z)
    have e : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    have e2 : -(2 * π / (48 * (M : ℝ) ^ 2)) * z.im + 2 * π =
        -2 * π * ((z : ℂ).im / (48 * (M : ℝ) ^ 2) - 1) := by
      rw [UpperHalfPlane.coe_im]; ring
    rw [slash_fTh3_apply, norm_mul, norm_mul, e, norm_zpow, zpow_neg, e2]
    have e3 : ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ (2 : ℤ) =
        ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 := by norm_cast
    rw [e3]
    calc 1 / 6 * ‖Th3 φ (((γ • z : ℍ) : ℂ) / 4)‖ *
          (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹
        ≤ 1 / 6 * (K * ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 *
            Real.exp (-2 * π * ((z : ℂ).im / (48 * (M : ℝ) ^ 2) - 1))) *
            (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / 6 * K * Real.exp (-2 * π * ((z : ℂ).im / (48 * (M : ℝ) ^ 2) - 1)) := by field_simp

lemma fTh3_slash {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0)
    (hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (3 * M ^ 2)) :
    (fTh3 φ) ∣[(2 : ℤ)] γ = fTh3 φ := by
  funext z
  have hdet := det_SL2 γ
  obtain ⟨c, hc⟩ : ((3 * M ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hc' : γ 1 0 = 3 * (M : ℤ) ^ 2 * c := by rw [hc]; push_cast; ring
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have hrel := smul_rel γ z
  have hcC : ((γ 1 0 : ℤ) : ℂ) = 3 * (M : ℂ) ^ 2 * c := by rw [hc']; push_cast; ring
  obtain ⟨m₆, hm₆⟩ := id h6
  have key_pos : ∀ (a b c₀ d : ℤ), a * d - b * (3 * (M : ℤ) ^ 2 * c₀) = 1 → 0 < d →
      ∀ τ' : ℂ, 0 < τ'.im → τ' * ((3 * (M : ℂ) ^ 2 * c₀) * z + d) = a * z + b →
      Th3 φ (τ' / 4) = ((3 * (M : ℂ) ^ 2 * c₀) * z + d) ^ 2 * Th3 φ ((z : ℂ) / 4) := by
    intro a b c₀ d hdet₀ hd₀ τ' hτ' hrel₀
    have hd_odd : Odd d := by
      have hM_eq : (M : ℤ) = 6 * (m₆ : ℤ) := by exact_mod_cast hm₆
      have h1 : Odd (a * d) :=
        ⟨54 * (m₆ : ℤ) ^ 2 * b * c₀, by rw [hM_eq] at hdet₀; linear_combination hdet₀⟩
      exact (Int.odd_mul.mp h1).2
    obtain ⟨j, hj⟩ := hd_odd
    let B₀ : ℤ := -(b * j * (j + 1))
    have h4B : b * (1 - d ^ 2) = 4 * B₀ := by dsimp [B₀]; rw [hj]; ring
    let a₁ : ℤ := a - 3 * (M : ℤ) ^ 2 * c₀ * d * b
    have hdet₁ : a₁ * d - B₀ * (12 * (M : ℤ) ^ 2 * c₀) = 1 := by
      have : a₁ * d - 4 * B₀ * (3 * (M : ℤ) ^ 2 * c₀) = 1 := by
        dsimp [a₁]; rw [← h4B]; linear_combination hdet₀
      linear_combination this
    set σ' : ℂ := τ' / 4 + ((-d * b : ℤ) : ℂ) / 4
    have hσ'im : 0 < σ'.im := by
      have e : σ' = ((1 / 4 : ℝ) : ℂ) * τ' + (((-d * b : ℝ) / 4 : ℝ) : ℂ) := by
        dsimp [σ']; push_cast; ring
      rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      positivity
    have hzim : 0 < ((z : ℂ) / 4).im := by
      have hz0 : 0 < (z : ℂ).im := z.im_pos
      have e : (z : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * (z : ℂ) := by push_cast; ring
      rw [e, Complex.im_ofReal_mul]; positivity
    have hrel₁ : σ' * ((12 * (M : ℂ) ^ 2 * c₀) * ((z : ℂ) / 4) + d) =
        a₁ * ((z : ℂ) / 4) + B₀ := by
      have h4BC : (b : ℂ) * (1 - (d : ℂ) ^ 2) = 4 * (B₀ : ℂ) := by
        have := congrArg (Int.cast : ℤ → ℂ) h4B; push_cast at this; exact this
      dsimp [σ', a₁]
      push_cast
      have hlin : (τ' * ((3 * (M : ℂ) ^ 2 * c₀) * z + d) +
            (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 =
          ((a : ℂ) * z + b + (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 := by
        rw [hrel₀]
      calc (τ' / 4 + -(d : ℂ) * b / 4) * ((12 * (M : ℂ) ^ 2 * c₀) * ((z : ℂ) / 4) + d)
          = (τ' * ((3 * (M : ℂ) ^ 2 * c₀) * z + d) +
              (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 := by ring
        _ = ((a : ℂ) * z + b + (-(d : ℂ) * b) * ((3 * (M : ℂ) ^ 2 * c₀) * z + d)) / 4 := hlin
        _ = ((a : ℂ) - 3 * (M : ℂ) ^ 2 * c₀ * d * b) * ((z : ℂ) / 4) +
              ((b : ℂ) * (1 - (d : ℂ) ^ 2)) / 4 := by ring
        _ = ((a : ℂ) - 3 * (M : ℂ) ^ 2 * c₀ * d * b) * ((z : ℂ) / 4) + B₀ := by rw [h4BC]; ring
    have htr := Th3_transform_level hM h6 hφ hε a₁ B₀ c₀ d hdet₁ hd₀ hzim hσ'im hrel₁
    have hq := Th3_even_add_quarter heven (τ' / 4) (-d * b)
    change Th3 φ σ' = Th3 φ (τ' / 4) at hq
    rw [← hq, htr]
    congr 2; ring
  have key : Th3 φ (((γ • z : ℍ) : ℂ) / 4) =
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Th3 φ ((z : ℂ) / 4) := by
    rcases lt_trichotomy (γ 1 1) 0 with hd | hd | hd
    · have h1 := key_pos (-(γ 0 0)) (-(γ 0 1)) (-c) (-(γ 1 1))
        (by linear_combination hdet + γ 0 1 * hc') (by linarith) ((γ • z : ℍ) : ℂ) (γ • z).im_pos
        (by rw [hcC] at hrel; push_cast; linear_combination -hrel)
      rw [h1, hcC]; push_cast; ring
    · exfalso
      rw [hd, hc'] at hdet
      have hM_eq : (M : ℤ) = 6 * (m₆ : ℤ) := by exact_mod_cast hm₆
      have h4 : (4 : ℤ) ∣ 1 :=
        ⟨-(27 * (m₆ : ℤ) ^ 2 * γ 0 1 * c), by rw [hM_eq] at hdet; linear_combination -hdet⟩
      exact absurd h4 (by decide)
    · have h1 := key_pos (γ 0 0) (γ 0 1) c (γ 1 1)
        (by linear_combination hdet + γ 0 1 * hc') hd ((γ • z : ℍ) : ℂ) (γ • z).im_pos
        (by rw [hcC] at hrel; exact hrel)
      rw [h1, hcC]
  rw [slash_fTh3_apply, key]
  unfold fTh3
  have e : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) =
      ((((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [e]; field_simp

noncomputable def cuspTh3 {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {φ : ℤ → ℤ → ℂ} (hφ : Per M φ)
    (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0)
    (hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y) :
    CuspForm ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
    where
  toFun := fTh3 φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact fTh3_slash hM h6 hφ heven hε γ hγ
  holo' := mdiff_fTh3 (hφ.bounded hM)
  zero_at_cusps' := by
    intro c hc
    have : NeZero (3 * M ^ 2) := ⟨by positivity⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact fTh3_slash_zero hM hφ γ

/- ### 3. `q`-Expansion & Final Proof of `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H1` -/

noncomputable def coeffTh3 (φ : ℤ → ℤ → ℂ) (n : ℕ) : ℂ :=
  (∑' p : ℤ × ℤ, if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then
    φ p.1 p.2 * (p.1 : ℂ) else 0) / 6

lemma hasSum_coeffTh3 {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C)
    (heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ coeffTh3 φ n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (fTh3 φ τ) := by
  classical
  have hzim : 0 < ((τ : ℂ) / 4).im := by
    have hτ0 : 0 < (τ : ℂ).im := τ.im_pos
    have e : (τ : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * (τ : ℂ) := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]; positivity
  let g : ℤ × ℤ → ℂ := fun p ↦ φ p.1 p.2 * tt3 ((τ : ℂ) / 4) p
  let idx : ℤ × ℤ → ℕ := fun p ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat
  have h0 : HasSum g (Th3 φ ((τ : ℂ) / 4)) := (summable_Th3 hb hzim).hasSum
  have h1 := h0.tsum_fiberwise idx
  have h2 := h1.mul_left (1 / 6 : ℂ)
  refine h2.congr_fun fun n ↦ ?_
  rw [tsum_subtype (idx ⁻¹' {n}) g]
  have key : ∀ p : ℤ × ℤ,
      ((idx ⁻¹' {n}).indicator g) p =
      (if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then φ p.1 p.2 * (p.1 : ℂ) else 0) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    intro p
    by_cases hp_supp : (p.1 + p.2) % 2 = 0
    · obtain ⟨m, hm⟩ := four_dvd_of_even_sum hp_supp
      have hm_nn : 0 ≤ m := by
        have : 0 ≤ p.1 ^ 2 + 3 * p.2 ^ 2 := by positivity
        linarith
      have hdiv4 : (p.1 ^ 2 + 3 * p.2 ^ 2) / 4 = m := by omega
      by_cases h : p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ)
      · have hmn : m = n := by omega
        have hmem : p ∈ ((fun p : ℤ × ℤ ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat)) ⁻¹' {n} := by
          show ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat = n
          rw [hdiv4, hmn, Int.toNat_natCast]
        rw [Set.indicator_of_mem hmem, if_pos h]
        dsimp only [g]
        have e : tt3 ((τ : ℂ) / 4) p = (p.1 : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
          unfold tt3 ee Function.Periodic.qParam
          rw [← Complex.exp_nat_mul]
          congr 2
          have hC : (p.1 : ℂ) ^ 2 + 3 * (p.2 : ℂ) ^ 2 = 4 * (n : ℂ) := by exact_mod_cast h
          rw [hC]; simp; field_simp
        rw [e]; ring
      · have hmem : p ∉ ((fun p : ℤ × ℤ ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat)) ⁻¹' {n} := by
          intro hp_in
          have hto : m.toNat = n := by simpa [hdiv4] using hp_in
          have hmn : m = n := by rw [← hto, Int.toNat_of_nonneg hm_nn]
          exact h (by linarith)
        rw [Set.indicator_of_notMem hmem, if_neg h, zero_mul]
    · have hphi0 : φ p.1 p.2 = 0 := heven p.1 p.2 hp_supp
      by_cases hmem : p ∈ ((fun p : ℤ × ℤ ↦ ((p.1 ^ 2 + 3 * p.2 ^ 2) / 4).toNat)) ⁻¹' {n}
      · rw [Set.indicator_of_mem hmem]; dsimp only [g]; rw [hphi0]; split_ifs <;> ring
      · rw [Set.indicator_of_notMem hmem, hphi0]; split_ifs <;> ring
  rw [tsum_congr key, tsum_mul_right]
  unfold coeffTh3
  rw [smul_eq_mul]; ring

theorem prime_dvd_level3 {m : ℕ} (h6 : 6 ∣ m) (p : ℕ) (hp : p.Prime) :
    p ∣ 3 * (2 * m) ^ 2 ↔ p ∣ m := by
  have heq : 3 * (2 * m) ^ 2 = 2 ^ 2 * 3 * m ^ 2 := by ring
  rw [heq]
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h12 | hm2
    · rcases (Nat.Prime.dvd_mul hp).mp h12 with h4 | h3
      · exact (hp.dvd_of_dvd_pow h4).trans ((by norm_num : 2 ∣ 6).trans h6)
      · exact h3.trans ((by norm_num : 3 ∣ 6).trans h6)
    · exact hp.dvd_of_dvd_pow hm2
  · intro h
    exact Dvd.dvd.mul_left (h.trans (dvd_pow_self m two_ne_zero)) (2 ^ 2 * 3)

theorem theta3_level (m : ℕ) (hm : 0 < m) (h6 : 6 ∣ m)
    (χ : MulChar (EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) ℂ)
    (hint : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1) :
    ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
            χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) *
              ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6 := by
  classical
  set M : ℕ := 2 * m
  have hM : 0 < M := Nat.mul_pos (by norm_num) hm
  have h6M : 6 ∣ M := h6.trans (dvd_mul_left m 2)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ → ℤ → ℂ, φ = fun x y ↦
      if (x + y) % 2 = 0 then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
          ⟨(x + y) / 2, y⟩)
      else 0 := ⟨_, rfl⟩
  have heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0 := fun x y hne ↦ by
    rw [hφdef]; simp only [if_neg hne]
  have hφ : Per M φ := by
    intro x y k
    have hM_cast : (M : ℤ) = 2 * (m : ℤ) := by simp [M]
    have hMk : (M : ℤ) * k = 2 * ((m : ℤ) * k) := by rw [hM_cast]; ring
    rw [hφdef]
    constructor
    · simp only
      have hmod : (x + (M : ℤ) * k + y) % 2 = (x + y) % 2 := by rw [hMk]; omega
      rw [hmod]
      by_cases he : (x + y) % 2 = 0
      · rw [if_pos he, if_pos he]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv : (x + (M : ℤ) * k + y) / 2 = (x + y) / 2 + (m : ℤ) * k := by
          rw [hMk]; omega
        rw [hdiv]
        exact ⟨⟨k, 0⟩, by refine EisensteinInt.ext ?_ ?_ <;> simp⟩
      · rw [if_neg he, if_neg he]
    · simp only
      have hmod : (x + (y + (M : ℤ) * k)) % 2 = (x + y) % 2 := by rw [hMk]; omega
      rw [hmod]
      by_cases he : (x + y) % 2 = 0
      · rw [if_pos he, if_pos he]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv : (x + (y + (M : ℤ) * k)) / 2 = (x + y) / 2 + (m : ℤ) * k := by
          rw [hMk]; omega
        rw [hdiv, hM_cast]
        exact ⟨⟨k, 2 * k⟩, by refine EisensteinInt.ext (by simp) (by simp; ring)⟩
      · rw [if_neg he, if_neg he]
  have hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y := by
    intro d hd x y
    obtain ⟨u, v, huv⟩ := hd
    have hM_cast : (M : ℤ) = 2 * (m : ℤ) := by simp [M]
    have hd_odd : d % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one d with h0 | h1
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
        have h21 : (2 : ℤ) ∣ 1 := ⟨u * j + v * (m : ℤ), by rw [hM_cast] at huv; linear_combination -huv⟩
        omega
      · exact h1
    have hunit : IsUnit (Ideal.Quotient.mk
        (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) (d : EisensteinInt)) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (u : EisensteinInt)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(2 * (v : EisensteinInt)), ?_⟩
      have huv' : u * d + 2 * v * (m : ℤ) = 1 := by rw [hM_cast] at huv; linarith
      have h1 : (u : EisensteinInt) * (d : EisensteinInt) +
          2 * (v : EisensteinInt) * (m : EisensteinInt) = 1 := by
        have hcast := congrArg (Int.cast : ℤ → EisensteinInt) huv'
        push_cast at hcast
        exact hcast
      linear_combination h1
    rw [hφdef]
    simp only
    have hmod_iff : (d * x + d * y) % 2 = 0 ↔ (x + y) % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
      have e : (2 * j + 1) * x + (2 * j + 1) * y = 2 * (j * (x + y)) + (x + y) := by ring
      rw [e]; omega
    by_cases he : (x + y) % 2 = 0
    · rw [if_pos (hmod_iff.mpr he), if_pos he]
      obtain ⟨r, hr⟩ : ∃ r, x + y = 2 * r := ⟨(x + y) / 2, by omega⟩
      have hdiv1 : (x + y) / 2 = r := by omega
      have hdiv2 : (d * x + d * y) / 2 = d * r := by
        have : d * x + d * y = 2 * (d * r) := by linear_combination d * hr
        omega
      have hmulZ : (⟨d * r, d * y⟩ : EisensteinInt) = (d : EisensteinInt) * ⟨r, y⟩ := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [hdiv1, hdiv2, hmulZ, map_mul, map_mul, hint d hunit]
      rfl
    · rw [if_neg (mt hmod_iff.mp he), if_neg he, mul_zero]
  refine ⟨3 * M ^ 2, by positivity, fun p hp ↦ prime_dvd_level3 h6 p hp,
    cuspTh3 hM h6M hφ heven hε, fun n ↦ ?_⟩
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := coeffTh3 φ) one_pos hper
    (f := cuspTh3 hM h6M hφ heven hε) (fun τ ↦ hasSum_coeffTh3 (hφ.bounded hM) heven τ) n
  rw [← h1]
  unfold coeffTh3
  congr 1
  let ι : EisensteinInt → ℤ × ℤ := fun z ↦ (2 * z.a - z.b, z.b)
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ heq
    have h2 : z₁.b = z₂.b := (Prod.mk.inj heq).2
    have h1' : 2 * z₁.a - z₁.b = 2 * z₂.a - z₂.b := (Prod.mk.inj heq).1
    exact EisensteinInt.ext (by omega) h2
  have hsupp : Function.support
      (fun p : ℤ × ℤ ↦ if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then φ p.1 p.2 * (p.1 : ℂ) else 0)
      ⊆ Set.range ι := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases he : (p.1 + p.2) % 2 = 0
    · exact ⟨⟨(p.1 + p.2) / 2, p.2⟩, Prod.ext (by dsimp [ι]; omega) rfl⟩
    · exfalso
      apply hp
      rw [heven p.1 p.2 he, zero_mul]
      split_ifs <;> rfl
  rw [← hι_inj.tsum_eq hsupp]
  refine tsum_congr fun z ↦ ?_
  dsimp only [ι]
  have hnorm_iff : ((2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 4 * (n : ℤ)) ↔ (z.norm = (n : ℤ)) := by
    rw [← EisensteinInt.four_mul_norm z]
    omega
  have hphi_z : φ (2 * z.a - z.b) z.b =
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
    rw [hφdef]
    simp only
    have he : (2 * z.a - z.b + z.b) % 2 = 0 := by omega
    have hd : (2 * z.a - z.b + z.b) / 2 = z.a := by omega
    rw [if_pos he, hd]
  simp only [hnorm_iff, hphi_z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

end CuspFormLevel

end DirectWeakBSD_Theta3Level

namespace DirectWeakBSD_J0FullModularityA

open scoped BigOperators
open Complex Real
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_CubicRecip
open DirectWeakBSD_SexticHecke
open DirectWeakBSD_Theta3Level
open OMAThetaStep (Per)
open OMAThetaStep3 (eps3)

/- ### 1. `theta3_level_three`: `3 ∣ m` Suffices Since `M = 2 * m` Automatically Has `6 ∣ M` -/

section Theta3Three
open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

theorem theta3_level_three (m : ℕ) (hm : 0 < m) (h3 : 3 ∣ m)
    (χ : MulChar (EisensteinInt ⧸ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) ℂ)
    (hint : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1) :
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
            χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) *
              ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6 := by
  classical
  set M : ℕ := 2 * m
  have hM : 0 < M := Nat.mul_pos (by norm_num) hm
  have h6M : 6 ∣ M := by
    obtain ⟨t, ht⟩ := h3
    exact ⟨t, by dsimp [M]; rw [ht]; ring⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ → ℤ → ℂ, φ = fun x y ↦
      if (x + y) % 2 = 0 then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
          ⟨(x + y) / 2, y⟩)
      else 0 := ⟨_, rfl⟩
  have heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → φ x y = 0 := fun x y hne ↦ by
    rw [hφdef]; simp only [if_neg hne]
  have hφ : Per M φ := by
    intro x y k
    have hM_cast : (M : ℤ) = 2 * (m : ℤ) := by simp [M]
    have hMk : (M : ℤ) * k = 2 * ((m : ℤ) * k) := by rw [hM_cast]; ring
    rw [hφdef]
    constructor
    · simp only
      have hmod : (x + (M : ℤ) * k + y) % 2 = (x + y) % 2 := by rw [hMk]; omega
      rw [hmod]
      by_cases he : (x + y) % 2 = 0
      · rw [if_pos he, if_pos he]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv : (x + (M : ℤ) * k + y) / 2 = (x + y) / 2 + (m : ℤ) * k := by
          rw [hMk]; omega
        rw [hdiv]
        exact ⟨⟨k, 0⟩, by refine EisensteinInt.ext ?_ ?_ <;> simp⟩
      · rw [if_neg he, if_neg he]
    · simp only
      have hmod : (x + (y + (M : ℤ) * k)) % 2 = (x + y) % 2 := by rw [hMk]; omega
      rw [hmod]
      by_cases he : (x + y) % 2 = 0
      · rw [if_pos he, if_pos he]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv : (x + (y + (M : ℤ) * k)) / 2 = (x + y) / 2 + (m : ℤ) * k := by
          rw [hMk]; omega
        rw [hdiv, hM_cast]
        exact ⟨⟨k, 2 * k⟩, by refine EisensteinInt.ext (by simp) (by simp; ring)⟩
      · rw [if_neg he, if_neg he]
  have hε : ∀ d : ℤ, IsCoprime d (M : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps3 d * φ x y := by
    intro d hd x y
    obtain ⟨u, v, huv⟩ := hd
    have hM_cast : (M : ℤ) = 2 * (m : ℤ) := by simp [M]
    have hd_odd : d % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one d with h0 | h1
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
        have h21 : (2 : ℤ) ∣ 1 := ⟨u * j + v * (m : ℤ), by rw [hM_cast] at huv; linear_combination -huv⟩
        omega
      · exact h1
    have hunit : IsUnit (Ideal.Quotient.mk
        (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) (d : EisensteinInt)) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (u : EisensteinInt)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(2 * (v : EisensteinInt)), ?_⟩
      have huv' : u * d + 2 * v * (m : ℤ) = 1 := by rw [hM_cast] at huv; linarith
      have h1 : (u : EisensteinInt) * (d : EisensteinInt) +
          2 * (v : EisensteinInt) * (m : EisensteinInt) = 1 := by
        have hcast := congrArg (Int.cast : ℤ → EisensteinInt) huv'
        push_cast at hcast
        exact hcast
      linear_combination h1
    rw [hφdef]
    simp only
    have hmod_iff : (d * x + d * y) % 2 = 0 ↔ (x + y) % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
      have e : (2 * j + 1) * x + (2 * j + 1) * y = 2 * (j * (x + y)) + (x + y) := by ring
      rw [e]; omega
    by_cases he : (x + y) % 2 = 0
    · rw [if_pos (hmod_iff.mpr he), if_pos he]
      obtain ⟨r, hr⟩ : ∃ r, x + y = 2 * r := ⟨(x + y) / 2, by omega⟩
      have hdiv1 : (x + y) / 2 = r := by omega
      have hdiv2 : (d * x + d * y) / 2 = d * r := by
        have : d * x + d * y = 2 * (d * r) := by linear_combination d * hr
        omega
      have hmulZ : (⟨d * r, d * y⟩ : EisensteinInt) = (d : EisensteinInt) * ⟨r, y⟩ := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [hdiv1, hdiv2, hmulZ, map_mul, map_mul, hint d hunit]
      rfl
    · rw [if_neg (mt hmod_iff.mp he), if_neg he, mul_zero]
  refine ⟨3 * M ^ 2, by positivity, cuspTh3 hM h6M hφ heven hε, fun n ↦ ?_⟩
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := coeffTh3 φ) one_pos hper
    (f := cuspTh3 hM h6M hφ heven hε) (fun τ ↦ hasSum_coeffTh3 (hφ.bounded hM) heven τ) n
  rw [← h1]
  unfold coeffTh3
  congr 1
  let ι : EisensteinInt → ℤ × ℤ := fun z ↦ (2 * z.a - z.b, z.b)
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ heq
    have h2 : z₁.b = z₂.b := (Prod.mk.inj heq).2
    have h1' : 2 * z₁.a - z₁.b = 2 * z₂.a - z₂.b := (Prod.mk.inj heq).1
    exact EisensteinInt.ext (by omega) h2
  have hsupp : Function.support
      (fun p : ℤ × ℤ ↦ if p.1 ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) then φ p.1 p.2 * (p.1 : ℂ) else 0)
      ⊆ Set.range ι := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases he : (p.1 + p.2) % 2 = 0
    · exact ⟨⟨(p.1 + p.2) / 2, p.2⟩, Prod.ext (by dsimp [ι]; omega) rfl⟩
    · exfalso
      apply hp
      rw [heven p.1 p.2 he, zero_mul]
      split_ifs <;> rfl
  rw [← hι_inj.tsum_eq hsupp]
  refine tsum_congr fun z ↦ ?_
  dsimp only [ι]
  have hnorm_iff : ((2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 4 * (n : ℤ)) ↔ (z.norm = (n : ℤ)) := by
    rw [← EisensteinInt.four_mul_norm z]
    omega
  have hphi_z : φ (2 * z.a - z.b) z.b =
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
    rw [hφdef]
    simp only
    have he : (2 * z.a - z.b + z.b) % 2 = 0 := by omega
    have hd : (2 * z.a - z.b + z.b) / 2 = z.a := by omega
    rw [if_pos he, hd]
  simp only [hnorm_iff, hphi_z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

end Theta3Three

/- ### 2. Odd-at-2 Sextic Character `epsOdd2 c` (`c % 4 = 1`) -/

section OddAtTwo
open DirectWeakBSD_EisensteinArith.EisensteinInt

def quadOdd2 (c : ℤ) (z : EisensteinInt) : EisensteinInt :=
  (jacobiSym z.norm c.natAbs : EisensteinInt)

noncomputable def epsOdd2 (c : ℤ) (α : EisensteinInt) : EisensteinInt :=
  quadOdd2 c α * eisCub c α

lemma quadOdd2_one (c : ℤ) : quadOdd2 c 1 = 1 := by
  unfold quadOdd2
  simp [jacobiSym.one_left]

lemma quadOdd2_mul (c : ℤ) (z w : EisensteinInt) :
    quadOdd2 c (z * w) = quadOdd2 c z * quadOdd2 c w := by
  unfold quadOdd2
  rw [EisensteinInt.norm_mul, jacobiSym.mul_left, Int.cast_mul]

lemma quadOdd2_conj (c : ℤ) (z : EisensteinInt) :
    quadOdd2 c z.conj = (quadOdd2 c z).conj := by
  unfold quadOdd2
  rw [EisensteinInt.norm_conj]
  exact (conj_intCast _).symm

lemma quadOdd2_periodic (c u v N : ℤ) (hN : (c.natAbs : ℤ) ∣ N) :
    quadOdd2 c ⟨u + N, v⟩ = quadOdd2 c ⟨u, v⟩ ∧
      quadOdd2 c ⟨u, v + N⟩ = quadOdd2 c ⟨u, v⟩ := by
  have h_eq : ∀ z' z : EisensteinInt, (c.natAbs : ℤ) ∣ z'.norm - z.norm →
      quadOdd2 c z' = quadOdd2 c z := by
    intro z' z ⟨q, hq⟩
    unfold quadOdd2
    congr 1
    refine jacobiSym.mod_left' ?_
    have heq : z'.norm = z.norm + (c.natAbs : ℤ) * q := by linarith
    rw [heq, Int.add_mul_emod_self_left]
  obtain ⟨q, rfl⟩ := hN
  refine ⟨h_eq _ _ ?_, h_eq _ _ ?_⟩
  · refine ⟨q * (2 * u + (c.natAbs : ℤ) * q - v), ?_⟩
    unfold EisensteinInt.norm; simp only; ring
  · refine ⟨q * (2 * v + (c.natAbs : ℤ) * q - u), ?_⟩
    unfold EisensteinInt.norm; simp only; ring

lemma quadOdd2_ne_zero {c : ℤ} (hc0 : c ≠ 0) {z : EisensteinInt} (h : quadOdd2 c z ≠ 0) :
    (c.natAbs : ℤ).gcd z.norm = 1 := by
  unfold quadOdd2 at h
  by_contra hgcd
  have hc_abs : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc0
  have hgcd' : z.norm.gcd c.natAbs ≠ 1 := by rwa [Int.gcd_comm]
  have hj0 : jacobiSym z.norm c.natAbs = 0 := jacobiSym.eq_zero_iff.mpr ⟨hc_abs, hgcd'⟩
  rw [hj0, Int.cast_zero] at h
  exact h rfl

lemma quadOdd2_intCast {c k : ℤ} (hcop : IsCoprime c k) :
    quadOdd2 c (k : EisensteinInt) = 1 := by
  unfold quadOdd2
  have hnorm : (k : EisensteinInt).norm = k ^ 2 := by rw [EisensteinInt.norm_intCast]; ring
  have hgcd : k.gcd c.natAbs = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    rcases Int.natAbs_eq c with h | h
    · rw [h] at hcop; exact hcop.symm
    · rw [h] at hcop; exact ((IsCoprime.neg_left_iff _ _).mp hcop).symm
  rw [hnorm, jacobiSym.sq_one' hgcd, Int.cast_one]

lemma quadOdd2_neg_two {c : ℤ} (hc4 : c % 4 = 1) :
    quadOdd2 c (-((2 : ℕ) : EisensteinInt)) = 1 := by
  have hcop : IsCoprime c (-2 : ℤ) := by
    refine (Int.prime_two.coprime_iff_not_dvd.mpr ?_).symm.neg_right
    omega
  have heq : (-((2 : ℕ) : EisensteinInt)) = ((-2 : ℤ) : EisensteinInt) := by
    refine EisensteinInt.ext ?_ ?_ <;> simp
  rw [heq]
  exact quadOdd2_intCast hcop

lemma quadOdd2_inert {c : ℤ} (hc0 : c ≠ 0) {p : ℕ} (hp : p.Prime) :
    ((p : ℤ) ∣ c → quadOdd2 c (-(p : EisensteinInt)) = 0) ∧
      (¬ (p : ℤ) ∣ c → quadOdd2 c (-(p : EisensteinInt)) = 1) := by
  have hn : (-(p : EisensteinInt)).norm = (p : ℤ) ^ 2 := by
    rw [EisensteinInt.norm_neg, EisensteinInt.norm_natCast]; ring
  constructor
  · intro hdvd
    unfold quadOdd2
    have hc_abs : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc0
    have hp_dvd_abs : p ∣ c.natAbs := Int.natCast_dvd.mp hdvd
    have hgcd_ne : ((p : ℤ) ^ 2).gcd c.natAbs ≠ 1 := by
      intro h1
      have hd1 : p ∣ ((p : ℤ) ^ 2).gcd c.natAbs :=
        Int.dvd_gcd ⟨(p : ℤ), by ring⟩ (Int.natCast_dvd_natCast.mpr hp_dvd_abs)
      rw [h1] at hd1
      exact hp.one_lt.ne' (Nat.dvd_one.mp hd1)
    rw [hn, jacobiSym.eq_zero_iff.mpr ⟨hc_abs, hgcd_ne⟩, Int.cast_zero]
  · intro hndvd
    have hcop : IsCoprime c (-(p : ℤ)) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm.neg_right
    have heq : (-(p : EisensteinInt)) = ((-(p : ℤ) : ℤ) : EisensteinInt) := by
      refine EisensteinInt.ext ?_ ?_ <;> simp
    rw [heq]
    exact quadOdd2_intCast hcop

lemma jacobiSym_eq_legendreSym_of_mod_four_one {c : ℤ} (hc4 : c % 4 = 1)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    jacobiSym (p : ℤ) c.natAbs = legendreSym p c := by
  have hp : p.Prime := Fact.out
  have hp_odd_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_odd : Odd p := Nat.odd_iff.mpr hp_odd_mod
  rw [jacobiSym.legendreSym.to_jacobiSym p c]
  rcases le_or_gt 0 c with hpos | hneg
  · have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hpos
    have hc_mod4 : c.natAbs % 4 = 1 := by omega
    rw [← hc_eq]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hc_mod4
  · have hc_eq : c = -(c.natAbs : ℤ) := by
      have : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos hneg.le
      linarith
    have hc_mod4 : c.natAbs % 4 = 3 := by omega
    have hc_mod2 : c.natAbs % 2 = 1 := by omega
    have hrec := (jacobiSym.quadratic_reciprocity_if hc_mod2 hp_odd_mod).symm
    have hneg1 : jacobiSym (-1) p = if p % 4 = 3 then -1 else 1 := by
      rw [jacobiSym.at_neg_one hp_odd]
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · rw [if_neg (by omega), ZMod.χ₄_nat_one_mod_four hp1]
      · rw [if_pos hp3, ZMod.χ₄_nat_three_mod_four hp3]
    have hmul : jacobiSym c p = jacobiSym (-1) p * jacobiSym (c.natAbs : ℤ) p := by
      conv_lhs => rw [hc_eq, show (-(c.natAbs : ℤ)) = (-1) * (c.natAbs : ℤ) by ring]
      exact jacobiSym.mul_left (-1) (c.natAbs : ℤ) p
    rw [hmul, hrec, hneg1]
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · simp [hc_mod4, hp1]
    · simp [hc_mod4, hp3]

lemma quadOdd2_split {c : ℤ} (hc4 : c % 4 = 1) {p : ℕ} [Fact p.Prime] (hp1 : p % 3 = 1)
    {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    quadOdd2 c ⟨A, C⟩ = (legendreSym p c : EisensteinInt) := by
  have hp7 := eis_seven_le_of_mod_three_one p hp1
  unfold quadOdd2
  rw [(eis_mem_set.mp hmem).1, jacobiSym_eq_legendreSym_of_mod_four_one hc4 (by omega)]

lemma eisIsTwist_epsOdd2 {c : ℤ} (hc4 : c % 4 = 1) : eisIsTwist (eisPsi (epsOdd2 c)) := by
  have hc0 : c ≠ 0 := by omega
  have hcub := eisCubGood_cub c hc0
  refine ⟨?_, ?_, ?_⟩
  · unfold eisPsi epsOdd2
    rw [quadOdd2_one, hcub.one, mul_one, mul_one]
  · intro α β ha hb hc hd
    unfold eisPsi epsOdd2
    rw [quadOdd2_mul, hcub.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    unfold eisPsi epsOdd2
    rw [quadOdd2_conj, hcub.conj α ha hb, conj_mul, conj_mul]

lemma epsOdd2_periodic (c u v k : ℤ) :
    epsOdd2 c ⟨u + ((9 * c.natAbs : ℕ) : ℤ) * k, v⟩ = epsOdd2 c ⟨u, v⟩ ∧
      epsOdd2 c ⟨u, v + ((9 * c.natAbs : ℕ) : ℤ) * k⟩ = epsOdd2 c ⟨u, v⟩ := by
  have h1 : (c.natAbs : ℤ) ∣ ((9 * c.natAbs : ℕ) : ℤ) * k := ⟨9 * k, by push_cast; ring⟩
  have h9 : (9 * (c.natAbs : ℤ)) ∣ ((9 * c.natAbs : ℕ) : ℤ) * k := ⟨k, by push_cast; ring⟩
  obtain ⟨q1, q2⟩ := quadOdd2_periodic c u v _ h1
  obtain ⟨c1, c2⟩ := eisCub_periodic c u v _ h9
  unfold epsOdd2
  exact ⟨by rw [q1, c1], by rw [q2, c2]⟩

lemma epsOdd2_eq_epsSextic_at_split {c : ℤ} (hc4 : c % 4 = 1) {p : ℕ} [Fact p.Prime]
    (hp1 : p % 3 = 1) (hpc : ¬ (p : ℤ) ∣ c) {w : EisensteinInt} (hw : w ∈ eisSet p) :
    epsOdd2 c w = epsSextic (16 * c) w := by
  have hp : p.Prime := Fact.out
  have hp7 := eis_seven_le_of_mod_three_one p hp1
  have hp2 : p ≠ 2 := by omega
  have hc0 : c ≠ 0 := by omega
  have h64c0 : 4 * (16 * c) ≠ 0 := by omega
  have hmem : (⟨w.a, w.b⟩ : EisensteinInt) ∈ eisSet p := hw
  obtain ⟨ζ, hζ1, hζ, hACζ⟩ := eis_exists_zeta_of_mem_eisSet p hp1 hmem
  have hp64c : ¬ (p : ℤ) ∣ 4 * (16 * c) := by
    intro hd
    have hd' : (p : ℤ) ∣ (2 : ℤ) ^ 6 * c := by convert hd using 1; ring
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd' with h64 | hc'
    · have h64' : p ∣ 2 ^ 6 :=
        Int.natCast_dvd_natCast.mp (by exact_mod_cast h64 : (p : ℤ) ∣ ((2 ^ 6 : ℕ) : ℤ))
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h64'))
    · exact hpc hc'
  unfold epsOdd2 epsSextic
  rw [quadOdd2_split hc4 hp1 hmem, quadZ_split (16 * c) hp1 hmem,
    ((eisCubGood_cub c hc0).split p hp1 w.a w.b hmem ζ hζ1 hζ hACζ).2 hpc,
    ((eisCubGood_cub (4 * (16 * c)) h64c0).split p hp1 w.a w.b hmem ζ hζ1 hζ hACζ).2 hp64c]
  have h4Z : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 ^ 2 := (ZMod.natCast_eq_zero_iff (2 ^ 2) p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hleg16 : legendreSym p (16 * c) = legendreSym p c := by
    change quadraticChar (ZMod p) (((16 * c : ℤ) : ZMod p)) = quadraticChar (ZMod p) (c : ZMod p)
    have e : ((16 * c : ℤ) : ZMod p) = (4 : ZMod p) ^ 2 * (c : ZMod p) := by push_cast; ring
    rw [e, map_mul, quadraticChar_sq_one' h4Z, one_mul]
  have hchi64 : chi3F p ζ ((4 * (16 * c) : ℤ) : ZMod p) = chi3F p ζ (c : ZMod p) := by
    have e : ((4 * (16 * c) : ℤ) : ZMod p) = (4 : ZMod p) ^ 3 * (c : ZMod p) := by push_cast; ring
    rw [e, chi3F_mul hp1 hζ1 hζ, chi3F_cube hp1 h4Z, one_mul]
  rw [hleg16, hchi64]

lemma eisCoeff_epsOdd2_two_pow {c : ℤ} (hc4 : c % 4 = 1) :
    eisCoeff (epsOdd2 c) 2 = 0 ∧
      ∀ k : ℕ, eisCoeff (epsOdd2 c) (2 ^ (k + 2)) = -2 * eisCoeff (epsOdd2 c) (2 ^ k) := by
  have hψ := eisIsTwist_epsOdd2 hc4
  refine ⟨by unfold eisCoeff; rw [eisTwistSum_eq_zero _ (by decide), zero_a], fun k ↦ ?_⟩
  have hcub2 : eisCub c (-((2 : ℕ) : EisensteinInt)) = 1 := by
    have heq : (-((2 : ℕ) : EisensteinInt)) = ((-2 : ℤ) : EisensteinInt) := by
      refine EisensteinInt.ext ?_ ?_ <;> simp
    rw [heq]
    refine eisCub_intCast c fun q hq _ hqc hq2 ↦ ?_
    have hq2' : q = 2 := by
      have hd : q ∣ 2 := Int.natCast_dvd.mp hq2
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    subst hq2'
    omega
  have hpsi2 : eisPsi (epsOdd2 c) (-((2 : ℕ) : EisensteinInt)) = (-2 : EisensteinInt) := by
    unfold eisPsi epsOdd2
    rw [quadOdd2_neg_two hc4, hcub2, mul_one, one_mul]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  unfold eisCoeff
  rw [eisTwistSum_inert hψ Nat.prime_two (by decide) k, hpsi2]
  simp [eisTwistSum_b hψ (2 ^ k)]

lemma eisCoeff_epsOdd2_bad {c : ℤ} (hc4 : c % 4 = 1) {p : ℕ} (hp : p.Prime)
    (hbad : p = 3 ∨ (p : ℤ) ∣ c) (r : ℕ) :
    eisCoeff (epsOdd2 c) (p ^ (r + 1)) = 0 := by
  have hψ := eisIsTwist_epsOdd2 hc4
  have hc0 : c ≠ 0 := by omega
  by_cases hp3 : p = 3
  · subst hp3
    unfold eisCoeff
    rw [eisTwistSum_eq_zero _ (by rw [pow_succ]; omega), zero_a]
  have hpc : (p : ℤ) ∣ c := hbad.resolve_left hp3
  rcases eis_mod_three hp hp3 with hp1 | hp2
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ, hζ1, hζ⟩ := exists_zeta3 hp1
    have hw := neg_jacobi3_mem_eisSet hp1 hζ1 hζ
    have hmem : (⟨(-jacobi3 p ζ).a, (-jacobi3 p ζ).b⟩ : EisensteinInt) ∈ eisSet p := hw
    have hq0 : quadOdd2 c (-jacobi3 p ζ) = 0 := by
      have h := quadOdd2_split hc4 hp1 hmem
      rwa [(legendreSym.eq_zero_iff p c).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc), Int.cast_zero] at h
    have hpsi0 : eisPsi (epsOdd2 c) (-jacobi3 p ζ) = 0 := by
      unfold eisPsi epsOdd2; rw [hq0, zero_mul, zero_mul]
    unfold eisCoeff
    rw [eisTwistSum_split_pow_eq_zero hψ hp hw hpsi0 r, zero_a]
  · have hq0 : quadOdd2 c (-(p : EisensteinInt)) = 0 := (quadOdd2_inert hc0 hp).1 hpc
    have hpsi0 : eisPsi (epsOdd2 c) (-(p : EisensteinInt)) = 0 := by
      unfold eisPsi epsOdd2; rw [hq0, zero_mul, zero_mul]
    have hall : ∀ k : ℕ, eisTwistSum (eisPsi (epsOdd2 c)) (p ^ (k + 1)) = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => rw [zero_add, pow_one]; exact eisTwistSum_eq_zero _ (by omega)
      | one => rw [eisTwistSum_inert hψ hp hp2 0, hpsi0, zero_mul]
      | more k _ _ => rw [eisTwistSum_inert hψ hp hp2 (k + 1), hpsi0, zero_mul]
    unfold eisCoeff
    rw [hall r, zero_a]

lemma eisCoeff_epsOdd2_good_eq_sextic {c : ℤ} (hc4 : c % 4 = 1) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpc : ¬ (p : ℤ) ∣ c) (k : ℕ) :
    eisCoeff (epsOdd2 c) (p ^ k) = eisCoeff (epsSextic (16 * c)) (p ^ k) := by
  have hψ1 := eisIsTwist_epsOdd2 hc4
  have h16c0 : 16 * c ≠ 0 := by omega
  have hψ2 := eisIsTwist_epsSextic h16c0
  have hp16c : ¬ (p : ℤ) ∣ 16 * c := by
    intro hd
    have hd' : (p : ℤ) ∣ (2 : ℤ) ^ 4 * c := by convert hd using 1; ring
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd' with h16 | hc'
    · have h16' : p ∣ 2 ^ 4 :=
        Int.natCast_dvd_natCast.mp (by exact_mod_cast h16 : (p : ℤ) ∣ ((2 ^ 4 : ℕ) : ℤ))
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h16'))
    · exact hpc hc'
  rcases eis_mod_three hp hp3 with hp1 | hpmod2
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := exists_zeta3 hp1
    let w := -jacobi3 p ζ₀
    have hw : w ∈ eisSet p := neg_jacobi3_mem_eisSet hp1 hζ₀1 hζ₀
    have heq_w : eisPsi (epsOdd2 c) w = eisPsi (epsSextic (16 * c)) w := by
      unfold eisPsi
      rw [epsOdd2_eq_epsSextic_at_split hc4 hp1 hpc hw]
    have hall : ∀ j : ℕ, eisTwistSum (eisPsi (epsOdd2 c)) (p ^ j) =
        eisTwistSum (eisPsi (epsSextic (16 * c))) (p ^ j) := by
      intro j
      induction j with
      | zero => rw [pow_zero, eisTwistSum_one hψ1, eisTwistSum_one hψ2]
      | succ j ih =>
        rw [eisTwistSum_split_succ hψ1 hp hw j, eisTwistSum_split_succ hψ2 hp hw j, heq_w, ih]
    unfold eisCoeff
    rw [hall k]
  · have hq1 : quadOdd2 c (-(p : EisensteinInt)) = 1 := (quadOdd2_inert (by omega) hp).2 hpc
    have hq2 : quadZ (16 * c) (-(p : EisensteinInt)) = 1 := (quadZ_inert (16 * c) hp).2 hp2 hp16c
    have hc1 : eisCub c (-(p : EisensteinInt)) = 1 := by
      have heq : -(p : EisensteinInt) = ((-(p : ℤ) : ℤ) : EisensteinInt) := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [heq]
      refine eisCub_intCast c fun q hq _ hqc hqp ↦ ?_
      have hqp' : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp (dvd_neg.mp hqp))
      subst hqp'
      exact hpc hqc
    have hc2 : eisCub (4 * (16 * c)) (-(p : EisensteinInt)) = 1 := by
      have heq : -(p : EisensteinInt) = ((-(p : ℤ) : ℤ) : EisensteinInt) := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [heq]
      refine eisCub_intCast (4 * (16 * c)) fun q hq _ hq64 hqp ↦ ?_
      have hqp' : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp (dvd_neg.mp hqp))
      rw [hqp'] at hq64
      have hd' : (p : ℤ) ∣ (2 : ℤ) ^ 6 * c := by convert hq64 using 1; ring
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd' with h64 | hc'
      · have h64' : p ∣ 2 ^ 6 :=
          Int.natCast_dvd_natCast.mp (by exact_mod_cast h64 : (p : ℤ) ∣ ((2 ^ 6 : ℕ) : ℤ))
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h64'))
      · exact hpc hc'
    have hpsi_eq : eisPsi (epsOdd2 c) (-(p : EisensteinInt)) =
        eisPsi (epsSextic (16 * c)) (-(p : EisensteinInt)) := by
      unfold eisPsi epsOdd2 epsSextic
      rw [hq1, hq2, hc1, hc2]
    have hall : ∀ j : ℕ, eisTwistSum (eisPsi (epsOdd2 c)) (p ^ j) =
        eisTwistSum (eisPsi (epsSextic (16 * c))) (p ^ j) := by
      intro j
      induction j using Nat.twoStepInduction with
      | zero => rw [pow_zero, eisTwistSum_one hψ1, eisTwistSum_one hψ2]
      | one => rw [pow_one, eisTwistSum_eq_zero _ (by omega), eisTwistSum_eq_zero _ (by omega)]
      | more j ih0 _ =>
        rw [eisTwistSum_inert hψ1 hp hpmod2 j, eisTwistSum_inert hψ2 hp hpmod2 j, hpsi_eq, ih0]
    unfold eisCoeff
    rw [hall k]

lemma tsum_chiZ3_div_six_gen {ε : EisensteinInt → EisensteinInt} (hψ : eisIsTwist (eisPsi ε))
    (n : ℕ) :
    (∑' z : EisensteinInt, if z.norm = (n : ℤ) then
      eisToComplex (chiZ3 ε z) * ((2 * z.a - z.b : ℤ) : ℂ) else 0) / 6 =
      ((eisCoeff ε n : ℤ) : ℂ) := by
  classical
  let U : Finset EisensteinInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}
  have hUmem : ∀ u, u ∈ U ↔ IsU6 u := fun u ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, IsU6]
  have hsupp : ∀ z ∉ (U ×ˢ eisSet n).image (fun p : EisensteinInt × EisensteinInt ↦ p.1 * p.2),
      (if z.norm = (n : ℤ) then
        eisToComplex (chiZ3 ε z) * ((2 * z.a - z.b : ℤ) : ℂ) else 0) = 0 := by
    intro z hz
    by_cases hn : z.norm = (n : ℤ)
    · rw [if_pos hn]
      by_cases hram : (z.a + z.b) % 3 = 0
      · rw [chiZ3_ramified _ hram, map_zero, zero_mul]
      · exfalso
        obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hram
        apply hz
        rw [Finset.mem_image]
        refine ⟨(u, α), Finset.mem_product.mpr ⟨(hUmem u).mpr hu,
          eis_mem_set.mpr ⟨?_, h1, h2⟩⟩, rfl⟩
        rw [EisensteinInt.norm_mul, isU6_norm hu, one_mul] at hn
        exact hn
    · rw [if_neg hn]
  have hinj : Set.InjOn (fun p : EisensteinInt × EisensteinInt ↦ p.1 * p.2)
      ((U ×ˢ eisSet n : Finset (EisensteinInt × EisensteinInt)) :
        Set (EisensteinInt × EisensteinInt)) := by
    rintro ⟨u, α⟩ hp ⟨u', α'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hα := eis_mem_set.mp hp.2
    have hα' := eis_mem_set.mp hp'.2
    have hu := (hUmem u).mp hp.1
    have hu' := (hUmem u').mp hp'.1
    have he' : u * α = u' * α' := he
    have e1 : u = u' := by
      rw [← unitPart3_unit_mul hu hα.2.1 hα.2.2, he', unitPart3_unit_mul hu' hα'.2.1 hα'.2.2]
    subst e1
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have := isU6_norm hu; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact Prod.ext rfl (mul_left_cancel₀ hu0 he')
  have hinner : ∀ α ∈ eisSet n, ∑ u ∈ U,
      (if (u * α).norm = (n : ℤ) then
        eisToComplex (chiZ3 ε (u * α)) *
          ((2 * (u * α).a - (u * α).b : ℤ) : ℂ) else 0) =
      6 * eisToComplex (eisPsi ε α) := by
    intro α hα
    have hα' := eis_mem_set.mp hα
    have hterm : ∀ u ∈ U,
        (if (u * α).norm = (n : ℤ) then
          eisToComplex (chiZ3 ε (u * α)) *
            ((2 * (u * α).a - (u * α).b : ℤ) : ℂ) else 0) =
        eisToComplex (ε α *
          (u.conj * ((2 * (u * α).a - (u * α).b : ℤ) : EisensteinInt))) := by
      intro u hu
      have hu' := (hUmem u).mp hu
      rw [if_pos (by rw [EisensteinInt.norm_mul, isU6_norm hu', one_mul]; exact hα'.1),
        chiZ3_unit_mul ε hu' hα'.2.1 hα'.2.2,
        ← map_intCast eisToComplex (2 * (u * α).a - (u * α).b), ← map_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum]
    dsimp only [U]
    rw [sum_units_proj_eq_six_mul α]
    have e : ε α * ((6 : EisensteinInt) * α) =
        (6 : EisensteinInt) * eisPsi ε α := by unfold eisPsi; ring
    rw [e, map_mul, map_ofNat]
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product_right,
    Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← map_sum,
    mul_div_cancel_left₀ _ (by norm_num : (6 : ℂ) ≠ 0)]
  change eisToComplex (eisTwistSum (eisPsi ε) n) = _
  rw [eisTwistSum_eq_intCast hψ n, map_intCast]
  rfl

theorem exists_cuspForm_odd2 {c : ℤ} (hc4 : c % 4 = 1) :
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((eisCoeff (epsOdd2 c) n : ℤ) : ℂ) := by
  have hc0 : c ≠ 0 := by omega
  have hcub := eisCubGood_cub c hc0
  have hone : epsOdd2 c 1 = 1 := by unfold epsOdd2; rw [quadOdd2_one, hcub.one, one_mul]
  have hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      epsOdd2 c (α * β) = epsOdd2 c α * epsOdd2 c β := fun α β ha hb hc' hd ↦ by
    unfold epsOdd2; rw [quadOdd2_mul, hcub.mul α β ha hb hc' hd]; ring
  set m : ℕ := 9 * c.natAbs
  have hm : 0 < m := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hc0)
  have h3 : 3 ∣ m := ⟨3 * c.natAbs, by dsimp [m]; ring⟩
  have hper := epsOdd2_periodic c
  have hnon : ∀ z : EisensteinInt, chiZ3 (epsOdd2 c) z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
    intro z hz
    by_cases hram : (z.a + z.b) % 3 = 0
    · exact absurd (chiZ3_ramified _ hram) hz
    obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hram
    rw [chiZ3_unit_mul _ hu h1 h2] at hz
    have hα : epsOdd2 c α ≠ 0 := right_ne_zero_of_mul hz
    have hgcd := quadOdd2_ne_zero hc0 (left_ne_zero_of_mul hα)
    have hmod3 : α.norm % 3 = 1 := eis_mod_norm h1 h2
    apply isUnit_mk3
    rw [EisensteinInt.norm_mul, isU6_norm hu, one_mul]
    have hcop : Nat.Coprime m α.norm.natAbs := by
      refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
      have hpnZ : (p : ℤ) ∣ α.norm := Int.natCast_dvd.mpr hpn
      by_cases hp3 : p = 3
      · subst hp3; obtain ⟨q, hq⟩ := hpnZ; omega
      rcases (Nat.Prime.dvd_mul hp).mp hpm with h9 | hpc
      · have h9' : p ∣ 3 ^ 2 := by norm_num; exact h9
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9'))
      · have hp_dvd_gcd : p ∣ (c.natAbs : ℤ).gcd α.norm :=
          Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hpc) hpnZ
        rw [hgcd] at hp_dvd_gcd
        exact hp.one_lt.ne' (Nat.dvd_one.mp hp_dvd_gcd)
    have hcopZ := Nat.Coprime.isCoprime hcop.symm
    rwa [Int.natAbs_of_nonneg (norm_nonneg α)] at hcopZ
  let χ := chi3Mod hone hmul h3 hper hnon
  have hchi : ∀ z : EisensteinInt,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) =
        eisToComplex (chiZ3 (epsOdd2 c) z) := chi3Fun_mk h3 hper
  have hints : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1 := by
    intro k hk
    have hcop_mk := not_dvd_of_isUnit_mk3 hk
    have hk3_ndvd : ¬ (3 : ℤ) ∣ k := by
      intro h3k
      have h3m : (3 : ℤ) ∣ (m : ℤ) := ⟨3 * (c.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
      exact absurd (hcop_mk 3 h3m h3k) (by decide)
    have hcopck : IsCoprime c k := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqc : (q : ℤ) ∣ c := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left c k)
      have hqk : (q : ℤ) ∣ k := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right c k)
      have hqm : (q : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Int.natCast_dvd.mp hqc) 9)
      have hu := hcop_mk q hqm hqk
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have hc_ndvd : ∀ n : ℤ, (n = k ∨ n = -k) →
        ∀ q : ℕ, q.Prime → q ≠ 3 → (q : ℤ) ∣ c → ¬ (q : ℤ) ∣ n := by
      intro n hn q hq _ hqc hqn
      have hqk : (q : ℤ) ∣ k := by
        rcases hn with rfl | rfl
        · exact hqn
        · exact dvd_neg.mp hqn
      have hqm : (q : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Int.natCast_dvd.mp hqc) 9)
      have hu := hcop_mk q hqm hqk
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    rw [hchi]
    by_cases hk3 : k % 3 = 1
    · rw [if_pos hk3]
      have h1 := chiZ3_unit_mul (epsOdd2 c) (u := 1) (α := (k : EisensteinInt))
        (Or.inl rfl) (by simp; exact hk3) (by simp)
      have heps : epsOdd2 c (k : EisensteinInt) = 1 := by
        unfold epsOdd2
        rw [quadOdd2_intCast hcopck, eisCub_intCast c (hc_ndvd k (Or.inl rfl)), one_mul]
      rw [one_mul, conj_one, one_mul, heps] at h1
      rw [h1, map_one]
    · rw [if_neg hk3]
      have h1 := chiZ3_unit_mul (epsOdd2 c) (u := ⟨-1, 0⟩) (α := ((-k : ℤ) : EisensteinInt))
        (Or.inr (Or.inl rfl)) (by simp; omega) (by simp)
      have heps : epsOdd2 c ((-k : ℤ) : EisensteinInt) = 1 := by
        unfold epsOdd2
        rw [quadOdd2_intCast (IsCoprime.neg_right hcopck),
          eisCub_intCast c (hc_ndvd (-k) (Or.inr rfl)), one_mul]
      have e : (⟨-1, 0⟩ : EisensteinInt) * ((-k : ℤ) : EisensteinInt) = (k : EisensteinInt) := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [e, heps] at h1
      have hconj : (⟨-1, 0⟩ : EisensteinInt).conj * 1 = -1 := by decide
      rw [h1, hconj, map_neg, map_one]
  obtain ⟨N, hN, f, hf⟩ := theta3_level_three m hm h3 χ hints
  refine ⟨N, hN, f, fun n ↦ ?_⟩
  rw [hf n, ← tsum_chiZ3_div_six_gen (eisIsTwist_epsOdd2 hc4) n]
  congr 2
  funext z
  rw [hchi]

end OddAtTwo

end DirectWeakBSD_J0FullModularityA

namespace DirectWeakBSD_J0FullModularityB

open scoped BigOperators
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_CubicRecip
open DirectWeakBSD_SexticHecke
open DirectWeakBSD_Theta3Level
open DirectWeakBSD_J0FullModularityA

/- ### 1. Even-at-2 Cusp Form Wrapper (`exists_cuspForm_even2`) -/

theorem exists_cuspForm_even2 {B : ℤ} (hB : B ≠ 0) :
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((eisCoeff (epsSextic B) n : ℤ) : ℂ) := by
  have h4B : 4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hcub := eisCubGood_cub (4 * B) h4B
  have hone : epsSextic B 1 = 1 := by unfold epsSextic; rw [quadZ_one, hcub.one, one_mul]
  have hmul : ∀ α β : EisensteinInt, α.a % 3 = 1 → α.b % 3 = 0 → β.a % 3 = 1 → β.b % 3 = 0 →
      epsSextic B (α * β) = epsSextic B α * epsSextic B β := fun α β ha hb hc hd ↦ by
    unfold epsSextic; rw [quadZ_mul, hcub.mul α β ha hb hc hd]; ring
  set m : ℕ := 36 * B.natAbs
  have hm_pos : 0 < m := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hB)
  have h6 : 6 ∣ m := ⟨6 * B.natAbs, by dsimp [m]; ring⟩
  have h3 : 3 ∣ m := (by norm_num : 3 ∣ 6).trans h6
  have hper := epsSextic_periodic B
  have hnon : ∀ z : EisensteinInt, chiZ3 (epsSextic B) z ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) := by
    intro z hz
    by_cases hram : (z.a + z.b) % 3 = 0
    · exact absurd (chiZ3_ramified _ hram) hz
    obtain ⟨u, α, hu, h1, h2, rfl⟩ := exists_unit6_mul hram
    rw [chiZ3_unit_mul _ hu h1 h2] at hz
    have hα : epsSextic B α ≠ 0 := right_ne_zero_of_mul hz
    obtain ⟨hodd, hgcdB⟩ := quadZ_ne_zero (left_ne_zero_of_mul hα)
    have hmod3 : α.norm % 3 = 1 := eis_mod_norm h1 h2
    apply isUnit_mk3
    rw [EisensteinInt.norm_mul, isU6_norm hu, one_mul]
    have hcop : Nat.Coprime m α.norm.natAbs := by
      refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
      have hpnZ : (p : ℤ) ∣ α.norm := Int.natCast_dvd.mpr hpn
      by_cases hp2 : p = 2
      · subst hp2; obtain ⟨c, hc⟩ := hpnZ; omega
      by_cases hp3 : p = 3
      · subst hp3; obtain ⟨c, hc⟩ := hpnZ; omega
      rcases (Nat.Prime.dvd_mul hp).mp hpm with h36 | hpB
      · have h36' : p ∣ 2 ^ 2 * 3 ^ 2 := by norm_num; exact h36
        rcases (Nat.Prime.dvd_mul hp).mp h36' with h4 | h9
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9))
      · have hp_dvd_gcd : p ∣ B.gcd (α.norm.natAbs : ℤ) :=
          Int.dvd_gcd (Int.natCast_dvd.mpr hpB) (Int.natCast_dvd_natCast.mpr hpn)
        rw [hgcdB] at hp_dvd_gcd
        exact hp.one_lt.ne' (Nat.dvd_one.mp hp_dvd_gcd)
    have hcopZ := Nat.Coprime.isCoprime hcop.symm
    rwa [Int.natAbs_of_nonneg (EisensteinInt.norm_nonneg α)] at hcopZ
  let χ := chi3Mod hone hmul h3 hper hnon
  have hchi : ∀ z : EisensteinInt,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)) z) =
        eisToComplex (chiZ3 (epsSextic B) z) := chi3Fun_mk h3 hper
  have hints : ∀ k : ℤ,
      IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt))
        (k : EisensteinInt)) = if k % 3 = 1 then 1 else -1 := by
    intro k hk
    have hcop_mk := not_dvd_of_isUnit_mk3 hk
    have hk2 : k % 2 = 1 := by
      by_contra h
      have h2k : (2 : ℤ) ∣ k := by omega
      have h2m : (2 : ℤ) ∣ (m : ℤ) := ⟨18 * (B.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
      exact absurd (hcop_mk 2 h2m h2k) (by decide)
    have hk3_ndvd : ¬ (3 : ℤ) ∣ k := by
      intro h3k
      have h3m : (3 : ℤ) ∣ (m : ℤ) := ⟨12 * (B.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
      exact absurd (hcop_mk 3 h3m h3k) (by decide)
    have hcopBk : IsCoprime B k := by
      refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      by_contra hne1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqB : (q : ℤ) ∣ B := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_left B k)
      have hqk : (q : ℤ) ∣ k := (Int.natCast_dvd_natCast.mpr hqdvd).trans (Int.gcd_dvd_right B k)
      have hqm : (q : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Int.natCast_dvd.mp hqB) 36)
      have hu := hcop_mk q hqm hqk
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    have h4B_ndvd : ∀ n : ℤ, (n = k ∨ n = -k) →
        ∀ q : ℕ, q.Prime → q ≠ 3 → (q : ℤ) ∣ 4 * B → ¬ (q : ℤ) ∣ n := by
      intro n hn q hq _ hq4B hqn
      have hqk : (q : ℤ) ∣ k := by
        rcases hn with rfl | rfl
        · exact hqn
        · exact dvd_neg.mp hqn
      have hqm : (q : ℤ) ∣ (m : ℤ) := by
        rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq4B with hq4 | hqB
        · have hq4' : q ∣ 2 ^ 2 :=
            Int.natCast_dvd_natCast.mp (by exact_mod_cast hq4 : (q : ℤ) ∣ ((2 ^ 2 : ℕ) : ℤ))
          have hq2 : q = 2 :=
            (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq4')
          rw [hq2]
          exact ⟨18 * (B.natAbs : ℤ), by dsimp [m]; push_cast; ring⟩
        · exact Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Int.natCast_dvd.mp hqB) 36)
      have hu := hcop_mk q hqm hqk
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))
    rw [hchi]
    by_cases hk3 : k % 3 = 1
    · rw [if_pos hk3]
      have h1 := chiZ3_unit_mul (epsSextic B) (u := 1) (α := (k : EisensteinInt))
        (Or.inl rfl) (by simp; exact hk3) (by simp)
      have heps : epsSextic B (k : EisensteinInt) = 1 := by
        unfold epsSextic
        rw [quadZ_intCast hk2 hcopBk, eisCub_intCast (4 * B) (h4B_ndvd k (Or.inl rfl)), one_mul]
      rw [one_mul, EisensteinInt.conj_one, one_mul, heps] at h1
      rw [h1, map_one]
    · rw [if_neg hk3]
      have h1 := chiZ3_unit_mul (epsSextic B) (u := ⟨-1, 0⟩) (α := ((-k : ℤ) : EisensteinInt))
        (Or.inr (Or.inl rfl)) (by simp; omega) (by simp)
      have heps : epsSextic B ((-k : ℤ) : EisensteinInt) = 1 := by
        unfold epsSextic
        rw [quadZ_intCast (by omega : (-k) % 2 = 1) (IsCoprime.neg_right hcopBk),
          eisCub_intCast (4 * B) (h4B_ndvd (-k) (Or.inr rfl)), one_mul]
      have e : (⟨-1, 0⟩ : EisensteinInt) * ((-k : ℤ) : EisensteinInt) = (k : EisensteinInt) := by
        refine EisensteinInt.ext ?_ ?_ <;> simp
      rw [e, heps] at h1
      have hconj : (⟨-1, 0⟩ : EisensteinInt).conj * 1 = -1 := by decide
      rw [h1, hconj, map_neg, map_one]
  obtain ⟨N, _hN, _hNm, f, hf⟩ := theta3_level m hm_pos h6 χ hints
  refine ⟨N, _hN, f, fun n ↦ ?_⟩
  rw [hf n, ← tsum_chiZ3_div_six hB n]
  congr 2
  funext z
  rw [hchi]

/- ### 2. 6th-Power-Free Factorization & Elementary Prime-Power Extraction -/

lemma sextic_free_rep {B : ℤ} (hB : B ≠ 0) :
    ∃ (b₀ : ℤ) (e : ℕ), 0 < e ∧ b₀ ≠ 0 ∧
      (∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 6 ∣ b₀) ∧ B = b₀ * (e : ℤ) ^ 6 := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (b₀ : ℤ) (e : ℕ),
    b₀.natAbs = n ∧ 0 < e ∧ b₀ ≠ 0 ∧ B = b₀ * (e : ℤ) ^ 6
  have hP : ∃ n, P n := ⟨B.natAbs, B, 1, rfl, one_pos, hB, by simp⟩
  obtain ⟨b₀, e, hb_abs, he_pos, hb₀, hBe⟩ := Nat.find_spec hP
  refine ⟨b₀, e, he_pos, hb₀, ?_, hBe⟩
  rintro q hq ⟨t, ht⟩
  have ht0 : t ≠ 0 := by rintro rfl; simp [ht] at hb₀
  have hPt : P t.natAbs := by
    refine ⟨t, e * q, rfl, Nat.mul_pos he_pos hq.pos, ht0, ?_⟩
    rw [hBe, ht]; push_cast; ring
  have hmin := Nat.find_min' hP hPt
  rw [← hb_abs, ht, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hmin
  have hq6 : 1 < q ^ 6 := one_lt_pow₀ hq.one_lt (by norm_num)
  have ht_pos : 0 < t.natAbs := Int.natAbs_pos.mpr ht0
  have hlt : t.natAbs < q ^ 6 * t.natAbs := by
    simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hq6 ht_pos
  exact absurd hmin (not_le.mpr hlt)

lemma factor_pow_of_not_pow_dvd {R : Type*} [CommRing R] (π : R) :
    ∀ (fuel : ℕ) (x : R), ¬ π ^ fuel ∣ x →
      ∃ (k : ℕ) (u₀ : R), ¬ π ∣ u₀ ∧ x = u₀ * π ^ k
  | 0, _, h => absurd (by simp : π ^ 0 ∣ _) h
  | fuel + 1, x, h => by
    by_cases hd : π ∣ x
    · obtain ⟨y, rfl⟩ := hd
      have hy : ¬ π ^ fuel ∣ y := fun h' ↦ h (by rw [pow_succ']; exact mul_dvd_mul_left π h')
      obtain ⟨k, u₀, hu₀, rfl⟩ := factor_pow_of_not_pow_dvd π fuel y hy
      exact ⟨k + 1, u₀, hu₀, by ring⟩
    · exact ⟨0, x, hd, by simp⟩

lemma nat_lt_pow_self {p : ℕ} (hp : 2 ≤ p) : ∀ m : ℕ, m < p ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := nat_lt_pow_self hp m
    have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    calc m + 1 < p ^ m + p ^ m := by omega
      _ = 2 * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ hp
      _ = p ^ (m + 1) := by rw [pow_succ']

lemma int_not_prime_pow_dvd_of_nonzero {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    ¬ (p : ℤ) ^ (n.natAbs + 1) ∣ n := by
  intro hd
  have hd_nat : p ^ (n.natAbs + 1) ∣ n.natAbs := by
    have := Int.natCast_dvd.mp (show (((p ^ (n.natAbs + 1) : ℕ) : ℤ)) ∣ n by simpa using hd)
    exact this
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd_nat
  have hlt := nat_lt_pow_self hp.two_le (n.natAbs + 1)
  omega

lemma int_factor_prime_pow {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    ∃ (r : ℕ) (s : ℤ), ¬ (p : ℤ) ∣ s ∧ n = s * (p : ℤ) ^ r :=
  factor_pow_of_not_pow_dvd (p : ℤ) (n.natAbs + 1) n (int_not_prime_pow_dvd_of_nonzero hp hn)

/- ### 3. Master DVR Criterion for `c₄ = 0` Additive Reduction (`localPolynomial = 1`) -/

section MasterAdditiveDVR
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem localPolynomial_eq_one_of_c4_zero_no_good_model {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (V : WeierstrassCurve K) [V.IsElliptic] (W₀ : WeierstrassCurve R) (hc₄ : W₀.c₄ = 0)
    (D : VariableChange K) (hDV : D • V = W₀.map (algebraMap R K))
    (hno : ¬ ∃ (W₁ : WeierstrassCurve R) (u_R : R),
      ¬ π ∣ W₁.Δ ∧ u_R ≠ 0 ∧ W₁.Δ * u_R ^ 12 = W₀.Δ ∧ W₁.c₆ * u_R ^ 6 = W₀.c₆ ∧ W₁.c₄ = 0) :
    V.localPolynomial R = 1 := by
  set W' : WeierstrassCurve K := V.minimal R
  have hVc₄ : V.c₄ = 0 := by
    have h1 := congrArg WeierstrassCurve.c₄ hDV
    rw [variableChange_c₄, map_c₄, hc₄, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 (Units.ne_zero _))
  have hW'c₄ : W'.c₄ = 0 := by
    show ((V.exists_isMinimal R).choose • V).c₄ = 0
    rw [variableChange_c₄, hVc₄, mul_zero]
  have hv_c₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W'.c₄ ≠ 1 := by
    rw [hW'c₄, map_zero]
    exact zero_ne_one
  have hnot_mul : ¬ W'.HasMultiplicativeReduction R := fun hm ↦ hv_c₄ hm.multiplicativeReduction
  have hnot_split : ¬ W'.HasSplitMultiplicativeReduction R :=
    fun hs ↦ hnot_mul hs.toHasMultiplicativeReduction
  have hnot_good : ¬ W'.HasGoodReduction R := by
    intro hg
    let W₁ : WeierstrassCurve R := integralModel R W'
    have hW₁_map : W₁.map (algebraMap R K) = W' := baseChange_integralModel_eq R W'
    let C : VariableChange K := (V.exists_isMinimal R).choose * D⁻¹
    have hCW₀ : C • W₀.map (algebraMap R K) = W₁.map (algebraMap R K) := by
      rw [hW₁_map]
      show ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) = V.minimal R
      rw [← hDV, mul_smul, inv_smul_smul]
      rfl
    have hW₁_c₄ : W₁.c₄ = 0 :=
      IsFractionRing.injective R K (by rw [integralModel_c₄_eq R W', hW'c₄, map_zero])
    have hW₁_Δ_ndvd : ¬ π ∣ W₁.Δ := by
      intro hdvd
      have hmem : W₁.Δ ∈ IsLocalRing.maximalIdeal R := by
        rw [hπ, Ideal.mem_span_singleton]; exact hdvd
      have hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K W₁.Δ) < 1 := (valuation_lt_one_iff_mem _ _).mpr hmem
      rw [integralModel_Δ_eq R W', hg.goodReduction] at hlt
      exact lt_irrefl _ hlt
    have hu_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hinv_lt : valuation K (IsDiscreteValuationRing.maximalIdeal R)
          ((C.u⁻¹ : Kˣ) : K) < 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
      obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hinv_lt.le
      have hrm : r ∈ IsLocalRing.maximalIdeal R := by
        rw [← hr] at hinv_lt
        exact (valuation_lt_one_iff_mem _ _).mp hinv_lt
      rw [hπ, Ideal.mem_span_singleton] at hrm
      obtain ⟨r', rfl⟩ := hrm
      have hΔ_eq : W₁.Δ = (π * r') ^ 12 * W₀.Δ := by
        apply IsFractionRing.injective R K
        have h1 := congrArg WeierstrassCurve.Δ hCW₀.symm
        rw [map_Δ, variableChange_Δ, map_Δ, ← hr] at h1
        simp only [h1, map_mul, map_pow]
      exact hW₁_Δ_ndvd ⟨r' ^ 12 * π ^ 11 * W₀.Δ, by rw [hΔ_eq]; ring⟩
    obtain ⟨u_R, hu_R⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_le
    have hu_R0 : u_R ≠ 0 := by
      rintro rfl
      rw [map_zero] at hu_R
      exact C.u.ne_zero hu_R.symm
    have hinv_mul : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K u_R = 1 := by
      rw [hu_R]; exact Units.inv_mul C.u
    have hΔ_rel : W₁.Δ * u_R ^ 12 = W₀.Δ := by
      apply IsFractionRing.injective R K
      have h1 := congrArg WeierstrassCurve.Δ hCW₀.symm
      rw [map_Δ, variableChange_Δ, map_Δ] at h1
      rw [map_mul, map_pow, h1, mul_right_comm, ← mul_pow, hinv_mul, one_pow, one_mul]
    have hc₆_rel : W₁.c₆ * u_R ^ 6 = W₀.c₆ := by
      apply IsFractionRing.injective R K
      have h1 := congrArg WeierstrassCurve.c₆ hCW₀.symm
      rw [map_c₆, variableChange_c₆, map_c₆] at h1
      rw [map_mul, map_pow, h1, mul_right_comm, ← mul_pow, hinv_mul, one_pow, one_mul]
    exact hno ⟨W₁, u_R, hW₁_Δ_ndvd, hu_R0, hΔ_rel, hc₆_rel, hW₁_c₄⟩
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg hnot_good, if_neg hnot_split, if_neg hnot_mul]

end MasterAdditiveDVR

/- ### 4. Application to `p = 3`, `p ≥ 5` (`p ∣ b₀`), and `p = 2` (`¬ (b₀ = 16 c ∧ c % 4 = 1)`) -/

lemma exact_val_from_disc_rel {p : ℕ} (hp : p.Prime)
    (b₀ : ℤ) (hb₀ : b₀ ≠ 0) :
    let P : Nat.Primes := ⟨p, hp⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
    let R := v.adicCompletionIntegers ℚ
    ∀ (W₁ : WeierstrassCurve R) (u_R : R),
      ¬ ((p : ℕ) : R) ∣ W₁.Δ → u_R ≠ 0 →
      W₁.Δ * u_R ^ 12 = ((-432 * b₀ ^ 2 : ℤ) : R) →
      ∃ k : ℕ, (p : ℤ) ^ (12 * k) ∣ -432 * b₀ ^ 2 ∧ ¬ (p : ℤ) ^ (12 * k + 1) ∣ -432 * b₀ ^ 2 ∧
        ∃ u₀ : R, ¬ ((p : ℕ) : R) ∣ u₀ ∧ u_R = u₀ * ((p : ℕ) : R) ^ k := by
  intro P v R W₁ u_R hW₁ u_R0 hΔ
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {((p : ℕ) : R)} :=
    OMACME.maximalIdeal_adicCompletionIntegers_symm P
  have hπ_prime : Prime ((p : ℕ) : R) := OMATW.tw4A1_prime hπ
  have hdisc0 : -432 * b₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₀)
  set F : ℕ := (-432 * b₀ ^ 2).natAbs + 1
  have hnotF : ¬ ((p : ℕ) : R) ^ F ∣ u_R := by
    intro hdF
    have hd12 : ((p : ℕ) : R) ^ F ∣ ((-432 * b₀ ^ 2 : ℤ) : R) := by
      rw [← hΔ]
      exact (hdF.trans (dvd_pow_self u_R (by norm_num))).trans (dvd_mul_left _ _)
    exact int_not_prime_pow_dvd_of_nonzero hp hdisc0
      (OMATW.tw4A1_pow_dvd_of_intCast hp hπ F (-432 * b₀ ^ 2) hd12)
  obtain ⟨k, u₀, hu₀, rfl⟩ := factor_pow_of_not_pow_dvd ((p : ℕ) : R) F u_R hnotF
  have hprod_eq : ((-432 * b₀ ^ 2 : ℤ) : R) = (W₁.Δ * u₀ ^ 12) * ((p : ℕ) : R) ^ (12 * k) := by
    rw [← hΔ]; ring
  have hdvd_lo : (p : ℤ) ^ (12 * k) ∣ -432 * b₀ ^ 2 :=
    OMATW.tw4A1_pow_dvd_of_intCast hp hπ (12 * k) (-432 * b₀ ^ 2)
      ⟨W₁.Δ * u₀ ^ 12, by rw [hprod_eq]; ring⟩
  have hndvd_hi : ¬ (p : ℤ) ^ (12 * k + 1) ∣ -432 * b₀ ^ 2 := by
    rintro ⟨q, hq⟩
    have hqR : ((-432 * b₀ ^ 2 : ℤ) : R) = (q : R) * ((p : ℕ) : R) * ((p : ℕ) : R) ^ (12 * k) := by
      rw [hq]; push_cast; ring
    rw [hprod_eq] at hqR
    have hcancel := mul_right_cancel₀ (pow_ne_zero (12 * k) hπ_prime.ne_zero) hqR
    have hp_dvd_unit : ((p : ℕ) : R) ∣ W₁.Δ * u₀ ^ 12 := ⟨(q : R), by rw [hcancel, mul_comm]⟩
    rcases hπ_prime.dvd_or_dvd hp_dvd_unit with h1 | h2
    · exact hW₁ h1
    · exact hu₀ (hπ_prime.dvd_of_dvd_pow h2)
  exact ⟨k, hdvd_lo, hndvd_hi, u₀, hu₀, rfl⟩

lemma prime_pow_exact_bounds {p : ℕ} (hp : p.Prime) {m e : ℕ} {s : ℤ} (hs : ¬ (p : ℤ) ∣ s)
    (hlo : (p : ℤ) ^ m ∣ (p : ℤ) ^ e * s) (hhi : ¬ (p : ℤ) ^ (m + 1) ∣ (p : ℤ) ^ e * s) :
    m = e := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hle : m ≤ e := by
    by_contra hgt
    push Not at hgt
    obtain ⟨d, hd⟩ : ∃ d, m = e + (d + 1) := ⟨m - e - 1, by omega⟩
    rw [hd, pow_add] at hlo
    have hdvd_s : (p : ℤ) ^ (d + 1) ∣ s :=
      (mul_dvd_mul_iff_left (pow_ne_zero e hpZ.ne_zero)).mp hlo
    exact hs ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero d)).trans hdvd_s)
  have hge : e < m + 1 := by
    by_contra hle'
    push Not at hle'
    obtain ⟨d, rfl⟩ : ∃ d, e = (m + 1) + d := ⟨e - (m + 1), by omega⟩
    exact hhi ⟨(p : ℤ) ^ d * s, by rw [pow_add]; ring⟩
  omega

lemma not_dvd_neg_432_mul_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) : ¬ (p : ℤ) ∣ -432 * s ^ 2 := by
  intro hd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd_pos : (p : ℤ) ∣ ((2 ^ 4 : ℕ) : ℤ) * (((3 ^ 3 : ℕ) : ℤ) * s ^ 2) := by
    obtain ⟨t, ht⟩ := hd
    exact ⟨-t, by push_cast; linarith⟩
  rcases hpZ.dvd_or_dvd hd_pos with h16 | hrest
  · have h16' : p ∣ 2 ^ 4 := Int.natCast_dvd_natCast.mp h16
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h16'))
  · rcases hpZ.dvd_or_dvd hrest with h27 | hs2
    · have h27' : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp h27
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h27'))
    · exact hs (hpZ.dvd_of_dvd_pow hs2)

lemma LFunction_eq_zero_of_localPolynomial_eq_one (E : WeierstrassCurve ℚ) (P : Nat.Primes)
    (hpoly : (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm P :
      HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
        ((Rat.HeightOneSpectrum.primesEquiv.symm P :
          HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    E.LFunction ((P : ℕ) ^ k) = 0 := by
  have h' := OMABridge.LFunction_prime_pow E P k
  have hinv : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have hmul := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using hmul
  unfold WeierstrassCurve.localPowerSeries at h'
  rw [hpoly, Polynomial.coe_one, hinv] at h'
  rw [h', PowerSeries.coeff_one, if_neg (by omega)]

theorem LFunction_j0_bad_three (E : WeierstrassCurve ℚ) [E.IsElliptic] {b₀ : ℤ} (hb₀ : b₀ ≠ 0)
    (D₀ : VariableChange ℚ)
    (hD₀ : D₀ • E = (⟨0, 0, 0, 0, b₀⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ))
    {k : ℕ} (hk : 1 ≤ k) :
    E.LFunction (3 ^ k) = 0 := by
  let P : Nat.Primes := ⟨3, Nat.prime_three⟩
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {((3 : ℕ) : R)} :=
    OMACME.maximalIdeal_adicCompletionIntegers_symm P
  let W₀Z : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, b₀⟩
  let W₀ : WeierstrassCurve R := W₀Z.map (Int.castRingHom R)
  have hW₀_c₄ : W₀.c₄ = 0 := by
    simp [W₀, W₀Z, WeierstrassCurve.map, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have hW₀_Δ : W₀.Δ = ((-432 * b₀ ^ 2 : ℤ) : R) := by
    rw [WeierstrassCurve.map_Δ]
    have hΔZ : W₀Z.Δ = -432 * b₀ ^ 2 := by
      simp [W₀Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔZ, eq_intCast]
  have hDV : (D₀.map (algebraMap ℚ K)) • E.baseChange K = W₀.map (algebraMap R K) := by
    change (D₀.map (algebraMap ℚ K)) • E.map (algebraMap ℚ K) = _
    rw [WeierstrassCurve.map_variableChange, hD₀, OMABridge.map_intCast_map,
      OMABridge.map_intCast_map]
  have hell : (E.baseChange K).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  refine LFunction_eq_zero_of_localPolynomial_eq_one E P ?_ hk
  refine localPolynomial_eq_one_of_c4_zero_no_good_model hπ (E.baseChange K) W₀ hW₀_c₄
    (D₀.map (algebraMap ℚ K)) hDV ?_
  rintro ⟨W₁, u_R, hW₁, hu_R0, hΔ_rel, -, -⟩
  rw [hW₀_Δ] at hΔ_rel
  obtain ⟨m, hlo, hhi, -⟩ := exact_val_from_disc_rel Nat.prime_three b₀ hb₀ W₁ u_R hW₁ hu_R0 hΔ_rel
  obtain ⟨r, s, hs, hbs⟩ := int_factor_prime_pow Nat.prime_three hb₀
  have hdisc_fac : -432 * b₀ ^ 2 = (3 : ℤ) ^ (2 * r + 3) * (-16 * s ^ 2) := by
    rw [hbs]; ring
  have hs' : ¬ (3 : ℤ) ∣ -16 * s ^ 2 := by
    intro hd
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    rcases hp3.dvd_or_dvd hd with h16 | hs2
    · omega
    · exact hs (hp3.dvd_of_dvd_pow hs2)
  rw [hdisc_fac] at hlo hhi
  have hm := prime_pow_exact_bounds Nat.prime_three hs' hlo hhi
  omega

theorem LFunction_j0_bad_ge5 (E : WeierstrassCurve ℚ) [E.IsElliptic] {b₀ : ℤ} (hb₀ : b₀ ≠ 0)
    (hfree : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 6 ∣ b₀)
    (D₀ : VariableChange ℚ)
    (hD₀ : D₀ • E = (⟨0, 0, 0, 0, b₀⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpb : (p : ℤ) ∣ b₀)
    {k : ℕ} (hk : 1 ≤ k) :
    E.LFunction (p ^ k) = 0 := by
  let P : Nat.Primes := ⟨p, hp⟩
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {((p : ℕ) : R)} :=
    OMACME.maximalIdeal_adicCompletionIntegers_symm P
  let W₀Z : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, b₀⟩
  let W₀ : WeierstrassCurve R := W₀Z.map (Int.castRingHom R)
  have hW₀_c₄ : W₀.c₄ = 0 := by
    simp [W₀, W₀Z, WeierstrassCurve.map, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have hW₀_Δ : W₀.Δ = ((-432 * b₀ ^ 2 : ℤ) : R) := by
    rw [WeierstrassCurve.map_Δ]
    have hΔZ : W₀Z.Δ = -432 * b₀ ^ 2 := by
      simp [W₀Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔZ, eq_intCast]
  have hDV : (D₀.map (algebraMap ℚ K)) • E.baseChange K = W₀.map (algebraMap R K) := by
    change (D₀.map (algebraMap ℚ K)) • E.map (algebraMap ℚ K) = _
    rw [WeierstrassCurve.map_variableChange, hD₀, OMABridge.map_intCast_map,
      OMABridge.map_intCast_map]
  have hell : (E.baseChange K).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  refine LFunction_eq_zero_of_localPolynomial_eq_one E P ?_ hk
  refine localPolynomial_eq_one_of_c4_zero_no_good_model hπ (E.baseChange K) W₀ hW₀_c₄
    (D₀.map (algebraMap ℚ K)) hDV ?_
  rintro ⟨W₁, u_R, hW₁, hu_R0, hΔ_rel, -, -⟩
  rw [hW₀_Δ] at hΔ_rel
  obtain ⟨m, hlo, hhi, -⟩ := exact_val_from_disc_rel hp b₀ hb₀ W₁ u_R hW₁ hu_R0 hΔ_rel
  obtain ⟨r, s, hs, hbs⟩ := int_factor_prime_pow hp hb₀
  have hr_ge1 : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rw [hr0', pow_zero, mul_one] at hbs
    exact hs (hbs ▸ hpb)
  have hr_le5 : r ≤ 5 := by
    by_contra hr6
    obtain ⟨d, rfl⟩ : ∃ d, r = 6 + d := ⟨r - 6, by omega⟩
    exact hfree p hp ⟨s * (p : ℤ) ^ d, by rw [hbs, pow_add]; ring⟩
  have hdisc_fac : -432 * b₀ ^ 2 = (p : ℤ) ^ (2 * r) * (-432 * s ^ 2) := by
    rw [hbs]; ring
  have hs' : ¬ (p : ℤ) ∣ -432 * s ^ 2 := not_dvd_neg_432_mul_sq hp hp2 hp3 hs
  rw [hdisc_fac] at hlo hhi
  have hm := prime_pow_exact_bounds hp hs' hlo hhi
  omega

theorem LFunction_j0_bad_two (E : WeierstrassCurve ℚ) [E.IsElliptic] {b₀ : ℤ} (hb₀ : b₀ ≠ 0)
    (hfree : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ^ 6 ∣ b₀)
    (hnot16 : ¬ ∃ c : ℤ, b₀ = 16 * c ∧ c % 4 = 1)
    (D₀ : VariableChange ℚ)
    (hD₀ : D₀ • E = (⟨0, 0, 0, 0, b₀⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ))
    {k : ℕ} (hk : 1 ≤ k) :
    E.LFunction (2 ^ k) = 0 := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {((2 : ℕ) : R)} :=
    OMACME.maximalIdeal_adicCompletionIntegers_symm P
  have hπ2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)} := by simpa using hπ
  have h2_prime : Prime (2 : R) := OMATW.tw4A1_prime hπ2
  obtain ⟨e_res⟩ := OMABridge.nonempty_residueField_equiv P
  have hmem_of_res0 : ∀ y : R, IsLocalRing.residue R y = 0 → y ∈ IsLocalRing.maximalIdeal R := by
    intro y hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    exact not_not.mpr hy
  have four_dvd_sq_sub_one : ∀ x : R, ¬ (2 : R) ∣ x → (4 : R) ∣ x ^ 2 - 1 := by
    intro x hx
    have hres_ne : e_res (IsLocalRing.residue R x) ≠ 0 := by
      intro h0
      have hr0 : IsLocalRing.residue R x = 0 := e_res.injective (by rw [h0, map_zero])
      have hmem : x ∈ IsLocalRing.maximalIdeal R := hmem_of_res0 x hr0
      rw [hπ2, Ideal.mem_span_singleton] at hmem
      exact hx hmem
    have hres1 : e_res (IsLocalRing.residue R x) = 1 :=
      (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hres_ne
    have hsub0 : IsLocalRing.residue R (x - 1) = 0 := by
      apply e_res.injective
      rw [map_sub, map_sub, hres1, map_one, map_one, sub_self, map_zero]
    have hmem : x - 1 ∈ IsLocalRing.maximalIdeal R := hmem_of_res0 (x - 1) hsub0
    rw [hπ2, Ideal.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    refine ⟨t + t ^ 2, ?_⟩
    have hx_eq : x = 1 + 2 * t := by linear_combination ht
    rw [hx_eq]; ring
  let W₀Z : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, b₀⟩
  let W₀ : WeierstrassCurve R := W₀Z.map (Int.castRingHom R)
  have hW₀_c₄ : W₀.c₄ = 0 := by
    simp [W₀, W₀Z, WeierstrassCurve.map, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have hW₀_Δ : W₀.Δ = ((-432 * b₀ ^ 2 : ℤ) : R) := by
    rw [WeierstrassCurve.map_Δ]
    have hΔZ : W₀Z.Δ = -432 * b₀ ^ 2 := by
      simp [W₀Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔZ, eq_intCast]
  have hW₀_c₆ : W₀.c₆ = ((-864 * b₀ : ℤ) : R) := by
    rw [WeierstrassCurve.map_c₆]
    have hc₆Z : W₀Z.c₆ = -864 * b₀ := by
      simp [W₀Z, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]; ring
    rw [hc₆Z, eq_intCast]
  have hDV : (D₀.map (algebraMap ℚ K)) • E.baseChange K = W₀.map (algebraMap R K) := by
    change (D₀.map (algebraMap ℚ K)) • E.map (algebraMap ℚ K) = _
    rw [WeierstrassCurve.map_variableChange, hD₀, OMABridge.map_intCast_map,
      OMABridge.map_intCast_map]
  have hell : (E.baseChange K).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  refine LFunction_eq_zero_of_localPolynomial_eq_one E P ?_ hk
  refine localPolynomial_eq_one_of_c4_zero_no_good_model hπ (E.baseChange K) W₀ hW₀_c₄
    (D₀.map (algebraMap ℚ K)) hDV ?_
  rintro ⟨W₁, u_R, hW₁, hu_R0, hΔ_rel, hc₆_rel, hW₁_c₄⟩
  rw [hW₀_Δ] at hΔ_rel
  rw [hW₀_c₆] at hc₆_rel
  obtain ⟨m, hlo, hhi, u₀, hu₀, rfl⟩ :=
    exact_val_from_disc_rel Nat.prime_two b₀ hb₀ W₁ u_R hW₁ hu_R0 hΔ_rel
  obtain ⟨r, c, hc2, hbc⟩ := int_factor_prime_pow Nat.prime_two hb₀
  have hr_le5 : r ≤ 5 := by
    by_contra hr6
    obtain ⟨d, rfl⟩ : ∃ d, r = 6 + d := ⟨r - 6, by omega⟩
    exact hfree 2 Nat.prime_two ⟨c * (2 : ℤ) ^ d, by rw [hbc, pow_add]; ring⟩
  have hdisc_fac : -432 * b₀ ^ 2 = (2 : ℤ) ^ (2 * r + 4) * (-27 * c ^ 2) := by
    rw [hbc]; ring
  have hc2' : ¬ (2 : ℤ) ∣ -27 * c ^ 2 := by
    intro hd
    have hp2 : Prime (2 : ℤ) := Int.prime_two
    rcases hp2.dvd_or_dvd hd with h27 | hc_sq
    · omega
    · exact hc2 (hp2.dvd_of_dvd_pow hc_sq)
  rw [hdisc_fac] at hlo hhi
  have hm := prime_pow_exact_bounds Nat.prime_two hc2' hlo hhi
  have hm1 : m = 1 := by omega
  have hr4 : r = 4 := by omega
  subst hm1 hr4
  have hb16 : b₀ = 16 * c := by rw [hbc]; ring
  -- Now extract `c % 4 = 1` from `W₁.c₄ = 0` and `W₁.c₆ * (u₀ * 2) ^ 6 = (-864 * (16 * c) : R)`.
  have ha₁_even : (2 : R) ∣ W₁.a₁ := by
    by_contra ha₁_odd
    obtain ⟨q4, hq4⟩ := four_dvd_sq_sub_one W₁.a₁ ha₁_odd
    have hc4_expand : W₁.c₄ = W₁.a₁ ^ 4 + 8 * W₁.a₁ ^ 2 * W₁.a₂ + 16 * W₁.a₂ ^ 2 -
        48 * W₁.a₄ - 24 * W₁.a₁ * W₁.a₃ := by
      simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have ha₁_sq : W₁.a₁ ^ 2 = 1 + 4 * q4 := by linear_combination hq4
    have h2_1 : (2 : R) ∣ 1 := by
      refine ⟨-(4 * q4 + 8 * q4 ^ 2 + 4 * W₁.a₁ ^ 2 * W₁.a₂ + 8 * W₁.a₂ ^ 2 -
          24 * W₁.a₄ - 12 * W₁.a₁ * W₁.a₃), ?_⟩
      have h0 : (1 + 4 * q4) ^ 2 + 8 * W₁.a₁ ^ 2 * W₁.a₂ + 16 * W₁.a₂ ^ 2 -
          48 * W₁.a₄ - 24 * W₁.a₁ * W₁.a₃ = 0 := by
        calc (1 + 4 * q4) ^ 2 + 8 * W₁.a₁ ^ 2 * W₁.a₂ + 16 * W₁.a₂ ^ 2 -
              48 * W₁.a₄ - 24 * W₁.a₁ * W₁.a₃
            = W₁.a₁ ^ 4 + 8 * W₁.a₁ ^ 2 * W₁.a₂ + 16 * W₁.a₂ ^ 2 -
                48 * W₁.a₄ - 24 * W₁.a₁ * W₁.a₃ := by rw [← ha₁_sq]; ring
          _ = W₁.c₄ := hc4_expand.symm
          _ = 0 := hW₁_c₄
      linear_combination h0
    exact OMATW.tw4A1_not_isUnit hπ2 (isUnit_of_dvd_one h2_1)
  obtain ⟨α₁, hα₁⟩ := ha₁_even
  set k_b : R := α₁ ^ 2 + W₁.a₂
  have hb₂_eq : W₁.b₂ = 4 * k_b := by
    simp [WeierstrassCurve.b₂, hα₁, k_b]; ring
  have h3b₄ : 3 * W₁.b₄ = 2 * k_b ^ 2 := by
    have hc4_eq : W₁.b₂ ^ 2 - 24 * W₁.b₄ = 0 := hW₁_c₄
    rw [hb₂_eq] at hc4_eq
    have h8 : (8 : R) * (3 * W₁.b₄ - 2 * k_b ^ 2) = 0 := by linear_combination -hc4_eq
    have h8_ne : (8 : R) ≠ 0 := by
      rw [show (8 : R) = (2 : R) ^ 3 by norm_num]
      exact pow_ne_zero 3 h2_prime.ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left h8_ne)
  have hc₆_form : W₁.c₆ = -8 * (-4 * k_b ^ 3 + 27 * W₁.a₃ ^ 2 + 108 * W₁.a₆) := by
    have hc₆_def : W₁.c₆ = -W₁.b₂ ^ 3 + 12 * W₁.b₂ * (3 * W₁.b₄) - 216 * (W₁.a₃ ^ 2 + 4 * W₁.a₆) := by
      simp [WeierstrassCurve.c₆, WeierstrassCurve.b₆]; ring
    rw [hc₆_def, hb₂_eq, h3b₄]; ring
  have h512_ne : (-512 : R) ≠ 0 := by
    intro h0
    have : (2 : R) ^ 9 = 0 := by linear_combination -h0
    exact pow_ne_zero 9 h2_prime.ne_zero this
  have hcore : (-4 * k_b ^ 3 + 27 * W₁.a₃ ^ 2 + 108 * W₁.a₆) * (u₀ ^ 3) ^ 2 = (27 * c : R) := by
    apply mul_left_cancel₀ h512_ne
    have hc₆_rel' : W₁.c₆ * (u₀ * (2 : R) ^ 1) ^ 6 = ((-864 * (16 * c) : ℤ) : R) := by
      rw [← hb16]; simpa using hc₆_rel
    rw [hc₆_form] at hc₆_rel'
    push_cast at hc₆_rel'
    linear_combination hc₆_rel'
  have hu₀3 : ¬ (2 : R) ∣ u₀ ^ 3 := fun hd ↦ hu₀ (h2_prime.dvd_of_dvd_pow hd)
  obtain ⟨qu, hqu⟩ := four_dvd_sq_sub_one (u₀ ^ 3) hu₀3
  have ha₃_odd : ¬ (2 : R) ∣ W₁.a₃ := by
    rintro ⟨α₃, hα₃⟩
    have h2_27c : (2 : R) ∣ ((27 * c : ℤ) : R) := by
      push_cast
      rw [← hcore, hα₃]
      exact ⟨(-2 * k_b ^ 3 + 54 * α₃ ^ 2 + 54 * W₁.a₆) * (u₀ ^ 3) ^ 2, by ring⟩
    have h2_27cZ : (2 : ℤ) ∣ 27 * c :=
      OMATW.tw4A1_dvd_of_intCast Nat.prime_two (OMATW.tw4A1_not_isUnit hπ) (27 * c)
        (by simpa using h2_27c)
    rcases Int.prime_two.dvd_or_dvd h2_27cZ with h27 | hc_even
    · omega
    · exact hc2 hc_even
  obtain ⟨qa, hqa⟩ := four_dvd_sq_sub_one W₁.a₃ ha₃_odd
  have h4_R : ((2 : ℕ) : R) ^ 2 ∣ ((27 * (c - 1) : ℤ) : R) := by
    rw [show ((2 : ℕ) : R) ^ 2 = 4 by norm_num]
    push_cast
    refine ⟨(-k_b ^ 3 + 27 * qa + 27 * W₁.a₆) * (u₀ ^ 3) ^ 2 + 27 * qu, ?_⟩
    have hu_sq : (u₀ ^ 3) ^ 2 = 1 + 4 * qu := by linear_combination hqu
    have ha_sq : W₁.a₃ ^ 2 = 1 + 4 * qa := by linear_combination hqa
    linear_combination -hcore + 27 * (u₀ ^ 3) ^ 2 * ha_sq + 27 * hu_sq
  have h4_Z : (2 : ℤ) ^ 2 ∣ 27 * (c - 1) :=
    OMATW.tw4A1_pow_dvd_of_intCast Nat.prime_two hπ 2 (27 * (c - 1)) h4_R
  obtain ⟨qc, hqc⟩ := h4_Z
  have hc_mod4 : c % 4 = 1 := by omega
  exact hnot16 ⟨c, hb16, hc_mod4⟩

/- ### 5. Good-Prime Induction & Final Proof of `TargetR4H1` -/

lemma twoStep_eq_of_eq {f g : ℕ → ℤ} {a p : ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ r, f (r + 2) = a * f (r + 1) - p * f r)
    (hg : ∀ r, g (r + 2) = a * g (r + 1) - p * g r) :
    ∀ k, f k = g k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih0 ih1 => rw [hf k, hg k, ih0, ih1]

end DirectWeakBSD_J0FullModularityB

namespace DirectWeakBSD_RatJ0Modularity

open scoped BigOperators
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_CubicRecip
open DirectWeakBSD_SexticHecke
open DirectWeakBSD_Theta3Level
open DirectWeakBSD_J0FullModularityA
open DirectWeakBSD_J0FullModularityB

def TargetRatJ0 : Prop :=
  ∀ b : ℚ, b ≠ 0 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, b⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

lemma nat_factor_pow (p : ℕ) :
    ∀ (fuel n : ℕ), ¬ p ^ fuel ∣ n → ∃ (k m : ℕ), ¬ p ∣ m ∧ n = m * p ^ k
  | 0, _, h => absurd (by simp : p ^ 0 ∣ _) h
  | fuel + 1, n, h => by
    by_cases hd : p ∣ n
    · obtain ⟨y, rfl⟩ := hd
      have hy : ¬ p ^ fuel ∣ y := fun h' ↦ h (by rw [pow_succ']; exact mul_dvd_mul_left p h')
      obtain ⟨k, m, hm, rfl⟩ := nat_factor_pow p fuel y hy
      exact ⟨k + 1, m, hm, by ring⟩
    · exact ⟨0, n, hd, by simp⟩

lemma eq_on_pos_of_coprime_mul_and_prime_pow {a g : ℕ → ℂ}
    (ha1 : a 1 = 1) (hg1 : g 1 = 1)
    (ha_mul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hg_mul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpp : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → a (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → a n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1; rw [ha1, hg1]
    have hn_ne1 : n ≠ 1 := h1
    set p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn_ne1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hnot_pow : ¬ p ^ (n + 1) ∣ n := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      have hlt := nat_lt_pow_self hp.two_le (n + 1)
      omega
    obtain ⟨k, m, hpm, hnm⟩ := nat_factor_pow p (n + 1) n hnot_pow
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero, mul_one] at hnm
      exact hpm (hnm ▸ hpn)
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      rw [hm0', zero_mul] at hnm
      omega
    by_cases hm1 : m = 1
    · rw [hnm, hm1, one_mul]
      exact hpp p hp k hk1
    · have hcop : (p ^ k).Coprime m :=
        (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        rw [hnm]
        simpa using Nat.mul_lt_mul_of_pos_left hpk_gt1 hm_pos
      have hm_gt1 : 1 < m := by omega
      have hpk_lt : p ^ k < n := by
        rw [hnm]
        have := Nat.mul_lt_mul_of_pos_right hm_gt1 (pos_of_gt hpk_gt1)
        simpa using this
      rw [hnm, mul_comm m (p ^ k), ha_mul (p ^ k) m hcop, hg_mul (p ^ k) m hcop,
        hpp p hp k hk1, ih m hm_lt (by omega)]

theorem solution_RatJ0 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H2 := by
  intro b hb W
  have hd_pos : 0 < b.den := b.den_pos
  have hdQ : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hELL : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : W.Δ = -432 * b ^ 2 := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  set B : ℤ := b.num * (b.den : ℤ) ^ 5
  have hB : B ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr hb) (pow_ne_zero 5 (Nat.cast_ne_zero.mpr hd_pos.ne'))
  obtain ⟨b₀, e, he_pos, hb₀, hfree, hBe⟩ := sextic_free_rep hB
  have heQ : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  set u₀ : ℚ := (e : ℚ) / (b.den : ℚ)
  have hu₀ : u₀ ≠ 0 := div_ne_zero heQ hdQ
  have hb_u₀ : b = (b₀ : ℚ) * u₀ ^ 6 := by
    have hbd : b * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
    have hBeQ : (b.num : ℚ) * (b.den : ℚ) ^ 5 = (b₀ : ℚ) * (e : ℚ) ^ 6 := by
      exact_mod_cast hBe
    have hb6 : b * (b.den : ℚ) ^ 6 = (b₀ : ℚ) * (e : ℚ) ^ 6 := by
      calc b * (b.den : ℚ) ^ 6 = (b * (b.den : ℚ)) * (b.den : ℚ) ^ 5 := by ring
        _ = (b.num : ℚ) * (b.den : ℚ) ^ 5 := by rw [hbd]
        _ = (b₀ : ℚ) * (e : ℚ) ^ 6 := hBeQ
    dsimp [u₀]
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 6 hdQ)]
    exact hb6
  let W₀ : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, b₀⟩
  let D₀ : VariableChange ℚ := ⟨Units.mk0 u₀ hu₀, 0, 0, 0⟩
  have hD₀ : D₀ • W = W₀.map (Int.castRingHom ℚ) := by
    ext
    · simp [D₀, W, W₀, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₁]
    · simp [D₀, W, W₀, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₂]
    · simp [D₀, W, W₀, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₃]
    · simp [D₀, W, W₀, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₄]
    · simp [D₀, W, W₀, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₆, hb_u₀]
      field_simp
  have hW₀_Δ : W₀.Δ = -432 * b₀ ^ 2 := by
    simp [W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hgood_sextic : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → ¬ (p : ℤ) ∣ b₀ →
      ∀ k : ℕ, eisCoeff (epsSextic b₀) (p ^ k) = W.LFunction (p ^ k) := by
    intro p hp hp2 hp3 hpb
    have : Fact p.Prime := ⟨hp⟩
    have hnot_dvd_Δ : ¬ (p : ℤ) ∣ W₀.Δ := by
      rw [hW₀_Δ]
      exact not_dvd_neg_432_mul_sq hp hp2 hp3 hpb
    obtain ⟨hLp, hLrec⟩ := OMABridge.LFunction_of_not_dvd_disc W W₀ D₀ hD₀ p hp hnot_dvd_Δ
    have h0 : eisCoeff (epsSextic b₀) (p ^ 0) = W.LFunction (p ^ 0) := by
      rw [pow_zero, eisCoeff_one hb₀, (OMAHecke.isMultiplicative_LFunction W).map_one]
    have h1 : eisCoeff (epsSextic b₀) (p ^ 1) = W.LFunction (p ^ 1) := by
      rw [pow_one, hLp]
      exact (eisCoeff_good_prime_trace hb₀ hp2 hp3 hpb).symm
    exact twoStep_eq_of_eq (f := fun k ↦ eisCoeff (epsSextic b₀) (p ^ k))
      (g := fun k ↦ W.LFunction (p ^ k)) h0 h1
      (fun r ↦ eisCoeff_good_prime_pow hb₀ hp hp2 hp3 hpb r)
      (fun r ↦ by rw [hLrec r, ← pow_one p, ← h1, pow_one])
  have hL_mult := OMAHecke.isMultiplicative_LFunction W
  have hg1 : ((W.LFunction 1 : ℤ) : ℂ) = 1 := by rw [hL_mult.map_one, Int.cast_one]
  have hg_mul : ∀ m₁ m₂ : ℕ, m₁.Coprime m₂ →
      ((W.LFunction (m₁ * m₂) : ℤ) : ℂ) = (W.LFunction m₁ : ℂ) * (W.LFunction m₂ : ℂ) := by
    intro m₁ m₂ hm₁₂
    rw [hL_mult.map_mul_of_coprime hm₁₂, Int.cast_mul]
  suffices hpp_ex : ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m₁ m₂ : ℕ, m₁.Coprime m₂ →
          (UpperHalfPlane.qExpansion 1 f).coeff (m₁ * m₂) =
            (UpperHalfPlane.qExpansion 1 f).coeff m₁ *
              (UpperHalfPlane.qExpansion 1 f).coeff m₂) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (W.LFunction (p ^ k) : ℂ)) by
    obtain ⟨N, hN, f, hf1, hf_mul, hf_pp⟩ := hpp_ex
    exact ⟨N, hN, f, eq_on_pos_of_coprime_mul_and_prime_pow hf1 hg1 hf_mul hg_mul hf_pp⟩
  by_cases hcase16 : ∃ c : ℤ, b₀ = 16 * c ∧ c % 4 = 1
  · obtain ⟨c, rfl, hc4⟩ := hcase16
    have hψ := eisIsTwist_epsOdd2 hc4
    obtain ⟨N, hN, f, hf⟩ := exists_cuspForm_odd2 hc4
    refine ⟨N, hN, f, ?_, ?_, ?_⟩
    · rw [hf 1]
      unfold eisCoeff
      rw [eisTwistSum_one hψ, EisensteinInt.one_a, Int.cast_one]
    · intro m₁ m₂ hm₁₂
      rw [hf, hf, hf]
      unfold eisCoeff
      rw [eisTwistSum_mul hψ hm₁₂, EisensteinInt.mul_a, eisTwistSum_b hψ m₁, eisTwistSum_b hψ m₂]
      push_cast; ring
    · intro p hp k hk
      rw [hf]
      congr 1
      by_cases hp2 : p = 2
      · subst hp2
        let a₆_min : ℤ := (c - 1) / 4
        have ha₆_eq : 1 + 4 * a₆_min = c := by dsimp [a₆_min]; omega
        let W₁ : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, a₆_min⟩
        have h2u₀ : 2 * u₀ ≠ 0 := mul_ne_zero two_ne_zero hu₀
        let D₁ : VariableChange ℚ := ⟨Units.mk0 (2 * u₀) h2u₀, 0, 0, 4 * u₀ ^ 3⟩
        have hD₁ : D₁ • W = W₁.map (Int.castRingHom ℚ) := by
          have hb16 : b = 16 * (c : ℚ) * u₀ ^ 6 := by
            rw [hb_u₀]; push_cast; ring
          have ha₆Q : (a₆_min : ℚ) = ((c : ℚ) - 1) / 4 := by
            have := congrArg (Int.cast : ℤ → ℚ) ha₆_eq; push_cast at this; linarith
          ext
          · simp [D₁, W, W₁, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₁]
          · simp [D₁, W, W₁, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₂]
          · simp [D₁, W, W₁, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₃]
            field_simp; ring
          · simp [D₁, W, W₁, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₄]
          · simp [D₁, W, W₁, WeierstrassCurve.map, WeierstrassCurve.variableChange_a₆,
              hb16, ha₆Q]
            field_simp; ring
        have hW₁_Δ : W₁.Δ = -27 * c ^ 2 := by
          have h : W₁.Δ = -27 * (1 + 4 * a₆_min) ^ 2 := by
            simp [W₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
              WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          rw [h, ha₆_eq]
        have h2_ndvd_W₁ : ¬ (2 : ℤ) ∣ W₁.Δ := by
          rw [hW₁_Δ]
          intro hd
          rcases Int.prime_two.dvd_or_dvd hd with h27 | hc_sq
          · omega
          · have hc_even := Int.prime_two.dvd_of_dvd_pow hc_sq
            omega
        obtain ⟨hL2, hL2rec⟩ :=
          OMABridge.LFunction_of_not_dvd_disc W W₁ D₁ hD₁ 2 Nat.prime_two h2_ndvd_W₁
        have hcard3 : Nat.card (W₁.map (Int.castRingHom (ZMod 2))).toAffine.Point = 3 :=
          card_point_zmod_two_min a₆_min
        have hL2_zero : W.LFunction 2 = 0 := by rw [hL2, hcard3]; norm_num
        obtain ⟨hC2_zero, hC2_rec⟩ := eisCoeff_epsOdd2_two_pow hc4
        have h0 : eisCoeff (epsOdd2 c) (2 ^ 0) = W.LFunction (2 ^ 0) := by
          rw [pow_zero, hL_mult.map_one]
          unfold eisCoeff; rw [eisTwistSum_one hψ, EisensteinInt.one_a]
        have h1 : eisCoeff (epsOdd2 c) (2 ^ 1) = W.LFunction (2 ^ 1) := by
          rw [pow_one, hC2_zero, hL2_zero]
        exact twoStep_eq_of_eq (f := fun j ↦ eisCoeff (epsOdd2 c) (2 ^ j))
          (g := fun j ↦ W.LFunction (2 ^ j)) (a := 0) (p := 2) h0 h1
          (fun r ↦ by rw [hC2_rec r]; ring)
          (fun r ↦ by rw [hL2rec r, hL2_zero]; ring) k
      by_cases hp3 : p = 3
      · subst hp3
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        rw [eisCoeff_epsOdd2_bad hc4 Nat.prime_three (Or.inl rfl) r,
          LFunction_j0_bad_three W hb₀ D₀ hD₀ hk]
      by_cases hpc : (p : ℤ) ∣ c
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        have hp16c : (p : ℤ) ∣ 16 * c := dvd_mul_of_dvd_right hpc 16
        rw [eisCoeff_epsOdd2_bad hc4 hp (Or.inr hpc) r,
          LFunction_j0_bad_ge5 W hb₀ hfree D₀ hD₀ hp hp2 hp3 hp16c hk]
      · have hp16c : ¬ (p : ℤ) ∣ 16 * c := by
          intro hd
          have hd' : (p : ℤ) ∣ ((2 ^ 4 : ℕ) : ℤ) * c := by convert hd using 1; norm_num
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd' with h16 | hc'
          · have h16' : p ∣ 2 ^ 4 := Int.natCast_dvd_natCast.mp h16
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h16'))
          · exact hpc hc'
        rw [eisCoeff_epsOdd2_good_eq_sextic hc4 hp hp2 hp3 hpc k,
          hgood_sextic hp hp2 hp3 hp16c k]
  · obtain ⟨N, hN, f, hf⟩ := exists_cuspForm_even2 hb₀
    refine ⟨N, hN, f, ?_, ?_, ?_⟩
    · rw [hf 1, eisCoeff_one hb₀, Int.cast_one]
    · intro m₁ m₂ hm₁₂
      rw [hf, hf, hf, eisCoeff_mul hb₀ hm₁₂, Int.cast_mul]
    · intro p hp k hk
      rw [hf]
      congr 1
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        rw [eisCoeff_bad_prime_pow hb₀ Nat.prime_two (Or.inl rfl) r,
          LFunction_j0_bad_two W hb₀ hfree hcase16 D₀ hD₀ hk]
      by_cases hp3 : p = 3
      · subst hp3
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        rw [eisCoeff_bad_prime_pow hb₀ Nat.prime_three (Or.inr (Or.inl rfl)) r,
          LFunction_j0_bad_three W hb₀ D₀ hD₀ hk]
      by_cases hpb : (p : ℤ) ∣ b₀
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        rw [eisCoeff_bad_prime_pow hb₀ hp (Or.inr (Or.inr hpb)) r,
          LFunction_j0_bad_ge5 W hb₀ hfree D₀ hD₀ hp hp2 hp3 hpb hk]
      · exact hgood_sextic hp hp2 hp3 hpb k


end DirectWeakBSD_RatJ0Modularity

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H2 :=
  DirectWeakBSD_RatJ0Modularity.solution_RatJ0

