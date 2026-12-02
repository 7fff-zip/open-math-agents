import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Local Euler Factor Structure of `WeierstrassCurve.LFunction`

We prove `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H1`:
for every elliptic curve `E` over `ℚ` and every prime `p`, either:
- `E` has good reduction at `p`, in which case there is a finite field `F` of cardinality `p`
  and an elliptic Weierstrass curve `W` over `F` such that
  `E.LFunction p = p + 1 - Nat.card W.toAffine.Point` and
  `E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)`,
- or `E` has bad reduction at `p`, in which case
  `E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)` for all `k` and
  `|E.LFunction p| ≤ 1`.
-/

namespace LocalEulerFactorProof

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

private lemma coeff_rec_two (a q : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
      g - PowerSeries.C a * (PowerSeries.X * g) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one] at h0 h1
  have hc0 : PowerSeries.coeff 0 g = 1 := by simpa using h0
  refine ⟨hc0, ?_, fun k ↦ ?_⟩
  · rw [hc0] at h1; simp at h1; linarith
  · have h2 := congrArg (PowerSeries.coeff (k + 2)) h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one] at h2
    simp at h2; linarith

private lemma coeff_rec_one (c : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C c * PowerSeries.X) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = c ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 1) g = c * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C c * PowerSeries.X) * g =
      g - PowerSeries.C c * (PowerSeries.X * g) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_one] at h0
  have hc0 : PowerSeries.coeff 0 g = 1 := by simpa using h0
  have hrec : ∀ k : ℕ, PowerSeries.coeff (k + 1) g = c * PowerSeries.coeff k g := by
    intro k
    have hk := congrArg (PowerSeries.coeff (k + 1)) h
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one] at hk
    simp at hk; linarith
  refine ⟨hc0, ?_, hrec⟩
  have h1 := hrec 0
  rw [hc0, mul_one] at h1
  exact h1

private lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

private lemma card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have _ : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).toEquiv,
    Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

private lemma mul_apply_pow_congr {p : ℕ} (hp : p.Prime) {A A' B B' : ArithmeticFunction ℤ}
    (hA : ∀ j, A (p ^ j) = A' (p ^ j)) (hB : ∀ j, B (p ^ j) = B' (p ^ j)) (k : ℕ) :
    (A * B) (p ^ k) = (A' * B') (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hx'.1)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hx'.1)
  rw [hi, hj, hA, hB]

private lemma prod_apply_pow_eq_one {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℤ)
    {p : ℕ} (hp : p.Prime)
    (hF : ∀ i ∈ s, ∀ j, F i (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) :
    ∀ j, (∏ i ∈ s, F i) (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  refine Finset.prod_induction F
    (fun G ↦ ∀ j, G (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) ?_ (fun _ ↦ rfl) hF
  intro A B hA hB j
  rw [mul_apply_pow_congr hp hA hB j, one_mul]

private lemma other_factor (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) {l p : ℕ}
    (hl : l.Prime) (hp : p.Prime) (hne : l ≠ p) (j : ℕ) :
    ArithmeticFunction.ofPowerSeries l f (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  rcases j with _ | j
  · simp [hf]
  · have hpj : 1 < p ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
    have hn : ¬∃ m, (fun x ↦ l ^ x) m = p ^ (j + 1) := by
      rintro ⟨m, hm⟩
      have hm' : l ^ m = p ^ (j + 1) := hm
      rcases m with _ | m
      · rw [pow_zero] at hm'; omega
      · have hd : l ∣ p ^ (j + 1) := hm' ▸ dvd_pow_self l (Nat.succ_ne_zero m)
        exact hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd))
    rw [ArithmeticFunction.ofPowerSeries_apply hl.one_lt, Function.extend_apply' _ _ _ hn,
      Pi.zero_apply, ArithmeticFunction.one_apply_ne hpj.ne']

private lemma northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun b ↦ ?_⟩
  simp only [card_residue]
  have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  exact (Set.finite_Iic b).preimage hinj.injOn

private lemma LFunction_apply_pow (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hp : p.Prime) (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) (k : ℕ) :
    W.LFunction (p ^ k) = PowerSeries.coeff k
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  have hother : ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v → ∀ j,
      ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)))
        ((W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
        (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
    intro w hw j
    rw [card_residue]
    refine other_factor _ (localPowerSeries_constantCoeff _)
      (Rat.HeightOneSpectrum.primesEquiv w).2 hp ?_ j
    intro h
    apply hw
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (h.trans hv.symm)
  have _ := northcott_card
  obtain ⟨s, hs, hvs⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    (fun w : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)))
    (fun w ↦ (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w ↦ localPowerSeries_constantCoeff _) (p ^ k)).and
    (Filter.eventually_ge_atTop {v})).exists
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  rw [← hs]
  have hv' : v ∈ s := Finset.singleton_subset_iff.mp hvs
  rw [← Finset.mul_prod_erase s _ hv',
    mul_apply_pow_congr hp (fun _ ↦ rfl) (prod_apply_pow_eq_one (s.erase v) _ hp
      (fun i hi ↦ hother i (Finset.ne_of_mem_erase hi))) k, mul_one]
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [card_residue, hv]
  rw [hcard, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]

theorem main_H1 :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro E _ p hp
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  have hv' : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by rw [hv]
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let WK : WeierstrassCurve K := (E : WeierstrassCurve ℚ).baseChange K
  have hL : ∀ k : ℕ, E.LFunction (p ^ k) = PowerSeries.coeff k (WK.localPowerSeries R) :=
    LFunction_apply_pow E v hp hv'
  have hLp : E.LFunction p = PowerSeries.coeff 1 (WK.localPowerSeries R) := by
    simpa only [pow_one] using hL 1
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residue, hv']
  have h0 : PowerSeries.constantCoeff (WK.localPolynomial R : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (WK.localPolynomial R : PowerSeries ℤ) * WK.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit _ 1 h0
  by_cases hgood : (WK.minimal R).HasGoodReduction R
  · left
    have hfin : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (hcard.symm ▸ hp.ne_zero)
    have hell : ((WK.minimal R).reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := WK.minimal R)).mp hgood
    simp only [WeierstrassCurve.localPolynomial, hgood, ↓reduceIte,
      Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] at hmul
    obtain ⟨_, hc1, hcrec⟩ := coeff_rec_two _ _ _ hmul
    refine ⟨IsLocalRing.ResidueField R, inferInstance, hfin, (WK.minimal R).reduction R,
      hell, hcard, ?_, ?_⟩
    · rw [hLp, hc1, hcard]
    · intro k
      rw [hL (k + 2), hL (k + 1), hL k, hLp, hcrec k, hc1, hcard]
  · right
    by_cases hsplit : (WK.minimal R).HasSplitMultiplicativeReduction R
    · simp only [WeierstrassCurve.localPolynomial, hgood, hsplit, ↓reduceIte,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] at hmul
      have hmul' : (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X) * WK.localPowerSeries R = 1 := by
        simpa only [map_one, one_mul] using hmul
      obtain ⟨_, hc1, hcrec⟩ := coeff_rec_one 1 _ hmul'
      refine ⟨fun k ↦ ?_, ?_⟩
      · rw [hL (k + 1), hL k, hLp, hcrec k, hc1]
      · rw [hLp, hc1]; norm_num
    · by_cases hmult : (WK.minimal R).HasMultiplicativeReduction R
      · simp only [WeierstrassCurve.localPolynomial, hgood, hsplit, hmult, ↓reduceIte,
          Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at hmul
        have hmul' : (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X) * WK.localPowerSeries R = 1 := by
          simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using hmul
        obtain ⟨_, hc1, hcrec⟩ := coeff_rec_one (-1) _ hmul'
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [hL (k + 1), hL k, hLp, hcrec k, hc1]
        · rw [hLp, hc1]; norm_num
      · simp only [WeierstrassCurve.localPolynomial, hgood, hsplit, hmult, ↓reduceIte,
          Polynomial.coe_one] at hmul
        have hmul' : (1 - PowerSeries.C (0 : ℤ) * PowerSeries.X) * WK.localPowerSeries R = 1 := by
          simpa only [map_zero, zero_mul, sub_zero] using hmul
        obtain ⟨_, hc1, hcrec⟩ := coeff_rec_one 0 _ hmul'
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [hL (k + 1), hL k, hLp, hcrec k, hc1]
        · rw [hLp, hc1]; norm_num

end LocalEulerFactorProof

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H1 :=
  LocalEulerFactorProof.main_H1
