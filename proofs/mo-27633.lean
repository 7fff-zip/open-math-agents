import OMAStatements.S_mo_27633

namespace Proof_S_mo_27633

open IsDedekindDomain NumberField IsLocalRing Polynomial Filter
open scoped Topology

private theorem pow_gt_one {a n : ℕ} (ha : 1 < a) (hn : n ≠ 0) : 1 < a ^ n :=
  one_lt_pow₀ ha hn

private theorem mod_pow_iff {r a n : ℕ} (h : 1 ≤ a ^ n) :
    (a : ZMod r) ^ n = 1 ↔ r ∣ a ^ n - 1 := by
  rw [← Nat.cast_pow, ← sub_eq_zero]
  have hs : ((a ^ n - 1 : ℕ) : ZMod r) = (↑(a ^ n : ℕ) : ZMod r) - 1 := by
    simp only [Nat.cast_sub h, Nat.cast_one]
  rw [← hs, ZMod.natCast_eq_zero_iff]

private theorem jacobi_of_primes {n : ℕ} (hn : n ≠ 0)
    (h : ∀ r, r.Prime → r ∣ n → jacobiSym 7 r = 1) : jacobiSym 7 n = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime r hr => exact h r hr dvd_rfl
  | mul a b ia ib =>
      have ha : a ≠ 0 := fun e => hn (by simp [e])
      have hb : b ≠ 0 := fun e => hn (by simp [e])
      rw [jacobiSym.mul_right' 7 ha hb,
        ia ha (fun r hr hd => h r hr (hd.trans (dvd_mul_right a b))),
        ib hb (fun r hr hd => h r hr (hd.trans (dvd_mul_left b a))), mul_one]

private theorem half_power_mod_seven (k : ℕ) :
    let a := 11 ^ 2 ^ (k + 1)
    let d := (a + 1) / 2
    d % 7 = 5 ∨ d % 7 = 6 := by
  dsimp
  have h : ∀ j : ℕ, (11 ^ 2 ^ j : ℕ) % 14 = 9 ∨ (11 ^ 2 ^ j : ℕ) % 14 = 11 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
        rw [pow_succ, pow_mul, Nat.pow_mod]
        rcases ih with h | h <;> rw [h] <;> norm_num
  have he := h (k + 1)
  omega

-- Each odd prime factor of the displayed cyclotomic factor forces a square
-- character for 7, because its multiplicative order for 11 has a larger 2-part.
private theorem prime_jacobi {r g k : ℕ} [Fact r.Prime]
    (hr2 : r ≠ 2) (hr7 : r ≠ 7)
    (hr : r ∣ (11 : ℕ) ^ 2 ^ (k + 1) + 1)
    (hg : r ∣ (7 : ℕ) ^ g - 1) (hg0 : g ≠ 0)
    (hk : padicValNat 2 g = k + 1) : jacobiSym 7 r = 1 := by
  have hp := Fact.out (p := r.Prime)
  have hodd : Odd r := hp.eq_two_or_odd'.resolve_left hr2
  have hn1 : (-1 : ZMod r) ≠ 1 := by
    intro he
    have hz : (2 : ZMod r) = 0 := by linear_combination -he
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h11 : (11 : ZMod r) ^ 2 ^ (k + 1) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hr
    push_cast at hz
    linear_combination hz
  have h11' : (11 : ZMod r) ^ 2 ^ (k + 2) = 1 := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_mul, h11]
    ring
  have horder : orderOf (11 : ZMod r) = 2 ^ (k + 2) := by
    obtain ⟨i, hi, hio⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h11')
    have hin : ¬ i ≤ k + 1 := by
      intro hle
      have he := orderOf_dvd_iff_pow_eq_one.mp
        (hio ▸ (pow_dvd_pow 2 hle : 2 ^ i ∣ 2 ^ (k + 1)))
      exact hn1 (h11.symm.trans he)
    rw [hio, show i = k + 2 by omega]
  have hnzero : (11 : ZMod r) ≠ 0 := by
    intro h
    simp [h] at h11'
  have hd := ZMod.orderOf_dvd_card_sub_one hnzero
  rw [horder] at hd
  obtain ⟨d, hd⟩ := hd
  have hdr : r / 2 = 2 ^ (k + 1) * d := by
    rw [show 2 ^ (k + 2) = 2 ^ (k + 1) * 2 by rw [← pow_succ]] at hd
    rw [mul_right_comm] at hd
    omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdg : 2 ^ (k + 1) ∣ g := (padicValNat_dvd_iff_le hg0).mpr (by omega)
  obtain ⟨m, hm⟩ := hdg
  have hmodd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hdvd
    have hdvd' : 2 ^ (k + 2) ∣ g := by
      rw [hm, show k + 2 = k + 1 + 1 by omega, pow_succ]
      exact mul_dvd_mul_left _ hdvd
    have := (padicValNat_dvd_iff_le hg0).mp hdvd'
    omega
  have h7 : (7 : ZMod r) ^ g = 1 := (mod_pow_iff (pow_gt_one (by decide : 1 < 7) hg0).le).mpr hg
  have hm1 : ((7 : ZMod r) ^ (r / 2)) ^ m = 1 := by
    rw [hdr, ← pow_mul, mul_assoc, mul_comm d m, ← mul_assoc, ← hm, pow_mul, h7, one_pow]
  have h7n : (7 : ZMod r) ≠ 0 := by
    intro hz
    exact hr7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
      ((ZMod.natCast_eq_zero_iff 7 r).mp hz))
  have hsq : ((7 : ZMod r) ^ (r / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show r / 2 * 2 = r - 1 by
      have := Nat.odd_iff.mp hodd
      omega]
    exact ZMod.pow_card_sub_one_eq_one h7n
  have hpow : (7 : ZMod r) ^ (r / 2) = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · rw [h, hmodd.neg_pow, one_pow] at hm1
      exact (hn1 hm1).elim
  have h7ni : ((7 : ℤ) : ZMod r) ≠ 0 := by simpa only [Int.cast_ofNat] using h7n
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases legendreSym.eq_one_or_neg_one r (a := 7) h7ni with h | h
  · exact h
  · have he := legendreSym.eq_pow r 7
    rw [h] at he
    simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one, hpow] at he
    exact (hn1 he).elim

private theorem padic_two_value {a k : ℕ} (ha : a ≠ 0)
    (h₁ : 2 ^ k ∣ a) (h₂ : ¬ 2 ^ (k + 1) ∣ a) : padicValNat 2 a = k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le ha).mp h₁
  have hlt := mt (padicValNat_dvd_iff_le ha).mpr h₂
  omega

-- The common prime-to-77 divisors of the two residue-field sizes minus one
-- would make the same Jacobi symbol equal to both 1 and -1.
private theorem arithmetic_obstruction {f g : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ n : ℕ, ¬ 11 ∣ n → ¬ 7 ∣ n → (n ∣ 11 ^ f - 1 ↔ n ∣ 7 ^ g - 1)) :
    False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : 1 < (11 : ℕ) ^ f := pow_gt_one (by decide) hf
  have hB : 1 < (7 : ℕ) ^ g := pow_gt_one (by decide) hg
  have hA0 : 11 ^ f - 1 ≠ 0 := by omega
  have hB0 : 7 ^ g - 1 ≠ 0 := by omega
  have h3g : 3 ∣ 7 ^ g - 1 := (mod_pow_iff hB.le).mp (by rw [show (7 : ZMod 3) = 1 by decide, one_pow] : (7 : ZMod 3) ^ g = 1)
  have h3f := (h 3 (by decide) (by decide)).mpr h3g
  have hef : Even f := by
    by_contra he
    have ho := Nat.not_even_iff_odd.mp he
    have hh := (mod_pow_iff hA.le).mpr h3f
    change (11 : ZMod 3) ^ f = 1 at hh
    rw [show (11 : ZMod 3) = -1 by decide, ho.neg_pow, one_pow] at hh
    exact (by decide : (-1 : ZMod 3) ≠ 1) hh
  have h4f := (mod_pow_iff (r := 4) hA.le).mp (by
    change (11 : ZMod 4) ^ f = 1
    rw [show (11 : ZMod 4) = -1 by decide, hef.neg_pow, one_pow])
  have h4g := (h 4 (by decide) (by decide)).mp h4f
  have heg : Even g := by
    by_contra he
    have ho := Nat.not_even_iff_odd.mp he
    have hh := (mod_pow_iff hB.le).mpr h4g
    change (7 : ZMod 4) ^ g = 1 at hh
    rw [show (7 : ZMod 4) = -1 by decide, ho.neg_pow, one_pow] at hh
    exact (by decide : (-1 : ZMod 4) ≠ 1) hh
  have h2pow (i : ℕ) : 2 ^ i ∣ 11 ^ f - 1 ↔ 2 ^ i ∣ 7 ^ g - 1 :=
    h _ (fun hd => (by decide : ¬ 11 ∣ 2) ((by decide : Nat.Prime 11).dvd_of_dvd_pow hd))
      (fun hd => (by decide : ¬ 7 ∣ 2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow hd))
  have hve : padicValNat 2 (11 ^ f - 1) = padicValNat 2 (7 ^ g - 1) := by
    apply le_antisymm
    · exact (padicValNat_dvd_iff_le hB0).mp ((h2pow _).mp pow_padicValNat_dvd)
    · exact (padicValNat_dvd_iff_le hA0).mp ((h2pow _).mpr pow_padicValNat_dvd)
  have hfval := padicValNat.pow_two_sub_one (by decide : 1 < 11) (by decide) hf hef
  have hgval := padicValNat.pow_two_sub_one (by decide : 1 < 7) (by decide) hg heg
  have h12 : padicValNat 2 12 = 2 := padic_two_value (by decide) (by decide) (by decide)
  have h10 : padicValNat 2 10 = 1 := padic_two_value (by decide) (by decide) (by decide)
  have h8 : padicValNat 2 8 = 3 := padic_two_value (by decide) (by decide) (by decide)
  have h6 : padicValNat 2 6 = 1 := padic_two_value (by decide) (by decide) (by decide)
  change _ = padicValNat 2 12 + padicValNat 2 10 + _ at hfval
  change _ = padicValNat 2 8 + padicValNat 2 6 + _ at hgval
  rw [h12, h10] at hfval
  rw [h8, h6] at hgval
  have hvg := one_le_padicValNat_of_dvd hg (even_iff_two_dvd.mp heg)
  obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 g = k + 1 := ⟨padicValNat 2 g - 1, by omega⟩
  have hvs : padicValNat 2 f = k + 2 := by omega
  let a : ℕ := 11 ^ 2 ^ (k + 1)
  let d : ℕ := (a + 1) / 2
  have haodd : Odd a := (by decide : Odd (11 : ℕ)).pow
  have hd : 2 * d = a + 1 := by
    have := Nat.odd_iff.mp haodd
    dsimp [d]
    omega
  have hd0 : d ≠ 0 := by
    intro he
    rw [he, mul_zero] at hd
    exact (Nat.succ_ne_zero a) hd.symm
  have hd7 := half_power_mod_seven k
  change d % 7 = 5 ∨ d % 7 = 6 at hd7
  have hnot7 : ¬ 7 ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hd4 : d % 4 = 1 := by
    have ha8 : a % 8 = 1 := by
      dsimp [a]
      rw [pow_succ, pow_mul, Nat.pow_mod]
      have hm := Nat.odd_iff.mp ((by decide : Odd (11 : ℕ)).pow (n := 2 ^ k))
      have : (11 ^ 2 ^ k : ℕ) % 8 = 1 ∨ (11 ^ 2 ^ k : ℕ) % 8 = 3 ∨
          (11 ^ 2 ^ k : ℕ) % 8 = 5 ∨ (11 ^ 2 ^ k : ℕ) % 8 = 7 := by omega
      rcases this with hh | hh | hh | hh <;> rw [hh]
    omega
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hdf : d ∣ 11 ^ f - 1 := by
    have hfdiv : 2 ^ (k + 2) ∣ f := (padicValNat_dvd_iff_le hf).mpr hvs.ge
    apply dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one 11 hfdiv)
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_mul]
    change d ∣ a ^ 2 - 1
    have hfactor : a ^ 2 - 1 = (a + 1) * (a - 1) := by
      simpa using Nat.pow_two_sub_pow_two a 1
    rw [hfactor]
    exact (show d ∣ a + 1 from ⟨2, by omega⟩).trans (dvd_mul_right _ _)
  have hnot11 : ¬ 11 ∣ d := by
    intro he
    have hh := (mod_pow_iff hA.le).mpr (he.trans hdf)
    change (11 : ZMod 11) ^ f = 1 at hh
    rw [show (11 : ZMod 11) = 0 by decide, zero_pow hf] at hh
    exact (by decide : (0 : ZMod 11) ≠ 1) hh
  have hdg := (h d hnot11 hnot7).mp hdf
  have hj : jacobiSym 7 d = 1 := by
    apply jacobi_of_primes hd0
    intro r hr hrd
    let : Fact r.Prime := ⟨hr⟩
    apply prime_jacobi (k := k) _ _ _ (hrd.trans hdg) hg hk
    · intro e
      subst r
      exact (Nat.not_even_iff_odd.mpr hdodd) (even_iff_two_dvd.mpr hrd)
    · exact fun e => hnot7 (e ▸ hrd)
    · rw [← hd]
      exact hrd.trans (dvd_mul_left _ _)
  have hj' : jacobiSym d 7 = 1 := (jacobiSym.quadratic_reciprocity_one_mod_four'
    (by decide : Odd (7 : ℕ)) hd4).symm.trans hj
  rw [jacobiSym.mod_left, ← Int.natCast_mod] at hj'
  rcases hd7 with hh | hh <;> rw [hh] at hj' <;> norm_num at hj'


open HeightOneSpectrum

-- Powers of the maximal ideal are closed balls with radii tending to zero.
private theorem adic_complete {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsAdicComplete (maximalIdeal (v.adicCompletionIntegers K)) (v.adicCompletionIntegers K) := by
  let L := v.adicCompletion K
  let A := v.adicCompletionIntegers K
  let V : Valuation L (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have norm_le_iff (x y : L) : ‖x‖ ≤ ‖y‖ ↔ V x ≤ V y := by
    change V.norm x ≤ V.norm y ↔ _
    rw [Valuation.norm_def, Valuation.norm_def, NNReal.coe_le_coe,
      (Valuation.RankOne.strictMono V).le_iff_le, Valuation.restrict_le_iff]
  have hπlt : ‖(π : L)‖ < 1 := by
    rw [← norm_one (α := L), lt_iff_not_ge, norm_le_iff, map_one, ← lt_iff_not_ge]
    have hmem : π ∈ maximalIdeal A := by
      rw [hπ.maximalIdeal_eq]
      exact Ideal.subset_span (by simp)
    exact (Valuation.mem_maximalIdeal_iff L V (a := π)).mp hmem
  have hπpos : 0 < ‖(π : L)‖ := norm_pos_iff.mpr (by
    exact (map_ne_zero_iff A.subtype A.subtype_injective).mpr hπ.ne_zero)
  have hball (n : ℕ) :
      ((maximalIdeal A ^ n : Ideal A) : Set A) =
        Subtype.val ⁻¹' Metric.closedBall (0 : L) (‖(π : L)‖ ^ n) := by
    rw [(adicCompletionIntegers.integers K v).maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπ n]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rw [← norm_pow, norm_le_iff, map_pow]
    rfl
  have hAdic : IsAdic (maximalIdeal A) := by
    rw [isAdic_iff]
    constructor
    · intro n
      rw [hball]
      exact (IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero _ hπpos.ne')).preimage
        continuous_subtype_val
    · intro s hs
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπlt
      refine ⟨n, ?_⟩
      rw [hball]
      exact (Set.preimage_mono (Metric.closedBall_subset_ball hn)).trans
        ((Set.preimage_mono hεt).trans hts)
  have : CompleteSpace A := (Valued.isClosed_valuationSubring L).completeSpace_coe
  exact hAdic.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

private theorem residue_char {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    CharP (𝓞 K ⧸ v.asIdeal) p := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  have h0 : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  exact (CharP.ringChar_of_prime_eq_zero hp h0) ▸ inferInstance

private theorem residue_size {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ f : ℕ, f ≠ 0 ∧ Nat.card (𝓞 K ⧸ v.asIdeal) = p ^ f := by
  let R := 𝓞 K ⧸ v.asIdeal
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field R := Ideal.Quotient.field _
  let : Finite R := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let : Fact p.Prime := ⟨hp⟩
  let : CharP R p := residue_char v hp hv
  let : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  let f := Module.finrank (ZMod p) R
  refine ⟨f, (Module.finrank_pos (R := ZMod p) (M := R)).ne', ?_⟩
  have : Fintype R := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

-- A root of unity of order invertible in the residue field keeps its order
-- on reduction, by evaluating the geometric sum at each power of the root.
private theorem reduce_primitive {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    {n : ℕ} {x : A} (f : A →+* B) (hn : (n : B) ≠ 0) (hx : IsPrimitiveRoot x n) :
    IsPrimitiveRoot (f x) n := by
  refine ⟨by rw [← map_pow, hx.pow_eq_one, map_one], fun m hm => ?_⟩
  apply hx.dvd_of_pow_eq_one
  by_contra he
  have hmul := geom_sum_mul (x ^ m) n
  rw [pow_right_comm, hx.pow_eq_one, one_pow, sub_self] at hmul
  have hs := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr he)
  have hfs := congrArg f hs
  simp [map_sum, hm] at hfs
  exact hn hfs

private theorem primitive_in_completion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p n : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) (hn : ¬ p ∣ n)
    (hd : n ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1) :
    ∃ x : v.adicCompletion K, IsPrimitiveRoot x n := by
  classical
  let R := 𝓞 K ⧸ v.asIdeal
  let A := v.adicCompletionIntegers K
  let I := maximalIdeal A
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field R := Ideal.Quotient.field _
  let : Finite R := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let : CharP R p := residue_char v hp hv
  let : IsAdicComplete I A := adic_complete v
  let φ := algebraMap (𝓞 K) A
  have hcomap : I.comap φ = v.asIdeal := by
    ext x
    rw [Ideal.mem_comap]
    let V : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)) := Valued.v
    have hmem : φ x ∈ I ↔ V (φ x : v.adicCompletion K) < 1 :=
      Valuation.mem_maximalIdeal_iff (v.adicCompletion K) V (a := φ x)
    refine hmem.trans ?_
    change Valued.v (((algebraMap (𝓞 K) A) x : A) : v.adicCompletion K) < 1 ↔ _
    rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
    exact v.valuation_lt_one_iff_mem (K := K) x
  let ι : R →+* A ⧸ I := Ideal.quotientMap I φ hcomap.ge
  have hi : Function.Injective ι := Ideal.quotientMap_injective' hcomap.le
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Rˣ)
  rw [Nat.card_units] at hu
  have hx₁ : IsPrimitiveRoot u (Nat.card R - 1) := IsPrimitiveRoot.iff_orderOf.mpr hu
  have hn0 : n ≠ 0 := fun he => hn (he ▸ dvd_zero p)
  have hpos : 0 < Nat.card R - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  obtain ⟨m, hm⟩ := hd
  have hx : IsPrimitiveRoot (↑(u ^ m) : R) n :=
    (hx₁.pow hpos (hm.trans (Nat.mul_comm n m))).map_of_injective
      (f := Units.coeHom R) Units.val_injective
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := v.asIdeal) (↑(u ^ m) : R)
  have hx' : IsPrimitiveRoot (Ideal.Quotient.mk I (φ a)) n := by
    have h := hx.map_of_injective (f := ι) hi
    rw [← ha] at h
    exact h
  let P : A[X] := X ^ n - 1
  have hmonic : P.Monic := monic_X_pow_sub_C (1 : A) hn0
  have hroot : P.eval (φ a) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [P, hx'.pow_eq_one]
  have hcast : (n : A ⧸ I) ≠ 0 := by
    have hne : (n : R) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff R p n).mp h)
    simpa using (map_ne_zero_iff ι hi).mpr hne
  have hderiv : IsUnit (Ideal.Quotient.mk I (P.derivative.eval (φ a))) := by
    apply isUnit_iff_ne_zero.mpr
    have hne : Ideal.Quotient.mk I (φ a) ≠ 0 := hx'.ne_zero hn0
    simp [P, derivative_X_pow, hcast, hne]
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian P hmonic (φ a) hroot hderiv
  have hbr : Ideal.Quotient.mk I b = Ideal.Quotient.mk I (φ a) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hba
  have hprim : IsPrimitiveRoot b n := by
    refine ⟨?_, fun m hm => hx'.dvd_of_pow_eq_one m ?_⟩
    · simpa [Polynomial.IsRoot, P, sub_eq_zero] using hb
    · simpa [hbr] using congrArg (Ideal.Quotient.mk I) hm
  exact ⟨b, hprim.map_of_injective A.subtype_injective⟩

private theorem primitive_to_dvd {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p n : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) (hn : ¬ p ∣ n)
    {x : K} (hx : IsPrimitiveRoot x n) :
    n ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1 := by
  let R := 𝓞 K ⧸ v.asIdeal
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field R := Ideal.Quotient.field _
  let : Finite R := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let : Fintype R := Fintype.ofFinite R
  let : CharP R p := residue_char v hp hv
  have hn0 : n ≠ 0 := fun he => hn (he ▸ dvd_zero p)
  have hint : IsIntegral ℤ x := ⟨X ^ n - 1, monic_X_pow_sub_C (1 : ℤ) hn0,
    by simp [hx.pow_eq_one]⟩
  let a : 𝓞 K := ⟨x, hint⟩
  have ha : IsPrimitiveRoot a n :=
    hx.of_map_of_injective (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  have hb := reduce_primitive (Ideal.Quotient.mk v.asIdeal)
    (fun h => hn ((CharP.cast_eq_zero_iff R p n).mp h)) ha
  rw [Nat.card_eq_fintype_card]
  exact hb.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (hb.ne_zero hn0))

private theorem transfer {K : Type} [Field K] [NumberField K]
    (v w : HeightOneSpectrum (𝓞 K)) {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hnp : ¬ p ∣ n) (hnq : ¬ q ∣ n) (h : OMA.S_mo_27633.RootsFromField K v)
    (hd : n ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1) :
    n ∣ Nat.card (𝓞 K ⧸ w.asIdeal) - 1 := by
  obtain ⟨x, hx⟩ := primitive_in_completion v hp hv hnp hd
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => hnp (he ▸ dvd_zero p))
  obtain ⟨y, hy⟩ := h x ⟨n, hn, hx.pow_eq_one⟩
  exact primitive_to_dvd w hq hw hnq
    ((hy ▸ hx).of_map_of_injective (f := algebraMap K (v.adicCompletion K))
      (algebraMap K (v.adicCompletion K)).injective)

private noncomputable def rationalPlace (p : ℕ) (hp : p.Prime) :
    HeightOneSpectrum (𝓞 ℚ) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  exact ⟨I.comap Rat.ringOfIntegersEquiv.toRingHom, hI.comap _,
    fun h => by
      have hh : (p : 𝓞 ℚ) ∈ I.comap Rat.ringOfIntegersEquiv.toRingHom := by
        simp [I, Ideal.mem_comap]
      rw [h, Ideal.mem_bot] at hh
      exact hp.ne_zero (Nat.cast_injective hh)⟩

private theorem rationalPlace_mem {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ (rationalPlace p hp).asIdeal ↔ p ∣ n := by
  simpa [rationalPlace, Ideal.mem_comap, Ideal.mem_span_singleton] using
    (Int.natCast_dvd_natCast (m := p) (n := n))

theorem rational_counterexample :
    ¬ (∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K)
      (_ : FiniteDimensional ℚ K) (_ : IsGalois ℚ K)
      (v w : HeightOneSpectrum (𝓞 K)),
      v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) =
        (rationalPlace 11 (by decide)).asIdeal ∧
      w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) =
        (rationalPlace 7 (by decide)).asIdeal ∧
      OMA.S_mo_27633.RootsFromField K v ∧ OMA.S_mo_27633.RootsFromField K w) := by
  rintro ⟨K, _, _, _, _, _, v, w, hv, hw, hvr, hwr⟩
  have hp : Nat.Prime 11 := by decide
  have hq : Nat.Prime 7 := by decide
  have hvp : (11 : 𝓞 K) ∈ v.asIdeal := by
    have hm := (rationalPlace_mem hp 11).mpr dvd_rfl
    rw [← hv, Ideal.mem_comap, map_natCast] at hm
    exact hm
  have hwq : (7 : 𝓞 K) ∈ w.asIdeal := by
    have hm := (rationalPlace_mem hq 7).mpr dvd_rfl
    rw [← hw, Ideal.mem_comap, map_natCast] at hm
    exact hm
  obtain ⟨f, hf, hfv⟩ := residue_size v hp hvp
  obtain ⟨g, hg, hgw⟩ := residue_size w hq hwq
  apply arithmetic_obstruction hf hg
  intro n hnp hnq
  rw [← hfv, ← hgw]
  exact ⟨transfer v w hp hq hvp hwq hnp hnq hvr, transfer w v hq hp hwq hvp hnq hnp hwr⟩

end Proof_S_mo_27633

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27633.main) := by
  intro h
  open Proof_S_mo_27633 in
  apply rational_counterexample
  apply h ℚ (Proof_S_mo_27633.rationalPlace 11 (by decide))
    (Proof_S_mo_27633.rationalPlace 7 (by decide))
  intro p q hp hq hpm hqm
  have hp' := (Proof_S_mo_27633.rationalPlace_mem (by decide : Nat.Prime 11) p).mp hpm
  have hq' := (Proof_S_mo_27633.rationalPlace_mem (by decide : Nat.Prime 7) q).mp hqm
  rw [← (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hp',
      ← (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq']
  decide
