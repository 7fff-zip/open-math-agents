-- Port: ZMod helpers, the quartic product expansion, the vanishing of power sums of inverses and the
-- product expansion of (2p-1).choose (p-1) from proofs/WolstenholmePrime.wolstenholme_bernoulli.lean,
-- adapted to (3p-1).choose (p-1) modulo p^3.
import OMAReductions.R_oeis_a005809_R1

namespace Jacobsthal3

open Finset
open scoped Nat

private lemma zmod_isUnit_natCast {M a : ℕ} (ha : a.Coprime M) : IsUnit (a : ZMod M) :=
  ⟨ZMod.unitOfCoprime a ha, rfl⟩

private lemma zmod_mul_ringInverse {M a : ℕ} (ha : a.Coprime M) :
    (a : ZMod M) * Ring.inverse (a : ZMod M) = 1 :=
  Ring.mul_inverse_cancel _ (zmod_isUnit_natCast ha)


private lemma prod_one_add_mod_quartic {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (t : R) (ht : t ^ 4 = 0) :
    (6 : R) * ∏ i ∈ s, (1 + t * f i) =
      6 + 6 * t * (∑ i ∈ s, f i) +
      3 * t ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) +
      t ^ 3 * ((∑ i ∈ s, f i) ^ 3 - 3 * (∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ 2) +
        2 * ∑ i ∈ s, f i ^ 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, sum_insert ha]
    have hmul : (6 : R) * ((1 + t * f a) * ∏ i ∈ s, (1 + t * f i)) =
        (1 + t * f a) * ((6 : R) * ∏ i ∈ s, (1 + t * f i)) := by ring
    rw [hmul, ih]
    set s1 := ∑ i ∈ s, f i
    set s2 := ∑ i ∈ s, f i ^ 2
    set s3 := ∑ i ∈ s, f i ^ 3
    linear_combination
      (f a * s1 ^ 3 - 3 * f a * s1 * s2 + 2 * f a * s3 +
        t * f a * 0) * ht

private lemma sum_inv_pow_eq_zero_zmod {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m)
    (h2m : ¬ p ∣ 2 ^ m - 1) (hp2 : 2 < p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ x : ZMod p, (x⁻¹) ^ m := by
    have hz : (0 : ZMod p)⁻¹ ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
    have hbij : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ x ∈ univ.erase (0 : ZMod p), (x⁻¹) ^ m := by
      refine sum_bij (fun k _ => (k : ZMod p)) (fun k hk => ?_)
        (fun a ha b hb hab => by
          rw [mem_Ico] at ha hb
          have : a % p = b % p := by
            have ha' : ((a : ZMod p)).val = ((b : ZMod p)).val := congrArg ZMod.val hab
            simpa [ZMod.val_natCast] using ha'
          rwa [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this)
        (fun x hx => by
          rw [mem_erase] at hx
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx.1 (by
            have := congrArg (Nat.cast : ℕ → ZMod p) h0
            simpa using this)
          exact ⟨x.val, mem_Ico.mpr ⟨hpos, ZMod.val_lt x⟩, by simp⟩)
        (fun _ _ => rfl)
      rw [mem_Ico] at hk
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro hz0
      rw [ZMod.natCast_eq_zero_iff] at hz0
      exact absurd (Nat.le_of_dvd hk.1 hz0) (by omega)
    rw [hbij, ← add_sum_erase univ (fun x : ZMod p => (x⁻¹) ^ m) (mem_univ (0 : ZMod p)), hz, zero_add]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  let e := Equiv.mulLeft₀ (2 : ZMod p) h2ne
  have hperm : ∑ x : ZMod p, (x⁻¹) ^ m = ∑ x : ZMod p, ((2 * x)⁻¹) ^ m :=
    (Fintype.sum_equiv e (fun x => ((e x)⁻¹) ^ m) (fun x => (x⁻¹) ^ m) (fun _ => rfl)).symm
  have hmul : ∑ x : ZMod p, ((2 * x)⁻¹) ^ m =
      ((2 : ZMod p)⁻¹) ^ m * ∑ x : ZMod p, (x⁻¹) ^ m := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_inv_rev, mul_pow, mul_comm ((2 : ZMod p)⁻¹ ^ m)]
  have hfact : (((2 : ZMod p)⁻¹) ^ m - 1) * ∑ x : ZMod p, (x⁻¹) ^ m = 0 := by
    have h1 := hperm.trans hmul
    linear_combination -h1
  have hne1 : ((2 : ZMod p)⁻¹) ^ m - 1 ≠ 0 := by
    intro h
    have hpow : (2 : ZMod p) ^ m = 1 := by
      have hh : ((2 : ZMod p)⁻¹) ^ m = 1 := sub_eq_zero.mp h
      calc (2 : ZMod p) ^ m = (2 : ZMod p) ^ m * (((2 : ZMod p)⁻¹) ^ m) := by rw [hh, mul_one]
        _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ m := by rw [← mul_pow]
        _ = 1 := by rw [mul_inv_cancel₀ h2ne, one_pow]
    have h2dvd : p ∣ 2 ^ m - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact h2m h2dvd
  rw [hfull]
  exact (mul_eq_zero.mp hfact).resolve_left hne1

private lemma choose_three {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ∃ X : ZMod (p ^ 4), (6 : ZMod (p ^ 4)) * ((3 * p - 1).choose (p - 1) : ZMod (p ^ 4)) =
      6 + (p : ZMod (p ^ 4)) ^ 3 * X := by
  let R := ZMod (p ^ 4)
  let t : R := (p : R)
  have ht4 : t ^ 4 = 0 := by
    change (p : ZMod (p ^ 4)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hk_cop : ∀ k ∈ Ico 1 p, k.Coprime (p ^ 4) := by
    intro k hk
    rw [mem_Ico] at hk
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm.pow_right 4
  let u : ℕ → R := fun k => Ring.inverse (k : R)
  have hu : ∀ k ∈ Ico 1 p, (k : R) * u k = 1 := fun k hk => zmod_mul_ringInverse (hk_cop k hk)
  have hdesc : (3 * p - 1).descFactorial (p - 1) = (p - 1)! * (3 * p - 1).choose (p - 1) :=
    Nat.descFactorial_eq_factorial_mul_choose (3 * p - 1) (p - 1)
  have hdesc_prod : (3 * p - 1).descFactorial (p - 1) = ∏ k ∈ Ico 1 p, (2 * p + k) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine prod_bij (fun i _ => p - 1 - i) (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_range] at hi₁ hi₂; omega)
      (fun k hk => by rw [mem_Ico] at hk; exact ⟨p - 1 - k, mem_range.mpr (by omega), by omega⟩)
      (fun i hi => by rw [mem_range] at hi; omega)
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  have hfac_prod : (p - 1)! = ∏ k ∈ Ico 1 p, k := by
    have h := Finset.prod_Ico_id_eq_factorial (p - 1)
    rw [show p - 1 + 1 = p by omega] at h
    exact h.symm
  have hD_cop : (p - 1)!.Coprime (p ^ 4) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right 4
    rw [Nat.Prime.dvd_factorial hp]
    omega
  have hprod_eq : (p - 1)! * (3 * p - 1).choose (p - 1) = ∏ k ∈ Ico 1 p, (2 * p + k) := by
    rw [← hdesc, hdesc_prod]
  have hR_eq : ((p - 1)! : R) * ((3 * p - 1).choose (p - 1) : R) =
      ((p - 1)! : R) * ∏ k ∈ Ico 1 p, (1 + (2 * t) * u k) := by
    have h0 : ((p - 1)! : R) * ((3 * p - 1).choose (p - 1) : R) =
        ∏ k ∈ Ico 1 p, (2 * t + (k : R)) := by
      have hcast := congrArg (Nat.cast : ℕ → R) hprod_eq
      rw [Nat.cast_mul, Nat.cast_prod (fun k => 2 * p + k) (Ico 1 p)] at hcast
      refine hcast.trans (prod_congr rfl fun k _ => ?_)
      push_cast
      rfl
    have hfac_R : ((p - 1)! : R) = ∏ k ∈ Ico 1 p, (k : R) := by
      rw [hfac_prod]
      exact Nat.cast_prod (fun k : ℕ => k) (Ico 1 p)
    rw [h0, hfac_R, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hk1 := hu k hk
    linear_combination (-(2 * t)) * hk1
  have hP : ((3 * p - 1).choose (p - 1) : R) = ∏ k ∈ Ico 1 p, (1 + (2 * t) * u k) := by
    exact (zmod_isUnit_natCast hD_cop).mul_left_cancel hR_eq
  have hs4 : (2 * t) ^ 4 = 0 := by rw [mul_pow, ht4, mul_zero]
  have h6P : (6 : R) * ((3 * p - 1).choose (p - 1) : R) =
      6 + 6 * (2 * t) * (∑ i ∈ Ico 1 p, u i) +
      3 * (2 * t) ^ 2 * ((∑ i ∈ Ico 1 p, u i) ^ 2 - ∑ i ∈ Ico 1 p, u i ^ 2) +
      (2 * t) ^ 3 * ((∑ i ∈ Ico 1 p, u i) ^ 3 - 3 * (∑ i ∈ Ico 1 p, u i) * (∑ i ∈ Ico 1 p, u i ^ 2) +
        2 * ∑ i ∈ Ico 1 p, u i ^ 3) := by
    rw [hP]
    exact prod_one_add_mod_quartic (Ico 1 p) u (2 * t) hs4
  set S1 := ∑ k ∈ Ico 1 p, u k
  set S2 := ∑ k ∈ Ico 1 p, u k ^ 2
  set S3 := ∑ k ∈ Ico 1 p, u k ^ 3
  set S4 := ∑ k ∈ Ico 1 p, u k ^ 4
  have hS3_cast : ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) S3 = 0 := by
    letI : Fact p.Prime := ⟨hp⟩
    simp only [S3, map_sum, map_pow, u]
    have hmap : ∀ k ∈ Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R)) =
          (k : ZMod p)⁻¹ := by
      intro k hk
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        rw [mem_Ico] at hk
        exact absurd (Nat.le_of_dvd hk.1 hz) (by omega)
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p)) (hu k hk)
      simp only [map_mul, map_natCast, map_one] at h1
      calc ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))
          = (k : ZMod p)⁻¹ * ((k : ZMod p) *
              ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
        _ = (k : ZMod p)⁻¹ := by rw [h1, mul_one]
    rw [sum_congr rfl fun k hk => by rw [hmap k hk]]
    exact sum_inv_pow_eq_zero_zmod hp (by omega)
      (by norm_num; exact Nat.not_dvd_of_pos_of_lt (by omega) hp7) (by omega)
  have hS2_cast : ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) S2 = 0 := by
    letI : Fact p.Prime := ⟨hp⟩
    simp only [S2, map_sum, map_pow, u]
    have hmap : ∀ k ∈ Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R)) =
          (k : ZMod p)⁻¹ := by
      intro k hk
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        rw [mem_Ico] at hk
        exact absurd (Nat.le_of_dvd hk.1 hz) (by omega)
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p)) (hu k hk)
      simp only [map_mul, map_natCast, map_one] at h1
      calc ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))
          = (k : ZMod p)⁻¹ * ((k : ZMod p) *
              ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
        _ = (k : ZMod p)⁻¹ := by rw [h1, mul_one]
    rw [sum_congr rfl fun k hk => by rw [hmap k hk]]
    exact sum_inv_pow_eq_zero_zmod hp (by omega)
      (by norm_num; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 3 < p)) (by omega)
  have hcast_zero_dvd : ∀ x : R,
      ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) x = 0 → ∃ c : R, x = t * c := by
    intro x hx
    haveI : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
    have hdvd : p ∣ x.val := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      exact hx
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(c : R), ?_⟩
    have hcast := congrArg (Nat.cast : ℕ → R) hc
    rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hcast
    exact hcast
  have hcast_zero_iff_mul_p3 : ∀ x : R,
      ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) x = 0 → t ^ 3 * x = 0 := by
    intro x hx
    obtain ⟨c, hc⟩ := hcast_zero_dvd x hx
    rw [hc]
    linear_combination c * ht4
  have ht3S3 : t ^ 3 * S3 = 0 := hcast_zero_iff_mul_p3 S3 hS3_cast
  have ht3S2 : t ^ 3 * S2 = 0 := hcast_zero_iff_mul_p3 S2 hS2_cast
  have hS2_dvd : ∃ d : R, S2 = t * d := hcast_zero_dvd S2 hS2_cast
  have hpair : 2 * S1 = -(t * S2 + t ^ 2 * S3 + t ^ 3 * S4) := by
    have h2S1 : 2 * S1 = ∑ k ∈ Ico 1 p, (u k + u (p - k)) := by
      rw [sum_add_distrib, two_mul]
      congr 1
      refine sum_bij (fun k _ => p - k) (fun k hk => ?_)
        (fun a ha b hb h => by rw [mem_Ico] at ha hb; omega)
        (fun k hk => by rw [mem_Ico] at hk; exact ⟨p - k, mem_Ico.mpr (by omega), by omega⟩)
        (fun k hk => by rw [mem_Ico] at hk; rw [Nat.sub_sub_self (by omega)])
      rw [mem_Ico] at hk ⊢; omega
    rw [h2S1]
    have hterm : ∀ k ∈ Ico 1 p,
        u k + u (p - k) = -(t * u k ^ 2 + t ^ 2 * u k ^ 3 + t ^ 3 * u k ^ 4) := by
      intro k hk
      rw [mem_Ico] at hk
      have hpk_mem : p - k ∈ Ico 1 p := mem_Ico.mpr (by omega)
      have hpk_sum : (k : R) + ((p - k : ℕ) : R) = t := by
        have h1 := congrArg (Nat.cast : ℕ → R) (show k + (p - k) = p by omega)
        simpa [Nat.cast_add, t] using h1
      have hsum_u : u k + u (p - k) = t * u k * u (p - k) := by
        calc u k + u (p - k)
            = u k * (((p - k : ℕ) : R) * u (p - k)) +
              u (p - k) * ((k : R) * u k) := by
                rw [hu (p - k) hpk_mem, mul_one, hu k (mem_Ico.mpr hk), mul_one]
          _ = ((p - k : ℕ) : R) * (u k * u (p - k)) + (k : R) * (u k * u (p - k)) := by ring
          _ = ((k : R) + ((p - k : ℕ) : R)) * (u k * u (p - k)) := by ring
          _ = t * u k * u (p - k) := by rw [hpk_sum]; ring
      have hprod_k : (k : R) * ((p - k : ℕ) : R) = t * (k : R) - (k : R) ^ 2 := by
        have hk_eq : ((p - k : ℕ) : R) = t - (k : R) := eq_sub_of_add_eq' hpk_sum
        rw [hk_eq]; ring
      have hid : (t * (k : R) - (k : R) ^ 2) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4) =
          -1 + t ^ 3 * u k ^ 3 := by
        have hku : (k : R) * u k = 1 := hu k (mem_Ico.mpr hk)
        calc (t * (k : R) - (k : R) ^ 2) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4)
            = t * ((k : R) * u k) * u k + t ^ 2 * ((k : R) * u k) * u k ^ 2 +
              t ^ 3 * ((k : R) * u k) * u k ^ 3 - ((k : R) * u k) ^ 2 -
              t * ((k : R) * u k) ^ 2 * u k - t ^ 2 * ((k : R) * u k) ^ 2 * u k ^ 2 := by ring
          _ = -1 + t ^ 3 * u k ^ 3 := by rw [hku]; ring
      have hid2 := congrArg (· * (t * u k * u (p - k))) hid
      have hlhs : (t * (k : R) - (k : R) ^ 2) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4) *
          (t * u k * u (p - k)) = t * u k ^ 2 + t ^ 2 * u k ^ 3 + t ^ 3 * u k ^ 4 := by
        rw [← hprod_k]
        calc ((k : R) * ((p - k : ℕ) : R)) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4) *
              (t * u k * u (p - k))
            = (((k : R) * u k) * (((p - k : ℕ) : R) * u (p - k))) *
                (t * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4)) := by ring
          _ = t * u k ^ 2 + t ^ 2 * u k ^ 3 + t ^ 3 * u k ^ 4 := by
              rw [hu k (mem_Ico.mpr hk), hu (p - k) hpk_mem, mul_one, one_mul]; ring
      have hrhs : (-1 + t ^ 3 * u k ^ 3) * (t * u k * u (p - k)) = -(u k + u (p - k)) := by
        calc (-1 + t ^ 3 * u k ^ 3) * (t * u k * u (p - k))
            = -(t * u k * u (p - k)) + t ^ 4 * u k ^ 4 * u (p - k) := by ring
          _ = -(u k + u (p - k)) := by rw [ht4, hsum_u]; ring
      rw [hlhs, hrhs] at hid2
      linear_combination hid2
    rw [sum_congr rfl hterm]
    simp only [sum_neg_distrib, sum_add_distrib, ← Finset.mul_sum]
    ring
  have hS1_dvd : ∃ c : R, S1 = t ^ 2 * c := by
    obtain ⟨d, hd⟩ := hS2_dvd
    have h2S1_t2 : 2 * S1 = t ^ 2 * (-d - S3 - t * S4) := by
      rw [hpair, hd]
      ring
    have h2_cop : Nat.Coprime 2 (p ^ 4) :=
      ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_right 4
    refine ⟨Ring.inverse (2 : R) * (-d - S3 - t * S4), ?_⟩
    have hinv2 : Ring.inverse (2 : R) * 2 = 1 := by
      rw [mul_comm]; exact zmod_mul_ringInverse h2_cop
    calc S1 = Ring.inverse (2 : R) * (2 * S1) := by
          rw [← mul_assoc, hinv2, one_mul]
      _ = Ring.inverse (2 : R) * (t ^ 2 * (-d - S3 - t * S4)) := by rw [h2S1_t2]
      _ = t ^ 2 * (Ring.inverse (2 : R) * (-d - S3 - t * S4)) := by ring
  obtain ⟨c, hc⟩ := hS1_dvd
  have hS1_sq : S1 ^ 2 = 0 := by
    rw [hc]
    linear_combination (t ^ 4 * c ^ 2) * 0 + (c ^ 2) * ht4
  have hS1_cu : S1 ^ 3 = 0 := by rw [pow_succ, hS1_sq, zero_mul]
  obtain ⟨d, hd⟩ := hS2_dvd
  refine ⟨12 * c - 12 * d + 8 * (S1 ^ 3 - 3 * S1 * S2 + 2 * S3), ?_⟩
  change (6 : R) * ((3 * p - 1).choose (p - 1) : R) =
    6 + t ^ 3 * (12 * c - 12 * d + 8 * (S1 ^ 3 - 3 * S1 * S2 + 2 * S3))
  linear_combination h6P + 12 * t * hc - 12 * t ^ 2 * hd + 12 * t ^ 2 * hS1_sq

theorem choose_three_mod {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    Nat.choose (3 * p) p ≡ 3 [MOD p ^ 3] := by
  obtain ⟨X, hX⟩ := choose_three hp hp7
  have hdvd : p ^ 3 ∣ p ^ 4 := pow_dvd_pow p (by norm_num)
  let cast3 := ZMod.castHom hdvd (ZMod (p ^ 3))
  have h1 := congrArg cast3 hX
  simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat] at h1
  have hp3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hp3, zero_mul, add_zero] at h1
  have h6_cop : Nat.Coprime 6 (p ^ 3) := by
    have h6p : Nat.Coprime 6 p := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 6 < p)
    exact h6p.pow_right 3
  have hC : (((3 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 3)) = 1 :=
    (zmod_isUnit_natCast h6_cop).mul_left_cancel (h1.trans (mul_one _).symm)
  have hid : (3 * p - 1 + 1).choose (p - 1 + 1) * (p - 1 + 1) =
      (3 * p - 1 + 1) * (3 * p - 1).choose (p - 1) :=
    (Nat.add_one_mul_choose_eq _ _).symm
  rw [show 3 * p - 1 + 1 = 3 * p by omega, show p - 1 + 1 = p by omega] at hid
  have hmain : Nat.choose (3 * p) p = 3 * (3 * p - 1).choose (p - 1) := by
    have hp0 : 0 < p := hp.pos
    apply Nat.eq_of_mul_eq_mul_right hp0
    rw [hid]
    ring
  rw [← ZMod.natCast_eq_natCast_iff, hmain, Nat.cast_mul, hC]
  norm_num

end Jacobsthal3

theorem OMA.solution : OMA.R_oeis_a005809_R1.H1 := by
  intro n hn hp _
  exact Jacobsthal3.choose_three_mod hp (by omega)

