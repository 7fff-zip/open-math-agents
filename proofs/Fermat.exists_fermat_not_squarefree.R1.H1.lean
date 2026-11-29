import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1

/-!
# Step H1 of Fermat.exists_fermat_not_squarefree.R1 (lifting the exponent)

Let `p` be an odd prime with `p ∣ 2^n + 1` (so `n ≠ 0`). Then `p ∤ 2^n - 1` (otherwise `p ∣ 2`),
`2^(2n) - 1 = (2^n - 1)(2^n + 1)` and `p ∣ 2^(2n) - 1`, so
`v_p(2^n + 1) = v_p(2^(2n) - 1) = v_p(2^(p-1) - 1) + v_p(2n) = v_p(2^(p-1) - 1) + v_p(n)`.
The middle equality is the lifting-the-exponent identity for `2^N - 1` (proved below from
Mathlib's `padicValNat.pow_sub_pow` with `d = gcd(N, p - 1)`, `p ∣ 2^d - 1`), and Fermat's little
theorem `p ∣ 2^(p-1) - 1` from `ZMod.pow_card_sub_one_eq_one`.
-/

namespace OMA.P16Fermat


theorem lte_aux {p n d m m' : ℕ} [Fact p.Prime] (hodd : Odd p) (hp2 : p ≠ 2) (hdpos : 0 < d)
    (hdp : ¬ p ∣ d) (hm'p : ¬ p ∣ m') (hpd : p ∣ 2 ^ d - 1) (hm : n = d * m)
    (hm' : p - 1 = d * m') (hm0 : m ≠ 0) (hm'0 : m' ≠ 0) :
    padicValNat p (2 ^ n - 1) = padicValNat p (2 ^ (p - 1) - 1) + padicValNat p n := by
  subst hm
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ 2 ^ d := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hlt : 1 < 2 ^ d := Nat.one_lt_two_pow hdpos.ne'
  have key : ∀ k : ℕ, k ≠ 0 →
      padicValNat p ((2 ^ d) ^ k - 1) = padicValNat p (2 ^ d - 1) + padicValNat p k := by
    intro k hk
    have h := padicValNat.pow_sub_pow hodd hlt hpd hnd hk
    rwa [one_pow] at h
  rw [hm', pow_mul, pow_mul, key m hm0, key m' hm'0, padicValNat.eq_zero_of_not_dvd hm'p,
    padicValNat.mul hdpos.ne' hm0, padicValNat.eq_zero_of_not_dvd hdp]
  omega

theorem lte {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n ≠ 0) (hdvd : p ∣ 2 ^ n - 1)
    (hF : p ∣ 2 ^ (p - 1) - 1) :
    padicValNat p (2 ^ n - 1) = padicValNat p (2 ^ (p - 1) - 1) + padicValNat p n := by
  haveI := Fact.mk hp
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left n (p - 1)
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right n (p - 1)
  have hdpos : 0 < Nat.gcd n (p - 1) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  have hdle : Nat.gcd n (p - 1) ≤ p - 1 := Nat.le_of_dvd hp1 (Nat.gcd_dvd_right n (p - 1))
  have hpd : p ∣ 2 ^ Nat.gcd n (p - 1) - 1 := by
    have := Nat.dvd_gcd hdvd hF
    rwa [Nat.pow_sub_one_gcd_pow_sub_one] at this
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    exact hn hm
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm'
    omega
  refine lte_aux (hp.odd_of_ne_two hp2) hp2 hdpos ?_ ?_ hpd hm hm' hm0 hm'0
  · intro h
    have := Nat.le_of_dvd hdpos h
    omega
  · intro h
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h
    have h2 : m' ≤ p - 1 := by
      rw [hm']
      exact Nat.le_mul_of_pos_left m' hdpos
    omega

theorem fermat2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  haveI := Fact.mk hp
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    ZMod.pow_card_sub_one_eq_one h2, Nat.cast_one, sub_self]

end OMA.P16Fermat

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R1.H1 := by
  intro p n hp hp2 hdvd
  haveI := Fact.mk hp
  have hnot2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hn : n ≠ 0 := by
    rintro rfl
    exact hnot2 hdvd
  have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow hn
  have hfac : 2 ^ (2 * n) - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ n = y + 1 := ⟨2 ^ n - 1, by omega⟩
    have hsq : (y + 1) ^ 2 = y * (y + 1 + 1) + 1 := by ring
    rw [mul_comm 2 n, pow_mul, hy, hsq, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hnot : ¬ p ∣ 2 ^ n - 1 := by
    intro h
    have e : 2 ^ n + 1 = (2 ^ n - 1) + 2 := by omega
    rw [e] at hdvd
    exact hnot2 ((Nat.dvd_add_right h).mp hdvd)
  have h2n : p ∣ 2 ^ (2 * n) - 1 := by
    rw [hfac]
    exact Dvd.dvd.mul_left hdvd _
  have key := OMA.P16Fermat.lte hp hp2 (by omega) h2n
    (OMA.P16Fermat.fermat2 hp hp2)
  rw [hfac, padicValNat.mul (a := 2 ^ n - 1) (b := 2 ^ n + 1) (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hnot,
    padicValNat.mul two_ne_zero hn, padicValNat.eq_zero_of_not_dvd hnot2] at key
  omega
