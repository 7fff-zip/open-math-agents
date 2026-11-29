import OMAReductions.R_oeis_a290281_R1
import Mathlib

namespace OMA.A290281H2Proof

open OMA.S_oeis_a290281

lemma pow_one_add {R : Type*} [CommRing R] (m : R) (hm : m * m = 0) :
    ∀ j : ℕ, (1 + m) ^ j = 1 + (j : R) * m
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, pow_one_add m hm j]
    push_cast
    linear_combination (j : R) * hm

theorem prime_dvd_carmichael {k p t : ℕ} (hp : p.Prime) (hk : k = p * p * t) (ht : 0 < t) :
    p ∣ carmichael k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hk0 : NeZero k := ⟨by subst hk; exact (Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) ht).ne'⟩
  set m : ℕ := p * t with hmdef
  have hmm : ((m : ZMod k) * (m : ZMod k)) = 0 := by
    have : (k : ZMod k) = 0 := ZMod.natCast_self k
    have e : ((m : ZMod k) * (m : ZMod k)) = (k : ZMod k) * (t : ZMod k) := by
      rw [hk, hmdef]; push_cast; ring
    rw [e, this, zero_mul]
  have hpow : (1 + (m : ZMod k)) ^ p = 1 := by
    rw [pow_one_add _ hmm p]
    have : (p : ZMod k) * (m : ZMod k) = 0 := by
      have e : (p : ZMod k) * (m : ZMod k) = (k : ZMod k) := by rw [hk, hmdef]; push_cast; ring
      rw [e, ZMod.natCast_self]
    rw [this, add_zero]
  have hne : (1 + (m : ZMod k)) ≠ 1 := by
    intro h
    have h0 : (m : ZMod k) = 0 := by linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hmpos : 0 < m := by rw [hmdef]; exact Nat.mul_pos hp.pos ht
    have hlt : m < k := by
      rw [hk, hmdef]
      have h2 := hp.two_le
      have hpt := Nat.mul_pos hp.pos ht
      nlinarith
    exact absurd (Nat.le_of_dvd hmpos h0) (by omega)
  have hunit : IsUnit (1 + (m : ZMod k)) := by
    apply IsUnit.of_mul_eq_one ((1 + (m : ZMod k)) ^ (p - 1))
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hpow]
  have hU : hunit.unit ^ p = 1 := by
    ext
    simp [hpow]
  have hU1 : hunit.unit ≠ 1 := by
    intro h
    apply hne
    have := congrArg Units.val h
    simpa using this
  have hord : orderOf hunit.unit = p := orderOf_eq_prime hU hU1
  unfold carmichael
  rw [← hord]
  exact Monoid.order_dvd_exponent _

theorem solution : OMA.R_oeis_a290281_R1.H2 := by
  intro k hk hsq hmod
  exfalso
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  obtain ⟨t, ht⟩ := hpp
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht; omega
    · exact h
  have hlam := prime_dvd_carmichael hp ht ht0
  have hphi : p ∣ k.totient := by
    have e : k = p * (p * t) := by rw [ht]; ring
    rw [e, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p t)]
    exact dvd_mul_right _ _
  have hdecomp := Nat.div_add_mod (k - 1) k.totient
  rw [hmod] at hdecomp
  have hk1 : p ∣ k - 1 := by
    rw [← hdecomp]
    exact dvd_add (dvd_mul_of_dvd_left hphi _) hlam
  have hpk : p ∣ k := ⟨p * t, by rw [ht]; ring⟩
  have h1 : p ∣ k - (k - 1) := Nat.dvd_sub hpk hk1
  rw [show k - (k - 1) = 1 by omega] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

end OMA.A290281H2Proof

theorem OMA.solution : OMA.R_oeis_a290281_R1.H2 := OMA.A290281H2Proof.solution
