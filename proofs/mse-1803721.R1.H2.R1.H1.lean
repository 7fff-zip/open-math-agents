import OMAReductions.R_mse_1803721_R1_H2_R1
import Mathlib
open OMA.R_mse_1803721_R1_H2_R1

private theorem collapse {p : ℕ} (hp : p.Prime) (x : ℕ) (hc : x.Coprime p) (m e : ℕ) :
    x^(m*p^(e+1)) ≡ x^(m*p) [MOD p^2] := by
  have ht := Nat.ModEq.pow_totient (hc.pow_right 2)
  have hphi : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  have he : p*p = p + (p^2).totient := by
    rw [hphi, Nat.add_comm p, ← Nat.mul_succ]; exact congrArg (p * ·) (Nat.sub_add_cancel hp.one_le).symm
  have step : (x^p)^p ≡ x^p [MOD p^2] := by
    rw [← pow_mul,he,pow_add]; simpa using ht.mul_left (x^p)
  have aux (k : ℕ) : x^(p^(k+1)) ≡ x^p [MOD p^2] := by
    induction k with
    | zero => simp only [zero_add, pow_one]; rfl
    | succ k ih =>
      rw [pow_succ p (k+1),pow_mul]; exact (ih.pow p).trans step
  simpa only [mul_comm m, pow_mul] using (aux e).pow m

private theorem smallmod {p : ℕ} (hp : p.Prime) (x m e : ℕ) : x^(m*p^e) ≡ x^m [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ p, ← Nat.mul_assoc, pow_mul, ZMod.pow_card]; exact ih

theorem OMA.solution : OMA.R_mse_1803721_R1_H2_R1.H1 := by
  intro p m e hp h5 hd
  let n := m*p^(e+1)
  have hpn : p ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e+1 ≠ 0)) _
  have h2 : p^2 ∣ (3^n + 2^n + 1 : ℕ) := dvd_trans (pow_dvd_pow_of_dvd hpn 2) hd
  have h1 : p ∣ (3^n + 2^n + 1 : ℕ) := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) h2
  constructor
  · have hh : (3^n + 2^n + 1 : ℕ) ≡ (3^m + 2^m + 1 : ℕ) [MOD p] := ((smallmod hp 3 m (e+1)).add (smallmod hp 2 m (e+1))).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1))
  · have hc (x : ℕ) (hx : 0 < x) (hxp : x < p) : x.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx hxp)).symm
    have hh : (3^n + 2^n + 1 : ℕ) ≡ (3^(m*p) + 2^(m*p) + 1 : ℕ) [MOD p^2] := ((collapse hp 3 (hc 3 (by omega) (by omega)) m e).add (collapse hp 2 (hc 2 (by omega) (by omega)) m e)).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
