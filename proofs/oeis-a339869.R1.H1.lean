import OMAReductions.R_oeis_a339869_R1
import Mathlib

namespace LehmerNSF

/-- If `p ^ 2 ∣ n` then `p ∣ φ n`. -/
lemma prime_dvd_totient_of_sq_dvd {p n : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p ∣ Nat.totient n := by
  have h1 : Nat.totient (p ^ 2) ∣ Nat.totient n := Nat.totient_dvd_of_dvd h
  rw [Nat.totient_prime_pow hp (by norm_num)] at h1
  exact (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) _).trans h1

/-- A non-squarefree `n > 1` has `y * φ n ≠ n - 1` for every `y`. -/
theorem not_squarefree_ne (n y : ℕ) (hn : 1 < n) (hsq : ¬ Squarefree n) :
    y * Nat.totient n ≠ n - 1 := by
  intro hy
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have hpn : p ∣ n := (Dvd.intro_left _ rfl).trans hpp
  have hpt : p ∣ Nat.totient n :=
    prime_dvd_totient_of_sq_dvd hp (by rw [sq]; exact hpp)
  have hp1 : p ∣ n - 1 := hy ▸ Dvd.dvd.mul_left hpt y
  have : p ∣ n - (n - 1) := Nat.dvd_sub hpn hp1
  rw [show n - (n - 1) = 1 by omega] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end LehmerNSF

theorem OMA.solution : OMA.R_oeis_a339869_R1.H1 :=
  fun n y hn hsq => LehmerNSF.not_squarefree_ne n y hn hsq
