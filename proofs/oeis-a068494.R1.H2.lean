import OMAReductions.R_oeis_a068494_R1
import Mathlib

namespace SqModTot

/-- If `p ^ 2 ∣ n` then `p ∣ φ n`. -/
lemma prime_dvd_totient_of_sq_dvd {p n : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p ∣ Nat.totient n := by
  have h1 : Nat.totient (p ^ 2) ∣ Nat.totient n := Nat.totient_dvd_of_dvd h
  rw [Nat.totient_prime_pow hp (by norm_num)] at h1
  exact (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) _).trans h1

/-- A non-squarefree `n` never has `n % φ n = 1`. -/
theorem mod_totient_ne_one (n : ℕ) (hsq : ¬ Squarefree n) : n % Nat.totient n ≠ 1 := by
  intro h
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have hpn : p ∣ n := (Dvd.intro _ rfl).trans hpp
  have hpt : p ∣ Nat.totient n := prime_dvd_totient_of_sq_dvd hp (by rw [sq]; exact hpp)
  have hd := Nat.mod_add_div n (Nat.totient n)
  rw [h] at hd
  have h2 : p ∣ Nat.totient n * (n / Nat.totient n) := Dvd.dvd.mul_right hpt _
  have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp (by rw [add_comm, hd]; exact hpn)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

end SqModTot

theorem OMA.solution : OMA.R_oeis_a068494_R1.H2 := fun n _ hsq h =>
  absurd h (SqModTot.mod_totient_ne_one n hsq)
