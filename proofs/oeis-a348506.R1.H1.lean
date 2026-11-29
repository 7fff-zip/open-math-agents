import OMAReductions.R_oeis_a348506_R1
import Mathlib

namespace USigmaNSF

open OMA.S_oeis_a348506

/-- For non-squarefree `k > 0`, some prime divisor `p` is not a unitary divisor, so
`usigma k < σ k`. -/
theorem usigma_lt (k : ℕ) (hk : 0 < k) (hsq : ¬ Squarefree k) :
    usigma k < ArithmeticFunction.sigma 1 k := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have hpk : p ∣ k := (Dvd.intro _ rfl).trans hpp
  have hpmem : p ∈ k.divisors := Nat.mem_divisors.mpr ⟨hpk, by omega⟩
  have hpq : p ∣ k / p := by
    obtain ⟨c, hc⟩ := hpp
    rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact Dvd.intro c rfl
  have hnot : p ∉ k.divisors.filter (fun d => Nat.Coprime d (k / d)) := by
    intro hmem
    have hc : Nat.Coprime p (k / p) := (Finset.mem_filter.mp hmem).2
    have : p ∣ Nat.gcd p (k / p) := Nat.dvd_gcd dvd_rfl hpq
    rw [hc] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  unfold usigma
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hpmem hnot hp.pos
    (fun _ _ _ => Nat.zero_le _)

end USigmaNSF

theorem OMA.solution : OMA.R_oeis_a348506_R1.H1 := USigmaNSF.usigma_lt
