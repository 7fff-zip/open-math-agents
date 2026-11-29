import OMAReductions.R_oeis_a317357_R1

-- Step oeis-a317357.R1.H1: hypothesis H1 of reduction oeis-a317357.R1
-- Credit: @loopstudioapp
-- If p^2 ∣ n + 1, reduce modulo p: the sum over 1 ≤ i ≤ n of i^n equals the sum over i < n + 1 =
-- p * (p * c), which is (p * c) times a period sum, hence 0 in ZMod p, while n ≡ -1 (mod p).

namespace OMAStepA317357H1

open Finset

theorem key (p e m : ℕ) :
    (∑ k ∈ range (p * m), ((k : ZMod p)) ^ e) = (m : ZMod p) * ∑ j ∈ range p, ((j : ZMod p)) ^ e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_succ]
    ring

end OMAStepA317357H1

open Finset OMAStepA317357H1 in
theorem OMA.solution : OMA.R_oeis_a317357_R1.H1 := by
  intro n hn hsq h
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, c, hc⟩ := hsq
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n + 1 := ⟨p * c, by rw [hc]; ring⟩
  have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h.of_dvd hpn)
  push_cast at h'
  have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).erase 0 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  have hsplit : (∑ k ∈ range (n + 1), ((k : ZMod p)) ^ n) =
      ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p)) ^ n := by
    rw [hIcc, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
    simp [zero_pow (by omega : n ≠ 0)]
  have hn' : n + 1 = p * (p * c) := by rw [hc]; ring
  have hsum := key p n (p * c)
  rw [← hn'] at hsum
  rw [← hsplit, hsum] at h'
  simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul] at h'
  have h1 : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  push_cast at h1
  rw [← h'] at h1
  simp at h1
