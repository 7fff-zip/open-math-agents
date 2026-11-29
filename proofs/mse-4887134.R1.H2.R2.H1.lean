import OMAReductions.R_mse_4887134_R1_H2_R2
import Mathlib

private theorem block (k p t b : ℕ) (hp : 1 < p) (S : Finset ℕ)
    (hs : 8 % p ∈ S) (hc : ∀ x ∈ S, x^2 % p ∈ S) (h1 : 1 ∉ S)
    (hper : 2^t ≡ 1 [MOD p]) (hbase : 3*2^b+1 ≡ 0 [MOD p])
    (h : 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]) : k % t ≠ b := by
  intro hk
  have he : 2^k ≡ 2^b [MOD p] := calc
    2^k = 2^(b+t*(k/t)) := by congr 1; simpa [hk] using (Nat.mod_add_div k t).symm
    _ = 2^b*(2^t)^(k/t) := by rw [pow_add, pow_mul]
    _ ≡ 2^b [MOD p] := by simpa using (hper.pow (k/t)).mul_left (2^b)
  have hd : p ∣ 3*2^k+1 := Nat.modEq_zero_iff_dvd.mp (((he.mul_left 3).add_right 1).trans hbase)
  have hall (j : ℕ) : 2^(3*2^j) % p ∈ S := by
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [pow_succ (2:ℕ) j, ← Nat.mul_assoc, pow_mul]
      rw [Nat.pow_mod]
      exact hc _ ih
  have hh := hall k
  have hz : 2^(3*2^k) % p = 1 % p := h.of_dvd hd
  rw [hz, Nat.mod_eq_of_lt hp] at hh
  exact h1 hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mse_4887134_R1_H2_R2.H1 := by
  intro k h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact block k 11 10 7 (by decide) {3,4,5,8,9} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 19 18 14 (by decide) {7,8,11} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 29 28 9 (by decide) {6,7,8,20,23} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 37 36 28 (by decide) {8,10,26,27} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 53 52 9 (by decide) {8,10,11,13,15,16,24,28,36,42,44,46,47,49} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 59 58 37 (by decide) {3,4,5,7,8,9,12,15,16,17,19,20,21,22,25,26,27,28,29,35,36,41,45,46,48,49,51,53,57} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 61 60 24 (by decide) {3,8,9,20,34,58} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 67 66 60 (by decide) {8,9,14,15,22,24,25,40,59,62,64} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 79 39 29 (by decide) {8,10,18,21,22,38,46,52,62,64,65,67} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 83 82 51 (by decide) {8,10,11,17,23,25,27,29,31,33,38,40,44,48,59,63,64,65,68,75,78} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 101 100 81 (by decide) {5,8,16,19,24,25,31,37,52,54,56,58,64,68,71,78,79,80,81,88,92,97} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 103 51 42 (by decide) {8,13,30,61,64,66,76,79} (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact block k 107 106 89 (by decide) {3,4,8,9,10,11,12,13,14,16,19,23,25,27,29,30,33,34,35,36,37,39,40,41,42,44,47,48,49,52,53,56,57,61,62,64,69,75,76,79,81,83,85,86,87,89,90,92,99,100,101,102,105} (by decide) (by decide) (by decide) (by decide) (by decide) h
