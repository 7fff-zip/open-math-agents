import OMAStatements.S_mo_474615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474615.main := by
  intro x n hn h8 reject
  let s := n.sqrt
  let k := 2*(s/2)
  have hk : k ≤ s := by dsimp [k]; omega
  have hs : s ≤ k+1 := by dsimp [k]; omega
  have hlo : s^2 ≤ n := Nat.sqrt_le' _
  have hhi : n < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hodd : n % 2 = 1 := by omega
  have heven : k^2 % 2 = 0 := by simp [k, pow_two, Nat.mul_mod]
  have test (m d : ℕ) (hd : 1 < d) (ho : d % 2 = 1)
      (hc : Nat.ModEq d n (m^2)) (hbound : d ≤ 4*s+4) : x < 4*(s:ℝ)+4 := by
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdv : p ∣ d := Nat.minFac_dvd _
    have := hp.two_le
    have : p ≠ 2 := by rintro h; rw [h] at hdv; omega
    exact (lt_of_not_ge fun hx => reject p hp (by omega) hx m (hc.of_dvd hdv)).trans_le
      (by exact_mod_cast (Nat.le_of_dvd (by omega) hdv).trans hbound)
  have ha : k^2 ≤ n := (Nat.pow_le_pow_left hk 2).trans hlo
  have hb : n < (k+2)^2 := hhi.trans_le (Nat.pow_le_pow_left (by omega) 2)
  by_cases h : k^2 + 1 < n
  · apply test k (n-k^2) (by omega) (by omega) (Nat.modEq_sub ha)
    have ht := Nat.pow_le_pow_left (show s+1 ≤ k+2 by omega) 2
    have ht' : n < k^2 + 4*k+4 := by nlinarith
    omega
  · have hb' : (k+2)^2 = k^2 + 4*k + 4 := by ring
    exact test (k+2) ((k+2)^2-n) (by omega) (by omega) (Nat.modEq_sub hb.le).symm (by omega)
