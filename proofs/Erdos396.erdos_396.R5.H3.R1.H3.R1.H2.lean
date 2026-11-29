import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R5.H3.R1.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R5.H3.R1.H3.R1
-- Credit: @futurum-dev

/-! Termwise: for a prime p > B ≥ 2 put h = (p + 1) / 2, r = R p, a = T / p^(r + 1). Then 3 h ≤ 2 p, so
a h^r 3^r ≤ 2^r (a p^r) ≤ 2^r (T / p), and h^r ≤ p^(r + 1) ≤ Z. Summing, the Z terms contribute
at most Y Z ≤ T / B. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H2 := by
  intro B T Y Z R hB hBYZ hZ
  have key : ∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p ≤ Z + (2 ^ R p * (T / p)) / 3 ^ R p := by
    intro p hp
    have hpm := Finset.mem_filter.1 hp
    have hpB : B < p := (Finset.mem_Ioc.1 hpm.1).1
    have hpZ := hZ p hp
    have hh : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    have hhp : (p + 1) / 2 ≤ p := by omega
    have e1 : ((p + 1) / 2) ^ R p ≤ Z :=
      le_trans (Nat.pow_le_pow_left hhp _)
        (le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) hpZ)
    have e2 : T / p ^ (R p + 1) * ((p + 1) / 2) ^ R p ≤ (2 ^ R p * (T / p)) / 3 ^ R p := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have a1 : T / p ^ (R p + 1) * p ^ R p ≤ T / p := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc T / p ^ (R p + 1) * p ^ R p * p = T / p ^ (R p + 1) * p ^ (R p + 1) := by ring
          _ ≤ T := Nat.div_mul_le_self _ _
      calc T / p ^ (R p + 1) * ((p + 1) / 2) ^ R p * 3 ^ R p
          = T / p ^ (R p + 1) * (3 * ((p + 1) / 2)) ^ R p := by rw [mul_pow]; ring
        _ ≤ T / p ^ (R p + 1) * (2 * p) ^ R p :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
        _ = 2 ^ R p * (T / p ^ (R p + 1) * p ^ R p) := by rw [mul_pow]; ring
        _ ≤ 2 ^ R p * (T / p) := Nat.mul_le_mul_left _ a1
    calc (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p
        = T / p ^ (R p + 1) * ((p + 1) / 2) ^ R p + ((p + 1) / 2) ^ R p := by ring
      _ ≤ (2 ^ R p * (T / p)) / 3 ^ R p + Z := Nat.add_le_add e2 e1
      _ = Z + (2 ^ R p * (T / p)) / 3 ^ R p := Nat.add_comm _ _
  have hc : ((Finset.Ioc B Y).filter Nat.Prime).card ≤ Y :=
    calc ((Finset.Ioc B Y).filter Nat.Prime).card ≤ (Finset.Ioc B Y).card := Finset.card_filter_le _ _
      _ = Y - B := Nat.card_Ioc _ _
      _ ≤ Y := Nat.sub_le _ _
  have hcz : ((Finset.Ioc B Y).filter Nat.Prime).card * Z ≤ T / B := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc ((Finset.Ioc B Y).filter Nat.Prime).card * Z * B ≤ Y * Z * B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = B * Y * Z := by ring
      _ ≤ T := hBYZ
  calc ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p
      ≤ ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, (Z + (2 ^ R p * (T / p)) / 3 ^ R p) :=
        Finset.sum_le_sum key
    _ = ((Finset.Ioc B Y).filter Nat.Prime).card * Z
        + ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, (2 ^ R p * (T / p)) / 3 ^ R p := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ T / B + ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, (2 ^ R p * (T / p)) / 3 ^ R p :=
        Nat.add_le_add_right hcz _
