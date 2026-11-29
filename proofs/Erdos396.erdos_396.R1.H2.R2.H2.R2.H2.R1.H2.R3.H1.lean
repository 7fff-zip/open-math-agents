import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Since p^(k+1) | n + 1, for i <= k the p-adic valuation of n - i is at most that of i + 1 (a common power
p^e with e <= k + 1 dividing n - i divides (n + 1) - (n - i) = i + 1, and v_p(i + 1) <= i <= k). Hence the sum
of the valuations of n, n - 1, ..., n - k is at most v_p((k + 1)!) <= k + 1 (Legendre). -/

namespace OMA396Sv

lemma val_le {p k n i : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) (hi : i ≤ k) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hv : padicValNat p (i + 1) < i + 1 := by
    have h1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : padicValNat p (i + 1) < p ^ padicValNat p (i + 1) := by
      first
        | exact Nat.lt_pow_self hp2
        | exact Nat.lt_pow_self _ _ hp2
        | exact Nat.lt_pow_self hp2 _
    omega
  have hd : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ n - i :=
    (pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd
  have hd2 : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ n + 1 :=
    (pow_dvd_pow p (min_le_right _ _)).trans hdvd
  have hd3 : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ i + 1 := by
    have h := Nat.dvd_sub hd2 hd
    have he : n + 1 - (n - i) = i + 1 := by omega
    rwa [he] at h
  have h4 : min (padicValNat p (n - i)) (k + 1) ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (by omega)).mp hd3
  omega

lemma sum_succ_val (p : ℕ) [Fact p.Prime] (L : ℕ) :
    ∑ i ∈ Finset.range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero L)]
    omega

lemma fact_val_le (p : ℕ) [Fact p.Prime] (L : ℕ) : padicValNat p L.factorial ≤ L := by
  have h := sub_one_mul_padicValNat_factorial (p := p) L
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 : 1 * padicValNat p L.factorial ≤ (p - 1) * padicValNat p L.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma sum_val_le {p k n : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  haveI := Fact.mk hp
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) :=
        Finset.sum_le_sum (fun i hi => val_le hp hkn hdvd (by
          have := Finset.mem_range.mp hi
          omega))
    _ = padicValNat p (k + 1).factorial := sum_succ_val p (k + 1)
    _ ≤ k + 1 := fact_val_le p (k + 1)

end OMA396Sv

open OMA396Sv in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro p k n hp hkn hdvd
  haveI := Fact.mk hp
  have hmul : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p
      = (n.descFactorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne', Finsupp.add_apply]
  have key1 : (n.descFactorial (k + 1)).factorization p
      = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
  rw [hmul, key1]
  exact sum_val_le hp (by omega) hdvd
