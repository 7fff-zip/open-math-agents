import OMAReductions.R_arxiv_2603_17434_R1_H2_R1
import Mathlib

/-! A proper Chebyshev value has an interior square root of unity modulo itself:
its predecessor. This excludes every odd prime power. -/
open Polynomial.Chebyshev

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1.H1 := by
  intro k j p e hk hj hp hp' hval
  let u (t : ℕ) : ℤ := (S ℤ (t : ℤ)).eval (k : ℤ)
  have h0 : u 0 = 1 := by simp [u]
  have h1 : u 1 = k := by simp [u]
  have recu (t : ℕ) : u (t+2) = (k:ℤ)*u (t+1)-u t := by
    simp [u, Nat.cast_add, S_add_two, Polynomial.eval_sub, Polynomial.eval_mul]
  have sep (t : ℕ) : 1 ≤ u t ∧ u t + 2 ≤ u (t+1) := by
    induction t with
    | zero => simp only [zero_add,h0,h1]; omega
    | succ t ih => rw [show t.succ+1=t+2 by omega,recu]; change 1 ≤ u (t+1) ∧ _
                   constructor <;> nlinarith [show (3:ℤ) ≤ k by exact_mod_cast hk, mul_nonneg (show (k:ℤ)-3 ≥ 0 by omega) (show 0 ≤ u (t+1) by omega)]
  have inv (t : ℕ) : u t ^ 2 + u (t+1)^2 - (k:ℤ)*u t*u (t+1) = 1 := by
    induction t with
    | zero => simp only [zero_add,h0,h1]; ring
    | succ t ih => change u (t+1)^2 + u (t+2)^2 - (k:ℤ)*u (t+1)*u (t+2) = 1; rw [recu]; linear_combination ih
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm] at hval
  change u (t+2) = (p:ℤ)^e at hval
  have hi := inv (t+1); have hs := sep (t+1); have hs' := sep t
  change u (t+1)^2 + u (t+2)^2 - (k:ℤ)*u (t+1)*u (t+2) = 1 at hi
  change 1 ≤ u (t+1) ∧ u (t+1) + 2 ≤ u (t+2) at hs
  let b := (u (t+1)).toNat
  have hb : (b:ℤ) = u (t+1) := Int.toNat_of_nonneg (by omega)
  have hb₂ : 2 ≤ b := by omega
  have hb₃ : b + 2 ≤ p^e := by exact_mod_cast (show (b:ℤ)+2 ≤ (p:ℤ)^e by omega)
  have hd : p^e ∣ (b-1)*(b+1) := by
    have hdi : (p:ℤ)^e ∣ (((b-1 : ℕ):ℤ)*((b+1:ℕ):ℤ)) := by
      refine ⟨(k:ℤ)*u (t+1)-u (t+2), ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_add, Nat.cast_one,hb,←hval]; linear_combination hi
    exact_mod_cast hdi
  by_cases hsmall : p ∣ b-1
  · have hlarge : ¬ p ∣ b+1 := by
      intro hh; have hh' := Nat.dvd_sub hh hsmall; rw [show b+1-(b-1)=2 by omega] at hh'; have := Nat.le_of_dvd (by decide : 0 < 2) hh'; omega
    have hdiv := ((hp.coprime_iff_not_dvd.mpr hlarge).pow_left e).dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (by omega : 0 < b-1) hdiv; omega
  · have hdiv := ((hp.coprime_iff_not_dvd.mpr hsmall).pow_left e).dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (by omega : 0 < b+1) hdiv; omega
