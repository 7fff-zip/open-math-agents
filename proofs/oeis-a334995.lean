import OMAStatements.S_oeis_a334995
import Mathlib

namespace OMA.S_oeis_a334995

def Lz (n : ℕ) : ℤ := 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ)

lemma cass (n : ℕ) : (Nat.fib (n+1) : ℤ) ^ 2 - (Nat.fib (n+1) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k+1) : ℤ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [h, pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma Lsq (n : ℕ) : (Lz n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n := by
  unfold Lz
  linear_combination 4 * cass n

lemma Lreal (n : ℕ) : ((Lz n : ℤ) : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  unfold Lz
  push_cast
  rw [Real.coe_fib_eq, Real.coe_fib_eq, pow_succ, pow_succ]
  have h5 : (0:ℝ) < Real.sqrt 5 := by positivity
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hpsi : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
  rw [hphi, hpsi]
  field_simp
  ring_nf


lemma recjn (n k : ℕ) : (Nat.fib ((k + 2) * n) : ℤ) = Lz n * (Nat.fib ((k + 1) * n) : ℤ) - (-1) ^ n * (Nat.fib (k * n) : ℤ) := by
  have hmul : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  have h : ((Nat.fib ((k + 2) * n) : ℤ) : ℝ) = ((Lz n * (Nat.fib ((k + 1) * n) : ℤ) - (-1) ^ n * (Nat.fib (k * n) : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [Lreal]
    rw [Real.coe_fib_eq, Real.coe_fib_eq, Real.coe_fib_eq, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul']
    have h5 : (0:ℝ) < Real.sqrt 5 := by positivity
    have hn : (-1 : ℝ) ^ n = Real.goldenRatio ^ n * Real.goldenConj ^ n := by
      rw [← mul_pow, hmul]
    rw [hn]
    field_simp
    ring
  exact_mod_cast h

lemma G_eq (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = (Nat.fib n : ℤ) ^ 2 * Lz n * (5 * (Nat.fib n : ℤ) ^ 2 + 2 * (-1) ^ n - 2) := by
  have f2 : (Nat.fib (2 * n) : ℤ) = Lz n * (Nat.fib n : ℤ) := by
    have h := recjn n 0
    norm_num at h
    exact h
  have f3 : (Nat.fib (3 * n) : ℤ) = Lz n * (Lz n * (Nat.fib n : ℤ)) - (-1) ^ n * (Nat.fib n : ℤ) := by
    have h := recjn n 1
    norm_num at h
    rw [h, f2]
  have f4 : (Nat.fib (4 * n) : ℤ) = Lz n * (Nat.fib (3 * n) : ℤ) - (-1) ^ n * (Nat.fib (2 * n) : ℤ) := by
    have h := recjn n 2
    norm_num at h
    exact h
  have f5 : (Nat.fib (5 * n) : ℤ) = Lz n * (Nat.fib (4 * n) : ℤ) - (-1) ^ n * (Nat.fib (3 * n) : ℤ) := by
    have h := recjn n 3
    norm_num at h
    exact h
  have f6 : (Nat.fib (6 * n) : ℤ) = Lz n * (Nat.fib (5 * n) : ℤ) - (-1) ^ n * (Nat.fib (4 * n) : ℤ) := by
    have h := recjn n 4
    norm_num at h
    exact h
  have hL := Lsq n
  have he : ((-1 : ℤ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hd : (a n : ℤ) = ((Int.natAbs (((Nat.fib (3 * n) : ℤ) - Nat.fib n) * ((Nat.fib (6 * n) : ℤ) - Nat.fib (2 * n)) - ((Nat.fib (5 * n) : ℤ) - Nat.fib n) * ((Nat.fib (4 * n) : ℤ) - Nat.fib (2 * n))) : ℕ) : ℤ) := by
    unfold a twiceArea F
    have e1 : n + n = 2 * n := by ring
    have e2 : n + 2 * n = 3 * n := by ring
    have e3 : n + 3 * n = 4 * n := by ring
    have e4 : n + 4 * n = 5 * n := by ring
    have e5 : n + 5 * n = 6 * n := by ring
    rw [e1, e2, e3, e4, e5]
  have hG : (Nat.fib n : ℤ) ^ 2 * Lz n * (5 * (Nat.fib n : ℤ) ^ 2 + 2 * (-1) ^ n - 2) ≥ 0 := by
    have hu : (1 : ℤ) ≤ Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hw : (Nat.fib n : ℤ) ≤ Nat.fib (n + 1) := by exact_mod_cast Nat.fib_mono (by omega)
    have hLp : (1 : ℤ) ≤ Lz n := by unfold Lz; linarith
    have hen : (-1 : ℤ) ≤ (-1) ^ n := by
      rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
    have : 0 ≤ 5 * (Nat.fib n : ℤ) ^ 2 + 2 * (-1) ^ n - 2 := by nlinarith
    positivity
  have hdG : ((Nat.fib (3 * n) : ℤ) - Nat.fib n) * ((Nat.fib (6 * n) : ℤ) - Nat.fib (2 * n)) - ((Nat.fib (5 * n) : ℤ) - Nat.fib n) * ((Nat.fib (4 * n) : ℤ) - Nat.fib (2 * n)) = (-1) ^ n * ((Nat.fib n : ℤ) ^ 2 * Lz n * (5 * (Nat.fib n : ℤ) ^ 2 + 2 * (-1) ^ n - 2)) := by
    rw [f6, f5, f4, f3, f2]
    linear_combination (Lz n * (-1) ^ n * (Nat.fib n : ℤ) ^ 2) * hL - (Lz n * (-1) ^ n * (Nat.fib n : ℤ) ^ 2) * he
  rw [hd, hdG, Int.natAbs_mul]
  have h1 : Int.natAbs ((-1 : ℤ) ^ n) = 1 := by simp
  rw [h1, one_mul]
  exact Int.natAbs_of_nonneg hG


lemma fibadd (m k : ℕ) : (Nat.fib (m + k + 2) : ℤ) = Nat.fib (m + k) + Nat.fib (m + k + 1) := by
  rw [Nat.fib_add_two]; push_cast; ring

end OMA.S_oeis_a334995

theorem OMA.solution : type_of% @OMA.S_oeis_a334995.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hm : 1 ≤ m := by omega
  have i1 : m + 8 - 1 = m + 7 := by omega
  have i2 : m + 8 - 2 = m + 6 := by omega
  have i3 : m + 8 - 3 = m + 5 := by omega
  have i4 : m + 8 - 4 = m + 4 := by omega
  have i5 : m + 8 - 5 = m + 3 := by omega
  have i6 : m + 8 - 6 = m + 2 := by omega
  have i7 : m + 8 - 7 = m + 1 := by omega
  have i8 : m + 8 - 8 = m := by omega
  rw [i1, i2, i3, i4, i5, i6, i7, i8]
  rw [OMA.S_oeis_a334995.G_eq (m + 8) (by omega), OMA.S_oeis_a334995.G_eq (m + 7) (by omega),
    OMA.S_oeis_a334995.G_eq (m + 6) (by omega), OMA.S_oeis_a334995.G_eq (m + 5) (by omega),
    OMA.S_oeis_a334995.G_eq (m + 4) (by omega), OMA.S_oeis_a334995.G_eq (m + 3) (by omega),
    OMA.S_oeis_a334995.G_eq (m + 2) (by omega), OMA.S_oeis_a334995.G_eq (m + 1) (by omega),
    OMA.S_oeis_a334995.G_eq m hm]
  have f2 : (Nat.fib (m + 2) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by
    simpa using OMA.S_oeis_a334995.fibadd m 0
  have f3 : (Nat.fib (m + 3) : ℤ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
    simpa using OMA.S_oeis_a334995.fibadd m 1
  have f4 : (Nat.fib (m + 4) : ℤ) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
    simpa using OMA.S_oeis_a334995.fibadd m 2
  have f5 : (Nat.fib (m + 5) : ℤ) = Nat.fib (m + 3) + Nat.fib (m + 4) := by
    simpa using OMA.S_oeis_a334995.fibadd m 3
  have f6 : (Nat.fib (m + 6) : ℤ) = Nat.fib (m + 4) + Nat.fib (m + 5) := by
    simpa using OMA.S_oeis_a334995.fibadd m 4
  have f7 : (Nat.fib (m + 7) : ℤ) = Nat.fib (m + 5) + Nat.fib (m + 6) := by
    simpa using OMA.S_oeis_a334995.fibadd m 5
  have f8 : (Nat.fib (m + 8) : ℤ) = Nat.fib (m + 6) + Nat.fib (m + 7) := by
    simpa using OMA.S_oeis_a334995.fibadd m 6
  have f9 : (Nat.fib (m + 9) : ℤ) = Nat.fib (m + 7) + Nat.fib (m + 8) := by
    simpa using OMA.S_oeis_a334995.fibadd m 7
  simp only [OMA.S_oeis_a334995.Lz, Nat.add_assoc, Nat.reduceAdd, pow_add]
  have cs := OMA.S_oeis_a334995.cass m
  simp only [f9, f8, f7, f6, f5, f4, f3, f2]
  generalize (Nat.fib m : ℤ) = u at *
  generalize (Nat.fib (m + 1) : ℤ) = w at *
  generalize ((-1 : ℤ) ^ m) = e at *
  linear_combination (-480 * u ^ 3 - 1320 * u ^ 2 * w - 360 * u * w ^ 2 + 840 * w ^ 3) * cs
