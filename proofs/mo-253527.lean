import OMAStatements.S_mo_253527
import Mathlib

namespace OMA.P253527

open OMA.S_mo_253527

private theorem step {x q : ℝ} (hx : 1 < x) (hq : 0 < q) :
    0 ≤ x - x^(1-q) ∧ min q 1 ≤ x^q - (x-x^(1-q))^q ∧
      x^q - (x-x^(1-q))^q ≤ max q 1 := by
  let v := x^q
  have hv : 1 ≤ v := Real.one_le_rpow hx.le hq.le
  have hv0 : 0 < v := by linarith
  let t := 1/v
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hv0).mpr hv
  have hvt : v*t = 1 := by dsimp [t]; field_simp
  have he : x-x^(1-q) = x*(1-t) := by
    rw [Real.rpow_sub (by linarith)]; simp [v,t,div_eq_mul_inv]; ring
  have ha : 0 ≤ 1-t := by linarith
  have hb : 1-t ≤ 1 := by linarith
  rw [he, Real.mul_rpow (by linarith) ha]
  refine ⟨mul_nonneg (by linarith) ha, ?_⟩
  change min q 1 ≤ v - v*(1-t)^q ∧ v - v*(1-t)^q ≤ max q 1
  rcases le_total q 1 with hs | hs
  · have b := rpow_one_add_le_one_add_mul_self (s := -t) (by linarith) hq.le hs
    simp only [← sub_eq_add_neg, mul_neg] at b
    rw [min_eq_left hs, max_eq_right hs]
    have e := Real.self_le_rpow_of_le_one ha hb hs
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left b hv0.le, congrArg (q * ·) hvt]
    · nlinarith [mul_le_mul_of_nonneg_left e hv0.le]
  · have b := one_add_mul_self_le_rpow_one_add (s := -t) (by linarith) hs
    simp only [← sub_eq_add_neg, mul_neg] at b
    rw [min_eq_right hs, max_eq_left hs]
    have e := Real.rpow_le_self_of_le_one ha hb hs
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left e hv0.le]
    · nlinarith [mul_le_mul_of_nonneg_left b hv0.le, congrArg (q * ·) hvt]

theorem main : ∀ (N p : ℝ), 0 < N → ∃ T : ℕ, seq N p T ≤ 1 ∧
    (∀ j < T, 1 < seq N p j) ∧
    (N ≤ 1 → T = 0) ∧ (1 < N → 1 ≤ p → T = 1) ∧
    (p < 1 → (N ^ (1-p) - 1) / max (1-p) 1 ≤ (T : ℝ) ∧
      (T : ℝ) ≤ N ^ (1-p) / min (1-p) 1) := by
  intro N p hN
  by_cases init : N ≤ 1
  · refine ⟨0, init, by simp, fun _ => rfl, fun h => (not_lt_of_ge init h).elim, ?_⟩
    intro hp
    have h := Real.rpow_le_one hN.le init (show 0 ≤ 1-p by linarith)
    simp only [Nat.cast_zero]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (le_trans zero_le_one (le_max_right _ _)),
      div_nonneg (Real.rpow_nonneg hN.le _) (le_min (by linarith) zero_le_one)⟩
  have big : 1 < N := lt_of_not_ge init
  by_cases hp : 1 ≤ p
  · refine ⟨1, ?_, ?_, fun h => (init h).elim, by simp, fun h => (not_lt_of_ge hp h).elim⟩
    · dsimp [seq]; linarith [Real.self_le_rpow_of_one_le big.le hp]
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact big
  let q := 1-p
  have hq : 0 < q := by dsimp [q]; linarith
  have hmin : 0 < min q 1 := lt_min hq one_pos
  have hmax : 0 < max q 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have acc (n : ℕ) (before : ∀ j < n, 1 < seq N p j) :
      0 ≤ seq N p n ∧ (n:ℝ) * min q 1 ≤ N^q - (seq N p n)^q ∧
      N^q - (seq N p n)^q ≤ (n:ℝ) * max q 1 := by
    induction n with
    | zero => simp [seq, hN.le]
    | succ n ih =>
      obtain ⟨_,hl,hu⟩ := ih (fun j hj => before j (by omega))
      obtain ⟨hs,hlo,hup⟩ := step (before n (by omega)) hq
      have he : 1-q = p := by dsimp [q]; ring
      rw [he] at hs hlo hup
      simp only [seq, Nat.cast_succ]
      exact ⟨hs, by linarith, by linarith⟩
  have ex : ∃ n, seq N p n ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (N^q / min q 1)
    have ha := acc n (fun j _ => h j)
    have hn' := (div_lt_iff₀ hmin).mp hn
    linarith [Real.rpow_nonneg ha.1 q, ha.2.1]
  classical
  let T := Nat.find ex
  have endval : seq N p T ≤ 1 := Nat.find_spec ex
  have before : ∀ j < T, 1 < seq N p j := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  obtain ⟨hs,hl,hu⟩ := acc T before
  refine ⟨T,endval,before,fun h => (init h).elim,fun _ h => (hp h).elim,fun _ => ⟨?_,?_⟩⟩
  · apply (div_le_iff₀ hmax).mpr
    linarith [Real.rpow_le_one hs endval hq.le]
  · apply (le_div_iff₀ hmin).mpr
    linarith [Real.rpow_nonneg hs q]

end OMA.P253527

theorem OMA.solution : type_of% @OMA.S_mo_253527.main := OMA.P253527.main
