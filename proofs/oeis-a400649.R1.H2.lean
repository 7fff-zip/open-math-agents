import OMAReductions.R_oeis_a400649_R1
import Mathlib

namespace OMAa400649H2

open OMA.S_oeis_a400649

noncomputable def EE (Q t : ℕ) : ℝ := 2*(Q:ℝ) / ((((Q:ℝ)+1)/((Q:ℝ)-1))^(2^t)-1)

noncomputable def ff (Q : ℕ) (z : ℝ) : ℝ := (z ^ 2 + (Q:ℝ) ^ 2) / (2 * z)

lemma step_eq (Q x : ℕ) (hx : 0 < x) : step Q x = (x * x + Q ^ 2) / (2 * x) := by
  unfold step
  have h : (x * x + Q ^ 2) / x = x + Q ^ 2 / x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hx, Nat.add_comm]
  rw [← h, Nat.div_div_eq_div_mul, Nat.mul_comm x 2]

lemma step_real (Q x : ℕ) (hx : 0 < x) :
    ((step Q x : ℕ) : ℝ) ≤ ff Q x ∧ ff Q x - 1 < ((step Q x : ℕ) : ℝ) := by
  rw [step_eq Q x hx]
  have h2x : 0 < 2 * x := by omega
  have hdm := Nat.div_add_mod (x * x + Q ^ 2) (2 * x)
  have hml := Nat.mod_lt (x * x + Q ^ 2) h2x
  set s := (x * x + Q ^ 2) / (2 * x)
  set r := (x * x + Q ^ 2) % (2 * x)
  have hxr : (0:ℝ) < 2 * (x:ℝ) := by exact_mod_cast h2x
  have e1 : (2 * (x:ℝ)) * s + r = (x:ℝ) ^ 2 + (Q:ℝ) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hdm
    push_cast at this
    linarith
  have e2 : (r:ℝ) < 2 * (x:ℝ) := by exact_mod_cast hml
  have e3 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  unfold ff
  constructor
  · rw [le_div_iff₀ hxr]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hxr]; nlinarith

lemma ff_diff (Q : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ff Q y - ff Q x = (y - x) * (x * y - (Q:ℝ) ^ 2) / (2 * x * y) := by
  unfold ff
  field_simp
  ring

lemma ff_mono (Q : ℕ) (x y : ℝ) (hQx : (Q:ℝ) ≤ x) (hxy : x ≤ y) (hQ : 0 < (Q:ℝ)) :
    0 ≤ ff Q y - ff Q x ∧ ff Q y - ff Q x ≤ (y - x) / 2 := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  rw [ff_diff Q x y hx hy]
  have hp : 0 < 2 * x * y := by positivity
  constructor
  · apply div_nonneg _ hp.le
    apply mul_nonneg (by linarith)
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sq_nonneg (Q:ℝ))]

lemma ff_small (Q : ℕ) (x y : ℝ) (hQx : (Q:ℝ) ≤ x) (hxy : x ≤ y) (hQ : 0 < (Q:ℝ))
    (hy9 : y ≤ 9 * (Q:ℝ) / 8) :
    ff Q y - ff Q x ≤ (y - x) * (17 / 162) := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  rw [ff_diff Q x y hx hy]
  have hp : 0 < 2 * x * y := by positivity
  rw [div_le_iff₀ hp]
  have hxy2 : x * y ≤ 81 * (Q:ℝ) ^ 2 / 64 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hxy2)]

lemma ff_ge (Q : ℕ) (x : ℝ) (hx : 0 < x) : (Q:ℝ) ≤ ff Q x := by
  unfold ff
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - Q)]

lemma ff_le_self (Q : ℕ) (y : ℝ) (hQy : (Q:ℝ) ≤ y) (hQ : 0 < (Q:ℝ)) : ff Q y ≤ y := by
  have hy : 0 < y := by linarith
  unfold ff
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma r_gt (Q : ℕ) (hQ : 2 ≤ Q) : 1 < ((Q:ℝ)+1)/((Q:ℝ)-1) := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma P_gt (Q : ℕ) (hQ : 2 ≤ Q) (i : ℕ) : 1 < (((Q:ℝ)+1)/((Q:ℝ)-1)) ^ (2 ^ i) :=
  one_lt_pow₀ (r_gt Q hQ) (by positivity)

lemma EE_pos (Q : ℕ) (hQ : 2 ≤ Q) (i : ℕ) : 0 < EE Q i := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  unfold EE
  have := P_gt Q hQ i
  apply div_pos (by linarith) (by linarith)

lemma EE_zero (Q : ℕ) (hQ : 2 ≤ Q) : (Q:ℝ) + EE Q 0 = (Q:ℝ) ^ 2 := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  unfold EE
  have h1 : (Q:ℝ) - 1 ≠ 0 := by linarith
  have h2 : ((Q:ℝ)+1)/((Q:ℝ)-1) - 1 = 2 / ((Q:ℝ) - 1) := by
    field_simp
    ring
  rw [pow_zero, pow_one, h2]
  field_simp
  ring

lemma EE_succ (Q : ℕ) (hQ : 2 ≤ Q) (i : ℕ) : (Q:ℝ) + EE Q (i+1) = ff Q ((Q:ℝ) + EE Q i) := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hP := P_gt Q hQ i
  set P := (((Q:ℝ)+1)/((Q:ℝ)-1)) ^ (2 ^ i) with hPdef
  have hsq : (((Q:ℝ)+1)/((Q:ℝ)-1)) ^ (2 ^ (i+1)) = P ^ 2 := by
    rw [hPdef, ← pow_mul, pow_succ]
  unfold EE ff
  rw [hsq, ← hPdef]
  have h1 : P - 1 ≠ 0 := by linarith
  have h2 : P ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : (Q:ℝ) + 2 * Q / (P - 1) ≠ 0 := by
    have : 0 < 2 * (Q:ℝ) / (P - 1) := div_pos (by linarith) (by linarith)
    linarith
  have h4 : P + 1 ≠ 0 := by linarith
  have hy : (Q:ℝ) + 2 * Q / (P - 1) = Q * (P + 1) / (P - 1) := by
    field_simp
    ring
  have hl : (Q:ℝ) + 2 * Q / (P ^ 2 - 1) = Q * (P ^ 2 + 1) / ((P - 1) * (P + 1)) := by
    rw [show P ^ 2 - 1 = (P - 1) * (P + 1) by ring]
    field_simp
    ring
  rw [hy, hl, div_pow]
  have hQ0 : (Q:ℝ) ≠ 0 := by linarith
  have hd : 2 * ((Q:ℝ) * (P + 1) / (P - 1)) ≠ 0 := by
    rw [← hy]; exact mul_ne_zero two_ne_zero h3
  rw [eq_div_iff hd]
  field_simp
  ring


lemma EE_anti (Q : ℕ) (hQ : 2 ≤ Q) : Antitone (EE Q) := by
  apply antitone_nat_of_succ_le
  intro i
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have h1 := EE_succ Q hQ i
  have h2 := ff_le_self Q ((Q:ℝ) + EE Q i) (by linarith [EE_pos Q hQ i]) (by linarith)
  linarith

lemma inv (Q : ℕ) (hQ : 2 ≤ Q) (i : ℕ) : Q ≤ (step Q)^[i] (Q^2) ∧ (((step Q)^[i] (Q^2) : ℕ) : ℝ) ≤ (Q:ℝ) + EE Q i ∧
    (Q:ℝ) + EE Q i - 2 < (((step Q)^[i] (Q^2) : ℕ) : ℝ) := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [EE_zero Q hQ]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · push_cast; exact le_refl _
    · push_cast; linarith
  | succ i ih =>
    obtain ⟨a, b, c⟩ := ih
    rw [Function.iterate_succ_apply']
    set x := (step Q)^[i] (Q^2)
    have hx : 0 < x := by omega
    obtain ⟨s1, s2⟩ := step_real Q x hx
    have hxr : (Q:ℝ) ≤ x := by exact_mod_cast a
    obtain ⟨m1, m2⟩ := ff_mono Q x ((Q:ℝ) + EE Q i) hxr b (by linarith)
    have hge := ff_ge Q x (by linarith)
    rw [EE_succ Q hQ i]
    refine ⟨?_, ?_, ?_⟩
    · have hlt : (Q:ℝ) < ((step Q x + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.mp hlt
      omega
    · linarith
    · linarith

lemma core (Q : ℕ) (hQ : 2 ≤ Q) (m t : ℕ) (hm : 1 ≤ m) (h1 : EE Q t ≤ (Q:ℝ)/8) (h2 : (m:ℝ) + 5/4 ≤ EE Q (t+1))
    (h3 : EE Q (t+1) < (m:ℝ) + 2) :
    (step Q)^[t+1] (Q^2) = Q + m + 1 ∧ ∀ i ≤ t+1, (step Q)^[i] (Q^2) ≠ Q := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · obtain ⟨a, b, c⟩ := inv Q hQ t
    rw [Function.iterate_succ_apply']
    set x := (step Q)^[t] (Q^2)
    have hx : 0 < x := by omega
    obtain ⟨s1, s2⟩ := step_real Q x hx
    have hxr : (Q:ℝ) ≤ x := by exact_mod_cast a
    obtain ⟨m1, m2⟩ := ff_mono Q x ((Q:ℝ) + EE Q t) hxr b (by linarith)
    have hsm := ff_small Q x ((Q:ℝ) + EE Q t) hxr b (by linarith) (by linarith)
    have hE := EE_succ Q hQ t
    have lo : ((Q + m : ℕ) : ℝ) < (step Q x : ℝ) := by push_cast; linarith
    have hi : (step Q x : ℝ) < ((Q + m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have lo' := Nat.cast_lt.mp lo
    have hi' := Nat.cast_lt.mp hi
    omega
  · intro i hi
    obtain ⟨a, b, c⟩ := inv Q hQ i
    have hanti := EE_anti Q hQ hi
    intro heq
    rw [heq] at c
    linarith


lemma stepA (q m : ℕ) (hm : m ^ 2 = 2 * q + 1) : step q (q + m + 1) = q + 1 := by
  rw [step_eq q _ (by omega)]
  apply Nat.div_eq_of_eq_mul_left (by omega)
  nlinarith [hm]

lemma stepB (q : ℕ) (hq : 2 ≤ q) : step q (q + 1) = q := by
  rw [step_eq q _ (by omega)]
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

lemma stepC (q m : ℕ) (hm : m ^ 2 = 2 * q + 1) : step (q + 1) (q + 1 + m + 1) = q + 1 := by
  rw [step_eq (q+1) _ (by omega)]
  apply Nat.div_eq_of_lt_le
  · nlinarith [hm]
  · nlinarith [hm]

end OMAa400649H2

open OMAa400649H2

theorem OMA.solution : OMA.R_oeis_a400649_R1.H2 := by
  intro q m t hq hm hwin
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  obtain ⟨a1, a2, a3⟩ := hwin q (Or.inl rfl)
  obtain ⟨b1, b2, b3⟩ := hwin (q+1) (Or.inr rfl)
  obtain ⟨cq, nq⟩ := core q hq m t hm1 a1 a2 a3
  obtain ⟨cq1, nq1⟩ := core (q+1) (by omega) m t hm1 b1 b2 b3
  have e2 : (OMA.S_oeis_a400649.step q)^[t+2] (q^2) = q + 1 := by
    rw [Function.iterate_succ_apply', cq, stepA q m hm]
  have e3 : (OMA.S_oeis_a400649.step q)^[t+3] (q^2) = q := by
    rw [Function.iterate_succ_apply', e2, stepB q hq]
  have f2 : (OMA.S_oeis_a400649.step (q+1))^[t+2] ((q+1)^2) = q + 1 := by
    rw [Function.iterate_succ_apply', cq1, stepC q m hm]
  constructor
  · refine ⟨e3, ?_⟩
    intro i hi
    have hi' : (OMA.S_oeis_a400649.step q)^[i] (q^2) = q := hi
    by_contra hlt
    rcases Nat.lt_or_ge i (t+2) with h | h
    · exact nq i (by omega) hi
    · have : i = t + 2 := by omega
      subst this
      rw [e2] at hi'
      omega
  · refine ⟨f2, ?_⟩
    intro i hi
    by_contra hlt
    exact nq1 i (by omega) hi
