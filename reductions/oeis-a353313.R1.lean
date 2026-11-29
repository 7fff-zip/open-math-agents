import OMAStatements.S_oeis_a353313

/-!
Reduction oeis-a353313.R1 of A353313 (n = 3k goes to k, n = 3k + r with r = 1, 2 goes to 5k + 3 + r).

It suffices to show that every orbit reaches a smaller number (strong induction), and
the first steps of the orbit of n depend only on n mod 3^j. Multiples of 3 go down at once.
Of the 18 classes n mod 27 prime to 3, ten go down after two or three steps for every
n >= 81 (n = 1 mod 27 is split mod 81: 1, 28, 55 go down after three to five steps), and
the numbers below 81 are checked by a kernel computation with explicit witnesses.
The eight classes left are grouped by n mod 9 into H1 (n = 10, 19), H2 (n = 2, 11),
H3 (n = 5, 14) and H4 (n = 7, 16), all mod 27. Each of them keeps 1/3 of its
members open at modulus 81 already (the drift of the map is only log(5^2/27)/3 per step).
-/

namespace OMA.R_oeis_a353313_R1

open OMA.S_oeis_a353313

/-- The classes n = 10, 19 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, (n % 27 = 10 ∨ n % 27 = 19) →
  ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

/-- The classes n = 2, 11 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, (n % 27 = 2 ∨ n % 27 = 11) →
  ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

/-- The classes n = 5, 14 (mod 27). -/
def H3 : Prop := ∀ n : ℕ, (n % 27 = 5 ∨ n % 27 = 14) →
  ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

/-- The classes n = 7, 16 (mod 27). -/
def H4 : Prop := ∀ n : ℕ, (n % 27 = 7 ∨ n % 27 = 16) →
  ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

lemma step_0 (n : ℕ) (h : n % 3 = 0) : step n = n / 3 := by
  unfold step; simp [h]

lemma step_1 (n : ℕ) (h : n % 3 = 1) : step n = 5 * (n / 3) + 4 := by
  unfold step; simp [h]

lemma step_2 (n : ℕ) (h : n % 3 = 2) : step n = 5 * (n / 3) + 5 := by
  unfold step; simp [h]

lemma lift (n m j : ℕ) (h : step^[j] n = m)
    (hm : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] m ∧ step^[p] (step^[t] m) = step^[t] m) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  obtain ⟨t, p, hp, h3, hc⟩ := hm
  refine ⟨t + j, p, hp, ?_, ?_⟩ <;> rw [Function.iterate_add_apply, h] <;> assumption

/-- Orbit witnesses for n < 81: after `t` steps (first list) the orbit is in a cycle of length `p`
(second list) through a multiple of 3. -/
theorem small_check : (List.range 81).all (fun n =>
    let t := [0, 2, 14, 0, 1, 13, 15, 4, 1, 0, 12, 3, 2, 3, 3, 0, 4, 14, 16, 11, 2, 5, 5, 2, 2, 2, 1, 1, 2, 3, 13, 18, 19, 4, 10, 1, 3, 13, 25, 4, 1, 51, 4, 54, 1, 0, 4, 2, 0, 1, 2, 15, 5, 15, 17, 18, 8, 12, 6, 9, 0, 24, 3, 6, 12, 24, 6, 27, 17, 0, 50, 3, 3, 30, 53, 0, 56, 33, 2, 3, 1].getD n 0
    let p := [1, 4, 103, 4, 4, 103, 103, 3, 103, 4, 103, 3, 4, 103, 3, 103, 6, 103, 103, 103, 3, 3, 103, 3, 103, 3, 103, 4, 3, 6, 103, 103, 103, 3, 103, 3, 4, 3, 103, 103, 3, 3, 3, 3, 3, 103, 3, 103, 6, 3, 6, 103, 6, 103, 103, 103, 6, 103, 3, 103, 3, 103, 3, 3, 3, 103, 103, 103, 6, 3, 3, 3, 103, 103, 3, 3, 3, 103, 103, 3, 103].getD n 0
    decide (0 < p) && step^[t] n % 3 == 0 && step^[p] (step^[t] n) == step^[t] n) = true := by
  decide +kernel

lemma small (n : ℕ) (hn : n < 81) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  have h := List.all_eq_true.mp small_check n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, _, h.1.1, Nat.dvd_of_mod_eq_zero h.1.2, h.2⟩

lemma down_1 (q : ℕ) : step^[3] (81 * q + 1) = 75 * q + 3 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 1) = 135 * q + 4 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 4) = 225 * q + 9 by rw [step_1 _ (by omega)]; omega]
  rw [show step (225 * q + 9) = 75 * q + 3 by rw [step_0 _ (by omega)]; omega]

lemma down_4 (q : ℕ) : step^[2] (81 * q + 4) = 45 * q + 3 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 4) = 135 * q + 9 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 9) = 45 * q + 3 by rw [step_0 _ (by omega)]; omega]

lemma down_8 (q : ℕ) : step^[2] (81 * q + 8) = 45 * q + 5 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 8) = 135 * q + 15 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 15) = 45 * q + 5 by rw [step_0 _ (by omega)]; omega]

lemma down_13 (q : ℕ) : step^[2] (81 * q + 13) = 45 * q + 8 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 13) = 135 * q + 24 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 24) = 45 * q + 8 by rw [step_0 _ (by omega)]; omega]

lemma down_17 (q : ℕ) : step^[2] (81 * q + 17) = 45 * q + 10 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 17) = 135 * q + 30 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 30) = 45 * q + 10 by rw [step_0 _ (by omega)]; omega]

lemma down_20 (q : ℕ) : step^[3] (81 * q + 20) = 75 * q + 20 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 20) = 135 * q + 35 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 35) = 225 * q + 60 by rw [step_2 _ (by omega)]; omega]
  rw [show step (225 * q + 60) = 75 * q + 20 by rw [step_0 _ (by omega)]; omega]

lemma down_22 (q : ℕ) : step^[2] (81 * q + 22) = 45 * q + 13 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 22) = 135 * q + 39 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 39) = 45 * q + 13 by rw [step_0 _ (by omega)]; omega]

lemma down_23 (q : ℕ) : step^[3] (81 * q + 23) = 75 * q + 23 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 23) = 135 * q + 40 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 40) = 225 * q + 69 by rw [step_1 _ (by omega)]; omega]
  rw [show step (225 * q + 69) = 75 * q + 23 by rw [step_0 _ (by omega)]; omega]

lemma down_25 (q : ℕ) : step^[3] (81 * q + 25) = 75 * q + 25 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 25) = 135 * q + 44 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 44) = 225 * q + 75 by rw [step_2 _ (by omega)]; omega]
  rw [show step (225 * q + 75) = 75 * q + 25 by rw [step_0 _ (by omega)]; omega]

lemma down_26 (q : ℕ) : step^[2] (81 * q + 26) = 45 * q + 15 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 26) = 135 * q + 45 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 45) = 45 * q + 15 by rw [step_0 _ (by omega)]; omega]

lemma down_28 (q : ℕ) : step^[3] (81 * q + 28) = 75 * q + 28 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 28) = 135 * q + 49 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 49) = 225 * q + 84 by rw [step_1 _ (by omega)]; omega]
  rw [show step (225 * q + 84) = 75 * q + 28 by rw [step_0 _ (by omega)]; omega]

lemma down_31 (q : ℕ) : step^[2] (81 * q + 31) = 45 * q + 18 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 31) = 135 * q + 54 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 54) = 45 * q + 18 by rw [step_0 _ (by omega)]; omega]

lemma down_35 (q : ℕ) : step^[2] (81 * q + 35) = 45 * q + 20 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 35) = 135 * q + 60 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 60) = 45 * q + 20 by rw [step_0 _ (by omega)]; omega]

lemma down_40 (q : ℕ) : step^[2] (81 * q + 40) = 45 * q + 23 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 40) = 135 * q + 69 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 69) = 45 * q + 23 by rw [step_0 _ (by omega)]; omega]

lemma down_44 (q : ℕ) : step^[2] (81 * q + 44) = 45 * q + 25 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 44) = 135 * q + 75 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 75) = 45 * q + 25 by rw [step_0 _ (by omega)]; omega]

lemma down_47 (q : ℕ) : step^[3] (81 * q + 47) = 75 * q + 45 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 47) = 135 * q + 80 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 80) = 225 * q + 135 by rw [step_2 _ (by omega)]; omega]
  rw [show step (225 * q + 135) = 75 * q + 45 by rw [step_0 _ (by omega)]; omega]

lemma down_49 (q : ℕ) : step^[2] (81 * q + 49) = 45 * q + 28 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 49) = 135 * q + 84 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 84) = 45 * q + 28 by rw [step_0 _ (by omega)]; omega]

lemma down_50 (q : ℕ) : step^[3] (81 * q + 50) = 75 * q + 48 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 50) = 135 * q + 85 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 85) = 225 * q + 144 by rw [step_1 _ (by omega)]; omega]
  rw [show step (225 * q + 144) = 75 * q + 48 by rw [step_0 _ (by omega)]; omega]

lemma down_52 (q : ℕ) : step^[3] (81 * q + 52) = 75 * q + 50 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 52) = 135 * q + 89 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 89) = 225 * q + 150 by rw [step_2 _ (by omega)]; omega]
  rw [show step (225 * q + 150) = 75 * q + 50 by rw [step_0 _ (by omega)]; omega]

lemma down_53 (q : ℕ) : step^[2] (81 * q + 53) = 45 * q + 30 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 53) = 135 * q + 90 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 90) = 45 * q + 30 by rw [step_0 _ (by omega)]; omega]

lemma down_55 (q : ℕ) : step^[3] (81 * q + 55) = 75 * q + 53 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 55) = 135 * q + 94 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 94) = 225 * q + 159 by rw [step_1 _ (by omega)]; omega]
  rw [show step (225 * q + 159) = 75 * q + 53 by rw [step_0 _ (by omega)]; omega]

lemma down_58 (q : ℕ) : step^[2] (81 * q + 58) = 45 * q + 33 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 58) = 135 * q + 99 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 99) = 45 * q + 33 by rw [step_0 _ (by omega)]; omega]

lemma down_62 (q : ℕ) : step^[2] (81 * q + 62) = 45 * q + 35 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 62) = 135 * q + 105 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 105) = 45 * q + 35 by rw [step_0 _ (by omega)]; omega]

lemma down_67 (q : ℕ) : step^[2] (81 * q + 67) = 45 * q + 38 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 67) = 135 * q + 114 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 114) = 45 * q + 38 by rw [step_0 _ (by omega)]; omega]

lemma down_71 (q : ℕ) : step^[2] (81 * q + 71) = 45 * q + 40 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 71) = 135 * q + 120 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 120) = 45 * q + 40 by rw [step_0 _ (by omega)]; omega]

lemma down_74 (q : ℕ) : step^[3] (81 * q + 74) = 75 * q + 70 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 74) = 135 * q + 125 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 125) = 225 * q + 210 by rw [step_2 _ (by omega)]; omega]
  rw [show step (225 * q + 210) = 75 * q + 70 by rw [step_0 _ (by omega)]; omega]

lemma down_76 (q : ℕ) : step^[2] (81 * q + 76) = 45 * q + 43 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 76) = 135 * q + 129 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 129) = 45 * q + 43 by rw [step_0 _ (by omega)]; omega]

lemma down_77 (q : ℕ) : step^[3] (81 * q + 77) = 75 * q + 73 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 77) = 135 * q + 130 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 130) = 225 * q + 219 by rw [step_1 _ (by omega)]; omega]
  rw [show step (225 * q + 219) = 75 * q + 73 by rw [step_0 _ (by omega)]; omega]

lemma down_79 (q : ℕ) : step^[3] (81 * q + 79) = 75 * q + 75 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 79) = 135 * q + 134 by rw [step_1 _ (by omega)]; omega]
  rw [show step (135 * q + 134) = 225 * q + 225 by rw [step_2 _ (by omega)]; omega]
  rw [show step (225 * q + 225) = 75 * q + 75 by rw [step_0 _ (by omega)]; omega]

lemma down_80 (q : ℕ) : step^[2] (81 * q + 80) = 45 * q + 45 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [show step (81 * q + 80) = 135 * q + 135 by rw [step_2 _ (by omega)]; omega]
  rw [show step (135 * q + 135) = 45 * q + 45 by rw [step_0 _ (by omega)]; omega]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a353313.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 81 with hs | hs
  · exact small n hs
  obtain ⟨q, s, hsl, rfl⟩ : ∃ q s, s < 81 ∧ n = 81 * q + s := ⟨n / 81, n % 81, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 81).symm⟩
  have hq : 1 ≤ q := by omega
  interval_cases s
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 3 (down_1 q) (ih _ (by omega))
  · exact h2 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_4 q) (ih _ (by omega))
  · exact h3 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h4 _ (by omega)
  · exact lift _ _ 2 (down_8 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h1 _ (by omega)
  · exact h2 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_13 q) (ih _ (by omega))
  · exact h3 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h4 _ (by omega)
  · exact lift _ _ 2 (down_17 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h1 _ (by omega)
  · exact lift _ _ 3 (down_20 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_22 q) (ih _ (by omega))
  · exact lift _ _ 3 (down_23 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 3 (down_25 q) (ih _ (by omega))
  · exact lift _ _ 2 (down_26 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 3 (down_28 q) (ih _ (by omega))
  · exact h2 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_31 q) (ih _ (by omega))
  · exact h3 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h4 _ (by omega)
  · exact lift _ _ 2 (down_35 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h1 _ (by omega)
  · exact h2 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_40 q) (ih _ (by omega))
  · exact h3 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h4 _ (by omega)
  · exact lift _ _ 2 (down_44 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h1 _ (by omega)
  · exact lift _ _ 3 (down_47 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_49 q) (ih _ (by omega))
  · exact lift _ _ 3 (down_50 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 3 (down_52 q) (ih _ (by omega))
  · exact lift _ _ 2 (down_53 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 3 (down_55 q) (ih _ (by omega))
  · exact h2 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_58 q) (ih _ (by omega))
  · exact h3 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h4 _ (by omega)
  · exact lift _ _ 2 (down_62 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h1 _ (by omega)
  · exact h2 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_67 q) (ih _ (by omega))
  · exact h3 _ (by omega)
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h4 _ (by omega)
  · exact lift _ _ 2 (down_71 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact h1 _ (by omega)
  · exact lift _ _ 3 (down_74 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 2 (down_76 q) (ih _ (by omega))
  · exact lift _ _ 3 (down_77 q) (ih _ (by omega))
  · exact lift _ _ 1 (step_0 _ (by omega)) (ih _ (by omega))
  · exact lift _ _ 3 (down_79 q) (ih _ (by omega))
  · exact lift _ _ 2 (down_80 q) (ih _ (by omega))

end OMA.R_oeis_a353313_R1
