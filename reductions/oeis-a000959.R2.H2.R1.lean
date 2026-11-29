import OMAReductions.R_oeis_a000959_R2

-- Credit: @catyeo18

namespace OMA.R_oeis_a000959_R2_H2_R1

open Finset OMA.S_oeis_a000959

/-- A gap either has a certificate using only the previous 128 gaps, or
fits the square-root bound from a dyadic block already present in the input. -/
def H1 : Prop :=
  ∀ i : ℕ, gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ range (min i 128), gilbreath (b 2) (1 + j) (i - j) ∨
    ∃ k : ℕ, (2 ^ (k + 1)) ^ 2 ≤ i ∧ gilbreath (b 2) 1 (i + 1) ≤ 2 + 2 * (2 ^ k : ℤ)

/-- Lay out the initial half-gap parities in a square of side twice the column count.
Both vertical halves have full column rank over the field of two elements. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ offset ∈ ({0, 2 ^ k} : Set ℕ),
    2 ^ k ≤ (Matrix.of (fun (r : Fin (2 ^ (k + 1))) (c : Fin (2 ^ k)) =>
      ((gilbreath (b 2) 1 ((r : ℕ) * 2 ^ (k + 1) + offset + (c : ℕ) + 1) / 2 : ℤ) :
        ZMod 2))).rank

lemma pascal_step (s : ℕ) (v : ℕ → ZMod 2) :
    (∑ j ∈ range (s + 2), ((s + 1).choose j : ZMod 2) * v j) =
      ∑ j ∈ range (s + 1), (s.choose j : ZMod 2) * (v j + v (j + 1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul, mul_add]
  have left : (∑ j ∈ range (s + 1), (s.choose (j + 1) : ZMod 2) * v (j + 1)) + v 0 =
      ∑ j ∈ range (s + 1), (s.choose j : ZMod 2) * v j := by
    calc
      _ = ∑ j ∈ range (s + 2), (s.choose j : ZMod 2) * v j := by
        conv_rhs => rw [sum_range_succ']
        simp
      _ = _ := by rw [sum_range_succ]; simp
  linear_combination left

/-- Recover any earlier entry from the binomial expansion along its right edge. -/
lemma reconstruct (f : ℕ → ℕ → ZMod 2)
    (step : ∀ t i, f t i = f t (i + 1) + f (t + 1) i) (s t i : ℕ) :
    f t i = ∑ j ∈ range (s + 1), (s.choose j : ZMod 2) * f (t + j) (i + (s - j)) := by
  induction s generalizing t i with
  | zero => simp
  | succ s ih =>
    rw [step t i, ih t (i + 1), ih (t + 1) i, ← sum_add_distrib]
    let v := fun j => f (t + j) (i + (s + 1 - j))
    change _ = ∑ j ∈ range (s + 2), ((s + 1).choose j : ZMod 2) * v j
    rw [pascal_step]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [v, mul_add]
    congr 2 <;> congr 1 <;> omega

lemma digit (n j : ℕ) : (n.choose j : ZMod 2) =
    ((n / 2).choose (j / 2) : ZMod 2) * ((n % 2).choose (j % 2) : ZMod 2) := by
  rw [mul_comm, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

/-- Lucas factorization at a power-of-two block boundary. -/
lemma separate (k a b j : ℕ) (hb : b < 2 ^ k) :
    ((2 ^ k * a + b).choose j : ZMod 2) =
      (a.choose (j / 2 ^ k) : ZMod 2) * (b.choose (j % 2 ^ k) : ZMod 2) := by
  induction k generalizing b j with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [this, Nat.mod_one]
  | succ k ih =>
    let M := 2 ^ k
    have hm : 0 < M := pow_pos (by decide) _
    rw [pow_succ'] at hb
    change b < 2 * M at hb
    rw [pow_succ']
    change (((2 * M) * a + b).choose j : ZMod 2) = _
    rw [digit ((2 * M) * a + b) j]
    have d : ((2 * M) * a + b) / 2 = M * a + b / 2 := by rw [mul_assoc]; omega
    have r : ((2 * M) * a + b) % 2 = b % 2 := by rw [mul_assoc]; omega
    rw [d, r, ih _ _ (by change b / 2 < M; omega)]
    rw [digit b (j % (2 * M))]
    have d' : j % (2 * M) / 2 = j / 2 % M := by
      rw [Nat.mod_mul_right_div_self]
    have r' : j % (2 * M) % 2 = j % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)
    rw [d', r', Nat.div_div_eq_div_mul]
    exact mul_assoc _ _ _

/-- Reshaping the reversed input parity word at a dyadic stride factors the
matrix through the nonzero coefficients of its right edge. -/
lemma parity_rank (f : ℕ → ℕ → ZMod 2) (step : ∀ t i, f t i = f t (i + 1) + f (t + 1) i)
    (e k m n : ℕ) (u : Fin m → ℕ) (v : Fin n → ℕ)
    (low : ∀ c, v c < 2 ^ k) (fits : ∀ r c, 2 ^ k * u r + v c ≤ e) :
    (Matrix.of (fun r c => f 0 (e - (2 ^ k * u r + v c)))).rank ≤
      ((range (e + 1)).filter (fun j => f j (e - j) ≠ 0)).card := by
  classical
  let S := (range (e + 1)).filter (fun j => f j (e - j) ≠ 0)
  let A : Matrix (Fin m) S (ZMod 2) := Matrix.of fun r j => ((u r).choose (j.val / 2 ^ k) : ZMod 2)
  let B : Matrix S (Fin n) (ZMod 2) := Matrix.of fun j c =>
    ((v c).choose (j.val % 2 ^ k) : ZMod 2) * f j.val (e - j.val)
  have factor : Matrix.of (fun r c => f 0 (e - (2 ^ k * u r + v c))) = A * B := by
    ext r c
    let s := 2 ^ k * u r + v c
    have h := fits r c
    change f 0 (e - s) = _
    rw [reconstruct f step s 0 (e - s)]
    simp only [zero_add, Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [Finset.sum_coe_sort S (fun j : ℕ => ((u r).choose (j / 2 ^ k) : ZMod 2) *
      (((v c).choose (j % 2 ^ k) : ZMod 2) * f j (e - j)))]
    change _ = ∑ j ∈ (range (e + 1)).filter _, _
    rw [sum_filter]
    calc
      _ = ∑ j ∈ range (s + 1), (s.choose j : ZMod 2) * f j (e - j) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        congr 2
        dsimp [s] at *
        omega
      _ = ∑ j ∈ range (e + 1), (s.choose j : ZMod 2) * f j (e - j) := by
        apply sum_subset_zero_on_sdiff (range_mono (by dsimp [s]; omega))
        · intro j hj
          have hj' := (mem_sdiff.mp hj).2
          simp only [mem_range, not_lt] at hj'
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        · intros; rfl
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [separate k (u r) (v c) j (low c)]
        by_cases hz : f j (e - j) = 0 <;> simp [hz, mul_assoc]
  rw [factor]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa [S] using A.rank_le_card_width)

/-- A subtraction from the endpoint has constant borrow on at least one of
the two half-blocks, so one fixed input matrix works for every endpoint. -/
lemma half_block (k e : ℕ) (fits : (2 ^ (k + 1)) ^ 2 ≤ e + 1) :
    ∃ offset ∈ ({0, 2 ^ k} : Set ℕ),
      ∃ u : Fin (2 ^ (k + 1)) → ℕ, ∃ v : Fin (2 ^ k) → ℕ,
        (∀ c, v c < 2 ^ (k + 1)) ∧
        ∀ r c, 2 ^ (k + 1) * u r + v c + ((r : ℕ) * 2 ^ (k + 1) + offset + (c : ℕ)) = e := by
  let w := 2 ^ k
  let M := 2 ^ (k + 1)
  have hm : M = 2 * w := pow_succ' 2 k
  have hw : 0 < w := Nat.two_pow_pos _
  have hp : 0 < M := Nat.two_pow_pos _
  have split := Nat.div_add_mod e M
  have remLt := Nat.mod_lt e hp
  have rect : M * M ≤ e + 1 := by simpa [M, pow_two] using fits
  by_cases large : w ≤ e % M + 1
  · refine ⟨0, by simp, fun r => e / M - r.val, fun c => e % M - c.val, ?_, ?_⟩
    · intro c; change e % M - c.val < M; omega
    · intro r c
      have hr : r.val < M := r.isLt
      have hc : c.val < w := c.isLt
      have rq : r.val ≤ e / M := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        have := Nat.mul_le_mul_right M (show r.val + 1 ≤ M by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      change M * (e / M - r.val) + (e % M - c.val) + (r.val * M + 0 + c.val) = e
      rw [Nat.mul_sub, Nat.mul_comm M r.val]
      have := Nat.mul_le_mul_left M rq
      rw [Nat.mul_comm M r.val] at this
      omega
  · refine ⟨w, by simp [w], fun r => e / M - (r.val + 1),
      fun c => M + e % M - (w + c.val), ?_, ?_⟩
    · intro c; change M + e % M - (w + c.val)<M; omega
    · intro r c
      have hr : r.val < M := r.isLt
      have hc : c.val < w := c.isLt
      have rq : r.val + 1 ≤ e / M := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        have upper := Nat.mul_le_mul_right M (show r.val + 1 ≤ M by omega)
        by_contra! above
        have eq : (r.val + 1) * M = e + 1 := by omega
        have congr := congrArg (fun n => n % M) eq
        simp only [Nat.mul_mod_left] at congr
        rw [Nat.add_mod] at congr
        have one : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
        rw [one, Nat.mod_eq_of_lt (by omega)] at congr
        omega
      change M * (e / M - (r.val + 1)) + (M + e % M - (w + c.val)) + (r.val * M + w + c.val) = e
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one, Nat.mul_comm M r.val]
      have := Nat.mul_le_mul_left M rq
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm M r.val] at this
      omega

lemma parity_step (t i : ℕ) :
    ((gilbreath (b 2) (t + 1) (i + 1) / 2 : ℤ) : ZMod 2) =
      ((gilbreath (b 2) (t + 1) (i + 1 + 1) / 2 : ℤ) : ZMod 2) +
      ((gilbreath (b 2) (t + 1 + 1) (i + 1) / 2 : ℤ) : ZMod 2) := by
  have hl := OMA.R_oeis_a000959_R2.tail_residue (t + 1) (i + 1) (by omega)
  have hr := OMA.R_oeis_a000959_R2.tail_residue (t + 1) (i + 1 + 1) (by omega)
  simp only [Nat.succ_ne_zero, if_false] at hl hr
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  let l := gilbreath (b 2) (t + 1) (i + 1)
  let r := gilbreath (b 2) (t + 1) (i + 1 + 1)
  change l % 2 = 0 at hl
  change r % 2 = 0 at hr
  change (l / 2) % 2 = (r / 2+|r - l|/2) % 2
  rcases le_total 0 (r - l) with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

/-- Each nonzero parity coefficient contributes at least two in the original units. -/
lemma prefix_rank_bound (k e : ℕ) (fits : (2 ^ (k + 1)) ^ 2 ≤ e + 1) (ranks : H2) :
    2 * (2 ^ k : ℤ) ≤ ∑ j ∈ range (e + 1), gilbreath (b 2) (1 + j) (e + 1 - j) := by
  classical
  let f := fun t i : ℕ => ((gilbreath (b 2) (t + 1) (i + 1) / 2 : ℤ) : ZMod 2)
  let cell := fun j : ℕ => gilbreath (b 2) (1 + j) (e + 1 - j)
  obtain ⟨offset, ho, u, v, hv, align⟩ := half_block k e fits
  have bound := parity_rank f parity_step e (k + 1) _ _ u v hv
    (fun r c => by have := align r c; omega)
  have grid : Matrix.of (fun r c => f 0 (e - (2 ^ (k + 1) * u r + v c))) =
      Matrix.of (fun (r : Fin (2 ^ (k + 1))) (c : Fin (2 ^ k)) =>
      ((gilbreath (b 2) 1 ((r : ℕ) * 2 ^ (k + 1) + offset + (c : ℕ) + 1) / 2 : ℤ) : ZMod 2)) := by
    ext r c
    have ha := align r c
    have eq : e - (2 ^ (k + 1) * u r + v c) = r.val * 2 ^ (k + 1) + offset + c.val := by omega
    simp [Matrix.of_apply, eq, f]
  rw [grid] at bound
  have card := (ranks k offset ho).trans bound
  let S := (range (e + 1)).filter (fun j => f j (e - j) ≠ 0)
  have counted : 2 * (S.card : ℤ) ≤ ∑ j ∈ range (e + 1), cell j := by
    calc
      _ = ∑ j ∈ range (e + 1), (if f j (e - j) ≠ 0 then (2 : ℤ) else 0) := by
        rw [← sum_filter]; simp [S, mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have nonneg := OMA.R_oeis_a000959_R2.row_nonnegative (1 + j) (e + 1 - j) (by omega)
        change 0 ≤ cell j at nonneg
        split_ifs with odd
        · by_contra! small
          have zero : cell j / 2 = 0 := by omega
          have idx : e - j + 1 = e + 1 - j := by omega
          simp only [f, Nat.add_comm j 1, idx] at odd
          exact odd (by change ((cell j / 2 : ℤ) : ZMod 2) = 0; rw [zero]; rfl)
        · exact nonneg
  change 2 ^ k ≤ S.card at card
  have hcast : (2 ^ k : ℤ) ≤ S.card := by exact_mod_cast card
  exact (by omega : 2 * (2 ^ k : ℤ) ≤ 2 * (S.card : ℤ)).trans counted

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2.H2 := by
  intro gaps ranks i
  rcases gaps i with localBound | ⟨k, fits, upper⟩
  · have extend : (∑ j ∈ range (min i 128), gilbreath (b 2) (1 + j) (i - j)) ≤
        ∑ j ∈ range i, gilbreath (b 2) (1 + j) (i - j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
        (fun j _ _ => OMA.R_oeis_a000959_R2.row_nonnegative _ _ (by omega))
    exact localBound.trans (by omega)
  · cases i with
    | zero =>
      have pos : 0 < (2 ^ (k + 1) : ℕ) ^ 2 := pow_pos (Nat.two_pow_pos _) _
      omega
    | succ e =>
      have h := prefix_rank_bound k e fits ranks
      exact upper.trans (by omega)

end OMA.R_oeis_a000959_R2_H2_R1
