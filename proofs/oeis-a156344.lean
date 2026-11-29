import OMAStatements.S_oeis_a156344

namespace OMA.P_oeis_a156344

open OMA.S_oeis_a156344

private def Reaches (x : ℚ) : Prop :=
  ∃ i m : ℕ, f^[i] x = (m : ℚ) ^ 2

private theorem Reaches.prepend {x : ℚ} {j : ℕ} (h : Reaches (f^[j] x)) :
    Reaches x := by
  obtain ⟨i, m, hm⟩ := h
  exact ⟨i + j, m, by rwa [Function.iterate_add_apply]⟩

private theorem step {k : ℕ} {x : ℚ} (hk : 0 < k)
    (hl : (k : ℚ) ^ 2 < x) (hu : x < ((k : ℚ) + 1) ^ 2) :
    f x = x * ((k : ℚ) + 1) / k := by
  have hkR : (0 : ℝ) ≤ k := by positivity
  have hlR : (k : ℝ) ^ 2 < (x : ℝ) := by exact_mod_cast hl
  have huR : (x : ℝ) < ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hu
  have hxR : (0 : ℝ) ≤ (x : ℝ) := (sq_nonneg _).trans hlR.le
  have hsl := (Real.lt_sqrt hkR).2 hlR
  have hsu := (Real.sqrt_lt hxR (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).2 huR
  have hf : ⌊Real.sqrt (x : ℝ)⌋ = (k : ℤ) := Int.floor_eq_iff.2 (by
    push_cast
    exact ⟨hsl.le, hsu⟩)
  have hc : ⌈Real.sqrt (x : ℝ)⌉ = (k : ℤ) + 1 := Int.ceil_eq_iff.2 (by
    push_cast
    rw [add_sub_cancel_right]
    exact ⟨hsl, hsu.le⟩)
  simp [f, hf, hc]

private def value (k a b : ℕ) : ℚ :=
  (k : ℚ) ^ 2 * (1 + (a : ℚ) / b)

private theorem value_lower {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    (k : ℚ) ^ 2 < value k a b := by
  have hd : (0 : ℚ) < (a : ℚ) / b := by positivity
  simpa [value] using
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right (1 : ℚ) hd)
      (by positivity : (0 : ℚ) < (k : ℚ) ^ 2))

private theorem next_upper {k a b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (h : k * a < b) : value (k + 1) a b < (((k + 1 : ℕ) : ℚ) + 1) ^ 2 := by
  have hkQ : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have kp : (0 : ℚ) < k := by positivity
  have bp : (0 : ℚ) < b := by positivity
  have hQ : (k : ℚ) * a < b := by exact_mod_cast h
  have hd : (a : ℚ) / b < 1 / k := by
    apply (div_lt_div_iff₀ bp kp).2
    linarith
  have hbound : ((k : ℚ) + 1) ^ 2 * (1 + 1 / (k : ℚ)) < ((k : ℚ) + 2) ^ 2 := by
    rw [show (1 : ℚ) + 1 / k = ((k : ℚ) + 1) / k by field_simp,
      ← mul_div_assoc, div_lt_iff₀ kp]
    nlinarith [sq_nonneg (k : ℚ)]
  simp only [value, Nat.cast_add, Nat.cast_one]
  rw [add_assoc, one_add_one_eq_two]
  exact (mul_lt_mul_of_pos_left (add_lt_add_right hd 1)
    (by positivity : (0 : ℚ) < ((k : ℚ) + 1) ^ 2)).trans hbound

-- Each transition takes one or two iterations. The new excess satisfies
-- the strict bound needed for descent at the following transition.
private theorem advance {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hu : value k a b < ((k : ℚ) + 1) ^ 2) :
    Reaches (value k a b) ∨
      ∃ j c d : ℕ, f^[j] (value k a b) = value (k + 1) c d ∧
        0 < c ∧ 0 < d ∧ k * c < d ∧
        ((c = a ∧ d = b) ∨ c = k * a - b) := by
  have kp : (0 : ℚ) < k := by positivity
  have bp : (0 : ℚ) < b := by positivity
  have ap : (0 : ℚ) < a := by positivity
  let K : ℚ := k
  have Kp : 0 < K := kp
  have Ks : 0 < K + 1 := by positivity
  have hs : f (value k a b) = K * (K + 1) * (1 + (a : ℚ) / b) := by
    rw [step hk (value_lower hk ha hb) hu]
    change K ^ 2 * (1 + (a : ℚ) / b) * (K + 1) / K = _
    field_simp
  rcases lt_trichotomy (k * a) b with hlt | heq | hgt
  · have hQ : K * a < b := by dsimp [K]; exact_mod_cast hlt
    have hd : K * ((a : ℚ) / b) < 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ bp, one_mul]
      exact hQ
    have hyL : K ^ 2 < f (value k a b) := by
      rw [hs]
      nlinarith [mul_pos Kp Ks, mul_pos (mul_pos Kp Ks) (div_pos ap bp)]
    have hyU : f (value k a b) < (K + 1) ^ 2 := by
      rw [hs]
      nlinarith [mul_pos Ks (sub_pos.mpr hd)]
    right
    refine ⟨2, a, b, ?_, ha, hb, hlt, Or.inl ⟨rfl, rfl⟩⟩
    change f (f (value k a b)) = _
    rw [step hk hyL hyU, hs]
    change K * (K + 1) * (1 + (a : ℚ) / b) * (K + 1) / K =
      ((k + 1 : ℕ) : ℚ) ^ 2 * (1 + (a : ℚ) / b)
    push_cast
    change K * (K + 1) * (1 + (a : ℚ) / b) * (K + 1) / K =
      (K + 1) ^ 2 * (1 + (a : ℚ) / b)
    field_simp
  · have hQ : K * a = b := by dsimp [K]; exact_mod_cast heq
    have hd : K * ((a : ℚ) / b) = 1 := by rw [← mul_div_assoc, hQ, div_self bp.ne']
    left
    refine ⟨1, k + 1, ?_⟩
    change f (value k a b) = _
    rw [hs, Nat.cast_add, Nat.cast_one]
    change K * (K + 1) * (1 + (a : ℚ) / b) = (K + 1) ^ 2
    linear_combination (K + 1) * hd
  · let c := k * a - b
    let d := b * (k + 1)
    have hc : 0 < c := Nat.sub_pos_of_lt hgt
    have hd : 0 < d := Nat.mul_pos hb (by omega)
    have hcQ : (c : ℚ) = K * a - b := by
      dsimp [c, K]
      rw [Nat.cast_sub hgt.le, Nat.cast_mul]
    have hdQ : (d : ℚ) = (b : ℚ) * (K + 1) := by simp [d, K]
    have hy : f (value k a b) = value (k + 1) c d := by
      rw [hs]
      simp only [value, Nat.cast_add, Nat.cast_one, hcQ, hdQ]
      change K * (K + 1) * (1 + (a : ℚ) / b) =
        (K + 1) ^ 2 * (1 + (K * a - b) / ((b : ℚ) * (K + 1)))
      field_simp
      ring
    have hu' : K ^ 2 * (1 + (a : ℚ) / b) < (K + 1) ^ 2 := hu
    have hu'' : K ^ 2 * (a : ℚ) < (b : ℚ) * (2 * K + 1) := by
      have h := mul_lt_mul_of_pos_right hu' bp
      have he : (a : ℚ) / b * b = a := div_mul_cancel₀ _ bp.ne'
      linear_combination h - K ^ 2 * he
    have hcd : k * c < d := by
      have h : K * c < (d : ℚ) := by
        rw [hcQ, hdQ]
        linarith only [hu'']
      dsimp [K] at h
      exact_mod_cast h
    exact Or.inr ⟨1, c, d, hy, hc, hd, hcd, Or.inr rfl⟩

private theorem finish (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (_hi : (k - 1) * a < b) (hu : value k a b < ((k : ℚ) + 1) ^ 2) :
    Reaches (value k a b) := by
  rcases advance hk ha hb hu with h | ⟨j, c, d, hj, hc, hd, hcd, hstep⟩
  · exact h
  · have hnext := next_upper hk hd hcd
    have hinext : (k + 1 - 1) * c < d := by simpa using hcd
    have hknext : 0 < k + 1 := by omega
    apply Reaches.prepend (j := j)
    rw [hj]
    exact finish (k + 1) c d hknext hc hd hinext hnext
termination_by (a, b - k * a)
decreasing_by
  rcases hstep with ⟨rfl, rfl⟩ | he
  · apply Prod.Lex.right
    rw [Nat.add_mul]
    simp only [one_mul]
    omega
  · apply Prod.Lex.left
    rw [he]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.succ_sub_one, Nat.succ_mul] at _hi ⊢
    omega

theorem solution : ∀ n : ℕ, 1 ≤ n → Reaches (n : ℚ) := by
  intro n hn
  let k := n.sqrt
  have hk : 0 < k := Nat.sqrt_pos.2 hn
  have hl : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hu : n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' n
  by_cases he : n = k ^ 2
  · exact ⟨0, k, by simpa using (show (n : ℚ) = (k : ℚ) ^ 2 by exact_mod_cast he)⟩
  let a := n - k ^ 2
  let b := k ^ 2
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; positivity
  have hbQ : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
  have hval : value k a b = (n : ℚ) := by
    simp only [value, a, b, Nat.cast_sub hl, Nat.cast_pow]
    field_simp
    ring
  have huv : value k a b < ((k : ℚ) + 1) ^ 2 := by rw [hval]; exact_mod_cast hu
  rw [← hval]
  rcases advance hk ha hb huv with h | ⟨j, c, d, hj, hc, hd, hcd, _⟩
  · exact h
  · apply Reaches.prepend (j := j)
    rw [hj]
    exact finish (k + 1) c d (by omega) hc hd (by simpa using hcd) (next_upper hk hd hcd)

end OMA.P_oeis_a156344

theorem OMA.solution : type_of% @OMA.S_oeis_a156344.main :=
  OMA.P_oeis_a156344.solution
