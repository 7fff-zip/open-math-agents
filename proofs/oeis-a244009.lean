import OMAStatements.S_oeis_a244009

namespace OMA.P_oeis_a244009
open OMA.S_oeis_a244009 Filter Topology

noncomputable def c (n : ℕ) : ℝ := 1 / ((n : ℝ) * ((n : ℝ) + 1) * 2 ^ n)

noncomputable def s (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, c (1 + j)

theorem hq3 (n : ℕ) : q (n + 3) = pb (n + 2) * q (n + 2) + pa (n + 2) * q (n + 1) := rfl
theorem hp3 (n : ℕ) : p (n + 3) = pb (n + 2) * p (n + 2) + pa (n + 2) * p (n + 1) := rfl

theorem hpa (n : ℕ) : (pa (n + 2) : ℝ) = -2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
  simp only [pa, if_neg (show n + 2 ≠ 1 by omega)]; push_cast; ring

theorem hpb (n : ℕ) : (pb (n + 2) : ℝ) = 3 * (n : ℝ) + 7 := by
  simp only [pb]; push_cast; ring

def QP (n : ℕ) : Prop :=
  (q (n + 1) : ℝ) = 2 ^ n * ((n + 1).factorial : ℝ) ∧
    (p (n + 1) : ℝ) = 2 ^ n * ((n + 1).factorial : ℝ) * s n

theorem qp_all (n : ℕ) : QP n ∧ QP (n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [q]
    · simp [p, s]
    · simp [q, pa, pb]; norm_num
    · simp [p, q, pa, pb, s, c, Nat.factorial]; norm_num
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_, ?_⟩
    · rw [show n + 1 + 1 + 1 = n + 3 from rfl, hq3]
      push_cast
      rw [hpa, hpb, show n + 2 = n + 1 + 1 from rfl, h3, h1]
      rw [Nat.factorial_succ (n + 1 + 1), Nat.factorial_succ (n + 1)]
      push_cast; ring
    · rw [show n + 1 + 1 + 1 = n + 3 from rfl, hp3]
      push_cast
      rw [hpa, hpb, show n + 2 = n + 1 + 1 from rfl, h4, h2]
      have e1 : s (n + 1 + 1) = s n + c (1 + n) + c (1 + (n + 1)) := by
        simp only [s, Finset.sum_range_succ]
      have e2 : s (n + 1) = s n + c (1 + n) := by simp only [s, Finset.sum_range_succ]
      rw [e1, e2, Nat.factorial_succ (n + 1 + 1), Nat.factorial_succ (n + 1)]
      unfold c
      push_cast
      have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      rw [Nat.factorial_succ n]
      push_cast
      field_simp
      ring

theorem hasSum_c : HasSum (fun j : ℕ => c (1 + j)) (1 - Real.log 2) := by
  have ha := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num [abs_of_pos])
  have hl : -Real.log (1 - 1 / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hl] at ha
  have hs := (hasSum_nat_add_iff' 1).mpr ha
  simp only [Finset.sum_range_one] at hs
  have hd := ha.sub (hs.mul_left 2)
  have hf : ∀ j : ℕ, c (1 + j) = (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) -
      2 * ((1 / 2) ^ (j + 1 + 1) / (((j + 1 : ℕ) : ℝ) + 1)) := by
    intro j; unfold c; push_cast; simp only [div_pow, one_pow]; field_simp; ring
  convert hd using 1
  · rfl
  · funext j; exact hf j
  · norm_num; ring

end OMA.P_oeis_a244009

open OMA.S_oeis_a244009 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244009.main := by
  have h := OMA.P_oeis_a244009.hasSum_c.tendsto_sum_nat
  refine h.congr ?_
  intro N
  obtain ⟨⟨h1, h2⟩, -⟩ := OMA.P_oeis_a244009.qp_all N
  rw [h1, h2]
  have : (0 : ℝ) < 2 ^ N * ((N + 1).factorial : ℝ) := by
    have := Nat.factorial_pos (N + 1); positivity
  field_simp
  rfl

-- The statement statements/oeis-a244009.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
