import OMAStatements.S_mo_351148

-- Proof for MathOverflow 351148: d·j! ≤ S d j ≤ d·j! + B_d·(j-1)! by induction on d, via
-- the recursion S (d+1) j = Σ_a a!·S d (j-a) and a!·b! ≤ 2·(a+b-2)! for a, b ≥ 2.

namespace OMA.P351148
open Filter Topology OMA.S_mo_351148 Finset

theorem S_zero_right (d : ℕ) : S d 0 = 1 := by
  simp [S, Finset.Nat.antidiagonalTuple_zero_right]

theorem S_one (j : ℕ) : S 1 j = j.factorial := by
  simp [S]

theorem S_succ (d j : ℕ) :
    S (d + 1) j = ∑ a ∈ Finset.range (j + 1), a.factorial * S d (j - a) := by
  unfold S
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun α _ => (⟨α 0, Fin.tail α⟩ : Σ _ : ℕ, (Fin d → ℕ)))
    (fun x _ => (Fin.cons x.1 x.2 : Fin (d + 1) → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hα
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
    simp only [Fin.tail]
    omega
  · rintro ⟨a, β⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro α _
    simp
  · rintro ⟨a, β⟩ _
    simp
  · intro α _
    rw [Fin.prod_univ_succ]
    rfl

theorem fact_two (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a.factorial * b.factorial ≤ 2 * (a + b - 2).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ a ha ih =>
    rw [Nat.factorial_succ]
    have h1 : a + 1 + b - 2 = (a + b - 2) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    calc (a + 1) * a.factorial * b.factorial = (a + 1) * (a.factorial * b.factorial) := by ring
      _ ≤ (a + 1) * (2 * (a + b - 2).factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + b - 2 + 1) * (2 * (a + b - 2).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((a + b - 2 + 1) * (a + b - 2).factorial) := by ring

theorem mid_sum (j : ℕ) (hj : 1 ≤ j) :
    ∑ a ∈ Finset.Ico 1 j, a.factorial * (j - a).factorial ≤ 4 * (j - 1).factorial := by
  rcases Nat.lt_or_ge j 3 with h | h
  · interval_cases j <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    have hs : Finset.Ico 1 (k + 3) = insert 1 (insert (k + 2) (Finset.Ico 2 (k + 2))) := by
      ext x; simp; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hmid : ∑ a ∈ Finset.Ico 2 (k + 2), a.factorial * (k + 3 - a).factorial
        ≤ k * (2 * (k + 1).factorial) := by
      have := Finset.sum_le_card_nsmul (Finset.Ico 2 (k + 2))
        (fun a => a.factorial * (k + 3 - a).factorial) (2 * (k + 1).factorial) (by
          intro a ha
          simp only [Finset.mem_Ico] at ha
          have := fact_two a (k + 3 - a) ha.1 (by omega)
          have h2 : a + (k + 3 - a) - 2 = k + 1 := by omega
          rw [h2] at this
          exact this)
      simpa using this
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 3 - (k + 2) = 1 := by omega
    rw [e1, e2]
    simp only [Nat.factorial_one, mul_one, one_mul]
    have h3 : k * (2 * (k + 1).factorial) = 2 * (k * (k + 1).factorial) := by ring
    have hk : k * (k + 1).factorial ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ (k + 1)]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- Two-sided bound by induction on `d`. -/
theorem bounds (d : ℕ) (hd : 1 ≤ d) : ∃ B : ℕ, ∀ j, 1 ≤ j →
    d * j.factorial ≤ S d j ∧ S d j ≤ d * j.factorial + B * (j - 1).factorial := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨0, fun j _ => by simp [S_one]⟩
  | succ d hd ih =>
    obtain ⟨B, hB⟩ := ih
    -- uniform bound S d b ≤ K * b!
    have hK : ∀ b, S d b ≤ (d + B) * b.factorial := by
      intro b
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [S_zero_right]; simp; omega
      · have := (hB b hb).2
        have : (b - 1).factorial ≤ b.factorial := Nat.factorial_le (by omega)
        nlinarith
    refine ⟨B + 4 * (d + B), fun j hj => ?_⟩
    rw [S_succ]
    have hs : Finset.range (j + 1) = insert 0 (insert j (Finset.Ico 1 j)) := by
      ext x; simp; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [Nat.factorial_zero, one_mul, Nat.sub_zero, Nat.sub_self, S_zero_right, mul_one]
    obtain ⟨hl, hu⟩ := hB j hj
    have hmid : ∑ a ∈ Finset.Ico 1 j, a.factorial * S d (j - a)
        ≤ (d + B) * (4 * (j - 1).factorial) := by
      calc ∑ a ∈ Finset.Ico 1 j, a.factorial * S d (j - a)
          ≤ ∑ a ∈ Finset.Ico 1 j, (d + B) * (a.factorial * (j - a).factorial) := by
            apply Finset.sum_le_sum
            intro a _
            have := hK (j - a)
            calc a.factorial * S d (j - a) ≤ a.factorial * ((d + B) * (j - a).factorial) :=
                  Nat.mul_le_mul_left _ this
              _ = (d + B) * (a.factorial * (j - a).factorial) := by ring
        _ = (d + B) * ∑ a ∈ Finset.Ico 1 j, a.factorial * (j - a).factorial := by
            rw [Finset.mul_sum]
        _ ≤ (d + B) * (4 * (j - 1).factorial) := Nat.mul_le_mul_left _ (mid_sum j hj)
    have e1 : (d + 1) * j.factorial = d * j.factorial + j.factorial := by ring
    have e2 : (B + 4 * (d + B)) * (j - 1).factorial
        = B * (j - 1).factorial + (d + B) * (4 * (j - 1).factorial) := by ring
    rw [e1, e2]
    constructor
    · omega
    · omega

end OMA.P351148

open Filter Topology OMA.S_mo_351148 in
theorem OMA.solution : type_of% @OMA.S_mo_351148.main := by
  intro d hd
  obtain ⟨B, hB⟩ := OMA.P351148.bounds d hd
  have hup : Tendsto (fun j : ℕ => (d : ℝ) + (B : ℝ) / (j : ℝ)) atTop (𝓝 (d : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [le_div_iff₀ hf]
    exact_mod_cast (hB j hj).1
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hfj : (j.factorial : ℝ) = j * ((j - 1).factorial : ℕ) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub hj]
      simp
    rw [div_le_iff₀ hf, add_mul, div_mul_eq_mul_div, hfj, mul_div_assoc,
      mul_div_cancel_left₀ _ hj'.ne', ← hfj]
    exact_mod_cast (hB j hj).2

