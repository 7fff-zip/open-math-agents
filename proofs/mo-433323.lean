import OMAStatements.S_mo_433323

open Finset Function OMA.S_mo_433323

private noncomputable def c : ℝ := Real.cos (Real.pi / 8)
private noncomputable def s : ℝ := Real.cos (3 * Real.pi / 8)
private noncomputable def u : ℝ := Real.cos (Real.pi / 4)

private noncomputable def cosTable : Fin 16 → ℝ :=
  ![1, c, u, s, 0, -s, -u, -c, -1, -c, -u, -s, 0, s, u, c]

private lemma cos_table (i : Fin 16) :
    Real.cos ((i.val : ℝ) * (Real.pi / 8)) = cosTable i := by
  fin_cases i
  · simp [cosTable]
  · simp [cosTable, c]
  · change Real.cos ((2 : ℝ) * (Real.pi / 8)) = u
    rw [show (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 by ring]
    rfl
  · change Real.cos ((3 : ℝ) * (Real.pi / 8)) = s
    rw [show (3 : ℝ) * (Real.pi / 8) = 3 * Real.pi / 8 by ring]
    rfl
  · change Real.cos ((4 : ℝ) * (Real.pi / 8)) = 0
    rw [show (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 by ring]
    exact Real.cos_pi_div_two
  · change Real.cos ((5 : ℝ) * (Real.pi / 8)) = -s
    rw [show (5 : ℝ) * (Real.pi / 8) = Real.pi - (3 * Real.pi / 8) by ring]
    exact Real.cos_pi_sub _
  · change Real.cos ((6 : ℝ) * (Real.pi / 8)) = -u
    rw [show (6 : ℝ) * (Real.pi / 8) = Real.pi - (Real.pi / 4) by ring]
    exact Real.cos_pi_sub _
  · change Real.cos ((7 : ℝ) * (Real.pi / 8)) = -c
    rw [show (7 : ℝ) * (Real.pi / 8) = Real.pi - (Real.pi / 8) by ring]
    exact Real.cos_pi_sub _
  · change Real.cos ((8 : ℝ) * (Real.pi / 8)) = -1
    rw [show (8 : ℝ) * (Real.pi / 8) = Real.pi by ring]
    exact Real.cos_pi
  · change Real.cos ((9 : ℝ) * (Real.pi / 8)) = -c
    rw [show (9 : ℝ) * (Real.pi / 8) = Real.pi / 8 + Real.pi by ring]
    exact Real.cos_add_pi _
  · change Real.cos ((10 : ℝ) * (Real.pi / 8)) = -u
    rw [show (10 : ℝ) * (Real.pi / 8) = Real.pi / 4 + Real.pi by ring]
    exact Real.cos_add_pi _
  · change Real.cos ((11 : ℝ) * (Real.pi / 8)) = -s
    rw [show (11 : ℝ) * (Real.pi / 8) = 3 * Real.pi / 8 + Real.pi by ring]
    exact Real.cos_add_pi _
  · change Real.cos ((12 : ℝ) * (Real.pi / 8)) = 0
    rw [show (12 : ℝ) * (Real.pi / 8) = Real.pi / 2 + Real.pi by ring]
    rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · change Real.cos ((13 : ℝ) * (Real.pi / 8)) = s
    rw [show (13 : ℝ) * (Real.pi / 8) = 2 * Real.pi - (3 * Real.pi / 8) by ring]
    exact Real.cos_two_pi_sub _
  · change Real.cos ((14 : ℝ) * (Real.pi / 8)) = u
    rw [show (14 : ℝ) * (Real.pi / 8) = 2 * Real.pi - (Real.pi / 4) by ring]
    exact Real.cos_two_pi_sub _
  · change Real.cos ((15 : ℝ) * (Real.pi / 8)) = c
    rw [show (15 : ℝ) * (Real.pi / 8) = 2 * Real.pi - (Real.pi / 8) by ring]
    exact Real.cos_two_pi_sub _

private lemma cos_prod (i j : ℕ) :
    Real.cos (2 * (i : ℝ) * (j : ℝ) * Real.pi / 16) =
      cosTable ⟨i * j % 16, Nat.mod_lt _ (by decide)⟩ := by
  have h : (i : ℝ) * (j : ℝ) =
      ((i * j % 16 : ℕ) : ℝ) + 16 * ((i * j / 16 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (i * j) 16).symm
  have he : 2 * (i : ℝ) * (j : ℝ) * Real.pi / 16 =
      ((i * j % 16 : ℕ) : ℝ) * (Real.pi / 8) +
      ((i * j / 16 : ℕ) : ℝ) * (2 * Real.pi) := by
    linear_combination Real.pi / 8 * h
  rw [he, Real.cos_add_nat_mul_two_pi]
  exact cos_table ⟨i * j % 16, Nat.mod_lt _ (by decide)⟩

private lemma entry16 (i j : Fin 16) :
    entry i j = (1 / 2 : ℝ) * cosTable ⟨i.val * j.val % 16, Nat.mod_lt _ (by decide)⟩ +
      if i.val = 0 ∧ j.val = 0 then 2
      else if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i = j ∨ i.val + j.val = 16) then 1
      else 0 := by
  unfold entry
  have hn : ((16 : ℕ) : ℝ) = 16 := by norm_num
  have hroot : Real.sqrt (16 : ℝ) = 4 := by norm_num
  rw [hn, hroot, cos_prod]
  ring

private def chosen (j : Fin 4) : Fin 16 :=
  ⟨4 * j.val + 1, by have := j.isLt; omega⟩

private noncomputable def weights : Fin 4 → ℝ := ![s, 1 + c, -s, -(1 + c)]

private lemma unit_circle : c^2 + s^2 = 1 := by
  have hs : s = Real.sin (Real.pi / 8) := by
    unfold s
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring,
      Real.cos_pi_div_two_sub]
  simpa [c, hs] using Real.cos_sq_add_sin_sq (Real.pi / 8)

private lemma c_pos : 0 < c := by
  apply Real.cos_pos_of_mem_Ioo
  have := Real.pi_pos
  constructor <;> linarith

private lemma s_pos : 0 < s := by
  apply Real.cos_pos_of_mem_Ioo
  have := Real.pi_pos
  constructor <;> linarith

private lemma s_lt_c : s < c := by
  apply Real.strictAntiOn_cos <;> have := Real.pi_pos
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

private lemma vector_relation (k : Fin 16) :
    (∑ j : Fin 4, weights j * entry k (chosen j)) = 0 := by
  rw [Fin.sum_univ_four]
  change s * entry k (chosen 0) + (1 + c) * entry k (chosen 1) +
    (-s) * entry k (chosen 2) + (-(1 + c)) * entry k (chosen 3) = 0
  simp only [entry16]
  fin_cases k <;>
    norm_num [chosen, cosTable, Fin.isValue] <;>
    nlinarith [unit_circle]

private lemma first_row (j : Fin 4) :
    entry 1 (chosen j) = (![1 + c / 2, -s / 2, -c / 2, s / 2] : Fin 4 → ℝ) j := by
  rw [entry16]
  fin_cases j <;>
    norm_num [chosen, cosTable, show (1 : Fin 16).val = 1 by decide] <;> ring

private lemma vectors_distinct :
    Injective (fun j : Fin 4 => fun i : Fin 16 => (entry i (chosen j) : ℂ)) := by
  intro j l he
  have hrow := congrArg (fun v : Fin 16 → ℂ => (v 1).re) he
  change (↑(entry 1 (chosen j)) : ℂ).re = (↑(entry 1 (chosen l)) : ℂ).re at hrow
  simp only [Complex.ofReal_re, first_row] at hrow
  fin_cases j <;> fin_cases l
  · rfl
  · change 1 + c / 2 = -s / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change 1 + c / 2 = -c / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change 1 + c / 2 = s / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change -s / 2 = 1 + c / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · rfl
  · change -s / 2 = -c / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change -s / 2 = s / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change -c / 2 = 1 + c / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change -c / 2 = -s / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · rfl
  · change -c / 2 = s / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change s / 2 = 1 + c / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change s / 2 = -s / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · change s / 2 = -c / 2 at hrow
    linarith [c_pos, s_pos, s_lt_c]
  · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433323.main) := by
  intro h
  have hf : ¬ LinearIndepOn ℂ id (candidateColumns 16) := by
    intro hl
    let indices : Fin 4 → candidateColumns 16 := fun j =>
      ⟨fun i => (entry i (chosen j) : ℂ), ⟨⟨chosen j, by simp [chosen]⟩, rfl⟩⟩
    have hi : Injective indices := fun _ _ he => vectors_distinct (congrArg Subtype.val he)
    have hl' : LinearIndependent ℂ (fun j : Fin 4 => fun i : Fin 16 =>
        (entry i (chosen j) : ℂ)) := hl.comp indices hi
    have relation : (∑ j : Fin 4, (weights j : ℂ) •
        (fun i : Fin 16 => (entry i (chosen j) : ℂ))) = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
      exact vector_relation i
    have hzero := Fintype.linearIndependent_iff.mp hl' _ relation (1 : Fin 4)
    have hre := congrArg Complex.re hzero
    simp [weights] at hre
    linarith [c_pos]
  exact hf (by simpa using h 4)
