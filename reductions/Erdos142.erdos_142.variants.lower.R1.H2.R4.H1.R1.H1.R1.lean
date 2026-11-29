import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1

/-!
Iterating the translate average leaves at most p times the q-th power of the
uncovered fraction. At density above the inverse cube of the logarithm, taking
q to be the ceiling of the fourth power of the logarithm leaves fewer than one
residue uncovered. Color each integer by a translate covering its residue.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1

open Filter

/-- Averaging over one translate removes at least the ambient density of E from U. -/
def H1 : Prop :=
  ∀ p : ℕ, 0 < p → ∀ E U : Finset (ZMod p), ∃ t : ZMod p,
    ((U.filter (fun x => x + t ∉ E)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (E.card : ℝ) / p)

/-- Four-term van der Waerden on an interval with a growing palette. The
quasipolynomial bound for fixed length in Quasipolynomial Bounds for Arithmetic
Progressions, equation (1.3), suffices at this palette size. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → Fin ⌈Real.log (N : ℝ) ^ 4⌉₊,
    ∃ a d : ℕ, 0 < d ∧ a + 3 * d < N ∧ ∀ i < 4, c (a + i * d) = c a

lemma iterated_cover (h : H1) {p : ℕ} (hp : 0 < p) (E : Finset (ZMod p))
    (hρ : 0 ≤ 1 - (E.card : ℝ) / p) (q : ℕ) (U : Finset (ZMod p)) :
    ∃ s : Fin q → ZMod p, ∃ V : Finset (ZMod p),
      (V.card : ℝ) ≤ U.card * (1 - (E.card : ℝ) / p) ^ q ∧
      ∀ x ∈ U, x ∉ V → ∃ j, x + s j ∈ E := by
  classical
  induction q generalizing U with
  | zero =>
    exact ⟨Fin.elim0, U, by simp, fun _ hx hn => (hn hx).elim⟩
  | succ q ih =>
    obtain ⟨t, ht⟩ := h p hp E U
    let W := U.filter (fun x => x + t ∉ E)
    obtain ⟨s, V, hV, hcovered⟩ := ih W
    refine ⟨Fin.cons t s, V, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ W.card * (1 - (E.card : ℝ) / p) ^ q := hV
        _ ≤ (U.card * (1 - (E.card : ℝ) / p)) * (1 - (E.card : ℝ) / p) ^ q :=
          mul_le_mul_of_nonneg_right ht (pow_nonneg hρ _)
        _ = _ := by ring
    · intro x hx hn
      by_cases hxt : x + t ∈ E
      · exact ⟨0, by simpa using hxt⟩
      · obtain ⟨j, hj⟩ := hcovered x (Finset.mem_filter.mpr ⟨hx, hxt⟩) hn
        exact ⟨j.succ, by simpa using hj⟩

lemma uncovered_lt_one {P δ : ℝ} {q : ℕ} (hP : 0 < P) (hδ : 0 ≤ 1 - δ)
    (hq : Real.log P < (q : ℝ) * δ) : P * (1 - δ) ^ q < 1 := by
  have hbase : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  calc
    P * (1 - δ) ^ q ≤ P * Real.exp (-δ) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hbase q) hP.le
    _ = Real.exp (Real.log P + (q : ℝ) * (-δ)) := by
      rw [Real.exp_add, Real.exp_log hP, Real.exp_nat_mul]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1.H1 := by
  classical
  intro havg hramsey
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hramsey] with p hmono
  intro hp E hfree
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hP : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  let q := ⌈Real.log (p : ℝ) ^ 4⌉₊
  let δ := (E.card : ℝ) / p
  have hδ : 0 ≤ 1 - δ := by
    have hcard : E.card ≤ p := by simpa using Finset.card_le_univ E
    exact sub_nonneg.mpr ((div_le_one hP).mpr (by exact_mod_cast hcard))
  rw [one_mul]
  by_contra! hlarge
  have hmass := (div_lt_iff₀ (pow_pos hL 3)).mp hlarge
  have hq : Real.log (p : ℝ) < (q : ℝ) * δ := by
    calc
      Real.log (p : ℝ) < Real.log (p : ℝ) ^ 4 * (E.card : ℝ) / p := by
        apply (lt_div_iff₀ hP).mpr
        nlinarith only [mul_lt_mul_of_pos_left hmass hL]
      _ = Real.log (p : ℝ) ^ 4 * δ := by dsimp [δ]; ring
      _ ≤ (q : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by dsimp [δ]; positivity)
  obtain ⟨s, V, hV, hcovered⟩ := iterated_cover havg hp.pos E hδ q Finset.univ
  have hVlt : (V.card : ℝ) < 1 := by
    apply lt_of_le_of_lt hV
    simpa [δ] using uncovered_lt_one hP hδ hq
  have hcard : V.card < 1 := by exact_mod_cast hVlt
  have hVempty : V = ∅ := Finset.card_eq_zero.mp (by omega)
  have hcover (x : ℕ) : ∃ j : Fin q, (x : ZMod p) + s j ∈ E :=
    hcovered x (Finset.mem_univ _) (by simp [hVempty])
  choose c hc using hcover
  obtain ⟨a, d, hd, hend, hcolor⟩ := hmono c
  have hdne : (d : ZMod p) ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp hz)
    omega
  apply hfree
  refine ⟨(a : ZMod p) + s (c a), (d : ZMod p), hdne, ?_⟩
  intro i hi
  have hx := hc (a + i * d)
  rw [hcolor i hi, Nat.cast_add, Nat.cast_mul] at hx
  simpa [add_right_comm] using hx

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1
