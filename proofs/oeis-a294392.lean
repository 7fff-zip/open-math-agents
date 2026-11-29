import OMAStatements.S_oeis_a294392

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_a294392_Proof

open OMA.S_oeis_a294392
open scoped BigOperators
open Filter Topology

/-! ### Section 1: Basic properties of `oddDivs`, `seq`, `a`, and the combinatorial sum `Bcomb` -/

lemma oddDivs_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ oddDivs k := by
  unfold oddDivs
  have h1 : 1 ∈ (Nat.divisors k).filter Odd := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd k, by omega⟩, odd_one⟩
  exact Finset.one_le_card.mpr ⟨1, h1⟩

lemma oddDivs_le_self (k : ℕ) : oddDivs k ≤ k := by
  unfold oddDivs
  have hsub : (Nat.divisors k).filter Odd ⊆ Finset.Icc 1 k := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
    exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1⟩
  calc ((Nat.divisors k).filter Odd).card
      ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
    _ = k := by simp

lemma seq_length (n : ℕ) : (OMA.S_oeis_a294392.seq n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [OMA.S_oeis_a294392.seq, ih]

lemma seq_getD_eq_a {m n : ℕ} (h : m ≤ n) : (OMA.S_oeis_a294392.seq n).getD m 0 = a m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hlen : m < (OMA.S_oeis_a294392.seq k).length := by rw [seq_length]; omega
      simp only [OMA.S_oeis_a294392.seq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hle

lemma a_zero : a 0 = 1 := rfl

lemma a_succ (m : ℕ) :
    a (m + 1) = ∑ i ∈ Finset.range (m + 1),
      m.descFactorial i * ((i + 1) * oddDivs (i + 1)) * a (m - i) := by
  have hlen : (OMA.S_oeis_a294392.seq m).length = m + 1 := seq_length m
  conv_lhs =>
    unfold a
    simp only [OMA.S_oeis_a294392.seq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
  refine Finset.sum_congr rfl fun i _ => ?_
  have him : m - i ≤ m := Nat.sub_le m i
  rw [← List.getD_eq_getElem?_getD, seq_getD_eq_a him]

lemma factorial_sub_mul_descFactorial {m i : ℕ} (hi : i ≤ m) :
    (m - i).factorial * m.descFactorial i = m.factorial := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ m := by omega
    rw [Nat.descFactorial_succ]
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    calc (m - (k + 1)).factorial * ((m - k) * m.descFactorial k)
        = ((m - (k + 1) + 1) * (m - (k + 1)).factorial) * m.descFactorial k := by
          rw [← hsub]; ring
      _ = (m - k).factorial * m.descFactorial k := by rw [← Nat.factorial_succ, ← hsub]
      _ = m.factorial := ih hk

noncomputable def B (n : ℕ) : ℝ := (a n : ℝ) / (n.factorial : ℝ)

lemma B_zero : B 0 = 1 := by simp [B, a_zero]

lemma B_recurrence (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * B (m + 1) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * (oddDivs k : ℝ) * B (m + 1 - k) := by
  unfold B
  rw [a_succ]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.factorial_succ]
  push_cast
  rw [mul_div_assoc', mul_div_mul_left _ _ hm1]
  rw [Finset.sum_div]
  have hsum : ∑ i ∈ Finset.range (m + 1),
      ((m.descFactorial i : ℝ) * (((i : ℝ) + 1) * (oddDivs (i + 1) : ℝ)) * (a (m - i) : ℝ)) /
        (m.factorial : ℝ) =
      ∑ i ∈ Finset.range (m + 1),
        (((i + 1 : ℕ) : ℝ) * (oddDivs (i + 1) : ℝ) * ((a (m - i) : ℝ) / ((m - i).factorial : ℝ))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac : ((m - i).factorial : ℝ) * (m.descFactorial i : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast factorial_sub_mul_descFactorial him
    have hsubf : ((m - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdesc : (m.descFactorial i : ℝ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac; exact hmf hfac.symm
    rw [← hfac]
    push_cast
    field_simp
  rw [hsum]
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    have : m + 1 - (i + 1) = m - i := by omega
    rw [this]

/-- Sum of `∏ oddDivs (v i)` over `r`-tuples `v` of positive integers summing to `n`. -/
def compSum (n r : ℕ) : ℝ :=
  ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
    (fun v => ∑ i, v i = n), ∏ i : Fin r, (oddDivs (v i) : ℝ)

noncomputable def Bcomb (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1), (r.factorial : ℝ)⁻¹ * compSum n r

lemma compSum_nonneg (n r : ℕ) : 0 ≤ compSum n r :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma compSum_zero_zero : compSum 0 0 = 1 := by
  unfold compSum
  have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 0)).filter
      (fun v => ∑ i, v i = 0)) = {Fin.elim0} := by
    ext v
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact Fin.elim0 i
    · intro hv; subst hv; exact ⟨fun i => Fin.elim0 i, by simp⟩
  rw [hcard, Finset.sum_singleton]
  simp

lemma compSum_succ_zero (m : ℕ) : compSum (m + 1) 0 = 0 := by
  unfold compSum
  have hempty : ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 (m + 1))).filter
      (fun v => ∑ i, v i = m + 1)) = ∅ := by
    ext v; simp
  rw [hempty, Finset.sum_empty]

lemma compSum_eq_zero_of_lt {n r : ℕ} (h : n < r) : compSum n r = 0 := by
  unfold compSum
  have hempty : ((Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
      (fun v => ∑ i, v i = n)) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]
    intro hv hsum
    have hge : r ≤ ∑ i : Fin r, v i := by
      calc r = ∑ _i : Fin r, 1 := by simp
        _ ≤ ∑ i : Fin r, v i := Finset.sum_le_sum fun i _ => (hv i).1
    omega
  rw [hempty, Finset.sum_empty]

lemma compSum_recurrence (m r : ℕ) :
    ((m + 1 : ℕ) : ℝ) * compSum (m + 1) (r + 1) =
      ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
        (k : ℝ) * (oddDivs k : ℝ) * compSum (m + 1 - k) r := by
  set S := (Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 (m + 1))).filter
    (fun v => ∑ i, v i = m + 1)
  have h1 : ((m + 1 : ℕ) : ℝ) * compSum (m + 1) (r + 1) =
      ∑ j : Fin (r + 1), ∑ v ∈ S, (v j : ℝ) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ) := by
    unfold compSum
    rw [Finset.mul_sum]
    calc ∑ v ∈ S, ((m + 1 : ℕ) : ℝ) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ)
        = ∑ v ∈ S, (∑ j : Fin (r + 1), (v j : ℝ)) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hsum : ∑ j : Fin (r + 1), v j = m + 1 := (Finset.mem_filter.mp hv).2
          rw [← Nat.cast_sum, hsum]
      _ = ∑ v ∈ S, ∑ j : Fin (r + 1), (v j : ℝ) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin (r + 1), ∑ v ∈ S, (v j : ℝ) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ) :=
          Finset.sum_comm
  have hsym : ∀ j : Fin (r + 1),
      ∑ v ∈ S, (v j : ℝ) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ) =
      ∑ v ∈ S, (v (Fin.last r) : ℝ) * ∏ i : Fin (r + 1), (oddDivs (v i) : ℝ) := by
    intro j
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap j (Fin.last r)
    refine Finset.sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
      refine ⟨fun i => hv.1 (σ i), ?_⟩
      simpa only [Function.comp_apply] using (Equiv.sum_comp σ v).trans hv.2
    · intro v₁ _ v₂ _ h
      ext i
      have := congr_fun h (σ.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
    · intro v hv
      refine ⟨v ∘ σ.symm, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
        refine ⟨fun i => hv.1 (σ.symm i), ?_⟩
        simpa only [Function.comp_apply] using (Equiv.sum_comp σ.symm v).trans hv.2
      · ext i; simp
    · intro v _
      have hlast : (v ∘ σ) (Fin.last r) = v j := by simp [σ]
      rw [hlast]
      congr 1
      exact (Equiv.prod_comp σ (fun i => (oddDivs (v i) : ℝ))).symm
  rw [h1]
  simp_rw [hsym, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  congr 1
  -- Split `v ∈ S` into `(k = v (Fin.last r), w = Fin.init v)`
  unfold compSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun v _ => ⟨v (Fin.last r), Fin.init v⟩) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hv
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset]
    have hsum := hv.2
    rw [Fin.sum_univ_castSucc] at hsum
    have hinit_sum : ∑ i : Fin r, Fin.init v i = m + 1 - v (Fin.last r) := by
      simp only [Fin.init]; omega
    refine ⟨hv.1 (Fin.last r), fun i => ⟨(hv.1 i.castSucc).1, ?_⟩, hinit_sum⟩
    have hle : Fin.init v i ≤ ∑ j : Fin r, Fin.init v j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro v₁ _ v₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact h.1
    · intro j
      exact congr_fun h.2 j
  · intro ⟨k, w⟩ hkw
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset] at hkw
    refine ⟨Fin.snoc w k, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]; exact hkw.1
        · intro j
          simp only [Fin.snoc_castSucc]
          exact ⟨(hkw.2.1 j).1, by have := (hkw.2.1 j).2; omega⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have := hkw.2.2
        have := hkw.1.2
        omega
    · simp [Fin.init_snoc]
  · intro v _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring

lemma Bcomb_zero : Bcomb 0 = 1 := by
  simp [Bcomb, compSum_zero_zero]

lemma Bcomb_recurrence (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Bcomb (m + 1) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * (oddDivs k : ℝ) * Bcomb (m + 1 - k) := by
  unfold Bcomb
  rw [Finset.sum_range_succ', compSum_succ_zero, mul_zero, add_zero, Finset.mul_sum]
  have hstep : ∑ r ∈ Finset.range (m + 1),
      ((m + 1 : ℕ) : ℝ) * (((r + 1).factorial : ℝ)⁻¹ * compSum (m + 1) (r + 1)) =
      ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc 1 (m + 1),
        (k : ℝ) * (oddDivs k : ℝ) * ((r.factorial : ℝ)⁻¹ * compSum (m + 1 - k) r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrec := compSum_recurrence m r
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast at hrec ⊢
    calc ((m : ℝ) + 1) * ((((r : ℝ) + 1) * (r.factorial : ℝ))⁻¹ * compSum (m + 1) (r + 1))
        = (((r : ℝ) + 1) * (r.factorial : ℝ))⁻¹ * (((m : ℝ) + 1) * compSum (m + 1) (r + 1)) := by
          ring
      _ = (((r : ℝ) + 1) * (r.factorial : ℝ))⁻¹ *
            (((r : ℝ) + 1) * ∑ k ∈ Finset.Icc 1 (m + 1),
              (k : ℝ) * (oddDivs k : ℝ) * compSum (m + 1 - k) r) := by rw [hrec]
      _ = (r.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 1),
            (k : ℝ) * (oddDivs k : ℝ) * compSum (m + 1 - k) r := by
          field_simp
      _ = ∑ k ∈ Finset.Icc 1 (m + 1),
            (k : ℝ) * (oddDivs k : ℝ) * ((r.factorial : ℝ)⁻¹ * compSum (m + 1 - k) r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hle : m + 1 - k + 1 ≤ m + 1 := by omega
  symm
  refine Finset.sum_subset (Finset.range_mono hle) ?_
  intro r hr hnot
  rw [Finset.mem_range] at hr hnot
  rw [compSum_eq_zero_of_lt (by omega), mul_zero]

lemma B_eq_Bcomb (n : ℕ) : B n = Bcomb n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [B_zero, Bcomb_zero]
    | succ m =>
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hm
      rw [B_recurrence, Bcomb_recurrence]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ih (m + 1 - k) (by omega)]

lemma B_ge_term {n r : ℕ} (hr : r ≤ n) :
    (r.factorial : ℝ)⁻¹ * compSum n r ≤ B n := by
  rw [B_eq_Bcomb, Bcomb]
  exact Finset.single_le_sum
    (fun k _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (compSum_nonneg n k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

lemma B_pos {n : ℕ} (hn : 1 ≤ n) : 0 < B n := by
  have h1 := B_ge_term (n := n) (r := 1) hn
  have hcomp : (1 : ℝ) ≤ compSum n 1 := by
    unfold compSum
    have hv : (fun _ : Fin 1 => n) ∈
        (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 n)).filter (fun v => ∑ i, v i = n) := by
      simp [hn]
    have hle := Finset.single_le_sum
      (f := fun v : Fin 1 → ℕ => ∏ i : Fin 1, (oddDivs (v i) : ℝ))
      (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hv
    simp only [Finset.prod_const, Finset.card_fin, pow_one] at hle
    have hd : (1 : ℝ) ≤ (oddDivs n : ℝ) := by exact_mod_cast oddDivs_pos hn
    linarith
  have : (1 : ℝ) ≤ B n := by
    calc (1 : ℝ) = ((Nat.factorial 1 : ℝ))⁻¹ * 1 := by simp
      _ ≤ ((Nat.factorial 1 : ℝ))⁻¹ * compSum n 1 := by gcongr
      _ ≤ B n := h1
  linarith

/-! ### Section 2: MVT telescoping comparison and auxiliary functions `f, F, g, G` -/

lemma mvt_antitone_bounds {f F : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ha : 0 < a)
    (hderiv : ∀ x, 0 < x → HasDerivAt F (-f x) x)
    (hanti : ∀ x y, 0 < x → x ≤ y → f y ≤ f x) :
    (b - a) * f b ≤ F a - F b ∧ F a - F b ≤ (b - a) * f a := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun x hx =>
    (hderiv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt F (-f x) x := fun x hx =>
    hderiv x (lt_trans ha hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x => -f x) hab hcont hdiff
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : F a - F b = (b - a) * f c := by
    have := (eq_div_iff hba.ne').mp hslope
    linarith
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_left (hanti c b (lt_trans ha hc.1) hc.2.le) hba.le,
    mul_le_mul_of_nonneg_left (hanti a c ha hc.1.le) hba.le⟩

lemma sum_antitone_lower {f F : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (K : ℕ)
    (hderiv : ∀ x, 0 < x → HasDerivAt F (-f x) x)
    (hanti : ∀ x y, 0 < x → x ≤ y → f y ≤ f x) :
    F t - F ((2 * (K : ℝ) + 1) * t) ≤
      2 * t * ∑ k ∈ Finset.range K, f ((2 * (k : ℝ) + 1) * t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add]
    have ha : 0 < (2 * (K : ℝ) + 1) * t := by positivity
    have hab : (2 * (K : ℝ) + 1) * t < (2 * ((K + 1 : ℕ) : ℝ) + 1) * t := by
      push_cast; nlinarith
    have hstep := (mvt_antitone_bounds hab ha hderiv hanti).2
    have hdiff : (2 * ((K + 1 : ℕ) : ℝ) + 1) * t - (2 * (K : ℝ) + 1) * t = 2 * t := by
      push_cast; ring
    rw [hdiff] at hstep
    linarith

lemma sum_antitone_upper {f F : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (K : ℕ)
    (hderiv : ∀ x, 0 < x → HasDerivAt F (-f x) x)
    (hanti : ∀ x y, 0 < x → x ≤ y → f y ≤ f x)
    (hfpos : ∀ x, 0 < x → 0 ≤ f x)
    (hFpos : ∀ x, 0 < x → 0 ≤ F x) :
    2 * t * ∑ k ∈ Finset.range K, f ((2 * (k : ℝ) + 1) * t) ≤ 2 * t * f t + F t := by
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    have h1 := hfpos t ht
    have h2 := hFpos t ht
    nlinarith
  | succ K =>
    have haux : ∀ m : ℕ, 2 * t * ∑ k ∈ Finset.range (m + 1), f ((2 * (k : ℝ) + 1) * t) ≤
        2 * t * f t + F t - F ((2 * (m : ℝ) + 1) * t) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        have ha : 0 < (2 * (m : ℝ) + 1) * t := by positivity
        have hab : (2 * (m : ℝ) + 1) * t < (2 * ((m + 1 : ℕ) : ℝ) + 1) * t := by
          push_cast; nlinarith
        have hstep := (mvt_antitone_bounds hab ha hderiv hanti).1
        have hdiff : (2 * ((m + 1 : ℕ) : ℝ) + 1) * t - (2 * (m : ℝ) + 1) * t = 2 * t := by
          push_cast; ring
        rw [hdiff] at hstep
        linarith
    have h1 := haux K
    have h2 := hFpos ((2 * (K : ℝ) + 1) * t) (by positivity)
    linarith

noncomputable def auxf (u : ℝ) : ℝ := Real.exp (-u) / (1 - Real.exp (-u))
noncomputable def auxF (u : ℝ) : ℝ := -Real.log (1 - Real.exp (-u))
noncomputable def auxg (u : ℝ) : ℝ := u * Real.exp (-u) / (1 - Real.exp (-u)) ^ 2
noncomputable def auxG (u : ℝ) : ℝ := u / (Real.exp u - 1) - Real.log (1 - Real.exp (-u))

lemma one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) := by
  have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  have : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  linarith

lemma auxf_pos {u : ℝ} (hu : 0 < u) : 0 ≤ auxf u :=
  div_nonneg (Real.exp_pos _).le (one_sub_exp_neg_pos hu).le

lemma auxF_pos {u : ℝ} (hu : 0 < u) : 0 ≤ auxF u := by
  unfold auxF
  have h1 := one_sub_exp_neg_pos hu
  have h2 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
  have := Real.log_nonpos h1.le h2
  linarith

lemma auxf_anti : ∀ x y, 0 < x → x ≤ y → auxf y ≤ auxf x := by
  intro x y hx hxy
  unfold auxf
  have h1x : 0 < 1 - Real.exp (-x) := one_sub_exp_neg_pos hx
  have h1y : 0 < 1 - Real.exp (-y) := one_sub_exp_neg_pos (lt_of_lt_of_le hx hxy)
  have hexp : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  rw [div_le_div_iff₀ h1y h1x]
  nlinarith

lemma hasDerivAt_auxF {u : ℝ} (hu : 0 < u) : HasDerivAt auxF (-auxf u) u := by
  unfold auxF auxf
  have h1 : HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id' u).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      hneg.exp
    have hsub := (hasDerivAt_const u (1 : ℝ)).sub hexp
    have hval : (0 : ℝ) - Real.exp (-u) * (-1) = Real.exp (-u) := by ring
    rwa [hval] at hsub
  have hlog : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    h1.log (one_sub_exp_neg_pos hu).ne'
  exact hlog.neg

lemma auxg_pos {u : ℝ} (hu : 0 < u) : 0 ≤ auxg u :=
  div_nonneg (mul_nonneg hu.le (Real.exp_pos _).le) (sq_nonneg _)

lemma auxG_pos {u : ℝ} (hu : 0 < u) : 0 ≤ auxG u := by
  unfold auxG
  have h1 : 0 ≤ u / (Real.exp u - 1) := div_nonneg hu.le (exp_sub_one_pos hu).le
  have h2 : 0 ≤ -Real.log (1 - Real.exp (-u)) := auxF_pos hu
  linarith

lemma u_div_exp_sub_one_anti : ∀ x y, 0 < x → x ≤ y →
    y / (Real.exp y - 1) ≤ x / (Real.exp x - 1) := by
  intro x y hx hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  -- Derivative of `u / (e^u - 1)` is `(e^u - 1 - u e^u) / (e^u - 1)^2 ≤ 0`
  have hderiv : ∀ u ∈ Set.Icc x y,
      HasDerivAt (fun t => t / (Real.exp t - 1))
        (((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    have hden : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u) u := by
      have h := (Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ))
      have hval : Real.exp u - 0 = Real.exp u := sub_zero _
      rwa [hval] at h
    have hdiv := (hasDerivAt_id' u).div hden (exp_sub_one_pos hu0).ne'
    have hval : (1 * (Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2 =
        ((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2 := by ring
    rwa [hval] at hdiv
  have hnonpos : ∀ u ∈ Set.Ioo x y,
      ((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2 ≤ 0 := by
    intro u hu
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    -- `e^u - 1 - u e^u = e^u (1 - u - e^{-u}) ≤ 0` since `1 - u ≤ e^{-u}`
    have h1 := Real.add_one_le_exp (-u)
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp u := Real.exp_pos u
    nlinarith
  have hcont : ContinuousOn (fun t => t / (Real.exp t - 1)) (Set.Icc x y) := fun u hu =>
    (hderiv u hu).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => t / (Real.exp t - 1))
    (fun u => ((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) hlt hcont
    (fun u hu => hderiv u (Set.Ioo_subset_Icc_self hu))
  have hle0 := hnonpos c hc
  have hsub : 0 < y - x := sub_pos.mpr hlt
  have hdiff : y / (Real.exp y - 1) - x / (Real.exp x - 1) ≤ 0 := by
    have := (div_le_iff₀ hsub).mp (hslope ▸ hle0)
    linarith
  linarith

lemma auxg_eq_mul {u : ℝ} (hu : 0 < u) :
    auxg u = (u / (Real.exp u - 1)) * (1 / (1 - Real.exp (-u))) := by
  unfold auxg
  have h1 : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
  have h2 : 1 - Real.exp (-u) ≠ 0 := (one_sub_exp_neg_pos hu).ne'
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h4 : (Real.exp u - 1) * Real.exp (-u) = 1 - Real.exp (-u) := by linarith
  field_simp
  nlinarith

lemma auxg_anti : ∀ x y, 0 < x → x ≤ y → auxg y ≤ auxg x := by
  intro x y hx hxy
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [auxg_eq_mul hx, auxg_eq_mul hy]
  have h1 : y / (Real.exp y - 1) ≤ x / (Real.exp x - 1) := u_div_exp_sub_one_anti x y hx hxy
  have h2 : 1 / (1 - Real.exp (-y)) ≤ 1 / (1 - Real.exp (-x)) := by
    apply one_div_le_one_div_of_le (one_sub_exp_neg_pos hx)
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  exact mul_le_mul h1 h2 (div_nonneg zero_le_one (one_sub_exp_neg_pos hy).le)
    (div_nonneg hx.le (exp_sub_one_pos hx).le)

lemma hasDerivAt_auxG {u : ℝ} (hu : 0 < u) : HasDerivAt auxG (-auxg u) u := by
  have hden : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u) u := by
    have h := (Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ))
    have hval : Real.exp u - 0 = Real.exp u := sub_zero _
    rwa [hval] at h
  have h1 : HasDerivAt (fun t : ℝ => t / (Real.exp t - 1))
      (((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) u := by
    have hdiv := (hasDerivAt_id' u).div hden (exp_sub_one_pos hu).ne'
    have hval : (1 * (Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2 =
        ((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2 := by ring
    rwa [hval] at hdiv
  have h2 : HasDerivAt auxF (-auxf u) u := hasDerivAt_auxF hu
  have hsum : HasDerivAt (fun t => t / (Real.exp t - 1) + auxF t)
      ((((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) + (-auxf u)) u :=
    h1.add h2
  have heq_fn : (fun t => t / (Real.exp t - 1) + auxF t) = auxG := by
    ext t; unfold auxF auxG; ring
  rw [heq_fn] at hsum
  have hval : (((Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) + (-auxf u) = -auxg u := by
    unfold auxf auxg
    rw [Real.exp_neg]
    have hne0 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hne1 : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
    have hne2 : 1 - (Real.exp u)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact (one_sub_exp_neg_pos hu).ne'
    field_simp
    ring
  rwa [hval] at hsum

/-! ### Section 3: Finite exponential sums `Z`, `M1`, `M2` and their exact bounds -/

noncomputable def Z (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t)

noncomputable def M1 (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t)

noncomputable def M2 (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t)

lemma Z_pos {n : ℕ} {t : ℝ} (hn : 1 ≤ n) : 0 < Z n t := by
  unfold Z
  have h1 : (1 : ℝ) * Real.exp (-(1 : ℝ) * t) ≤
      ∑ m ∈ Finset.Icc 1 n, (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t) := by
    have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hle := Finset.single_le_sum
      (f := fun m => (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t))
      (fun m _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hmem
    have hd : (1 : ℝ) ≤ (oddDivs 1 : ℝ) := by exact_mod_cast oddDivs_pos le_rfl
    have he : 0 < Real.exp (-(1 : ℝ) * t) := Real.exp_pos _
    have this : (1 : ℝ) * Real.exp (-(1 : ℝ) * t) ≤ (oddDivs 1 : ℝ) * Real.exp (-(1 : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hd he.le
    exact this.trans (by simpa only [Nat.cast_one] using hle)
  have : 0 < (1 : ℝ) * Real.exp (-(1 : ℝ) * t) := by positivity
  linarith

/-- Rewriting `∑_{m=1}^n w(m) * oddDivs(m)` by swapping divisor `d = 2k+1` and quotient `q`. -/
lemma sum_oddDivs_eq_double_sum (n : ℕ) (w : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 n, (oddDivs m : ℝ) * w m =
      ∑ k ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)), w ((2 * k + 1) * q) := by
  -- Express `oddDivs m` as sum over odd divisors of `m`
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      (oddDivs m : ℝ) * w m = ∑ d ∈ (Nat.divisors m).filter Odd, w m := by
    intro m _
    rw [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨(p.2 - 1) / 2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h
    rcases h with ⟨⟨hm1, hmn⟩, ⟨⟨hdvd, hm0⟩, hodd⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdn : d ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans hmn
    have hd_eq : 2 * ((d - 1) / 2) + 1 = d := by
      rcases hodd with ⟨k, rfl⟩; omega
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega), one_mul]
      exact Nat.le_of_dvd (by omega) hdvd
    · rw [hd_eq]
      exact Nat.div_le_div_right hmn
  · intro ⟨m₁, d₁⟩ h₁ ⟨m₂, d₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have hd₁ : 2 * ((d₁ - 1) / 2) + 1 = d₁ := by rcases h₁.2.2 with ⟨k, rfl⟩; omega
    have hd₂ : 2 * ((d₂ - 1) / 2) + 1 = d₂ := by rcases h₂.2.2 with ⟨k, rfl⟩; omega
    have hd_eq : d₁ = d₂ := by omega
    have hm_eq : m₁ = m₂ := by
      have hmul₁ := Nat.mul_div_cancel' h₁.2.1.1
      have hmul₂ := Nat.mul_div_cancel' h₂.2.1.1
      rw [← hmul₁, ← hmul₂, heq.2, hd_eq]
    subst hm_eq; subst hd_eq; rfl
  · intro ⟨k, q⟩ hkq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hkq
    rcases hkq with ⟨hk, hq1, hqle⟩
    have hmul_le : (2 * k + 1) * q ≤ n := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hqle
      linarith
    refine ⟨⟨(2 * k + 1) * q, 2 * k + 1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨by nlinarith, hmul_le⟩, ⟨⟨dvd_mul_right _ _, by positivity⟩, ⟨k, rfl⟩⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨by omega, Nat.mul_div_cancel_left q (by omega)⟩
  · intro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h
    have hd_eq : 2 * ((d - 1) / 2) + 1 = d := by rcases h.2.2 with ⟨k, rfl⟩; omega
    rw [hd_eq, Nat.mul_div_cancel' h.2.1.1]

/-- Finite geometric sum `∑_{q=1}^Q r^q = r (1 - r^Q) / (1 - r)`. -/
lemma geom_sum_Icc_one {r : ℝ} (hr : r ≠ 1) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, r ^ q = r * (1 - r ^ Q) / (1 - r) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hIcc : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp
    ring

/-- Finite weighted geometric sum `∑_{q=1}^Q q r^q = r (1 - (Q+1) r^Q + Q r^{Q+1}) / (1 - r)^2`. -/
lemma weighted_geom_sum_Icc_one {r : ℝ} (hr : r ≠ 1) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * r ^ q =
      r * (1 - ((Q : ℝ) + 1) * r ^ Q + (Q : ℝ) * r ^ (Q + 1)) / (1 - r) ^ 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hIcc : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    push_cast
    field_simp
    ring

lemma Z_upper {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Z n t ≤ (Real.log (1 / t) + t + 2) / (2 * t) := by
  unfold Z
  rw [sum_oddDivs_eq_double_sum]
  have hinner : ∀ k ∈ Finset.range n,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)), Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) ≤
        auxf ((2 * (k : ℝ) + 1) * t) := by
    intro k _
    set u := (2 * (k : ℝ) + 1) * t
    have hu : 0 < u := by positivity
    set r := Real.exp (-u)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpow : ∀ q ∈ Finset.Icc 1 (n / (2 * k + 1)),
        Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) = r ^ q := by
      intro q _
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast; ring
    rw [Finset.sum_congr rfl hpow, geom_sum_Icc_one hr1.ne]
    unfold auxf
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ r ^ (n / (2 * k + 1)) := pow_nonneg hr0.le _
    nlinarith
  have hsum_le : ∑ k ∈ Finset.range n,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)), Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) ≤
      ∑ k ∈ Finset.range n, auxf ((2 * (k : ℝ) + 1) * t) :=
    Finset.sum_le_sum hinner
  have hmvt := sum_antitone_upper ht n (fun x hx => hasDerivAt_auxF hx) auxf_anti
    (fun x hx => auxf_pos hx) (fun x hx => auxF_pos hx)
  -- Bound `2 * t * auxf t ≤ 2`
  have hft : 2 * t * auxf t ≤ 2 := by
    unfold auxf
    have h1 : 1 - Real.exp (-t) > 0 := one_sub_exp_neg_pos ht
    have h2 : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
      have hexp := Real.add_one_le_exp t
      have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (-t) := Real.exp_pos _
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ h1]
    nlinarith
  -- Bound `auxF t = -log(1 - e^{-t}) ≤ log(1/t) + t`
  have hFt : auxF t ≤ Real.log (1 / t) + t := by
    unfold auxF
    have h1 : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
      have hexp := Real.add_one_le_exp t
      have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (-t) := Real.exp_pos _
      nlinarith
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    linarith
  have h2t : 0 < 2 * t := by positivity
  rw [le_div_iff₀ h2t]
  nlinarith

lemma Z_lower {n : ℕ} {t : ℝ} (ht : 0 < t) (_hn : 4 ≤ n) :
    (1 - Real.exp (-(n : ℝ) * t / 2)) *
        (Real.log (1 / t) - auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * t)) / (2 * t) ≤ Z n t := by
  set K := n / 4
  have hKn : K ≤ n := Nat.div_le_self n 4
  unfold Z
  rw [sum_oddDivs_eq_double_sum]
  have hsub : ∑ k ∈ Finset.range K,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)), Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) ≤
      ∑ k ∈ Finset.range n,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)), Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKn)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hinner : ∀ k ∈ Finset.range K,
      (1 - Real.exp (-(n : ℝ) * t / 2)) * auxf ((2 * (k : ℝ) + 1) * t) ≤
        ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)), Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) := by
    intro k hk
    rw [Finset.mem_range] at hk
    set a := 2 * k + 1
    set Q := n / a
    set u := (a : ℝ) * t
    have hu : 0 < u := by positivity
    set r := Real.exp (-u)
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpow : ∀ q ∈ Finset.Icc 1 Q,
        Real.exp (-((a * q : ℕ) : ℝ) * t) = r ^ q := by
      intro q _
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hpow, geom_sum_Icc_one hr1.ne]
    -- Show `a * Q ≥ n / 2` in ℝ
    have haQ_nat : n < a * (Q + 1) := by
      calc n < n / a * a + a := Nat.lt_div_mul_add (by omega)
        _ = a * (Q + 1) := by simp only [Q]; ring
    have ha_le : 2 * a ≤ n := by omega
    have haQ_real : (n : ℝ) / 2 ≤ ((a * Q : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (a * Q) := by nlinarith
      have : (n : ℝ) ≤ 2 * ((a * Q : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hrQ : r ^ Q ≤ Real.exp (-(n : ℝ) * t / 2) := by
      simp only [r]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have : (Q : ℝ) * -u = -(((a * Q : ℕ) : ℝ) * t) := by simp only [u]; push_cast; ring
      rw [this]
      nlinarith
    have hauxf_eq : auxf ((2 * (k : ℝ) + 1) * t) = r / (1 - r) := by
      unfold auxf
      have heq : (2 * (k : ℝ) + 1) * t = u := by simp only [u, a]; push_cast; ring
      rw [heq]
    rw [hauxf_eq, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hr0 : 0 < r := Real.exp_pos _
    nlinarith
  have hsum_ge := Finset.sum_le_sum hinner
  rw [← Finset.mul_sum] at hsum_ge
  have hmvt := sum_antitone_lower ht K (fun x hx => hasDerivAt_auxF hx) auxf_anti
  -- `Real.log (1 / t) ≤ auxF t` because `1 - e^{-t} ≤ t`
  have hFt_lo : Real.log (1 / t) ≤ auxF t := by
    unfold auxF
    have h1 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t); linarith
    have hlog := Real.log_le_log (one_sub_exp_neg_pos ht) h1
    rw [one_div, Real.log_inv]
    linarith
  have hfac_nonneg : 0 ≤ 1 - Real.exp (-(n : ℝ) * t / 2) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have : Real.exp (-(n : ℝ) * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have h2t : 0 < 2 * t := by positivity
  have hcomb : (1 - Real.exp (-(n : ℝ) * t / 2)) *
      (Real.log (1 / t) - auxF ((2 * (K : ℝ) + 1) * t)) ≤
      2 * t * ((1 - Real.exp (-(n : ℝ) * t / 2)) *
        ∑ k ∈ Finset.range K, auxf ((2 * (k : ℝ) + 1) * t)) := by
    have hstep : Real.log (1 / t) - auxF ((2 * (K : ℝ) + 1) * t) ≤
        2 * t * ∑ k ∈ Finset.range K, auxf ((2 * (k : ℝ) + 1) * t) := by linarith
    calc (1 - Real.exp (-(n : ℝ) * t / 2)) *
            (Real.log (1 / t) - auxF ((2 * (K : ℝ) + 1) * t))
        ≤ (1 - Real.exp (-(n : ℝ) * t / 2)) *
            (2 * t * ∑ k ∈ Finset.range K, auxf ((2 * (k : ℝ) + 1) * t)) :=
          mul_le_mul_of_nonneg_left hstep hfac_nonneg
      _ = 2 * t * ((1 - Real.exp (-(n : ℝ) * t / 2)) *
            ∑ k ∈ Finset.range K, auxf ((2 * (k : ℝ) + 1) * t)) := by ring
  rw [div_le_iff₀ h2t]
  nlinarith

lemma M1_upper {n : ℕ} {t : ℝ} (ht : 0 < t) :
    M1 n t ≤ (Real.log (1 / t) + t + 1 + 2 * Real.exp t) / (2 * t ^ 2) := by
  unfold M1
  have hrewrite : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t) =
      ∑ m ∈ Finset.Icc 1 n, (oddDivs m : ℝ) * ((m : ℝ) * Real.exp (-(m : ℝ) * t)) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrewrite, sum_oddDivs_eq_double_sum]
  have hinner : ∀ k ∈ Finset.range n,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)),
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) ≤
        (1 / t) * auxg ((2 * (k : ℝ) + 1) * t) := by
    intro k _
    set u := (2 * (k : ℝ) + 1) * t
    have hu : 0 < u := by positivity
    set r := Real.exp (-u)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    set Q := n / (2 * k + 1)
    have hpow : ∀ q ∈ Finset.Icc 1 Q,
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) =
          (2 * (k : ℝ) + 1) * ((q : ℝ) * r ^ q) := by
      intro q _
      rw [← Real.exp_nat_mul]
      push_cast
      have : -((2 * (k : ℝ) + 1) * (q : ℝ)) * t = (q : ℝ) * -((2 * (k : ℝ) + 1) * t) := by ring
      rw [this]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, weighted_geom_sum_Icc_one hr1.ne]
    have hnum : 1 - ((Q : ℝ) + 1) * r ^ Q + (Q : ℝ) * r ^ (Q + 1) ≤ 1 := by
      have : 0 ≤ r ^ Q * (1 + (Q : ℝ) * (1 - r)) := by
        apply mul_nonneg (pow_nonneg hr0.le _)
        have : 0 ≤ (Q : ℝ) * (1 - r) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      have heq : 1 - ((Q : ℝ) + 1) * r ^ Q + (Q : ℝ) * r ^ (Q + 1) =
          1 - r ^ Q * (1 + (Q : ℝ) * (1 - r)) := by rw [pow_succ]; ring
      linarith
    have hdiv : r * (1 - ((Q : ℝ) + 1) * r ^ Q + (Q : ℝ) * r ^ (Q + 1)) / (1 - r) ^ 2 ≤
        r / (1 - r) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)
    have hrhs : (2 * (k : ℝ) + 1) * (r / (1 - r) ^ 2) = (1 / t) * auxg u := by
      unfold auxg
      have htne : t ≠ 0 := ht.ne'
      simp only [u, r]
      field_simp
    linarith
  have hsum_le : ∑ k ∈ Finset.range n,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)),
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) ≤
      (1 / t) * ∑ k ∈ Finset.range n, auxg ((2 * (k : ℝ) + 1) * t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hinner
  have hmvt := sum_antitone_upper ht n (fun x hx => hasDerivAt_auxG hx) auxg_anti
    (fun x hx => auxg_pos hx) (fun x hx => auxG_pos hx)
  -- Bound `2 * t * auxg t ≤ 2 * exp t`
  have hgt : 2 * t * auxg t ≤ 2 * Real.exp t := by
    rw [auxg_eq_mul ht]
    have h1 : t / (Real.exp t - 1) ≤ 1 := by
      rw [div_le_one (exp_sub_one_pos ht)]
      linarith [Real.add_one_le_exp t]
    have h2 : t / (1 - Real.exp (-t)) ≤ Real.exp t := by
      rw [div_le_iff₀ (one_sub_exp_neg_pos ht)]
      have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have hexp := Real.add_one_le_exp t
      nlinarith
    have h1pos : 0 ≤ t / (Real.exp t - 1) := div_nonneg ht.le (exp_sub_one_pos ht).le
    have h2pos : 0 ≤ 1 / (1 - Real.exp (-t)) := div_nonneg zero_le_one (one_sub_exp_neg_pos ht).le
    calc 2 * t * (t / (Real.exp t - 1) * (1 / (1 - Real.exp (-t))))
        = 2 * (t / (Real.exp t - 1)) * (t / (1 - Real.exp (-t))) := by ring
      _ ≤ 2 * 1 * Real.exp t := by
          apply mul_le_mul (by linarith) h2 (div_nonneg ht.le (one_sub_exp_neg_pos ht).le) (by linarith)
      _ = 2 * Real.exp t := by ring
  -- Bound `auxG t ≤ 1 + log(1/t) + t`
  have hGt : auxG t ≤ 1 + Real.log (1 / t) + t := by
    unfold auxG
    have h1 : t / (Real.exp t - 1) ≤ 1 := by
      rw [div_le_one (exp_sub_one_pos ht)]
      linarith [Real.add_one_le_exp t]
    have h2 : -Real.log (1 - Real.exp (-t)) ≤ Real.log (1 / t) + t := by
      have hle : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
        have hexp := Real.add_one_le_exp t
        have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
        have hpos : 0 < Real.exp (-t) := Real.exp_pos _
        nlinarith
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      rw [one_div, Real.log_inv]
      linarith
    linarith
  have h2t2 : 0 < 2 * t ^ 2 := by positivity
  rw [le_div_iff₀ h2t2]
  have hscale : 2 * t ^ 2 * ((1 / t) * ∑ k ∈ Finset.range n, auxg ((2 * (k : ℝ) + 1) * t)) =
      2 * t * ∑ k ∈ Finset.range n, auxg ((2 * (k : ℝ) + 1) * t) := by
    have htne : t ≠ 0 := ht.ne'
    field_simp
  nlinarith

lemma M1_lower {n : ℕ} {t : ℝ} (ht : 0 < t) (hn : 4 ≤ n)
    (hsmall : ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2) ≤ 1) :
    (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) *
        (Real.log (1 / t) - auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * t)) / (2 * t ^ 2) ≤ M1 n t := by
  set K := n / 4
  have hKn : K ≤ n := Nat.div_le_self n 4
  unfold M1
  have hrewrite : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t) =
      ∑ m ∈ Finset.Icc 1 n, (oddDivs m : ℝ) * ((m : ℝ) * Real.exp (-(m : ℝ) * t)) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrewrite, sum_oddDivs_eq_double_sum]
  have hsub : ∑ k ∈ Finset.range K,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)),
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) ≤
      ∑ k ∈ Finset.range n,
      ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)),
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKn)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hinner : ∀ k ∈ Finset.range K,
      (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) * ((1 / t) * auxg ((2 * (k : ℝ) + 1) * t)) ≤
        ∑ q ∈ Finset.Icc 1 (n / (2 * k + 1)),
          (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) := by
    intro k hk
    rw [Finset.mem_range] at hk
    set a := 2 * k + 1
    set Q := n / a
    set u := (a : ℝ) * t
    have hu : 0 < u := by positivity
    set r := Real.exp (-u)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpow : ∀ q ∈ Finset.Icc 1 Q,
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.exp (-(((2 * k + 1) * q : ℕ) : ℝ) * t) =
          (a : ℝ) * ((q : ℝ) * r ^ q) := by
      intro q _
      simp only [r, u, a]
      rw [← Real.exp_nat_mul]
      push_cast
      have : -((2 * (k : ℝ) + 1) * (q : ℝ)) * t = (q : ℝ) * -((2 * (k : ℝ) + 1) * t) := by ring
      rw [this]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, weighted_geom_sum_Icc_one hr1.ne]
    have haQ_nat : n < a * (Q + 1) := by
      calc n < n / a * a + a := Nat.lt_div_mul_add (by omega)
        _ = a * (Q + 1) := by simp only [Q]; ring
    have ha_le : 2 * a ≤ n := by omega
    have haQ_real : (n : ℝ) / 2 ≤ ((a * Q : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (a * Q) := by nlinarith
      have : (n : ℝ) ≤ 2 * ((a * Q : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hrQ : r ^ Q ≤ Real.exp (-(n : ℝ) * t / 2) := by
      simp only [r]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have : (Q : ℝ) * -u = -(((a * Q : ℕ) : ℝ) * t) := by simp only [u]; push_cast; ring
      rw [this]; nlinarith
    have hQn : (Q : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n a
    have hnum : 1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2) ≤
        1 - ((Q : ℝ) + 1) * r ^ Q + (Q : ℝ) * r ^ (Q + 1) := by
      have h1 : ((Q : ℝ) + 1) * r ^ Q ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2) :=
        mul_le_mul (by linarith) hrQ (pow_nonneg hr0.le _) (by positivity)
      have h2 : 0 ≤ (Q : ℝ) * r ^ (Q + 1) := by positivity
      linarith
    have hdiv : (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) * (r / (1 - r) ^ 2) ≤
        r * (1 - ((Q : ℝ) + 1) * r ^ Q + (Q : ℝ) * r ^ (Q + 1)) / (1 - r) ^ 2 := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (a : ℝ))
    have hlhs : (a : ℝ) * ((1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) * (r / (1 - r) ^ 2)) =
        (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) * ((1 / t) * auxg ((2 * (k : ℝ) + 1) * t)) := by
      unfold auxg
      have htne : t ≠ 0 := ht.ne'
      simp only [u, r, a]; push_cast; field_simp
    linarith
  have hsum_ge := Finset.sum_le_sum hinner
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
  have hmvt := sum_antitone_lower ht K (fun x hx => hasDerivAt_auxG hx) auxg_anti
  have hGt_lo : Real.log (1 / t) ≤ auxG t := by
    unfold auxG
    have h1 : 0 ≤ t / (Real.exp t - 1) := div_nonneg ht.le (exp_sub_one_pos ht).le
    have h2 : Real.log (1 / t) ≤ -Real.log (1 - Real.exp (-t)) := by
      have hle : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
      have hlog := Real.log_le_log (one_sub_exp_neg_pos ht) hle
      rw [one_div, Real.log_inv]; linarith
    linarith
  have hfac_nonneg : 0 ≤ 1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2) := by linarith
  have h2t2 : 0 < 2 * t ^ 2 := by positivity
  rw [div_le_iff₀ h2t2]
  have hscale : 2 * t ^ 2 * ((1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) *
      ((1 / t) * ∑ k ∈ Finset.range K, auxg ((2 * (k : ℝ) + 1) * t))) =
      (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) *
        (2 * t * ∑ k ∈ Finset.range K, auxg ((2 * (k : ℝ) + 1) * t)) := by
    have htne : t ≠ 0 := ht.ne'
    field_simp
  have hcomb : (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) *
      (Real.log (1 / t) - auxG ((2 * (K : ℝ) + 1) * t)) ≤
      (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * t / 2)) *
        (2 * t * ∑ k ∈ Finset.range K, auxg ((2 * (k : ℝ) + 1) * t)) :=
    mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg
  nlinarith

lemma M2_upper {n : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    M2 n t ≤ 192 / t ^ 4 := by
  unfold M2
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      (m : ℝ) ^ 2 * (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t) ≤
        (48 / t ^ 3) * (Real.exp (-t / 2)) ^ m := by
    intro m _
    have hd : (oddDivs m : ℝ) ≤ (m : ℝ) := by exact_mod_cast oddDivs_le_self m
    -- `(m * t / 2)^3 / 6 ≤ exp (m * t / 2)`
    have hu : 0 ≤ (m : ℝ) * t / 2 := by positivity
    have hexp_sum := Real.sum_le_exp_of_nonneg hu 4
    have hterm3 : ((m : ℝ) * t / 2) ^ 3 / 6 ≤ Real.exp ((m : ℝ) * t / 2) := by
      have h3 : ((m : ℝ) * t / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤
          ∑ i ∈ Finset.range 4, ((m : ℝ) * t / 2) ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum
          (f := fun i => ((m : ℝ) * t / 2) ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
      norm_num [Nat.factorial] at h3
      linarith
    have hm3 : (m : ℝ) ^ 3 * Real.exp (-((m : ℝ) * t / 2)) ≤ 48 / t ^ 3 := by
      have hmul : Real.exp ((m : ℝ) * t / 2) * Real.exp (-((m : ℝ) * t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (-((m : ℝ) * t / 2)) := Real.exp_pos _
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < t ^ 3)]
      have hprod := mul_le_mul_of_nonneg_right hterm3 hpos.le
      rw [hmul] at hprod
      have hpow3 : ((m : ℝ) * t / 2) ^ 3 / 6 * Real.exp (-((m : ℝ) * t / 2)) =
          (m : ℝ) ^ 3 * Real.exp (-((m : ℝ) * t / 2)) * t ^ 3 / 48 := by ring
      linarith
    have hexp_split : Real.exp (-(m : ℝ) * t) =
        Real.exp (-((m : ℝ) * t / 2)) * (Real.exp (-t / 2)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hexp_split]
    have hpow_pos : 0 ≤ (Real.exp (-t / 2)) ^ m := pow_nonneg (Real.exp_pos _).le m
    have hm2 : (m : ℝ) ^ 2 * (oddDivs m : ℝ) ≤ (m : ℝ) ^ 3 := by
      have : (m : ℝ) ^ 2 * (oddDivs m : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      linarith
    calc (m : ℝ) ^ 2 * (oddDivs m : ℝ) *
            (Real.exp (-((m : ℝ) * t / 2)) * (Real.exp (-t / 2)) ^ m)
        ≤ (m : ℝ) ^ 3 * (Real.exp (-((m : ℝ) * t / 2)) * (Real.exp (-t / 2)) ^ m) :=
          mul_le_mul_of_nonneg_right hm2 (mul_nonneg (Real.exp_pos _).le hpow_pos)
      _ = ((m : ℝ) ^ 3 * Real.exp (-((m : ℝ) * t / 2))) * (Real.exp (-t / 2)) ^ m := by ring
      _ ≤ (48 / t ^ 3) * (Real.exp (-t / 2)) ^ m := mul_le_mul_of_nonneg_right hm3 hpow_pos
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  set r := Real.exp (-t / 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [geom_sum_Icc_one hr1.ne] at hsum
  have hgeom : r * (1 - r ^ n) / (1 - r) ≤ 4 / t := by
    have h1r : t / 4 ≤ 1 - r := by
      -- `1 - e^{-t/2} ≥ (t/2) * e^{-t/2}` and `e^{t/2} ≤ 2` for `t ≤ 1` (since `e^{1/2} ≤ 2` via `1/(1 - 1/2) = 2`? Wait: `e^{-t/2} ≥ 1 - t/2 ≥ 1/2`!)
      -- Even better: `e^{-t/2} ≤ 1 - t/2 + t^2/8`? Wait: we know `e^u ≥ 1 + u`, so `1 - e^{-u} ≥ u / (1 + u)`!
      -- For `u = t/2 ≤ 1/2`, `u / (1 + u) ≥ (t/2) / (3/2) = t/3 ≥ t/4`!!
      have hu : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have hmul : Real.exp (t / 2) * r = 1 := by
        simp only [r]; rw [← Real.exp_add]
        have : t / 2 + -t / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have h1 : (1 + t / 2) * r ≤ 1 := by nlinarith
      have h2 : t / 2 * r ≤ 1 - r := by linarith
      have h3 : 1 - t / 2 ≤ r := by linarith [Real.add_one_le_exp (-t / 2)]
      nlinarith
    have hnum : r * (1 - r ^ n) ≤ 1 := by
      have : 0 ≤ r ^ n := pow_nonneg hr0.le n
      nlinarith
    calc r * (1 - r ^ n) / (1 - r)
        ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 1 / (t / 4) := one_div_le_one_div_of_le (by positivity) h1r
      _ = 4 / t := by ring
  calc ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t)
      ≤ (48 / t ^ 3) * (r * (1 - r ^ n) / (1 - r)) := hsum
    _ ≤ (48 / t ^ 3) * (4 / t) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 192 / t ^ 4 := by ring

/-! ### Section 4: Elementary Stirling bound, upper bound on `log (B n)`, and Chebyshev lower bound -/

lemma log_factorial_le (r : ℕ) :
    Real.log (r.factorial : ℝ) ≤ ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) - (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
    -- Need `log (r + 1) ≤ (r + 2) log (r + 2) - (r + 1) log (r + 1) - 1`
    -- i.e. `1 ≤ (r + 2) * log ((r + 2) / (r + 1))`
    have hpos1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hstep : 1 ≤ ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1)) := by
      have h1 : ((r : ℝ) + 1) / ((r : ℝ) + 2) - 1 = -(1 / ((r : ℝ) + 2)) := by
        field_simp; ring
      rw [h1] at hlog
      have h2 : 1 / ((r : ℝ) + 2) ≤ Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1) := by linarith
      have := mul_le_mul_of_nonneg_left h2 hpos2.le
      rw [mul_one_div_cancel hpos2.ne'] at this
      exact this
    have : ((r : ℝ) + 1 + 1) = (r : ℝ) + 2 := by ring
    rw [this]
    linarith

/-- Upper bound `log (B n) ≤ n * t + Z n t` for all `n ≥ 1`, `t > 0`. -/
lemma log_B_le {n : ℕ} {t : ℝ} (hn : 1 ≤ n) :
    Real.log (B n) ≤ (n : ℝ) * t + Z n t := by
  have hcomp_bound : ∀ r : ℕ, Real.exp (-(n : ℝ) * t) * compSum n r ≤ (Z n t) ^ r := by
    intro r
    unfold compSum
    rw [Finset.mul_sum]
    have hterm : ∀ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
        (fun v => ∑ i, v i = n),
        Real.exp (-(n : ℝ) * t) * ∏ i : Fin r, (oddDivs (v i) : ℝ) =
          ∏ i : Fin r, ((oddDivs (v i) : ℝ) * Real.exp (-(v i : ℝ) * t)) := by
      intro v hv
      have hsum : ∑ i : Fin r, v i = n := (Finset.mem_filter.mp hv).2
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      have hexp : ∑ i : Fin r, -(v i : ℝ) * t = -(n : ℝ) * t := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Nat.cast_sum, hsum]
      rw [hexp, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    calc ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter (fun v => ∑ i, v i = n),
            ∏ i : Fin r, ((oddDivs (v i) : ℝ) * Real.exp (-(v i : ℝ) * t))
        ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
            ∏ i : Fin r, ((oddDivs (v i) : ℝ) * Real.exp (-(v i : ℝ) * t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      _ = ∏ _i : Fin r, Z n t := by
          unfold Z
          exact (Finset.prod_univ_sum (t := fun _ : Fin r => Finset.Icc 1 n)
            (f := fun _ m => (oddDivs m : ℝ) * Real.exp (-(m : ℝ) * t))).symm
      _ = (Z n t) ^ r := by rw [Finset.prod_const, Finset.card_fin]
  have hB_exp : Real.exp (-(n : ℝ) * t) * B n ≤ Real.exp (Z n t) := by
    rw [B_eq_Bcomb, Bcomb, Finset.mul_sum]
    calc ∑ r ∈ Finset.range (n + 1),
            Real.exp (-(n : ℝ) * t) * ((r.factorial : ℝ)⁻¹ * compSum n r)
        = ∑ r ∈ Finset.range (n + 1),
            (r.factorial : ℝ)⁻¹ * (Real.exp (-(n : ℝ) * t) * compSum n r) := by
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r ∈ Finset.range (n + 1), (Z n t) ^ r / (r.factorial : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hcomp_bound r) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ Real.exp (Z n t) := Real.sum_le_exp_of_nonneg (Z_pos hn).le (n + 1)
  have hB_le : B n ≤ Real.exp ((n : ℝ) * t + Z n t) := by
    rw [Real.exp_add]
    have hmul : Real.exp ((n : ℝ) * t) * Real.exp (-(n : ℝ) * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp ((n : ℝ) * t) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left hB_exp hpos.le
    calc B n = (Real.exp ((n : ℝ) * t) * Real.exp (-(n : ℝ) * t)) * B n := by rw [hmul, one_mul]
      _ = Real.exp ((n : ℝ) * t) * (Real.exp (-(n : ℝ) * t) * B n) := by ring
      _ ≤ Real.exp ((n : ℝ) * t) * Real.exp (Z n t) := this
  have hlog := Real.log_le_log (B_pos hn) hB_le
  rwa [Real.log_exp] at hlog

/-- Finite-sum variance identity for `m` i.i.d. draws from `Icc 1 n` with normalized weights `p`. -/
lemma finset_iid_variance {n m : ℕ} {p : ℕ → ℝ} {μ : ℝ}
    (hp1 : ∑ k ∈ Finset.Icc 1 n, p k = 1)
    (hpμ : ∑ k ∈ Finset.Icc 1 n, p k * (k : ℝ) = μ) :
    ∑ ω ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 n),
      (∏ i : Fin m, p (ω i)) * ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 =
      (m : ℝ) * ∑ k ∈ Finset.Icc 1 n, p k * ((k : ℝ) - μ) ^ 2 := by
  set Ω := Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 n)
  have hzero : ∑ k ∈ Finset.Icc 1 n, p k * ((k : ℝ) - μ) = 0 := by
    have : ∑ k ∈ Finset.Icc 1 n, p k * ((k : ℝ) - μ) =
        (∑ k ∈ Finset.Icc 1 n, p k * (k : ℝ)) - μ * (∑ k ∈ Finset.Icc 1 n, p k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hpμ, hp1, mul_one, sub_self]
  have hdiff : ∀ ω : Fin m → ℕ,
      ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ((ω i : ℝ) - μ) * ((ω j : ℝ) - μ) := by
    intro ω
    have h1 : (∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ = ∑ i : Fin m, ((ω i : ℝ) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul_sum]
  simp_rw [hdiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ i : Fin m, ∑ ω ∈ Ω, ∑ j : Fin m,
        (∏ k : Fin m, p (ω k)) * (((ω i : ℝ) - μ) * ((ω j : ℝ) - μ)) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ ω ∈ Ω,
        (∏ k : Fin m, p (ω k)) * (((ω i : ℝ) - μ) * ((ω j : ℝ) - μ)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  -- Evaluate inner sum for each `(i, j)` using `Finset.prod_univ_sum`
  have heval : ∀ i j : Fin m,
      ∑ ω ∈ Ω, (∏ k : Fin m, p (ω k)) * (((ω i : ℝ) - μ) * ((ω j : ℝ) - μ)) =
        if i = j then ∑ k ∈ Finset.Icc 1 n, p k * ((k : ℝ) - μ) ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      let F : Fin m → ℕ → ℝ := fun k x => if k = i then p x * ((x : ℝ) - μ) ^ 2 else p x
      have hprod : ∀ ω : Fin m → ℕ,
          (∏ k : Fin m, p (ω k)) * (((ω i : ℝ) - μ) * ((ω i : ℝ) - μ)) =
            ∏ k : Fin m, F k (ω k) := by
        intro ω
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun k => F k (ω k)) (Finset.mem_univ i)]
        have herase : ∏ k ∈ Finset.univ.erase i, F k (ω k) =
            ∏ k ∈ Finset.univ.erase i, p (ω k) :=
          Finset.prod_congr rfl fun k hk => by simp [F, Finset.ne_of_mem_erase hk]
        rw [herase]; simp only [F, ite_true]; ring
      simp_rw [hprod]
      rw [← Finset.prod_univ_sum]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have herase : ∏ k ∈ Finset.univ.erase i, ∑ x ∈ Finset.Icc 1 n, F k x = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp [F, Finset.ne_of_mem_erase hk, hp1]
      rw [herase, mul_one]
      simp [F]
    · let F : Fin m → ℕ → ℝ := fun k x =>
        if k = i then p x * ((x : ℝ) - μ)
        else if k = j then p x * ((x : ℝ) - μ)
        else p x
      have hprod : ∀ ω : Fin m → ℕ,
          (∏ k : Fin m, p (ω k)) * (((ω i : ℝ) - μ) * ((ω j : ℝ) - μ)) =
            ∏ k : Fin m, F k (ω k) := by
        intro ω
        have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
        have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hi_mem,
          ← Finset.mul_prod_erase _ (fun k => F k (ω k)) hi_mem,
          ← Finset.mul_prod_erase _ _ hj_mem,
          ← Finset.mul_prod_erase _ (fun k => F k (ω k)) hj_mem]
        have herase : ∏ k ∈ (Finset.univ.erase i).erase j, F k (ω k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, p (ω k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [F, hki, hkj]
        rw [herase]
        simp only [F, ite_true, Ne.symm hij, ite_false]
        ring
      simp_rw [hprod]
      rw [← Finset.prod_univ_sum]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F, hzero])
  simp_rw [heval, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Chebyshev lower bound on `compSum n (m + 1)`. -/
lemma compSum_lower_chebyshev {n m : ℕ} {t L Bw : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (hBw : 0 < Bw)
    (hvar : (m : ℝ) * M2 n t / (Z n t * Bw ^ 2) ≤ 1 / 2)
    (hhi : (m : ℝ) * (M1 n t / Z n t) + Bw < (n : ℝ))
    (hlo : L ≤ (m : ℝ) * (M1 n t / Z n t) - Bw) :
    Real.exp (L * t) * ((1 / 2) * (Z n t) ^ m) ≤ compSum n (m + 1) := by
  set Zv := Z n t
  have hZv : 0 < Zv := Z_pos hn
  set μ := M1 n t / Zv
  set p : ℕ → ℝ := fun k => (oddDivs k : ℝ) * Real.exp (-(k : ℝ) * t) / Zv
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hZv.le
  have hp1 : ∑ k ∈ Finset.Icc 1 n, p k = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hZv.ne'
  have hpμ : ∑ k ∈ Finset.Icc 1 n, p k * (k : ℝ) = μ := by
    simp only [p, μ]
    have : ∑ k ∈ Finset.Icc 1 n,
        (oddDivs k : ℝ) * Real.exp (-(k : ℝ) * t) / Zv * (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (oddDivs k : ℝ) * Real.exp (-(k : ℝ) * t)) / Zv := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    simpa [M1] using this
  have hpvar_le : ∑ k ∈ Finset.Icc 1 n, p k * ((k : ℝ) - μ) ^ 2 ≤ M2 n t / Zv := by
    have hexpand : ∑ k ∈ Finset.Icc 1 n, p k * ((k : ℝ) - μ) ^ 2 =
        (∑ k ∈ Finset.Icc 1 n, p k * (k : ℝ) ^ 2) - μ ^ 2 := by
      have h1 : ∀ k ∈ Finset.Icc 1 n,
          p k * ((k : ℝ) - μ) ^ 2 = p k * (k : ℝ) ^ 2 - 2 * μ * (p k * (k : ℝ)) + μ ^ 2 * p k :=
        fun k _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hpμ, hp1]
      ring
    rw [hexpand]
    have hM2 : ∑ k ∈ Finset.Icc 1 n, p k * (k : ℝ) ^ 2 = M2 n t / Zv := by
      unfold M2
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by simp only [p]; ring
    rw [hM2]
    linarith [sq_nonneg μ]
  set Ω := Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 n)
  set P : (Fin m → ℕ) → ℝ := fun ω => ∏ i : Fin m, p (ω i)
  have hP_nonneg : ∀ ω, 0 ≤ P ω := fun ω => Finset.prod_nonneg fun i _ => hp_nonneg (ω i)
  have hP_sum : ∑ ω ∈ Ω, P ω = 1 := by
    simp only [P, Ω]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin m => Finset.Icc 1 n) (f := fun _ k => p k),
      Finset.prod_const, Finset.card_fin, hp1, one_pow]
  set Good := Ω.filter (fun ω => |(∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ| < Bw)
  set Bad := Ω.filter (fun ω => Bw ≤ |(∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ|)
  have hBad_bound : ∑ ω ∈ Bad, P ω ≤ 1 / 2 := by
    have h1 : Bw ^ 2 * ∑ ω ∈ Bad, P ω ≤
        ∑ ω ∈ Bad, P ω * ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have habs : Bw ≤ |(∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ| := (Finset.mem_filter.mp hω).2
      have hsq : Bw ^ 2 ≤ ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 := by
        calc Bw ^ 2 ≤ |(∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ| ^ 2 := pow_le_pow_left₀ hBw.le habs 2
          _ = ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 := sq_abs _
      have := mul_le_mul_of_nonneg_left hsq (hP_nonneg ω)
      linarith
    have h2 : ∑ ω ∈ Bad, P ω * ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 ≤
        ∑ ω ∈ Ω, P ω * ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω _ _ => mul_nonneg (hP_nonneg ω) (sq_nonneg _))
    have h3 : ∑ ω ∈ Ω, P ω * ((∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ) ^ 2 ≤
        (m : ℝ) * (M2 n t / Zv) := by
      rw [finset_iid_variance hp1 hpμ]
      exact mul_le_mul_of_nonneg_left hpvar_le (Nat.cast_nonneg m)
    have h4 : Bw ^ 2 * ∑ ω ∈ Bad, P ω ≤ (m : ℝ) * (M2 n t / Zv) := h1.trans (h2.trans h3)
    have h5 : ∑ ω ∈ Bad, P ω ≤ (m : ℝ) * M2 n t / (Zv * Bw ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : (m : ℝ) * (M2 n t / Zv) * Zv = (m : ℝ) * M2 n t := by field_simp
      nlinarith
    exact h5.trans hvar
  have hGood_ge : 1 / 2 ≤ ∑ ω ∈ Good, P ω := by
    have hpart : ∑ ω ∈ Good, P ω + ∑ ω ∈ Bad, P ω = ∑ ω ∈ Ω, P ω := by
      have hdisj : Disjoint Good Bad := by
        rw [Finset.disjoint_filter]
        intro ω _ h1 h2; linarith
      have hunion : Good ∪ Bad = Ω := by
        ext ω
        simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge |(∑ i : Fin m, (ω i : ℝ)) - (m : ℝ) * μ| Bw with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      rw [← Finset.sum_union hdisj, hunion]
    linarith
  -- Inject `Good` into `S_{n, m+1}` via `ω ↦ Fin.snoc ω (n - ∑ i, ω i)`
  set T := (Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Icc 1 n)).filter
    (fun v => ∑ i, v i = n)
  let φ : (Fin m → ℕ) → (Fin (m + 1) → ℕ) := fun ω => Fin.snoc ω (n - ∑ i, ω i)
  have hφ_mem : ∀ ω ∈ Good, φ ω ∈ T := by
    intro ω hω
    have hΩ := (Finset.mem_filter.mp hω).1
    have habs := (Finset.mem_filter.mp hω).2
    have hlt_real : (∑ i : Fin m, (ω i : ℝ)) < (n : ℝ) := by
      have := (abs_lt.mp habs).2; linarith
    have hlt_nat : ∑ i : Fin m, ω i < n := by
      have : ((∑ i : Fin m, ω i : ℕ) : ℝ) < (n : ℝ) := by rwa [Nat.cast_sum]
      exact_mod_cast this
    simp only [T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [φ, Fin.snoc_last]; omega
      · intro j
        simp only [φ, Fin.snoc_castSucc]
        exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hΩ j)
    · rw [Fin.sum_univ_castSucc]
      simp only [φ, Fin.snoc_castSucc, Fin.snoc_last]
      omega
  have hφ_inj : Set.InjOn φ Good := by
    intro ω₁ _ ω₂ _ h
    have := congr_arg Fin.init h
    simpa only [φ, Fin.init_snoc] using this
  have hterm : ∀ ω ∈ Good,
      Real.exp (L * t) * (Zv ^ m * P ω) ≤ ∏ i : Fin (m + 1), (oddDivs (φ ω i) : ℝ) := by
    intro ω hω
    have habs := (Finset.mem_filter.mp hω).2
    have hge_real : L ≤ ∑ i : Fin m, (ω i : ℝ) := by
      have := (abs_lt.mp habs).1; linarith
    have hlt_real : (∑ i : Fin m, (ω i : ℝ)) < (n : ℝ) := by
      have := (abs_lt.mp habs).2; linarith
    have hlt_nat : ∑ i : Fin m, ω i < n := by
      have : ((∑ i : Fin m, ω i : ℕ) : ℝ) < (n : ℝ) := by rwa [Nat.cast_sum]
      exact_mod_cast this
    have hZvP : Zv ^ m * P ω =
        (∏ i : Fin m, (oddDivs (ω i) : ℝ)) * Real.exp (-(∑ i : Fin m, (ω i : ℝ)) * t) := by
      simp only [P, p]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
        mul_div_cancel₀ _ (pow_ne_zero m hZv.ne'), Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hZvP, Fin.prod_univ_castSucc]
    simp only [φ, Fin.snoc_castSucc, Fin.snoc_last]
    have hd_last : (1 : ℝ) ≤ (oddDivs (n - ∑ i : Fin m, ω i) : ℝ) := by
      exact_mod_cast oddDivs_pos (by omega)
    have hprod_nonneg : 0 ≤ ∏ i : Fin m, (oddDivs (ω i) : ℝ) :=
      Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    have hexp_le : Real.exp (L * t) * Real.exp (-(∑ i : Fin m, (ω i : ℝ)) * t) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (L * t) *
            ((∏ i : Fin m, (oddDivs (ω i) : ℝ)) * Real.exp (-(∑ i : Fin m, (ω i : ℝ)) * t))
        = (∏ i : Fin m, (oddDivs (ω i) : ℝ)) *
            (Real.exp (L * t) * Real.exp (-(∑ i : Fin m, (ω i : ℝ)) * t)) := by ring
      _ ≤ (∏ i : Fin m, (oddDivs (ω i) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp_le hprod_nonneg
      _ ≤ (∏ i : Fin m, (oddDivs (ω i) : ℝ)) * (oddDivs (n - ∑ i : Fin m, ω i) : ℝ) :=
          mul_le_mul_of_nonneg_left hd_last hprod_nonneg
  calc Real.exp (L * t) * ((1 / 2) * Zv ^ m)
      ≤ Real.exp (L * t) * (Zv ^ m * ∑ ω ∈ Good, P ω) := by
        have hpos : 0 ≤ Real.exp (L * t) * Zv ^ m := by positivity
        nlinarith
    _ = ∑ ω ∈ Good, Real.exp (L * t) * (Zv ^ m * P ω) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ ω ∈ Good, ∏ i : Fin (m + 1), (oddDivs (φ ω i) : ℝ) := Finset.sum_le_sum hterm
    _ = ∑ v ∈ Good.image φ, ∏ i : Fin (m + 1), (oddDivs (v i) : ℝ) :=
        (Finset.sum_image (f := fun v : Fin (m + 1) → ℕ =>
          ∏ i : Fin (m + 1), (oddDivs (v i) : ℝ)) hφ_inj).symm
    _ ≤ compSum n (m + 1) := by
        unfold compSum
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨ω, hω, rfl⟩
          exact hφ_mem ω hω
        · intro _ _ _
          exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

/-! ### Section 5: Asymptotic helpers for `t n`, `S n`, `Z`, `M1`, `M2` -/

noncomputable def Sfun (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
noncomputable def tfun (n : ℕ) : ℝ := (1 / 2) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    rw [← this, Real.log_pow]; norm_num
  linarith

lemma eventually_log_ge (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ Real.log (n : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨⌈Real.exp M⌉₊ + 1, fun n hn => ?_⟩
  have h1 : Real.exp M ≤ (n : ℝ) := by
    have hceil : Real.exp M ≤ (⌈Real.exp M⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (⌈Real.exp M⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog := Real.log_le_log (Real.exp_pos M) h1
  rwa [Real.log_exp] at hlog

lemma log_pos_of_ge_three {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log (n : ℝ) := by
  apply Real.log_pos
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma Sfun_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Sfun n :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (log_pos_of_ge_three hn))

lemma tfun_pos {n : ℕ} (hn : 3 ≤ n) : 0 < tfun n := by
  unfold tfun
  have := log_pos_of_ge_three hn
  positivity

lemma n_mul_tfun {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) * tfun n = (1 / 2) * Sfun n := by
  unfold tfun Sfun
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) := log_pos_of_ge_three hn
  rw [Real.sqrt_div hlog.le, Real.sqrt_mul hn0.le]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  field_simp
  nlinarith

lemma two_tfun_mul_Sfun {n : ℕ} (hn : 3 ≤ n) : 2 * tfun n * Sfun n = Real.log (n : ℝ) := by
  unfold tfun Sfun
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) := log_pos_of_ge_three hn
  rw [Real.sqrt_div hlog.le, Real.sqrt_mul hn0.le]
  have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
    Real.mul_self_sqrt hlog.le
  field_simp
  linarith

lemma two_tfun_sq_mul_n {n : ℕ} (hn : 3 ≤ n) :
    2 * (tfun n) ^ 2 * (n : ℝ) = Real.log (n : ℝ) / 2 := by
  unfold tfun
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) := log_pos_of_ge_three hn
  rw [mul_pow, Real.sq_sqrt (div_nonneg hlog.le hn0.le)]
  field_simp

lemma log_inv_tfun {n : ℕ} (hn : 3 ≤ n) :
    Real.log (1 / tfun n) =
      (1 / 2) * Real.log (n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ)) + Real.log 2 := by
  unfold tfun
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) := log_pos_of_ge_three hn
  have h1 : 1 / ((1 / 2) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) =
      2 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [Real.sqrt_div hlog.le, Real.sqrt_div hn0.le]
    have hs1 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have hs2 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
    field_simp
  rw [h1, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (div_pos hn0 hlog)).ne',
    Real.log_sqrt (div_nonneg hn0.le hlog.le), Real.log_div hn0.ne' hlog.ne']
  ring

lemma eventually_tfun_le (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, tfun n ≤ c := by
  have h1 : ∀ᶠ n : ℕ in atTop, (4 / c ^ 4) ≤ (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨⌈4 / c ^ 4⌉₊ + 1, fun n hn => by
      have : 4 / c ^ 4 ≤ (⌈4 / c ^ 4⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈4 / c ^ 4⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith⟩
  filter_upwards [h1, Filter.eventually_ge_atTop 3] with n hn hn3
  unfold tfun
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := log_le_two_sqrt hn0
  have hdiv : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    rw [div_le_div_iff₀ hn0 hsq_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    nlinarith
  have hsqn : 2 / c ^ 2 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / c ^ 2)]
    apply Real.sqrt_le_sqrt
    have : (2 / c ^ 2) ^ 2 = 4 / c ^ 4 := by ring
    linarith
  have hdiv2 : Real.log (n : ℝ) / (n : ℝ) ≤ c ^ 2 := by
    calc Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := hdiv
      _ ≤ 2 / (2 / c ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqn
      _ = c ^ 2 := by field_simp
  have hrt : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ c := by
    calc Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hdiv2
      _ = c := Real.sqrt_sq hc.le
  linarith

lemma eventually_log_inv_tfun_div_log (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 / 2 - ε ≤ Real.log (1 / tfun n) / Real.log (n : ℝ) ∧
      Real.log (1 / tfun n) / Real.log (n : ℝ) ≤ 1 / 2 + ε := by
  have hM1 := eventually_log_ge (max 1 ((2 / ε) ^ 2))
  have hM2 := eventually_log_ge (Real.log 2 / ε)
  filter_upwards [hM1, hM2, Filter.eventually_ge_atTop 3] with n h1 h2 hn3
  have hlog1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) h1
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_sq : (2 / ε) ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) h1
  rw [log_inv_tfun hn3]
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog1
  have hloglog_le : Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ ε := by
    have hle := log_le_two_sqrt hlog_pos
    have hsqrt : 2 / ε ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / ε)]
      exact Real.sqrt_le_sqrt hlog_sq
    have hmul : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt hlog_pos.le
    rw [div_le_iff₀ hlog_pos]
    have hpos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have : 2 ≤ ε * Real.sqrt (Real.log (n : ℝ)) := by
      have := (div_le_iff₀ hε).mp hsqrt; linarith
    nlinarith
  have hlog2_le : Real.log 2 / Real.log (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlog_pos]
    have := (div_le_iff₀ hε).mp h2
    linarith
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsplit : ((1 / 2) * Real.log (n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ)) + Real.log 2) /
      Real.log (n : ℝ) =
      1 / 2 - (1 / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        Real.log 2 / Real.log (n : ℝ) := by
    field_simp
  rw [hsplit]
  constructor
  · have : 0 ≤ Real.log 2 / Real.log (n : ℝ) := div_nonneg hlog2_pos hlog_pos.le
    linarith
  · have : 0 ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
      div_nonneg hloglog_nonneg hlog_pos.le
    linarith

lemma eventually_np1_exp_neg_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2) ≤ c := by
  have hlog1 := eventually_log_ge 1
  have hN : ∀ᶠ n : ℕ in atTop, 12288 / c ≤ (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨⌈12288 / c⌉₊ + 1, fun n hn => by
      have : 12288 / c ≤ (⌈12288 / c⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈12288 / c⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith⟩
  filter_upwards [hlog1, hN, Filter.eventually_ge_atTop 4] with n hlog hbig hn4
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hnt : (1 / 4) * Real.sqrt (n : ℝ) ≤ (n : ℝ) * tfun n / 2 := by
    rw [n_mul_tfun hn3]
    unfold Sfun
    have : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have := Real.sqrt_le_sqrt this
    linarith
  -- `exp ((n * tfun n) / 2) ≥ exp (√n / 4) ≥ (√n / 4)^4 / 24 = n^2 / 6144`
  have hu : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hexp_ge : (n : ℝ) ^ 2 / 6144 ≤ Real.exp ((n : ℝ) * tfun n / 2) := by
    have h4 : ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ i ∈ Finset.range 5, ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum
        (f := fun i => ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    have hpow : ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 / 256 := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
      calc ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ^ 4
          = (1 / 4 : ℝ) ^ 4 * (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 / 256 := by rw [hsq]; ring
    rw [hpow] at h4
    norm_num [Nat.factorial] at h4
    have hmono := Real.exp_le_exp.mpr hnt
    linarith
  have hmul : Real.exp ((n : ℝ) * tfun n / 2) * Real.exp (-(n : ℝ) * tfun n / 2) = 1 := by
    rw [← Real.exp_add]
    have : (n : ℝ) * tfun n / 2 + -(n : ℝ) * tfun n / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hexp_le : Real.exp (-(n : ℝ) * tfun n / 2) ≤ 6144 / (n : ℝ) ^ 2 := by
    have hpos : 0 < Real.exp (-(n : ℝ) * tfun n / 2) := Real.exp_pos _
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    have hprod := mul_le_mul_of_nonneg_right hexp_ge hpos.le
    rw [hmul] at hprod
    linarith
  have hnp1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  calc ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2)
      ≤ (2 * (n : ℝ)) * (6144 / (n : ℝ) ^ 2) :=
        mul_le_mul hnp1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = 12288 / (n : ℝ) := by field_simp; ring
    _ ≤ c := by
        rw [div_le_iff₀ hn0]
        have := (div_le_iff₀ hc).mp hbig
        linarith

lemma auxF_le_inv {u : ℝ} (hu : 0 < u) : auxF u ≤ 1 / u := by
  unfold auxF
  have h1 : 0 < 1 - Real.exp (-u) := one_sub_exp_neg_pos hu
  have hlog := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1)
  rw [one_div, Real.log_inv] at hlog
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h2 : (1 - Real.exp (-u))⁻¹ - 1 = 1 / (Real.exp u - 1) := by
    have hne1 : 1 - Real.exp (-u) ≠ 0 := h1.ne'
    have hne2 : Real.exp u - 1 ≠ 0 := (exp_sub_one_pos hu).ne'
    field_simp
    nlinarith
  have h3 : 1 / (Real.exp u - 1) ≤ 1 / u :=
    one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])
  linarith

lemma auxG_le_three_div {u : ℝ} (hu : 0 < u) : auxG u ≤ 3 / u := by
  unfold auxG
  have hsum := Real.sum_le_exp_of_nonneg hu.le 3
  have hexp2 : u ^ 2 / 2 ≤ Real.exp u - 1 := by
    have h2 : 1 + u + u ^ 2 / 2 = ∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have h1 : u / (Real.exp u - 1) ≤ 2 / u := by
    rw [div_le_div_iff₀ (exp_sub_one_pos hu) hu]
    linarith
  have h2 : -Real.log (1 - Real.exp (-u)) ≤ 1 / u := auxF_le_inv hu
  have h3 : 2 / u + 1 / u = 3 / u := by ring
  linarith

lemma eventually_auxG_cutoff_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) ≤ c := by
  have hlog1 := eventually_log_ge 1
  have hN : ∀ᶠ n : ℕ in atTop, (18 / c) ^ 2 ≤ (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨⌈(18 / c) ^ 2⌉₊ + 1, fun n hn => by
      have : (18 / c) ^ 2 ≤ (⌈(18 / c) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈(18 / c) ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith⟩
  filter_upwards [hlog1, hN, Filter.eventually_ge_atTop 4] with n hlog hbig hn4
  have hn3 : 3 ≤ n := by omega
  set u := (2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n
  have hu_pos : 0 < u := by have := tfun_pos hn3; positivity
  have hK : (n : ℝ) / 3 ≤ 2 * ((n / 4 : ℕ) : ℝ) + 1 := by
    have hnat : n ≤ 3 * (2 * (n / 4) + 1) := by omega
    have : (n : ℝ) ≤ 3 * (2 * ((n / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hu_ge : (1 / 6) * Real.sqrt (n : ℝ) ≤ u := by
    have hnt : (1 / 2) * Real.sqrt (n : ℝ) ≤ (n : ℝ) * tfun n := by
      rw [n_mul_tfun hn3]; unfold Sfun
      have : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      linarith [Real.sqrt_le_sqrt this]
    have h1 := mul_le_mul_of_nonneg_right hK (tfun_pos hn3).le
    linarith
  have hsq : 18 / c ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 18 / c)]
    exact Real.sqrt_le_sqrt hbig
  have hu_ge2 : 3 / c ≤ u := by
    have : (1 / 6 : ℝ) * (18 / c) = 3 / c := by ring
    linarith
  calc auxG u ≤ 3 / u := auxG_le_three_div hu_pos
    _ ≤ 3 / (3 / c) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hu_ge2
    _ = c := by field_simp

lemma eventually_Z_div_Sfun (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 / 2 - ε ≤ Z n (tfun n) / Sfun n ∧ Z n (tfun n) / Sfun n ≤ 1 / 2 + ε := by
  have hε4 : 0 < min (ε / 4) (1 / 4) := by positivity
  set η := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := hε4
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  have hη_le1 : η ≤ 1 / 4 := min_le_right _ _
  have h1 := eventually_log_inv_tfun_div_log η hη_pos
  have h2 := eventually_tfun_le 1 zero_lt_one
  have h3 := eventually_log_ge (max 1 (3 / η))
  have h4 := eventually_np1_exp_neg_small η hη_pos
  have h5 := eventually_auxG_cutoff_small η hη_pos
  filter_upwards [h1, h2, h3, h4, h5, Filter.eventually_ge_atTop 4] with
    n hlogt ht1 hlogM hexp hG hn4
  have hn3 : 3 ≤ n := by omega
  have ht : 0 < tfun n := tfun_pos hn3
  have hS : 0 < Sfun n := Sfun_pos hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_three hn3
  have hlog1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogM
  have hlog3 : 3 / η ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogM
  have h2tS : 2 * tfun n * Sfun n = Real.log (n : ℝ) := two_tfun_mul_Sfun hn3
  constructor
  · -- Lower bound
    have hZlo := Z_lower ht hn4
    have hauxF_le : auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) ≤ η := by
      have hle : auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) ≤
          auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) := by
        unfold auxF auxG
        have hu : 0 < (2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n := by positivity
        have : 0 ≤ ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) /
            (Real.exp ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) - 1) :=
          div_nonneg hu.le (exp_sub_one_pos hu).le
        linarith
      linarith
    have hexp_le : Real.exp (-(n : ℝ) * tfun n / 2) ≤ η := by
      have hnp1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < Real.exp (-(n : ℝ) * tfun n / 2) := Real.exp_pos _
      nlinarith
    have hdiv_eq :
        ((1 - Real.exp (-(n : ℝ) * tfun n / 2)) *
          (Real.log (1 / tfun n) - auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n)) /
          (2 * tfun n)) / Sfun n =
        (1 - Real.exp (-(n : ℝ) * tfun n / 2)) *
          (Real.log (1 / tfun n) / Real.log (n : ℝ) -
            auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ)) := by
      rw [div_div, h2tS, mul_div_assoc, sub_div]
    have hlo1 : 1 - η ≤ 1 - Real.exp (-(n : ℝ) * tfun n / 2) := by linarith
    have hFdiv : auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ) ≤ η := by
      rw [div_le_iff₀ hlog_pos]; nlinarith
    have hlo2 : 1 / 2 - 2 * η ≤
        Real.log (1 / tfun n) / Real.log (n : ℝ) -
          auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ) := by
      linarith [hlogt.1]
    have hprod : (1 - η) * (1 / 2 - 2 * η) ≤ Z n (tfun n) / Sfun n := by
      calc (1 - η) * (1 / 2 - 2 * η)
          ≤ (1 - Real.exp (-(n : ℝ) * tfun n / 2)) *
              (Real.log (1 / tfun n) / Real.log (n : ℝ) -
                auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ)) :=
            mul_le_mul hlo1 hlo2 (by linarith) (by linarith)
        _ = ((1 - Real.exp (-(n : ℝ) * tfun n / 2)) *
              (Real.log (1 / tfun n) - auxF ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n)) /
              (2 * tfun n)) / Sfun n := hdiv_eq.symm
        _ ≤ Z n (tfun n) / Sfun n := div_le_div_of_nonneg_right hZlo hS.le
    nlinarith
  · -- Upper bound
    have hZup := Z_upper (n := n) ht
    have hdiv_eq : ((Real.log (1 / tfun n) + tfun n + 2) / (2 * tfun n)) / Sfun n =
        Real.log (1 / tfun n) / Real.log (n : ℝ) + (tfun n + 2) / Real.log (n : ℝ) := by
      rw [div_div, h2tS]; ring
    have h3div : (tfun n + 2) / Real.log (n : ℝ) ≤ η := by
      rw [div_le_iff₀ hlog_pos]
      have : 3 ≤ η * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hlog3; linarith
      linarith
    calc Z n (tfun n) / Sfun n
        ≤ ((Real.log (1 / tfun n) + tfun n + 2) / (2 * tfun n)) / Sfun n :=
          div_le_div_of_nonneg_right hZup hS.le
      _ = Real.log (1 / tfun n) / Real.log (n : ℝ) + (tfun n + 2) / Real.log (n : ℝ) := hdiv_eq
      _ ≤ (1 / 2 + η) + η := by linarith [hlogt.2]
      _ ≤ 1 / 2 + ε := by linarith

lemma eventually_M1_div_n (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ M1 n (tfun n) / (n : ℝ) ∧ M1 n (tfun n) / (n : ℝ) ≤ 1 + ε := by
  set η := min (ε / 10) (1 / 8)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ ε / 10 := min_le_left _ _
  have hη_le1 : η ≤ 1 / 8 := min_le_right _ _
  have h1 := eventually_log_inv_tfun_div_log η hη_pos
  have h2 := eventually_tfun_le 1 zero_lt_one
  have h3 := eventually_log_ge (max 1 ((2 + 2 * Real.exp 1) / η))
  have h4 := eventually_np1_exp_neg_small η hη_pos
  have h5 := eventually_auxG_cutoff_small η hη_pos
  filter_upwards [h1, h2, h3, h4, h5, Filter.eventually_ge_atTop 4] with
    n hlogt ht1 hlogM hexp hG hn4
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have ht : 0 < tfun n := tfun_pos hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_three hn3
  have hlog1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogM
  have hlogB : (2 + 2 * Real.exp 1) / η ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogM
  have h2t2n : 2 * (tfun n) ^ 2 * (n : ℝ) = Real.log (n : ℝ) / 2 := two_tfun_sq_mul_n hn3
  constructor
  · -- Lower bound
    have hM1lo := M1_lower ht hn4 (by linarith)
    have hdiv_eq :
        ((1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2)) *
          (Real.log (1 / tfun n) - auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n)) /
          (2 * (tfun n) ^ 2)) / (n : ℝ) =
        2 * (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2)) *
          (Real.log (1 / tfun n) / Real.log (n : ℝ) -
            auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ)) := by
      rw [div_div, h2t2n]; field_simp
    have hGdiv : auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ) ≤ η := by
      rw [div_le_iff₀ hlog_pos]; nlinarith
    have hlo1 : 1 - η ≤ 1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2) := by linarith
    have hlo2 : 1 / 2 - 2 * η ≤
        Real.log (1 / tfun n) / Real.log (n : ℝ) -
          auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ) := by
      linarith [hlogt.1]
    have hprod : 2 * (1 - η) * (1 / 2 - 2 * η) ≤ M1 n (tfun n) / (n : ℝ) := by
      calc 2 * (1 - η) * (1 / 2 - 2 * η)
          ≤ 2 * (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2)) *
              (Real.log (1 / tfun n) / Real.log (n : ℝ) -
                auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n) / Real.log (n : ℝ)) := by
            apply mul_le_mul (by linarith) hlo2 (by linarith) (by linarith)
        _ = ((1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * tfun n / 2)) *
              (Real.log (1 / tfun n) - auxG ((2 * ((n / 4 : ℕ) : ℝ) + 1) * tfun n)) /
              (2 * (tfun n) ^ 2)) / (n : ℝ) := hdiv_eq.symm
        _ ≤ M1 n (tfun n) / (n : ℝ) := div_le_div_of_nonneg_right hM1lo hn0.le
    nlinarith
  · -- Upper bound
    have hM1up := M1_upper (n := n) ht
    have hdiv_eq :
        ((Real.log (1 / tfun n) + tfun n + 1 + 2 * Real.exp (tfun n)) /
          (2 * (tfun n) ^ 2)) / (n : ℝ) =
        2 * (Real.log (1 / tfun n) / Real.log (n : ℝ)) +
          2 * ((tfun n + 1 + 2 * Real.exp (tfun n)) / Real.log (n : ℝ)) := by
      rw [div_div, h2t2n]; field_simp; ring
    have hexpt : Real.exp (tfun n) ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
    have hrem : (tfun n + 1 + 2 * Real.exp (tfun n)) / Real.log (n : ℝ) ≤ η := by
      rw [div_le_iff₀ hlog_pos]
      have : 2 + 2 * Real.exp 1 ≤ η * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hlogB; linarith
      linarith
    calc M1 n (tfun n) / (n : ℝ)
        ≤ ((Real.log (1 / tfun n) + tfun n + 1 + 2 * Real.exp (tfun n)) /
            (2 * (tfun n) ^ 2)) / (n : ℝ) := div_le_div_of_nonneg_right hM1up hn0.le
      _ = 2 * (Real.log (1 / tfun n) / Real.log (n : ℝ)) +
            2 * ((tfun n + 1 + 2 * Real.exp (tfun n)) / Real.log (n : ℝ)) := hdiv_eq
      _ ≤ 2 * (1 / 2 + η) + 2 * η := by linarith [hlogt.2]
      _ ≤ 1 + ε := by linarith

/-! ### Section 6: Upper bound, Lower bound, and main asymptotic equivalence -/

lemma eventually_log_B_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (B n) ≤ (1 + ε) * Sfun n := by
  filter_upwards [eventually_Z_div_Sfun ε hε, Filter.eventually_ge_atTop 3] with n hZ hn3
  have hS : 0 < Sfun n := Sfun_pos hn3
  have hup := log_B_le (t := tfun n) (by omega : 1 ≤ n)
  rw [n_mul_tfun hn3] at hup
  have hZle : Z n (tfun n) ≤ (1 / 2 + ε) * Sfun n := (div_le_iff₀ hS).mp hZ.2
  linarith

lemma eventually_log_B_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * Sfun n ≤ Real.log (B n) := by
  set δ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  -- Needed small tolerances
  have hZ_asym := eventually_Z_div_Sfun (min (δ / 8) (1 / 8)) (by positivity)
  have hM1_asym := eventually_M1_div_n (δ / 8) (by positivity)
  have ht_le1 := eventually_tfun_le 1 zero_lt_one
  -- We also need `Sfun n` large, `log n` large for Chebyshev, and `Sfun n ≤ n`
  have hlog_big := eventually_log_ge (max 1 (max (320 / δ) ((4 + Real.log 2) / (δ / 8))))
  have htfun_small := eventually_tfun_le (min (δ / 32) (1 / 4)) (by positivity)
  have hN_big : ∀ᶠ n : ℕ in atTop, (max (16 / δ) (8 / (δ / 8))) ^ 2 ≤ (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨⌈(max (16 / δ) (8 / (δ / 8))) ^ 2⌉₊ + 1, fun n hn => by
      have h1 : (max (16 / δ) (8 / (δ / 8))) ^ 2 ≤ (⌈(max (16 / δ) (8 / (δ / 8))) ^ 2⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈(max (16 / δ) (8 / (δ / 8))) ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith⟩
  filter_upwards [hZ_asym, hM1_asym, ht_le1, hlog_big, htfun_small, hN_big,
    Filter.eventually_ge_atTop 4] with n hZ hM1 ht1 hlogM htsmall hN hn4
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have ht : 0 < tfun n := tfun_pos hn3
  have hS : 0 < Sfun n := Sfun_pos hn3
  have hlog1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogM
  have hlog_cheb : 320 / δ ≤ Real.log (n : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogM)
  have hlog_const : (4 + Real.log 2) / (δ / 8) ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogM)
  have hS_ge_sqrt : Real.sqrt (n : ℝ) ≤ Sfun n := by
    unfold Sfun
    exact Real.sqrt_le_sqrt (by nlinarith only [hn0, hlog1])
  have hsqrt_big : max (16 / δ) (8 / (δ / 8)) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ max (16 / δ) (8 / (δ / 8)))]
    exact Real.sqrt_le_sqrt hN
  have hS_big1 : 16 / δ ≤ Sfun n := le_trans (le_max_left _ _) (hsqrt_big.trans hS_ge_sqrt)
  have hS_big2 : 8 / (δ / 8) ≤ Sfun n := le_trans (le_max_right _ _) (hsqrt_big.trans hS_ge_sqrt)
  -- Bounds on `Zv = Z n (tfun n)`
  set Zv := Z n (tfun n)
  have hZv_pos : 0 < Zv := Z_pos hn1
  have hZ_lo : (1 / 2 - min (δ / 8) (1 / 8)) * Sfun n ≤ Zv := (le_div_iff₀ hS).mp hZ.1
  have hZ_hi : Zv ≤ (1 / 2 + min (δ / 8) (1 / 8)) * Sfun n := (div_le_iff₀ hS).mp hZ.2
  have hZ_ge_38 : (3 / 8) * Sfun n ≤ Zv := by
    have hmin : min (δ / 8) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    nlinarith only [hZ_lo, hmin, hS]
  have hZ_le_58 : Zv ≤ (5 / 8) * Sfun n := by
    have hmin : min (δ / 8) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    nlinarith only [hZ_hi, hmin, hS]
  have hZ_big : 6 / δ ≤ Zv := by
    have : (3 / 8 : ℝ) * (16 / δ) = 6 / δ := by ring
    linarith
  have hZv_ge6 : 6 ≤ Zv := by
    have h1 := (div_le_iff₀ hδ_pos).mp hZ_big
    nlinarith only [h1, hδ_le_quarter, hZv_pos]
  -- Show `Sfun n ≤ n` and `Zv ≤ n`
  have hS_le_n : Sfun n ≤ (n : ℝ) := by
    have hnt : (n : ℝ) * tfun n = (1 / 2) * Sfun n := n_mul_tfun hn3
    have htle : tfun n ≤ 1 / 4 := le_trans htsmall (min_le_right _ _)
    nlinarith only [hnt, htle, hn0]
  have hZ_le_n : Zv ≤ (n : ℝ) := by linarith
  -- Choose `r = ⌊(1 - δ) * Zv⌋₊`
  set r := ⌊(1 - δ) * Zv⌋₊
  have hr_le_real : (r : ℝ) ≤ (1 - δ) * Zv := Nat.floor_le (mul_nonneg (by linarith) hZv_pos.le)
  have hr_ge_real : (1 - δ) * Zv - 1 ≤ (r : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - δ) * Zv)
    linarith
  have hr_ge2 : 2 ≤ r := by
    have h1 : (2 : ℝ) ≤ (1 - δ) * Zv := by nlinarith only [hδ_le_quarter, hZv_ge6]
    exact Nat.le_floor h1
  have hr_le_n : r ≤ n := by
    have h1 : (r : ℝ) ≤ (n : ℝ) := by nlinarith only [hr_le_real, hδ_pos, hZv_pos, hZ_le_n]
    exact_mod_cast h1
  have hrp1_le_Z : (r : ℝ) + 1 ≤ Zv := by
    have h1 : 6 ≤ δ * Zv := by
      have := (div_le_iff₀ hδ_pos).mp hZ_big; linarith
    linarith
  -- Set `m = r - 1` so `r = m + 1`
  set m := r - 1
  have hm_eq : m + 1 = r := by omega
  have hm_real : (m : ℝ) = (r : ℝ) - 1 := by
    have : 1 ≤ r := by omega
    rw [Nat.cast_sub this]; simp
  have hm_le_Z : (m : ℝ) ≤ Zv := by linarith
  -- Check ratio `(m : ℝ) / Zv`
  have hm_div_Z_lo : 1 - δ - 2 / Zv ≤ (m : ℝ) / Zv := by
    rw [le_div_iff₀ hZv_pos]
    have h2 : (2 / Zv) * Zv = 2 := div_mul_cancel₀ 2 hZv_pos.ne'
    have hmul : (1 - δ - 2 / Zv) * Zv = (1 - δ) * Zv - 2 := by linarith
    linarith
  have hm_div_Z_hi : (m : ℝ) / Zv ≤ 1 - δ := by
    rw [div_le_iff₀ hZv_pos]; linarith
  have h2_div_Z : 2 / Zv ≤ δ / 3 := by
    rw [div_le_iff₀ hZv_pos]
    have h1 := (div_le_iff₀ hδ_pos).mp hZ_big
    linarith
  -- Check mean `m * (M1 / Zv)`
  set M1v := M1 n (tfun n)
  have hM1_lo : (1 - δ / 8) * (n : ℝ) ≤ M1v := (le_div_iff₀ hn0).mp hM1.1
  have hM1_hi : M1v ≤ (1 + δ / 8) * (n : ℝ) := (div_le_iff₀ hn0).mp hM1.2
  have hM1_nonneg : 0 ≤ M1v := by nlinarith only [hM1_lo, hδ_le_quarter, hn0]
  have hmean_eq : (m : ℝ) * (M1v / Zv) = ((m : ℝ) / Zv) * M1v := by ring
  have hmean_hi : (m : ℝ) * (M1v / Zv) ≤ (1 - 3 * δ / 4) * (n : ℝ) := by
    rw [hmean_eq]
    have h1 : ((m : ℝ) / Zv) * M1v ≤ (1 - δ) * ((1 + δ / 8) * (n : ℝ)) :=
      mul_le_mul hm_div_Z_hi hM1_hi hM1_nonneg (by linarith)
    have h2 : (1 - δ) * (1 + δ / 8) ≤ 1 - 3 * δ / 4 := by nlinarith only [hδ_pos]
    have h3 : (1 - δ) * ((1 + δ / 8) * (n : ℝ)) ≤ (1 - 3 * δ / 4) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith
    linarith
  have hmean_lo : (1 - 3 * δ / 2) * (n : ℝ) ≤ (m : ℝ) * (M1v / Zv) := by
    rw [hmean_eq]
    have h1 : (1 - 4 * δ / 3) * ((1 - δ / 8) * (n : ℝ)) ≤ ((m : ℝ) / Zv) * M1v :=
      mul_le_mul (by linarith) hM1_lo (by nlinarith only [hδ_le_quarter, hn0]) (by linarith)
    have h2 : 1 - 3 * δ / 2 ≤ (1 - 4 * δ / 3) * (1 - δ / 8) := by nlinarith only [hδ_pos]
    have h3 : (1 - 3 * δ / 2) * (n : ℝ) ≤ (1 - 4 * δ / 3) * ((1 - δ / 8) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith
    linarith
  -- Apply Chebyshev with `Bw = (δ / 4) * n` and `L = (1 - 7 * δ / 4) * n`
  set Bw := (δ / 4) * (n : ℝ)
  set L := (1 - 7 * δ / 4) * (n : ℝ)
  have hBw_pos : 0 < Bw := by positivity
  have hhi : (m : ℝ) * (M1v / Zv) + Bw < (n : ℝ) := by
    simp only [Bw]
    have h1 : (1 - 3 * δ / 4) * (n : ℝ) + (δ / 4) * (n : ℝ) = (1 - δ / 2) * (n : ℝ) := by ring
    have h2 : (1 - δ / 2) * (n : ℝ) < (n : ℝ) := by nlinarith only [hδ_pos, hn0]
    linarith
  have hlo : L ≤ (m : ℝ) * (M1v / Zv) - Bw := by
    simp only [L, Bw]
    have h1 : (1 - 7 * δ / 4) * (n : ℝ) = (1 - 3 * δ / 2) * (n : ℝ) - (δ / 4) * (n : ℝ) := by ring
    linarith
  -- Variance condition `(m : ℝ) * M2 / (Zv * Bw^2) ≤ 1 / 2`
  have hvar : (m : ℝ) * M2 n (tfun n) / (Zv * Bw ^ 2) ≤ 1 / 2 := by
    have hM2 : M2 n (tfun n) ≤ 192 / (tfun n) ^ 4 := M2_upper ht ht1
    have hM2_nonneg : 0 ≤ M2 n (tfun n) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hstep1 : (m : ℝ) * M2 n (tfun n) / (Zv * Bw ^ 2) ≤ M2 n (tfun n) / Bw ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (m : ℝ) * M2 n (tfun n) * Bw ^ 2 ≤ Zv * M2 n (tfun n) * Bw ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm_le_Z hM2_nonneg) (sq_nonneg _)
      linarith
    have hstep2 : M2 n (tfun n) / Bw ^ 2 ≤ (192 / (tfun n) ^ 4) / Bw ^ 2 :=
      div_le_div_of_nonneg_right hM2 (sq_nonneg _)
    have ht4n2 : (tfun n) ^ 4 * (n : ℝ) ^ 2 = (Real.log (n : ℝ)) ^ 2 / 16 := by
      have h2t2 := two_tfun_sq_mul_n hn3
      have hsq : (2 * (tfun n) ^ 2 * (n : ℝ)) ^ 2 = (Real.log (n : ℝ) / 2) ^ 2 := by rw [h2t2]
      have h1 : (2 * (tfun n) ^ 2 * (n : ℝ)) ^ 2 = 4 * ((tfun n) ^ 4 * (n : ℝ) ^ 2) := by ring
      have h2 : (Real.log (n : ℝ) / 2) ^ 2 = (Real.log (n : ℝ)) ^ 2 / 4 := by ring
      linarith
    have hstep3 : (192 / (tfun n) ^ 4) / Bw ^ 2 = 49152 / (δ ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
      simp only [Bw]
      rw [div_div]
      have hden : (tfun n) ^ 4 * (δ / 4 * (n : ℝ)) ^ 2 =
          δ ^ 2 * (Real.log (n : ℝ)) ^ 2 / 256 := by
        calc (tfun n) ^ 4 * (δ / 4 * (n : ℝ)) ^ 2
            = (δ ^ 2 / 16) * ((tfun n) ^ 4 * (n : ℝ) ^ 2) := by ring
          _ = (δ ^ 2 / 16) * ((Real.log (n : ℝ)) ^ 2 / 16) := by rw [ht4n2]
          _ = δ ^ 2 * (Real.log (n : ℝ)) ^ 2 / 256 := by ring
      rw [hden, div_div_eq_mul_div]
      ring
    have hstep4 : 49152 / (δ ^ 2 * (Real.log (n : ℝ)) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 320 ≤ δ * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp hlog_cheb; linarith
      have h2 : (320 : ℝ) ^ 2 ≤ (δ * Real.log (n : ℝ)) ^ 2 := by nlinarith only [h1]
      have h3 : (δ * Real.log (n : ℝ)) ^ 2 = δ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
      linarith
    linarith
  have hcomp := compSum_lower_chebyshev hn1 ht hBw_pos hvar hhi hlo
  rw [hm_eq] at hcomp
  -- Combine with `B n ≥ (r!)⁻¹ * compSum n r`
  have hB_ge : (r.factorial : ℝ)⁻¹ * (Real.exp (L * tfun n) * ((1 / 2) * Zv ^ m)) ≤ B n := by
    calc (r.factorial : ℝ)⁻¹ * (Real.exp (L * tfun n) * ((1 / 2) * Zv ^ m))
        ≤ (r.factorial : ℝ)⁻¹ * compSum n r :=
          mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ B n := B_ge_term hr_le_n
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hlhs_pos : 0 < (r.factorial : ℝ)⁻¹ * (Real.exp (L * tfun n) * ((1 / 2) * Zv ^ m)) := by
    positivity
  have hlogB := Real.log_le_log hlhs_pos hB_ge
  rw [Real.log_mul (inv_ne_zero hfac_pos.ne') (by positivity),
    Real.log_inv,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp,
    Real.log_mul (by norm_num) (pow_ne_zero m hZv_pos.ne'),
    Real.log_pow,
    one_div, Real.log_inv] at hlogB
  -- Use elementary Stirling `log (r!) ≤ (r + 1) * log (r + 1) - r`
  have hstir := log_factorial_le r
  have hlog_rp1 : Real.log ((r : ℝ) + 1) ≤ Real.log Zv :=
    Real.log_le_log (by positivity) hrp1_le_Z
  have hstir2 : Real.log (r.factorial : ℝ) ≤ ((r : ℝ) + 1) * Real.log Zv - (r : ℝ) := by
    have : ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) * Real.log Zv :=
      mul_le_mul_of_nonneg_left hlog_rp1 (by positivity)
    linarith
  have hlogB2 : L * tfun n + (r : ℝ) - 2 * Real.log Zv - Real.log 2 ≤ Real.log (B n) := by
    rw [hm_real] at hlogB
    linarith
  -- Substitute `L * tfun n`, `r ≥ (1 - δ) * Zv - 1`, and bound `log Zv ≤ log n`
  have hLt : L * tfun n = (1 - 7 * δ / 4) * ((1 / 2) * Sfun n) := by
    simp only [L]
    rw [mul_assoc, n_mul_tfun hn3]
  have hlogZ_le : Real.log Zv ≤ Real.log (n : ℝ) := Real.log_le_log hZv_pos hZ_le_n
  -- Show `2 * log n ≤ (δ / 8) * Sfun n` via `2 * tfun n * Sfun n = log n` and `tfun n ≤ δ / 32`
  have hlog_le_S : 2 * Real.log (n : ℝ) ≤ (δ / 8) * Sfun n := by
    rw [← two_tfun_mul_Sfun hn3]
    have htle : tfun n ≤ δ / 32 := le_trans htsmall (min_le_left _ _)
    nlinarith only [htle, hS]
  have hconst_le_S : 1 + Real.log 2 ≤ (δ / 8) * Sfun n := by
    have h1 : 1 + Real.log 2 ≤ (δ / 8) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 8)).mp hlog_const
      linarith
    have hlog_le_S1 : Real.log (n : ℝ) ≤ Sfun n := by
      rw [← two_tfun_mul_Sfun hn3]
      have htle : tfun n ≤ 1 / 4 := le_trans htsmall (min_le_right _ _)
      nlinarith only [htle, hS]
    nlinarith only [h1, hlog_le_S1, hδ_pos]
  have hZ_lower_term : (1 - δ) * (1 / 2 - δ / 8) * Sfun n ≤ (1 - δ) * Zv := by
    have hmin : min (δ / 8) (1 / 8) ≤ δ / 8 := min_le_left _ _
    have h1 : (1 / 2 - δ / 8) * Sfun n ≤ Zv := by nlinarith only [hZ_lo, hmin, hS]
    nlinarith only [h1, hδ_le_quarter]
  -- Combine all lower-bound terms:
  -- `(1 - 7δ/4)/2 + (1 - δ)(1/2 - δ/8) - δ/8 - δ/8 = 1 - 7δ/4 + δ^2/8 ≥ 1 - 2δ ≥ 1 - ε`!
  have hcoef : 1 - ε ≤ (1 - 7 * δ / 4) * (1 / 2) + (1 - δ) * (1 / 2 - δ / 8) - δ / 8 - δ / 8 := by
    nlinarith only [hδ_pos, hδ_le_eps]
  have hmulS : (1 - ε) * Sfun n ≤
      ((1 - 7 * δ / 4) * (1 / 2) + (1 - δ) * (1 / 2 - δ / 8) - δ / 8 - δ / 8) * Sfun n :=
    mul_le_mul_of_nonneg_right hcoef hS.le
  have hexpand : ((1 - 7 * δ / 4) * (1 / 2) + (1 - δ) * (1 / 2 - δ / 8) - δ / 8 - δ / 8) * Sfun n =
      (1 - 7 * δ / 4) * ((1 / 2) * Sfun n) + (1 - δ) * (1 / 2 - δ / 8) * Sfun n -
        (δ / 8) * Sfun n - (δ / 8) * Sfun n := by ring
  linarith

theorem main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log ((a n : ℝ) / (n.factorial : ℝ)))
      (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_log_B_upper c hc, eventually_log_B_lower c hc,
    Filter.eventually_ge_atTop 3] with n hup hlo hn3
  have hS : 0 < Sfun n := Sfun_pos hn3
  change ‖Real.log (B n) - Sfun n‖ ≤ c * ‖Sfun n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hS, abs_le]
  constructor <;> linarith

end OMA_a294392_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294392.main :=
  OMA_a294392_Proof.main_proof

