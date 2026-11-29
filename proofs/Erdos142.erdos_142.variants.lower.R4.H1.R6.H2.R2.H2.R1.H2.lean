import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1
import Mathlib

/-!
# A greedy hitting set for a family of large rows

Step H2 of reduction R4.H1.R6.H2.R2.H2.R1 of Erdős 142 (reduction by @bennybuoy): if every x in
X has a row of at least m labels inside a nonempty label set L, and |L| log |X| < q m, then
some q labels hit every row. The standard greedy covering lemma.

Proof. For U ⊆ X the labels of L lie in at least |U| m rows of U in total, so some label lies
in at least |U| m / |L| of them (`avg`). Choosing labels greedily, after n steps at most
|X| (1 - m/|L|)^n rows are unhit (`greedy`). With n = q this is less than
|X| exp(-log |X|) = 1, so every row is hit (`hit`).
-/

namespace OMAHitting

open Finset

/-- Some label lies in at least |U| m / |L| of the rows indexed by U. -/
theorem avg (L : Finset ℕ) (row : ℕ → Finset ℕ) (m : ℕ) (hL : L.Nonempty) (U : Finset ℕ)
    (hU : ∀ x ∈ U, row x ⊆ L ∧ m ≤ (row x).card) :
    ∃ l : ℕ, U.card * m ≤ (U.filter (fun x => l ∈ row x)).card * L.card := by
  by_contra h
  push Not at h
  have hsum : ∑ l ∈ L, (U.filter (fun x => l ∈ row x)).card
      = ∑ x ∈ U, (row x).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hU x hx).1]
  have hlow : U.card * m ≤ ∑ x ∈ U, (row x).card := by
    have h1 := Finset.card_nsmul_le_sum U (fun x => (row x).card) m (fun x hx => (hU x hx).2)
    rwa [smul_eq_mul] at h1
  have hlt : ∑ l ∈ L, (U.filter (fun x => l ∈ row x)).card * L.card
      < ∑ _l ∈ L, U.card * m :=
    Finset.sum_lt_sum_of_nonempty hL (fun l _ => h l)
  rw [← Finset.sum_mul, hsum, Finset.sum_const, smul_eq_mul] at hlt
  have h2 : U.card * m * L.card ≤ (∑ x ∈ U, (row x).card) * L.card :=
    Nat.mul_le_mul_right _ hlow
  have h3 : L.card * (U.card * m) = U.card * m * L.card := Nat.mul_comm _ _
  omega

/-- Greedy choice of n labels leaves at most |X| (1 - m/|L|)^n rows unhit. -/
theorem greedy (X L : Finset ℕ) (row : ℕ → Finset ℕ) (m : ℕ) (hL : L.Nonempty)
    (hX : ∀ x ∈ X, row x ⊆ L ∧ m ≤ (row x).card) (hmL : m ≤ L.card) :
    ∀ n : ℕ, ∃ lab : Fin n → ℕ,
      ((X.filter (fun x => ∀ i, lab i ∉ row x)).card : ℝ)
        ≤ X.card * (1 - (m : ℝ) / L.card) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨lab, hlab⟩ := ih
    obtain ⟨U, hUdef⟩ : ∃ U : Finset ℕ, U = X.filter (fun x => ∀ i, lab i ∉ row x) :=
      ⟨_, rfl⟩
    rw [← hUdef] at hlab
    have hUX : ∀ x ∈ U, row x ⊆ L ∧ m ≤ (row x).card := by
      intro x hx
      rw [hUdef, Finset.mem_filter] at hx
      exact hX x hx.1
    obtain ⟨l0, hl0⟩ := avg L row m hL U hUX
    refine ⟨Fin.cons l0 lab, ?_⟩
    have hset : X.filter (fun x => ∀ i : Fin (n + 1), (Fin.cons l0 lab : Fin (n + 1) → ℕ) i ∉ row x)
        = U.filter (fun x => ¬ l0 ∈ row x) := by
      ext x
      simp only [Finset.mem_filter, hUdef, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => l0 ∈ row x)
    have hLR : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL.card_pos
    have h1 : (U.card : ℝ) * m ≤ ((U.filter (fun x => l0 ∈ row x)).card : ℝ) * L.card := by
      exact_mod_cast hl0
    have h2 : ((U.filter (fun x => l0 ∈ row x)).card : ℝ)
        + ((U.filter (fun x => ¬ l0 ∈ row x)).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (m : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hmL
    have hr0 : 0 ≤ 1 - (m : ℝ) / L.card := by
      rw [sub_nonneg, div_le_one hLR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ l0 ∈ row x)).card : ℝ)
        ≤ U.card * (1 - (m : ℝ) / L.card) := by
      have h4 : (U.card : ℝ) * m / L.card ≤ ((U.filter (fun x => l0 ∈ row x)).card : ℝ) := by
        rw [div_le_iff₀ hLR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (m : ℝ) / L.card) = U.card - U.card * m / L.card := by
        ring
      linarith
    calc ((U.filter (fun x => ¬ l0 ∈ row x)).card : ℝ)
        ≤ U.card * (1 - (m : ℝ) / L.card) := h3
      _ ≤ ((X.card : ℝ) * (1 - (m : ℝ) / L.card) ^ n) * (1 - (m : ℝ) / L.card) :=
          mul_le_mul_of_nonneg_right hlab hr0
      _ = (X.card : ℝ) * (1 - (m : ℝ) / L.card) ^ (n + 1) := by ring

/-- If |L| log |X| < q m then q labels hit every row. -/
theorem hit (X L : Finset ℕ) (row : ℕ → Finset ℕ) (m q : ℕ) (hL : L.Nonempty)
    (hX : ∀ x ∈ X, row x ⊆ L ∧ m ≤ (row x).card)
    (hq : (L.card : ℝ) * Real.log (X.card : ℝ) < (q : ℝ) * m) :
    ∃ labels : Fin q → ℕ, ∀ x ∈ X, ∃ t : Fin q, labels t ∈ row x := by
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · exact ⟨fun _ => 0, fun x hx => by rw [hXe] at hx; exact absurd hx (Finset.notMem_empty _)⟩
  obtain ⟨x0, hx0⟩ := hXne
  have hmL : m ≤ L.card := le_trans (hX x0 hx0).2 (Finset.card_le_card (hX x0 hx0).1)
  obtain ⟨lab, hlab⟩ := greedy X L row m hL hX hmL q
  refine ⟨lab, ?_⟩
  have hLR : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  have hXR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x0, hx0⟩
  have hr0 : 0 ≤ 1 - (m : ℝ) / L.card := by
    rw [sub_nonneg, div_le_one hLR]
    exact_mod_cast hmL
  have hρ : Real.log (X.card : ℝ) < (q : ℝ) * ((m : ℝ) / L.card) := by
    rw [← mul_div_assoc, lt_div_iff₀ hLR]
    linarith
  have hpow : (1 - (m : ℝ) / L.card) ^ q < Real.exp (-Real.log (X.card : ℝ)) := by
    calc (1 - (m : ℝ) / L.card) ^ q ≤ Real.exp (-((m : ℝ) / L.card)) ^ q :=
          pow_le_pow_left₀ hr0 (by linarith [Real.add_one_le_exp (-((m : ℝ) / L.card))]) _
      _ = Real.exp ((q : ℝ) * -((m : ℝ) / L.card)) := (Real.exp_nat_mul _ _).symm
      _ < Real.exp (-Real.log (X.card : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  have hsmall : ((X.filter (fun x => ∀ i, lab i ∉ row x)).card : ℝ) < 1 := by
    calc ((X.filter (fun x => ∀ i, lab i ∉ row x)).card : ℝ)
        ≤ X.card * (1 - (m : ℝ) / L.card) ^ q := hlab
      _ < X.card * Real.exp (-Real.log (X.card : ℝ)) := mul_lt_mul_of_pos_left hpow hXR
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hXR, mul_inv_cancel₀ hXR.ne']
  have hzero : (X.filter (fun x => ∀ i, lab i ∉ row x)).card = 0 := by
    have h : (X.filter (fun x => ∀ i, lab i ∉ row x)).card < 1 := by exact_mod_cast hsmall
    omega
  intro x hx
  by_contra hno
  have hmem : x ∈ X.filter (fun x => ∀ i, lab i ∉ row x) := by
    rw [Finset.mem_filter]
    exact ⟨hx, fun i hi => hno ⟨i, hi⟩⟩
  rw [Finset.card_eq_zero] at hzero
  rw [hzero] at hmem
  exact absurd hmem (Finset.notMem_empty _)

end OMAHitting

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1.H2 :=
  fun X L row m q hL hX hq => OMAHitting.hit X L row m q hL hX hq
