import OMAStatements.S_aist_depolarizing_qubit_quantum_capacity_threshold
import Mathlib

namespace DepHelp
open OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold
open Filter Matrix
open scoped BigOperators ComplexOrder Matrix Topology

lemma kraus_zero {n : ℕ} (e : ErrorString n) :
    kraus 0 e = if e = 0 then 1 else 0 := by
  ext x y
  split_ifs with he
  · subst he
    simp only [kraus, Pi.zero_apply]
    have h1 : errorWeight 0 0 = 1 := by simp [errorWeight]
    have h2 : pauli 0 = 1 := by simp [pauli]
    simp only [h1, h2, Real.sqrt_one, Complex.ofReal_one, one_mul, Matrix.one_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      exact he (funext fun i => by simpa using not_exists.mp h i)
    simp only [kraus, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [errorWeight, hi]


lemma channel_zero {n : ℕ} (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    channelOutput 0 ρ = ρ := by
  unfold channelOutput
  rw [Finset.sum_eq_single (0 : ErrorString n)]
  · simp [kraus_zero]
  · intro e _ he
    simp [kraus_zero, he]
  · simp

lemma env_zero {n : ℕ} (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (h : ρ.trace = 1) :
    environmentOutput 0 ρ = Matrix.diagonal (fun e : ErrorString n => ((if e = 0 then 1 else 0 : ℝ) : ℂ)) := by
  ext e f
  unfold environmentOutput
  by_cases he : e = 0 <;> by_cases hf : f = 0
  · subst he; subst hf; simp [kraus_zero, h]
  · simp [kraus_zero, he, hf, eq_comm]
  · simp [kraus_zero, he, hf]
  · simp [kraus_zero, he, hf, Matrix.diagonal_apply]

lemma sum_eig_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hA : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (d i) := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have hr : (∏ i, (Polynomial.X - Polynomial.C ((d i : ℂ)))).roots =
      Finset.univ.val.map (fun i => (d i : ℂ)) := by
    rw [Finset.prod_eq_multiset_prod,
      show Finset.univ.val.map (fun i => Polynomial.X - Polynomial.C ((d i : ℂ))) =
        (Finset.univ.val.map (fun i => (d i : ℂ))).map (fun a => Polynomial.X - Polynomial.C a) by
          simp [Multiset.map_map]]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  rw [Matrix.charpoly_diagonal, hr] at h1
  have h2 : Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have := congrArg (Multiset.map Complex.re) h1
    simp only [Multiset.map_map] at this
    simpa [Function.comp_def] using this.symm
  have h3 := congrArg (fun m => (Multiset.map g m).sum) h2
  simp only [Multiset.map_map, Function.comp_def] at h3
  exact h3


lemma herm_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

lemma entropy_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    entropy (Matrix.diagonal (fun i => (d i : ℂ))) = (∑ i, Real.negMulLog (d i)) / Real.log 2 := by
  have hH := herm_diag d
  unfold entropy
  rw [dif_pos hH]
  congr 1
  convert sum_eig_diag d hH Real.negMulLog

lemma entropy_le {ι : Type} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (ht : A.trace = 1) : entropy A ≤ Real.log (Fintype.card ι) / Real.log 2 := by
  classical
  unfold entropy
  rw [dif_pos hA.1]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  have hnn : ∀ i, 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg
  have hsum : ∑ i, hA.1.eigenvalues i = 1 := by
    have h := hA.1.trace_eq_sum_eigenvalues
    rw [ht] at h
    have h2 : ((∑ i, hA.1.eigenvalues i : ℝ) : ℂ) = 1 := by
      rw [h]; push_cast; rfl
    exact_mod_cast h2
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun _ => 1 / N)
    (p := hA.1.eigenvalues) (fun i _ => by positivity) (by simp [Finset.card_univ, hN])
    (fun i _ => hnn i)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hJ
  have h3 : Real.negMulLog (1 / N) = Real.log N / N := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [h3] at hJ
  have := mul_le_mul_of_nonneg_left hJ hNpos.le
  rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul, mul_div_cancel₀ _ hNpos.ne'] at this
  exact this


lemma rate_zero (n : ℕ) (hn : 1 ≤ n) : capacityRate 0 n = 1 := by
  unfold capacityRate
  have hG : IsGreatest {v : ℝ | ∃ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ v = coherentInformation 0 ρ} (n : ℝ) := by
    have hlog : Real.log ((2 : ℝ) ^ n) / Real.log 2 = n := by
      rw [Real.log_pow]; field_simp [(Real.log_pos one_lt_two).ne']
    have henv : ∀ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ, ρ.trace = 1 →
        entropy (environmentOutput 0 ρ) = 0 := by
      intro ρ h
      rw [env_zero ρ h, entropy_diag]
      have : ∀ e : ErrorString n, Real.negMulLog (if e = 0 then 1 else 0) = 0 := by
        intro e; split_ifs <;> simp
      simp [this]
    have hcard : (Fintype.card (QubitBasis n) : ℝ) = 2 ^ n := by
      simp [QubitBasis]
    constructor
    · refine ⟨Matrix.diagonal (fun _ => (((1 : ℝ) / 2 ^ n : ℝ) : ℂ)), ?_, ?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n)
      · rw [Matrix.trace_diagonal]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : ((Fintype.card (QubitBasis n) : ℕ) : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
          rw [← hcard]; simp
        rw [this, ← Complex.ofReal_mul]
        rw [mul_one_div_cancel (by positivity)]
        simp
      · unfold coherentInformation
        have htr : (Matrix.diagonal (fun _ : QubitBasis n => (((1 : ℝ) / 2 ^ n : ℝ) : ℂ))).trace = 1 := by
          rw [Matrix.trace_diagonal]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : ((Fintype.card (QubitBasis n) : ℕ) : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
            rw [← hcard]; simp
          rw [this, ← Complex.ofReal_mul]
          rw [mul_one_div_cancel (by positivity)]
          simp
        rw [henv _ htr, channel_zero, entropy_diag]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero]
        rw [hcard, Real.negMulLog, one_div, Real.log_inv]
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [← hlog]
        field_simp
    · rintro v ⟨ρ, hρ, ht, rfl⟩
      unfold coherentInformation
      rw [henv ρ ht, channel_zero, sub_zero]
      have := entropy_le ρ hρ ht
      rw [hcard, hlog] at this
      exact this
  rw [hG.csSup_eq]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

lemma zero_mem : (0 : ℝ) ∈ positiveCapacityNoise := by
  refine ⟨⟨le_rfl, by norm_num⟩, 1, one_pos, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (rate_zero n hn).symm

end DepHelp

theorem OMA.solution : type_of% @OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold.main := by
  obtain ⟨p, hp⟩ := Real.exists_isLUB (s := OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold.positiveCapacityNoise)
    ⟨0, DepHelp.zero_mem⟩ ⟨1 / 3, fun q hq => hq.1.2⟩
  exact ⟨p, hp⟩
