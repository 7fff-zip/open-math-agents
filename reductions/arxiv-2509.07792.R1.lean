import OMAStatements.S_arxiv_2509_07792

namespace OMA.R_arxiv_2509_07792_R1

open Complex Filter Asymptotics

def H1 : Prop :=
  (fun T : ℝ => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ~[atTop]
    (fun T : ℝ => T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)))

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (fun T : ℝ => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv n riemannZeta ρ) ~[atTop]
      (fun T : ℝ => (((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ))

def H3 : Prop :=
  RiemannHypothesis → ∀ k : ℕ, 2 ≤ k → ∀ n : Fin k → ℕ, (∀ j, 1 ≤ n j) →
    Tendsto (fun T : ℝ => OMA.S_arxiv_2509_07792.mixedMoment n T /
        ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) ^ (∑ j, n j + 1) : ℝ) : ℂ))
      atTop (nhds (OMA.S_arxiv_2509_07792.leadingConstant n : ℂ))

theorem ofReal_finsum {ι : Sort*} (g : ι → ℝ) :
    ((∑ᶠ i, g i : ℝ) : ℂ) = ∑ᶠ i, (g i : ℂ) :=
  Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective g

theorem ofReal_finsum_mem {α : Type*} (s : Set α) (f : α → ℝ) :
    ((∑ᶠ x ∈ s, f x : ℝ) : ℂ) = ∑ᶠ x ∈ s, (f x : ℂ) := by
  rw [ofReal_finsum]
  exact finsum_congr fun x => ofReal_finsum _

theorem isEquivalent_ofReal {u v : ℝ → ℝ} (h : u ~[atTop] v) :
    (fun T => (u T : ℂ)) ~[atTop] (fun T => (v T : ℂ)) := by
  unfold IsEquivalent at h ⊢
  rw [← isLittleO_norm_norm] at h ⊢
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using h

theorem bijOn_zeroOrdinates (hRH : RiemannHypothesis) (T : ℝ) :
    Set.BijOn (fun γ : ℝ => (1 / 2 + γ * I : ℂ)) (OMA.S_arxiv_2509_07792.zeroOrdinates T)
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro γ ⟨h0, hT, hz⟩
    refine ⟨hz, ?_, ?_⟩ <;> simpa using by assumption
  · intro a _ b _ h
    simpa using congrArg Complex.im h
  · rintro ρ ⟨hz, h0, hT⟩
    have htriv : ¬∃ m : ℕ, ρ = -2 * (m + 1) := by
      rintro ⟨m, rfl⟩
      simp at h0
    have hone : ρ ≠ 1 := by
      rintro rfl
      simp at h0
    have hre : ρ.re = 1 / 2 := hRH ρ hz htriv hone
    have hρ : (1 / 2 + (ρ.im : ℂ) * I : ℂ) = ρ := by
      apply Complex.ext <;> simp [hre]
    refine ⟨ρ.im, ⟨h0, hT, ?_⟩, hρ⟩
    rw [hρ]
    exact hz

theorem finsum_zeroOrdinates {M : Type*} [AddCommMonoid M] (hRH : RiemannHypothesis) (T : ℝ)
    (g : ℂ → M) :
    ∑ᶠ γ ∈ OMA.S_arxiv_2509_07792.zeroOrdinates T, g (1 / 2 + γ * I) =
      ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}, g ρ :=
  finsum_mem_eq_of_bijOn _ (bijOn_zeroOrdinates hRH T) fun _ _ => rfl

theorem zero_re_pos {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re := by
  by_contra h
  replace h := not_lt.mp h
  have hsre : 1 ≤ (1 - ρ).re := by simp; linarith
  have hsim : (1 - ρ).im ≠ 0 := by simpa using him
  have hn : ∀ n : ℕ, (1 - ρ) ≠ -n := by
    intro n hc
    apply hsim
    rw [hc]
    simp
  have h1 : (1 - ρ) ≠ 1 := by
    intro hc
    apply hsim
    rw [hc]
    simp
  have key := riemannZeta_one_sub hn h1
  rw [sub_sub_cancel, hz] at key
  have hcos : Complex.cos (Real.pi * (1 - ρ) / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have him' := congrArg Complex.im hk
    simp at him'
    exact him him'
  have hG : Complex.Gamma (1 - ρ) ≠ 0 := Complex.Gamma_ne_zero hn
  have hζ : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro hc
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hc.1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hG) hcos) hζ key.symm

theorem zeroSet_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  apply ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨hz, h0, hT⟩
  refine ⟨?_, by simpa [riemannZetaZeros] using hz⟩
  have hre1 : ρ.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  have hre0 := zero_re_pos hz h0.ne'
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + |T| := by
      rw [abs_of_pos hre0, abs_of_pos h0]
      linarith [le_abs_self T]

theorem leadingConstant_ne_zero {k : ℕ} (n : Fin k → ℕ) :
    OMA.S_arxiv_2509_07792.leadingConstant n ≠ 0 := by
  unfold OMA.S_arxiv_2509_07792.leadingConstant
  have h1 : ((-1 : ℝ)) ^ (∑ j, n j + k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (∏ j, ((n j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  have h3 : ((∑ j, n j + 1).factorial : ℝ) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero h1 h2) h3

theorem case_zero (h1 : H1) (hRH : RiemannHypothesis) (n : Fin 0 → ℕ) :
    OMA.S_arxiv_2509_07792.mixedMoment n ~[atTop] OMA.S_arxiv_2509_07792.mainTerm n := by
  have hm : OMA.S_arxiv_2509_07792.mixedMoment n = fun T =>
      ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ) : ℝ) : ℂ) := by
    funext T
    rw [ofReal_finsum_mem,
      ← finsum_zeroOrdinates hRH T fun ρ => ((analyticOrderNatAt riemannZeta ρ : ℝ) : ℂ)]
    simp [OMA.S_arxiv_2509_07792.mixedMoment, OMA.S_arxiv_2509_07792.zeroMultiplicity]
  have hc : OMA.S_arxiv_2509_07792.leadingConstant n = 1 := by
    simp [OMA.S_arxiv_2509_07792.leadingConstant]
  have ht : OMA.S_arxiv_2509_07792.mainTerm n = fun T =>
      ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) : ℝ) : ℂ) := by
    funext T
    rw [OMA.S_arxiv_2509_07792.mainTerm, hc]
    congr 1
    simp
  rw [hm, ht]
  exact isEquivalent_ofReal h1

theorem leadingConstant_one (n : Fin 1 → ℕ) :
    OMA.S_arxiv_2509_07792.leadingConstant n = (-1) ^ (n 0 + 1) / (n 0 + 1 : ℝ) := by
  simp only [OMA.S_arxiv_2509_07792.leadingConstant, Fin.sum_univ_one, Fin.prod_univ_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : ((n 0).factorial : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hf

theorem case_one (h2 : H2) (hRH : RiemannHypothesis) (n : Fin 1 → ℕ) (hn : ∀ j, 1 ≤ n j) :
    OMA.S_arxiv_2509_07792.mixedMoment n ~[atTop] OMA.S_arxiv_2509_07792.mainTerm n := by
  have hm : OMA.S_arxiv_2509_07792.mixedMoment n = fun T =>
      ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv (n 0) riemannZeta ρ := by
    funext T
    rw [← finsum_zeroOrdinates hRH T fun ρ =>
      (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv (n 0) riemannZeta ρ]
    simp [OMA.S_arxiv_2509_07792.mixedMoment, OMA.S_arxiv_2509_07792.zeroMultiplicity]
  have ht : OMA.S_arxiv_2509_07792.mainTerm n = fun T =>
      (((-1) ^ (n 0 + 1) / (n 0 + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n 0 + 1) : ℝ) : ℂ) := by
    funext T
    rw [OMA.S_arxiv_2509_07792.mainTerm, leadingConstant_one, Fin.sum_univ_one]
  rw [hm, ht]
  exact h2 (n 0) (hn 0)

theorem case_ge_two (h3 : H3) (hRH : RiemannHypothesis) {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ j, 1 ≤ n j) :
    OMA.S_arxiv_2509_07792.mixedMoment n ~[atTop] OMA.S_arxiv_2509_07792.mainTerm n := by
  have hc : (OMA.S_arxiv_2509_07792.leadingConstant n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (leadingConstant_ne_zero n)
  apply isEquivalent_of_tendsto_one
  have hlim := (h3 hRH k hk n hn).div_const (OMA.S_arxiv_2509_07792.leadingConstant n : ℂ)
  rw [div_self hc] at hlim
  refine hlim.congr fun T => ?_
  rw [Pi.div_apply, OMA.S_arxiv_2509_07792.mainTerm, mul_assoc,
    Complex.ofReal_mul (OMA.S_arxiv_2509_07792.leadingConstant n), div_div, mul_comm]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2509_07792.main := by
  intro h1 h2 h3 hRH k n hn
  match k, n, hn with
  | 0, n, _ => exact case_zero h1 hRH n
  | 1, n, hn => exact case_one h2 hRH n hn
  | k + 2, n, hn => exact case_ge_two h3 hRH (by omega) n hn

end OMA.R_arxiv_2509_07792_R1
