import OMAStatements.S_mo_365681
import Mathlib

namespace OMA.P_mo_365681

open OMA.S_mo_365681

noncomputable abbrev G : ℝ → ℝ := expNegInvGlue

noncomputable abbrev G' : ℝ → ℝ := deriv expNegInvGlue

lemma G_diff (t : ℝ) : DifferentiableAt ℝ G t :=
  (expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero t

lemma G'_cd : ContDiff ℝ 1 G' := by
  have h : ContDiff ℝ (1 + 1) expNegInvGlue := expNegInvGlue.contDiff
  exact (contDiff_succ_iff_deriv.mp h).2.2

lemma G'_diff (t : ℝ) : DifferentiableAt ℝ G' t :=
  G'_cd.differentiable one_ne_zero t

/-- The key vanishing: `G' x * G (-x) = 0`. -/
lemma key (x : ℝ) : G' x * G (-x) = 0 := by
  rcases lt_or_ge x 0 with hx | hx
  · have : G' x = 0 := by
      have h : (expNegInvGlue : ℝ → ℝ) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        exact expNegInvGlue.zero_of_nonpos (le_of_lt ht)
      simp only [G']
      rw [h.deriv_eq]
      simp
    rw [this, zero_mul]
  · have : G (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    rw [this, mul_zero]

/-- `p ↦ u p.1 * v p.2` has derivative with explicit partials. -/
lemma hasFDeriv_prod (u v : ℝ → ℝ) (p : ℝ × ℝ) (hu : DifferentiableAt ℝ u p.1)
    (hv : DifferentiableAt ℝ v p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => u q.1 * v q.2)
      (u p.1 • ((deriv v p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        v p.2 • ((deriv u p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => u q.1) ((deriv u p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have := hu.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    exact this
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => v q.2) ((deriv v p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have := hv.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    exact this
  exact h1.mul h2

lemma dx_two (u1 v1 u2 v2 : ℝ → ℝ) (hu1 : Differentiable ℝ u1) (hv1 : Differentiable ℝ v1)
    (hu2 : Differentiable ℝ u2) (hv2 : Differentiable ℝ v2) (p : ℝ × ℝ) :
    dx (fun q : ℝ × ℝ => u1 q.1 * v1 q.2 + u2 q.1 * v2 q.2) p =
      deriv u1 p.1 * v1 p.2 + deriv u2 p.1 * v2 p.2 := by
  have h := (hasFDeriv_prod u1 v1 p (hu1 _) (hv1 _)).add (hasFDeriv_prod u2 v2 p (hu2 _) (hv2 _))
  unfold dx
  rw [show (fun q : ℝ × ℝ => u1 q.1 * v1 q.2 + u2 q.1 * v2 q.2) =
    (fun q : ℝ × ℝ => u1 q.1 * v1 q.2) + (fun q : ℝ × ℝ => u2 q.1 * v2 q.2) from rfl, h.fderiv]
  simp
  ring

lemma dy_two (u1 v1 u2 v2 : ℝ → ℝ) (hu1 : Differentiable ℝ u1) (hv1 : Differentiable ℝ v1)
    (hu2 : Differentiable ℝ u2) (hv2 : Differentiable ℝ v2) (p : ℝ × ℝ) :
    dy (fun q : ℝ × ℝ => u1 q.1 * v1 q.2 + u2 q.1 * v2 q.2) p =
      u1 p.1 * deriv v1 p.2 + u2 p.1 * deriv v2 p.2 := by
  have h := (hasFDeriv_prod u1 v1 p (hu1 _) (hv1 _)).add (hasFDeriv_prod u2 v2 p (hu2 _) (hv2 _))
  unfold dy
  rw [show (fun q : ℝ × ℝ => u1 q.1 * v1 q.2 + u2 q.1 * v2 q.2) =
    (fun q : ℝ × ℝ => u1 q.1 * v1 q.2) + (fun q : ℝ × ℝ => u2 q.1 * v2 q.2) from rfl, h.fderiv]
  simp

noncomputable abbrev H : ℝ → ℝ := fun t => G (-t)

lemma G_d : Differentiable ℝ G := G_diff

lemma G'_d : Differentiable ℝ G' := G'_diff

lemma H_d : Differentiable ℝ H := G_d.comp differentiable_id.neg

lemma H_deriv (t : ℝ) : deriv H t = - G' (-t) := by
  have := deriv_comp_neg (f := G) (x := t)
  simpa using this

lemma H'_d : Differentiable ℝ (deriv H) := by
  have : deriv H = fun t => - G' (-t) := funext H_deriv
  rw [this]
  exact (G'_d.comp differentiable_id.neg).neg

lemma keyH (x : ℝ) : deriv H x * G x = 0 := by
  rw [H_deriv]
  have := key (-x)
  simp only [neg_neg] at this
  linarith [this]

lemma keyG (x : ℝ) : deriv G x * H x = 0 := key x

noncomputable def phi : ℝ × ℝ → ℝ := fun q => G q.1 * G q.2 + H q.1 * H q.2

end OMA.P_mo_365681

open OMA.S_mo_365681 OMA.P_mo_365681

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365681.main) := by
  intro hmain
  have hcd : ContDiffOn ℝ 2 phi Set.univ := by
    have g2 : ContDiff ℝ 2 G := expNegInvGlue.contDiff
    have h2 : ContDiff ℝ 2 H := g2.comp contDiff_neg
    apply ContDiff.contDiffOn
    unfold phi
    exact ((g2.comp contDiff_fst).mul (g2.comp contDiff_snd)).add
      ((h2.comp contDiff_fst).mul (h2.comp contDiff_snd))
  have hdy : dy phi = fun q : ℝ × ℝ => G q.1 * deriv G q.2 + H q.1 * deriv H q.2 := by
    funext q
    exact dy_two G G H H G_d G_d H_d H_d q
  have hpde : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), dx (dy phi) p * phi p = dx phi p * dy phi p := by
    intro p _
    have hdx : dx phi p = deriv G p.1 * G p.2 + deriv H p.1 * H p.2 :=
      dx_two G G H H G_d G_d H_d H_d p
    rw [hdx, hdy, dx_two G (deriv G) H (deriv H) G_d G'_d H_d H'_d p]
    simp only [phi]
    have ha := keyG p.1
    have hb := keyH p.1
    linear_combination (deriv G p.2 * H p.2 - G p.2 * deriv H p.2) * ha +
      (deriv H p.2 * G p.2 - H p.2 * deriv G p.2) * hb
  obtain ⟨l, r, hlr⟩ := hmain Set.univ isOpen_univ phi hcd hpde
  have g1 : 0 < G 1 := expNegInvGlue.pos_of_pos one_pos
  have gm : G (-1) = 0 := expNegInvGlue.zero_of_nonpos (by norm_num)
  have e1 := hlr (1, 1) trivial
  have e2 := hlr (-1, -1) trivial
  have e3 := hlr (1, -1) trivial
  simp only [phi, H, neg_neg, gm] at e1 e2 e3
  have hl1 : l 1 ≠ 0 := by
    intro h; rw [h] at e1; nlinarith
  have hr1 : r (-1) ≠ 0 := by
    intro h; rw [h] at e2; nlinarith
  have : l 1 * r (-1) = 0 := by linarith
  exact mul_ne_zero hl1 hr1 this
