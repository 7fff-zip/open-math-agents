import OMAStatements.S_oeis_a106369

/-!
Václav Kotěšovec's A106369 asymptotic for circular Carlitz compositions up to rotation.
Hadjicostas, J. Integer Sequences 20 (2017), Article 17.8.5, gives the exact
cyclic and rotation-quotient generating functions. Knopfmacher and Prodinger,
European J. Combinatorics 19 (1998), p. 580, identify the dominant simple pole
for ordinary Carlitz compositions. This proof derives the required rooted
enumeration by summing unequal-neighbor walks, extracts its dominant pole, and
bounds the rotation error by counting compositions of at most half the mass.
-/
namespace Carlitz
open Filter

private noncomputable def realAtom (r : ℝ) (n : ℕ) := r^(n+1)/(1+r^(n+1))
private noncomputable def profile (r : ℝ) := ∑' n, realAtom r n

private theorem geom {r : ℝ} (h0 : 0≤r) (h1 : r<1) :
    Summable (fun n : ℕ => r^(n+1)) := by
  simpa only [pow_succ] using (summable_geometric_of_lt_one h0 h1).mul_right r

private theorem atom_bound {r : ℝ} (hr : 0≤r) (n : ℕ) : ‖realAtom r n‖ ≤ r^(n+1) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold realAtom; positivity)]
  unfold realAtom
  have hp : 0 ≤ r^(n+1) := by positivity
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (r^(n+1))]

theorem real_summable {r : ℝ} (h0 : 0≤r) (h1 : r<1) : Summable (realAtom r) :=
  (geom h0 h1).of_norm_bounded (atom_bound h0)

theorem continuous_interval {l b : ℝ} (hl : 0≤l) (hb : l≤b) (h1 : b<1) :
    ContinuousOn profile (Set.Icc l b) := by
  change ContinuousOn (fun x => ∑' n, realAtom x n) _
  refine continuousOn_tsum (u := fun n => b^(n+1)) ?_ (geom (hl.trans hb) h1) ?_
  · intro n
    unfold realAtom
    refine (show ContinuousOn (fun x : ℝ => x^(n+1)) _ by fun_prop).div (show ContinuousOn (fun x : ℝ => 1+x^(n+1)) _ by fun_prop) ?_
    intro x hx
    have hh : 0≤x := hl.trans hx.1
    positivity
  · intro n x hx
    have hh : 0≤x := hl.trans hx.1
    exact (atom_bound hh n).trans (by gcongr; exact hx.2)

theorem profile_strict {r s : ℝ} (hr : 0≤r) (hrs : r<s) (hs : s<1) :
    profile r < profile s := by
  have h0 : 0 ≤ s := hr.trans hrs.le
  have h (i : ℕ) : realAtom r i < realAtom s i := by
    unfold realAtom
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have := pow_lt_pow_left₀ hrs hr (show i+1≠0 by omega)
    linarith
  exact (real_summable hr (hrs.trans hs)).tsum_lt_tsum (fun i => (h i).le) (h 0)
    (real_summable h0 hs)

theorem root_exists : ∃ r : ℝ, 1/2 < r ∧ r < 125/216 ∧ profile r = 1 := by
  have small : profile (1/2) < 1 := by
    have hs := geom (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    have he : (∑' n : ℕ, (1/2:ℝ)^(n+1)) = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    apply lt_of_lt_of_eq _ he
    apply (real_summable (by norm_num : (0:ℝ)≤1/2) (by norm_num)).tsum_lt_tsum (i:=0) _ _ hs
    · intro n
      exact (le_abs_self _).trans (atom_bound (by norm_num : (0:ℝ)≤1/2) n)
    · norm_num [realAtom]
  have large : 1 < profile (125/216) := by
    have h := (real_summable (by norm_num : (0:ℝ)≤125/216) (by norm_num)).sum_le_tsum
      (Finset.range 8) (fun n _ => by unfold realAtom; positivity)
    change _ ≤ profile _ at h
    apply lt_of_lt_of_le _ h
    norm_num [Finset.sum_range_succ,realAtom]
  have hi := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 125/216)
    (continuous_interval (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨r,hr,he⟩ := hi (show (1:ℝ)∈Set.Icc (profile (1/2)) (profile (125/216)) from ⟨small.le,large.le⟩)
  refine ⟨r,?_,?_,he⟩
  · rcases hr.1.lt_or_eq with h|h
    · exact h
    · rw [←h] at he; linarith
  · rcases hr.2.lt_or_eq with h|h
    · exact h
    · rw [h] at he; linarith

end Carlitz

namespace Carlitz
open Complex

private noncomputable def complexAtom (z : ℂ) (n : ℕ) := z^(n+1)/(1+z^(n+1))
private noncomputable def complexProfile (z : ℂ) := ∑' n, complexAtom z n

private theorem compareAtom (w : ℂ) (hw : ‖w‖<1) :
    (w/(1+w)).re ≤ ‖w‖/(1+‖w‖) ∧
    (w.re < ‖w‖ → (w/(1+w)).re < ‖w‖/(1+‖w‖)) := by
  have hr := Complex.re_le_norm w
  have hnorm : w.re*w.re+w.im*w.im = ‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hn : 1+w ≠ 0 := by
    intro h
    have he : w = -1 := by linear_combination h
    simp [he] at hw
  have hpos : 0 < Complex.normSq (1+w) := Complex.normSq_pos.mpr hn
  have hd : Complex.normSq (1+w)=1+2*w.re+‖w‖^2 := by
    simp [Complex.normSq_apply,←hnorm]; ring
  have hx : (w/(1+w)).re = (w.re+‖w‖^2)/Complex.normSq (1+w) := by
    rw [Complex.div_re, ← add_div]
    simp [←hnorm]; ring
  rw [hx]
  have hp : 0 < 1+‖w‖ := by positivity
  constructor
  · apply (div_le_div_iff₀ hpos hp).2
    rw [hd]; nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hw.le)]
  · intro h
    apply (div_lt_div_iff₀ hpos hp).2
    rw [hd]; nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hw)]

theorem complex_summable {z : ℂ} (hz : ‖z‖<1) : Summable (complexAtom z) := by
  have hg : Summable (fun n : ℕ => ‖z‖^(n+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖z‖
  apply (hg.div_const (1-‖z‖)).of_norm_bounded
  intro n
  have hh := norm_sub_norm_le (1:ℂ) (-(z^(n+1)))
  simp only [norm_one,norm_neg,sub_neg_eq_add, norm_pow] at hh
  have hle : ‖z‖^(n+1) ≤ ‖z‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
  unfold complexAtom
  rw [norm_div,norm_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

private theorem re_sum {z : ℂ} (hz : ‖z‖<1) :
   Summable (fun n => (complexAtom z n).re) :=
  (Complex.reCLM.summable (complex_summable hz))

theorem dominant_root {r : ℝ} (hu : r<1) (hroot : profile r=1)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hzero : complexProfile z=1) : z=(r:ℂ) := by
  have hz1 := lt_of_le_of_lt hz hu
  have hs := re_sum hz1
  have ht := real_summable (norm_nonneg z) hz1
  have hterm (n : ℕ) : (complexAtom z n).re ≤ realAtom ‖z‖ n := by
    have hp : ‖z^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz1 (by omega)
    simpa only [complexAtom,realAtom,norm_pow] using (compareAtom (z^(n+1)) hp).1
  have he : (∑' n, (complexAtom z n).re) = 1 := by
    rw [←Complex.re_tsum (complex_summable hz1)]; simpa [complexProfile] using congrArg Complex.re hzero
  have htot := hs.tsum_le_tsum hterm ht
  change _ ≤ profile ‖z‖ at htot
  rw [he] at htot
  have hrad : ‖z‖=r := by
    apply le_antisymm hz
    by_contra! h
    have hh := profile_strict (norm_nonneg _) h hu
    rw [hroot] at hh; linarith
  have hreal : z.re = ‖z‖ := by
    apply le_antisymm (Complex.re_le_norm z)
    by_contra! h
    have h0 : (complexAtom z 0).re < realAtom ‖z‖ 0 := by
      simpa only [complexAtom,realAtom,Nat.zero_add,pow_one] using (compareAtom z hz1).2 h
    have hlt := hs.tsum_lt_tsum hterm h0 ht
    change _ < profile ‖z‖ at hlt
    rw [he,hrad,hroot] at hlt; linarith
  have him : z.im=0 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,hreal] at h
    nlinarith [sq_nonneg z.im]
  exact Complex.ext (by simpa using hreal.trans hrad) (by simpa using him)

end Carlitz

namespace Carlitz
open Complex

theorem atom_est {b : ℝ} (hb : b<1) {z : ℂ} (hz : ‖z‖<b) (n : ℕ) :
    ‖complexAtom z n‖ ≤ b^(n+1)/(1-b) := by
  have h0 : 0 ≤ b := (norm_nonneg z).trans hz.le
  have hp : ‖z^(n+1)‖ ≤ b^(n+1) := by rw [norm_pow]; gcongr
  have hb' : b^(n+1) ≤ b := by
    rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 hb.le)
  have hh := norm_sub_norm_le (1:ℂ) (-(z^(n+1)))
  simp only [norm_one,norm_neg,sub_neg_eq_add] at hh
  unfold complexAtom
  rw [norm_div]
  exact div_le_div₀ (by positivity) hp (by linarith) (by linarith)

private theorem denom_ne {z : ℂ} (hz : ‖z‖<1) (n : ℕ) : 1+z^(n+1)≠0 := by
  intro h
  have h1 : z^(n+1) = -1 := by linear_combination h
  have hp : ‖z^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  simp [h1] at hp

private theorem atom_deriv {z : ℂ} (hz : ‖z‖<1) (n : ℕ) :
    HasDerivAt (fun w => complexAtom w n) ((n+1:ℕ)*z^n/(1+z^(n+1))^2) z := by
  have hp := hasDerivAt_pow (n+1) z
  have hd := hp.div (hp.const_add 1) (denom_ne hz n)
  apply hd.congr_deriv
  simp only [Nat.add_sub_cancel]
  ring

theorem atom_diff {b : ℝ} (hb : b<1) (n : ℕ) :
    DifferentiableOn ℂ (fun z => complexAtom z n) (Metric.ball 0 b) := by
  intro z hz
  have h : ‖z‖ < b := by simpa using hz
  exact (atom_deriv (h.trans hb) n).differentiableAt.differentiableWithinAt

private theorem majorant {b : ℝ} (h0 : 0≤b) (h1 : b<1) :
    Summable (fun n : ℕ => b^(n+1)/(1-b)) := by
  simpa only [pow_succ] using ((summable_geometric_of_lt_one h0 h1).mul_right b).div_const (1-b)

theorem profile_holomorphic {b : ℝ} (h0 : 0≤b) (h1 : b<1) :
    DifferentiableOn ℂ complexProfile (Metric.ball 0 b) := by
  apply Complex.differentiableOn_tsum_of_summable_norm (majorant h0 h1) (atom_diff h1) Metric.isOpen_ball
  intro n z hz; exact atom_est h1 (by simpa using hz) n

theorem positive_derivative {r : ℝ} (hr : 0<r) (hu : r<1) :
    0 < (deriv complexProfile (r:ℂ)).re := by
  let b := (r+1)/2
  have rb : r < b := by dsimp [b]; linarith
  have b1 : b < 1 := by dsimp [b]; linarith
  have hh := Complex.hasSum_deriv_of_summable_norm (majorant (hr.le.trans rb.le) b1) (atom_diff b1)
    Metric.isOpen_ball (fun n z hz => atom_est b1 (by simpa using hz) n)
    (z:=(r:ℂ)) (by simpa [Complex.norm_real,abs_of_pos hr] using rb)
  have hd (n : ℕ) : deriv (fun w => complexAtom w n) (r:ℂ) =
      (((n+1:ℕ):ℝ)*r^n/(1+r^(n+1))^2:ℝ) := by
    rw [(atom_deriv (by simpa [Complex.norm_real,abs_of_pos hr] using hu) n).deriv]; push_cast; rfl
  simp_rw [hd] at hh
  have hR := Complex.reCLM.hasSum hh
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at hR
  change HasSum _ (deriv complexProfile (r:ℂ)).re at hR
  rw [←hR.tsum_eq]
  apply hR.summable.tsum_pos (fun _ => by positivity) 0
  positivity

end Carlitz

namespace Carlitz
open Filter Topology Complex Metric

theorem real_profile_agrees {r : ℝ} (hr : 0 ≤ r) (hb : r<1) :
    complexProfile (r:ℂ) = (profile r:ℂ) := by
  have h := Complex.ofRealCLM.hasSum (real_summable hr hb).hasSum
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro n
    simp [complexAtom,realAtom]
  · rfl

/-- A nonvanishing function on a closed complex disk stays nonvanishing on a slightly
larger closed disk when it is continuous past the boundary. -/
private theorem enlarge {q : ℂ → ℂ} {r b : ℝ} (hb : r<b)
    (hc : ContinuousOn q (closedBall 0 b)) (hn : ∀ z : ℂ, ‖z‖≤r → q z≠0) :
    ∃ R : ℝ, r<R ∧ R≤b ∧ ∀ z : ℂ, ‖z‖≤R → q z≠0 := by
  let S := closedBall (0:ℂ) b ∩ q ⁻¹' {0}
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hcompact : IsCompact S := (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed Set.inter_subset_left
  by_cases hne : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hne continuous_norm.continuousOn
    have hqr : q z=0 := hz.2
    have hx : r<‖z‖ := lt_of_not_ge (fun h => hn z h hqr)
    have hzb : ‖z‖≤b := by simpa using hz.1
    refine ⟨(r+‖z‖)/2,by linarith,by linarith,?_⟩
    intro x hle hzero
    have hxS : x ∈ S := ⟨by simp only [mem_closedBall,dist_zero_right]; linarith, hzero⟩
    have hm := hmin hxS
    dsimp at hm
    linarith
  · refine ⟨b,hb,le_rfl,?_⟩
    intro x hx hzero
    exact hne ⟨x, (show x ∈ closedBall 0 b by simpa using hx), hzero⟩

/-- Removing the simple zero by divided differences gives a holomorphic nonvanishing
factor on a closed disk of radius strictly larger than the dominant root. -/
theorem regular_factor {r : ℝ} (hr : 0<r) (hb : r<1) (hroot : profile r=1) :
    ∃ R : ℝ, r<R ∧ R<1 ∧
      DifferentiableOn ℂ (dslope complexProfile (r:ℂ)) (closedBall 0 R) ∧
      ∀ z : ℂ, ‖z‖≤R → dslope complexProfile (r:ℂ) z≠0 := by
  let u := (r+1)/2
  let b := (r+u)/2
  have hu : r<u := by dsimp [u]; linarith
  have hu1 : u<1 := by dsimp [u]; linarith
  have hru : r<b := by dsimp [b]; linarith
  have hbu : b<u := by dsimp [b]; linarith
  have hh := profile_holomorphic (hr.le.trans hu.le) hu1
  have hq := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
    (show (r:ℂ) ∈ ball 0 u by simpa [Complex.norm_real,abs_of_pos hr] using hu))).2 hh
  have hbase : complexProfile (r:ℂ)=1 := by rw [real_profile_agrees hr.le hb,hroot,Complex.ofReal_one]
  have hn (z : ℂ) (hz : ‖z‖ ≤ r) : dslope complexProfile (r:ℂ) z≠0 := by
    by_cases e : z=(r:ℂ)
    · subst z; rw [dslope_same]
      have hh := positive_derivative hr hb
      intro x; rw [x] at hh; simp at hh
    · intro h
      have hh := sub_smul_dslope complexProfile (r:ℂ) z
      rw [h,smul_zero, hbase] at hh
      exact e (dominant_root hb hroot hz (by linear_combination -hh))
  obtain ⟨R,hR,hRb,hqR⟩ := enlarge hru (hq.continuousOn.mono (closedBall_subset_ball hbu)) hn
  exact ⟨R,hR,(hRb.trans_lt hbu).trans hu1,hq.mono (closedBall_subset_ball (hRb.trans_lt hbu)),hqR⟩

end Carlitz

namespace Carlitz
open Filter Topology Complex Metric

/-- Multiplying a logarithmic derivative by the variable produces a pole of coefficient one. -/
theorem remove_pole {r : ℝ} (hr : 0<r) (hb : r<1) (hroot : profile r=1) :
    ∃ R : ℝ, r<R ∧ R<1 ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      (fun z => z*deriv complexProfile z/(1-complexProfile z) - (1-z/(r:ℂ))⁻¹) =ᶠ[𝓝 0] g := by
  obtain ⟨R,hR,hbR,hd,hn⟩ := regular_factor hr hb hroot
  let q := dslope complexProfile (r:ℂ)
  have hq : DifferentiableOn ℂ q (ball 0 R) := hd.mono ball_subset_closedBall
  have hq' := hq.deriv isOpen_ball
  have hrz : complexProfile (r:ℂ)=1 := by rw [real_profile_agrees hr.le hb,hroot,ofReal_one]
  have he : complexProfile = fun z => (z-(r:ℂ))*q z+1 := by
    funext z
    have h := sub_smul_dslope complexProfile (r:ℂ) z
    rw [smul_eq_mul,hrz] at h
    linear_combination -h
  refine ⟨R,hR,hbR,fun z => -1-z*deriv q z/q z,?_,?_⟩
  · refine (show DifferentiableOn ℂ (fun _ : ℂ => (-1:ℂ)) _ by fun_prop).sub ((differentiableOn_id.mul hq').div hq ?_)
    intro z hz
    exact hn z (by simpa using (ball_subset_closedBall hz))
  · have hball : ball (0:ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ (hr.trans hR)
    have haway : {z : ℂ | z ≠ (r:ℂ)} ∈ 𝓝 0 :=
      (isClosed_singleton (X:=ℂ) (x:=(r:ℂ))).isOpen_compl.mem_nhds
        (by simpa using (Ne.symm (show (r:ℂ)≠0 by exact_mod_cast hr.ne')))
    filter_upwards [hball,haway] with z hz hne
    have hzq : q z ≠ 0 := hn z (by simpa using (ball_subset_closedBall hz))
    have hdiff := (hq z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdif := (((hasDerivAt_id z).sub_const (r:ℂ)).mul hdiff.hasDerivAt).add_const 1
    have hd' : deriv complexProfile z = q z+(z-r)*deriv q z := by
      rw [he]; simpa using hdif.deriv
    rw [hd',congrFun he z]
    have hh : 1-((z-(r:ℂ))*q z+1) = -(z-r)*q z := by ring
    rw [hh]
    have hr₀ : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    have hzr : z-(r:ℂ)≠0 := sub_ne_zero.mpr hne
    have ha : 1-z/(r:ℂ) = -(z-r)/r := by field_simp; ring
    rw [ha,inv_div]
    field_simp
    ring

end Carlitz
open scoped NNReal

namespace Carlitz
open Complex Metric Filter Topology

private noncomputable def weighted (z : ℂ) := ∑' n : ℕ, (n+1:ℂ)*complexAtom z n
private noncomputable def jet (z : ℂ) := z * deriv complexProfile z/(1-complexProfile z)-weighted z

private theorem weighted_holomorphic {b : ℝ} (hb : 0≤b) (h1 : b<1) :
    DifferentiableOn ℂ weighted (ball 0 b) := by
  have hu : Summable (fun n : ℕ => (n:ℝ)*b^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖b‖<1 by simpa [Real.norm_eq_abs,abs_of_nonneg hb] using h1)
  have hw := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)*b^n) 1).2 hu
  apply Complex.differentiableOn_tsum_of_summable_norm (hw.div_const (1-b)) _ isOpen_ball
  · intro n z hz
    have h := atom_est h1 (by simpa using hz) n
    rw [norm_mul,show (n:ℂ)+1=((n+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    calc
      _ ≤ ((n+1:ℕ):ℝ)*(b^(n+1)/(1-b)) := by gcongr
      _ = _ := by ring
  · intro n; exact (atom_diff h1 n).const_mul _

theorem jet_extension {r : ℝ} (hr : 0<r) (hb : r<1) (hroot : profile r=1) :
    ∃ (R : ℝ≥0) (g : ℂ → ℂ), r < R ∧ DifferentiableOn ℂ g (closedBall 0 R) ∧
       (fun z => jet z-(1-z/(r:ℂ))⁻¹) =ᶠ[𝓝 0] g := by
  obtain ⟨U,hU,hu,g,hg,hf⟩ := remove_pole hr hb hroot
  let R : ℝ≥0 := ⟨(r+U)/2,(by linarith)⟩
  have hR : (R:ℝ)<U := by change (r+U)/2<U; linarith
  refine ⟨R,fun z => g z-weighted z,(by change r < (r+U)/2; linarith),?_,?_⟩
  · exact (hg.sub (weighted_holomorphic (hr.le.trans hU.le) hu)).mono (closedBall_subset_ball hR)
  · filter_upwards [hf] with z hz
    unfold jet
    linear_combination hz

end Carlitz

namespace Carlitz
open Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal

private theorem pole_series {r : ℝ} (hr : 0<r) :
    HasFPowerSeriesAt (fun z : ℂ => (1-z/(r:ℂ))⁻¹)
      (ofScalars ℂ (fun n : ℕ => ((r:ℂ)⁻¹)^n)) 0 := by
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(R:ℝ≥0∞), ?_, by exact_mod_cast (show 0 < R from hr), ?_⟩
  · apply le_radius_of_bound _ 1
    intro n
    simp only [ofScalars_norm,norm_pow, norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    change (r⁻¹)^n*r^n ≤ 1
    rw [←mul_pow,inv_mul_cancel₀ hr.ne',one_pow]
  · intro z hz
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right] at hz
    change ‖z‖ < r at hz
    have hn : ‖z/(r:ℂ)‖ < 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (div_lt_one hr).2 hz
    simpa only [ofScalars_apply_eq, smul_eq_mul, div_pow, mul_pow, inv_pow, div_eq_mul_inv, mul_comm, zero_add]
      using hasSum_geometric_of_norm_lt_one hn

theorem analytic_transfer {a : ℕ → ℝ} {f : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hgen : HasFPowerSeriesAt f (ofScalars ℂ fun n => (a n:ℂ)) 0)
    (hext : ∃ (R : ℝ≥0) (g : ℂ → ℂ), r < R ∧
      DifferentiableOn ℂ g (Metric.closedBall 0 R) ∧
      (fun z => f z-(1-z/(r:ℂ))⁻¹) =ᶠ[𝓝 0] g) :
    Tendsto (fun n => a n*r^n) atTop (𝓝 1) := by
  obtain ⟨R,g,hR,hg,he⟩ := hext
  have h0 : 0 < R := by exact_mod_cast (hr.trans hR)
  have hh := (hgen.sub (pole_series hr)).eq_formalMultilinearSeries_of_eventually
    (hg.hasFPowerSeriesOnBall h0).hasFPowerSeriesAt he
  have hm : (r:ℂ) ∈ Metric.eball 0 (R:ℝ≥0∞) := by
    simpa [Metric.eball_coe,Metric.mem_ball,Complex.norm_real,abs_of_pos hr] using hR
  have hsum := (hg.hasFPowerSeriesOnBall h0).hasSum hm
  rw [←hh,←ofScalars_sub] at hsum
  have hT := Complex.continuous_re.continuousAt.tendsto.comp hsum.summable.tendsto_atTop_zero
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : Tendsto (fun n => a n*r^n-1) atTop (𝓝 0) := by
    convert hT using 1
    · funext n
      simp only [Function.comp_apply, ofScalars_apply_eq, Pi.sub_apply, smul_eq_mul,sub_mul]
      rw [show ((r:ℂ)⁻¹)^n*(r:ℂ)^n=1 by rw [←mul_pow,inv_mul_cancel₀ hr0,one_pow]]
      simp only [Complex.sub_re, Complex.one_re, ←Complex.ofReal_mul, ←Complex.ofReal_pow, Complex.ofReal_re]
    · simp
  simpa using ht.add_const 1

end Carlitz

namespace Carlitz

/-- A rooted circular list of total n and length at least two contributes its
total divided by its length, once per distinct ordered list. -/
private noncomputable def rooted (n : ℕ) : ℝ := ∑' w : List ℕ,
  if 2 ≤ w.length ∧ w.sum=n ∧ (∀ x ∈ w, 0<x) ∧
      (w ++ w.take 1).IsChain (· ≠ ·)
  then (n:ℝ)/w.length else 0

theorem rooted_nonneg (n : ℕ) : 0 ≤ rooted n := by
  apply tsum_nonneg
  intro w
  split <;> positivity

end Carlitz



namespace CarlitzWords

def Proper (w : List ℕ) : Prop := 2≤w.length ∧ (w ++ w.take 1).IsChain (· ≠ ·)

instance (w : List ℕ) : Decidable (Proper w) := by unfold Proper; infer_instance

theorem sum_lists (n : ℕ) (F : List ℕ → ℝ) :
    (∑' w : List ℕ, if w.sum=n ∧ (∀ x∈w, 0<x) then F w else 0) =
    ∑ c : Composition n, F c.blocks := by
  classical
  let S := (Finset.univ : Finset (Composition n)).image Composition.blocks
  have mem (w : List ℕ) : w ∈ S ↔ w.sum=n ∧ ∀ x∈w, 0<x := by
    constructor
    · intro h; obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨c.blocks_sum,fun _ hx => c.blocks_pos hx⟩
    · rintro ⟨hs,hp⟩; exact Finset.mem_image.mpr ⟨⟨w,fun hx => hp _ hx,hs⟩,Finset.mem_univ _,rfl⟩
  rw [tsum_eq_sum (s:=S) (fun w h => if_neg (fun q => h ((mem w).2 q)))]
  calc
    _ = ∑ w ∈ S, F w := by apply Finset.sum_congr rfl; intro w hw; exact if_pos ((mem w).1 hw)
    _ = _ := Finset.sum_image (by intro c _ d _ h; exact Composition.ext h)

private theorem cyclic_one (w : List ℕ) :
    ((w.rotate 1) ++ (w.rotate 1).take 1).IsChain (· ≠ ·) ↔
      (w ++ w.take 1).IsChain (· ≠ ·) := by
  cases w with
  | nil => simp
  | cons a w =>
    cases w with
    | nil => simp
    | cons b t =>
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append,
        List.take_succ_cons,List.take_zero]
      change ((b::t ++ [a]) ++ [b]).IsChain (· ≠ ·) ↔ (a::b::(t++[a])).IsChain (· ≠ ·)
      rw [List.isChain_append,List.isChain_cons_cons]
      have eh : (b::(t++[a])).getLast? = some a := by
        change ((b::t)++[a]).getLast? = some a
        exact List.getLast?_concat
      simp [eh,and_comm]

theorem proper_rotate (w : List ℕ) (j : ℕ) : Proper (w.rotate j) ↔ Proper w := by
  have one (v : List ℕ) : Proper (v.rotate 1) ↔ Proper v := by
    unfold Proper; rw [List.length_rotate,cyclic_one]
  induction j with
  | zero => simp
  | succ j ih => simpa only [List.rotate_rotate] using (one (w.rotate j)).trans ih

def rot {n : ℕ} (j : ℕ) (c : Composition n) : Composition n where
  blocks := c.blocks.rotate j
  blocks_pos := fun h => c.blocks_pos (List.mem_rotate.mp h)
  blocks_sum := (c.blocks.rotate_perm j).sum_eq.trans c.blocks_sum

noncomputable def rotation (n j : ℕ) : Composition n ≃ Composition n :=
  Equiv.ofBijective (rot j) ((Finite.injective_iff_bijective).1
    (by intro c d h; exact Composition.ext (List.rotate_injective j (congrArg Composition.blocks h))))

private theorem pad {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, (if j<k then f j else 0) = ∑ j ∈ Finset.range k, f j := by
  classical
  calc
    _ = ∑ j ∈ Finset.range k, (if j<k then f j else 0) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro j _ hj; simp_all
    _ = _ := by apply Finset.sum_congr rfl; intro j hj; exact if_pos (Finset.mem_range.mp hj)

private theorem rotated_head_sum {n : ℕ} (c : Composition n) :
    ∑ j ∈ Finset.range c.length, (((c.blocks.rotate j).headD 0:ℕ):ℝ) = n := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he (j : Fin c.length) : (c.blocks.rotate j.val).headD 0=c.blocksFun j := by
    have hd (w : List ℕ) : w.headD 0=w.head?.getD 0 := by cases w <;> rfl
    rw [hd,List.head?_rotate j.isLt,List.getElem?_eq_getElem j.isLt]
    rfl
  simp_rw [he]
  exact_mod_cast c.sum_blocksFun

theorem average_first (n : ℕ) :
    (∑ c : Composition n, if Proper c.blocks then (n:ℝ)/c.length else 0) =
    ∑ c : Composition n, if Proper c.blocks then ((c.blocks.headD 0:ℕ):ℝ) else 0 := by
  classical
  let f (j : ℕ) (c : Composition n) : ℝ := if Proper c.blocks ∧ j<c.length
    then ((c.blocks.headD 0:ℕ):ℝ)/ (c.length:ℝ) else 0
  have average (c : Composition n) : (if Proper c.blocks then (n:ℝ)/c.length else 0) =
      ∑ j ∈ Finset.range n, f j (rotation n j c) := by
    change _ = ∑ j ∈ Finset.range n, (if Proper (c.blocks.rotate j) ∧ j<(c.blocks.rotate j).length
      then (((c.blocks.rotate j).headD 0:ℕ):ℝ)/(c.blocks.rotate j).length else 0)
    simp_rw [proper_rotate,List.length_rotate]
    change _ = ∑ j ∈ Finset.range n, (if Proper c.blocks ∧ j<c.length then _ else 0)
    by_cases hc : Proper c.blocks
    · simp only [hc,true_and,if_true]
      rw [pad c.length_le,← Finset.sum_div,rotated_head_sum]
    · simp [hc]
  calc
    _ = ∑ c : Composition n, ∑ j ∈ Finset.range n, f j (rotation n j c) := Finset.sum_congr rfl (fun c _ => average c)
    _ = ∑ j ∈ Finset.range n, ∑ c : Composition n, f j (rotation n j c) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range n, ∑ c : Composition n, f j c := Finset.sum_congr rfl (fun j _ => (rotation n j).sum_comp (f j))
    _ = ∑ c : Composition n, ∑ j ∈ Finset.range n, f j c := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp [f]
      by_cases hc : Proper c.blocks
      · simp only [hc,true_and,if_true]
        rw [pad c.length_le]
        have hp : (c.length:ℝ) ≠ 0 := by exact_mod_cast (show c.length≠0 by have:=hc.1; change 2 ≤ c.length at this; omega)
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp
      · simp [hc]

end CarlitzWords


namespace CarlitzWords

def mass (w : List ℕ) := (w.map Nat.succ).sum

def encode (w : List ℕ) : Composition (mass w) where
  blocks := w.map Nat.succ
  blocks_pos := by simp
  blocks_sum := rfl

private theorem decode_encode (w : List ℕ) : (w.map Nat.succ).map Nat.pred=w := by induction w with | nil => rfl | cons a w ih => simp [ih]
private theorem encode_decode {n : ℕ} (c : Composition n) :
    (c.blocks.map Nat.pred).map Nat.succ=c.blocks := by
  rw [List.map_map]; exact List.map_congr_left (fun a h => Nat.succ_pred_eq_of_pos (c.blocks_pos h)) |>.trans (List.map_id _)

def wordsEquiv : (Σ n, Composition n) ≃ List ℕ where
  toFun p := p.2.blocks.map Nat.pred
  invFun w := ⟨mass w,encode w⟩
  left_inv := by
    rintro ⟨n,c⟩
    have he:=encode_decode c
    have hm : mass (c.blocks.map Nat.pred)=n := by unfold mass; rw [he,c.blocks_sum]
    rcases c with ⟨b,hp,hs⟩
    subst n
    change (b.map Nat.pred).map Nat.succ=b at he
    change (⟨((b.map Nat.pred).map Nat.succ).sum,⟨(b.map Nat.pred).map Nat.succ,_,rfl⟩⟩ : Σ n, Composition n) = ⟨b.sum,⟨b,_,rfl⟩⟩
    have eqv (u v : List ℕ) (hu : ∀ {i}, i∈u → 0 < i) (hv : ∀ {i}, i∈v → 0 < i) (h : u=v) :
        (⟨u.sum,⟨u,hu,rfl⟩⟩ : Σ n, Composition n) = ⟨v.sum,⟨v,hv,rfl⟩⟩ := by subst v; rfl
    exact eqv _ _ (by simp) (fun h => hp h) he
  right_inv := decode_encode

@[simp] theorem decode_mass (n : ℕ) (c : Composition n) : mass (wordsEquiv ⟨n,c⟩)=n := by
  change ((c.blocks.map Nat.pred).map Nat.succ).sum=n
  rw [encode_decode,c.blocks_sum]

theorem mass_summable {r : ℝ} (h0 : 0≤r) (hr : r<1/2) :
    Summable (fun w : List ℕ => ((mass w:ℝ)+1)*r^(mass w)) := by
  rw [←wordsEquiv.summable_iff]
  change Summable (fun p : Σ n, Composition n => ((mass (wordsEquiv p):ℝ)+1)*r^(mass (wordsEquiv p)))
  apply (summable_sigma_of_nonneg (fun _ => by positivity)).2
  refine ⟨fun n => (hasSum_fintype _).summable,?_⟩
  simp only [decode_mass,tsum_fintype,Finset.sum_const,Finset.card_univ,composition_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hh : ‖2*r‖<1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 hh
  have ht := hs.add (summable_geometric_of_norm_lt_one hh)
  apply Summable.of_nonneg_of_le (fun _=> by positivity) _ ht
  intro n
  simp only [pow_one]
  rw [mul_pow]
  calc
    _ ≤ (2:ℝ)^n*((n+1)*r^n) := by gcongr <;> norm_num
    _ = _ := by ring

theorem summable_words {z : ℂ} (hz : ‖z‖<1/2) {f : List ℕ → ℂ}
    (hf : ∀ w, ‖f w‖≤((mass w:ℝ)+1)*‖z‖^(mass w)) : Summable f :=
  (mass_summable (norm_nonneg _) hz).of_norm_bounded hf

def nilCons : Unit ⊕ (ℕ × List ℕ) ≃ List ℕ where
  toFun := fun x => match x with | .inl _ => [] | .inr (a,w) => a::w
  invFun := fun w => match w with | [] => .inl () | a::t => .inr (a,t)
  left_inv := by rintro (⟨⟩|⟨a,w⟩) <;> rfl
  right_inv := by intro w; cases w <;> rfl

end CarlitzWords


namespace CarlitzWords
open Carlitz

noncomputable def value (z : ℂ) (i : ℕ) (w : List ℕ) : ℂ :=
  if (w++[i]).IsChain (· ≠ ·) then z^(mass w) else 0

def endpoint (i : ℕ) (w : List ℕ) := w.headD i

noncomputable def marked (z : ℂ) (i j : ℕ) (w : List ℕ) :=
  if endpoint i w=j then value z i w else 0

noncomputable def X (z : ℂ) (i j : ℕ) := ∑' w, marked z i j w
noncomputable def S (z : ℂ) (i : ℕ) := ∑' w, value z i w

private theorem value_summable {z : ℂ} (hz : ‖z‖<1/2) (i : ℕ) : Summable (value z i) := by
  apply summable_words hz
  intro w
  unfold value
  split
  · rw [norm_pow]; exact le_mul_of_one_le_left (by positivity) (by have := Nat.cast_nonneg (α:=ℝ) (mass w); linarith)
  · simp; positivity

theorem marked_summable {z : ℂ} (hz : ‖z‖<1/2) (i j : ℕ) : Summable (marked z i j) := by
  let s := {w | endpoint i w=j}
  have eq : marked z i j = s.indicator (value z i) := by
    funext w
    by_cases h : endpoint i w=j <;> simp [s,marked,h]
  rw [eq]
  exact (value_summable hz i).indicator s

theorem sum_X {z : ℂ} (hz : ‖z‖<1/2) (i : ℕ) : HasSum (X z i) (S z i) := by
  have h := (value_summable hz i).hasSum.tsum_fiberwise (endpoint i)
  change HasSum (fun j => ∑' w, if endpoint i w=j then value z i w else 0) _
  simpa only [S,tsum_subtype,Set.indicator,Set.mem_preimage,Set.mem_singleton_iff] using h

private theorem split_list {f : List ℕ → ℂ} (h : Summable f) :
    ∑' w, f w = f [] + ∑' a : ℕ, ∑' w, f (a::w) := by
  have hs := nilCons.summable_iff.mpr h
  have hp := hs.comp_injective Sum.inr_injective
  rw [←nilCons.tsum_eq f, Summable.tsum_sum (f:=fun x => f (nilCons x)) (hasSum_fintype _).summable hp]
  simpa [nilCons] using congrArg (f [] + ·) hp.tsum_prod

theorem cons_value (z : ℂ) (i j : ℕ) (w : List ℕ) : value z i (j::w) =
    z^(j+1)*(value z i w-marked z i j w) := by
  cases w with
  | nil => by_cases h : i=j <;> simp [value,marked,endpoint,mass,h,ne_comm]
  | cons b t =>
    by_cases h : b=j
    · simp [h,value,marked,endpoint]
    · have ne := Ne.symm h
      by_cases hc : ((b::t)++[i]).IsChain (· ≠ ·)
      · simp_all [value,marked,endpoint,mass,pow_add]
      · simp_all [value,marked,endpoint]

theorem walk_rec {z : ℂ} (hz : ‖z‖<1/2) (i j : ℕ) :
    X z i j = (if i=j then 1 else 0) + z^(j+1)*(S z i-X z i j) := by
  unfold X
  conv_lhs => rw [split_list (marked_summable hz i j)]
  have zero (a : ℕ) (ha : a≠j) : ∑' w, marked z i j (a::w) = 0 := by simp [marked,endpoint,ha]
  rw [tsum_eq_single j zero]
  have one (w : List ℕ) : marked z i j (j::w)=z^(j+1)*(value z i w-marked z i j w) := by
    simpa [marked,endpoint] using cons_value z i j w
  simp_rw [one]
  rw [tsum_mul_left,(value_summable hz i).tsum_sub (marked_summable hz i j)]
  simp [S,marked,endpoint,value,mass]

end CarlitzWords


namespace CarlitzWords
open Carlitz

noncomputable def closedWeight (z : ℂ) (w : List ℕ) : ℂ :=
  if Proper w then ((w.headD 0 : ℂ)+1)*z^(mass w) else 0

theorem head_le_mass {w : List ℕ} (h : w ≠ []) : w.headD 0 + 1 ≤ mass w := by
  cases w with
  | nil => contradiction
  | cons a w => simp [mass]

theorem closed_summable {z : ℂ} (hz : ‖z‖<1/2) : Summable (closedWeight z) := by
  apply summable_words hz
  intro w
  unfold closedWeight
  split
  next h =>
    have wn : w≠[] := by rintro rfl; simp [Proper] at h
    rw [norm_mul,norm_pow,show (w.headD 0:ℂ)+1=((w.headD 0+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    have hh : ((w.headD 0+1:ℕ):ℝ) ≤ (mass w : ℝ) := by exact_mod_cast head_le_mass wn
    gcongr; linarith
  next => simp; positivity

private theorem closed_term (z : ℂ) (i : ℕ) (w : List ℕ) :
    (if w.headD 0=i then closedWeight z w else 0) =
    ((i:ℂ)+1)*(marked z i i w - (if w=[] then 1 else 0)) := by
  cases w with
  | nil => simp [closedWeight,Proper,marked,endpoint,value,mass]
  | cons a w =>
    by_cases ha : a=i
    · subst i
      cases w with
      | nil => simp [closedWeight,Proper,marked,endpoint,value]
      | cons b t => simp [closedWeight,Proper,marked,endpoint,value]
    · simp [marked,endpoint,ha]

theorem closed_trace {z : ℂ} (hz : ‖z‖<1/2) :
    HasSum (fun i : ℕ => (i+1:ℂ)*(X z i i-1)) (∑' w, closedWeight z w) := by
  have hh := (closed_summable hz).hasSum.tsum_fiberwise (fun w : List ℕ => w.headD 0)
  refine hh.congr_fun ?_
  intro i
  rw [tsum_subtype]
  have he (w : List ℕ) : ((fun w : List ℕ => w.headD 0) ⁻¹' {i}).indicator (closedWeight z) w =
      ((i:ℂ)+1)*(marked z i i w - (if w=[] then 1 else 0)) := by
    classical
    rw [Set.indicator_apply]
    by_cases hh : w.headD 0=i <;> simpa [hh] using closed_term z i w
  simp_rw [he]
  have hen : HasSum (fun w : List ℕ => if w=[] then (1:ℂ) else 0) 1 := by
    simpa using (hasSum_single (f:=fun w : List ℕ => if w=[] then (1:ℂ) else 0) [] (fun w hw => if_neg hw))
  have hm := marked_summable hz i i
  rw [tsum_mul_left,hm.tsum_sub hen.summable,hen.tsum_eq]
  rfl

end CarlitzWords


namespace CarlitzWords
open Carlitz

theorem nonzero_denom {z : ℂ} (hz : ‖z‖<1/2) (j : ℕ) : 1+z^(j+1) ≠ 0 := by
  intro h
  have he : z^(j+1) = -1 := by linear_combination h
  have hl : ‖z^(j+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by linarith) (by omega)
  simp [he] at hl

theorem resolvent {z : ℂ} (hz : ‖z‖<1/2) (i j : ℕ) :
    X z i j = (if i=j then 1/(1+z^(i+1)) else 0) + S z i * complexAtom z j := by
  have h:=walk_rec hz i j
  unfold complexAtom
  by_cases eq : i=j
  · subst j; simp at h ⊢
    field_simp [nonzero_denom hz i]; linear_combination h
  · simp only [if_neg eq,zero_add] at h ⊢
    field_simp [nonzero_denom hz j]; linear_combination h

private theorem total_id {z : ℂ} (hz : ‖z‖<1/2) (i : ℕ) :
    S z i*(1-complexProfile z) = 1/(1+z^(i+1)) := by
  have hsingle : HasSum (fun j : ℕ => if i=j then 1/(1+z^(i+1)) else 0) (1/(1+z^(i+1))) := by
    have hh:=hasSum_single (f:=fun j : ℕ => if i=j then 1/(1+z^(i+1)) else 0) i (fun j hj => if_neg (Ne.symm hj))
    simpa using hh
  have hsum := hsingle.add ((complex_summable (z:=z) (by linarith)).hasSum.mul_left (S z i))
  have h : S z i = 1/(1+z^(i+1)) + S z i*complexProfile z :=
    (sum_X hz i).unique (hsum.congr_fun (fun j => resolvent hz i j))
  linear_combination h

theorem profile_denom {z : ℂ} (hz : ‖z‖<1/2) : 1-complexProfile z ≠ 0 := by
  intro h
  have hr:=total_id hz 0
  rw [h,mul_zero] at hr
  exact (one_div_ne_zero (nonzero_denom hz 0)) hr.symm

theorem diagonal {z : ℂ} (hz : ‖z‖<1/2) (i : ℕ) :
    X z i i - 1 = z^(i+1)/(1+z^(i+1))^2 / (1-complexProfile z)-complexAtom z i := by
  have hs : S z i = 1/(1+z^(i+1))/(1-complexProfile z) :=
    (eq_div_iff (profile_denom hz)).2 (total_id hz i)
  rw [resolvent hz,if_pos rfl,hs]
  unfold complexAtom
  field_simp [nonzero_denom hz i,profile_denom hz]
  ring

end CarlitzWords


namespace CarlitzWords
open Carlitz

theorem rooted_eq (n : ℕ) :
    rooted n = ∑ c : Composition n, if Proper c.blocks then ((c.blocks.headD 0:ℕ):ℝ) else 0 := by
  rw [← average_first]
  change rooted n = ∑ c : Composition n, (fun w : List ℕ => if Proper w then (n:ℝ)/w.length else 0) c.blocks
  rw [←sum_lists n (fun w : List ℕ => if Proper w then (n:ℝ)/w.length else 0)]
  unfold rooted
  apply tsum_congr
  intro w
  by_cases h1 : w.sum=n ∧ ∀ x∈w, 0<x
  · rw [if_pos h1]
    by_cases h : Proper w
    · rw [if_pos h, if_pos ⟨h.1,h1.1,h1.2,h.2⟩]
    · rw [if_neg h, if_neg (fun q => h ⟨q.1,q.2.2.2⟩)]
  · simp only [if_neg h1]; apply if_neg; aesop

private theorem proper_map (w : List ℕ) : Proper (w.map Nat.succ) ↔ Proper w := by
  unfold Proper
  rw [List.length_map,←List.map_take,←List.map_append,List.isChain_map]
  simp

private theorem encoded_weight (z : ℂ) (w : List ℕ) : closedWeight z w =
    (if Proper (w.map Nat.succ) then (((w.map Nat.succ).headD 0:ℕ):ℂ) else 0)*z^(mass w) := by
  simp only [proper_map]; unfold closedWeight
  by_cases h : Proper w
  · simp only [if_pos h]; cases w with
    | nil => simp [Proper] at h
    | cons a t => simp
  · simp [h]

theorem mass_series {z : ℂ} (hz : ‖z‖<1/2) :
    HasSum (fun n => (rooted n:ℂ)*z^n) (∑' w, closedWeight z w) := by
  have h := wordsEquiv.hasSum_iff.mpr (closed_summable hz).hasSum
  refine h.sigma (fun n => ?_)
  rw [rooted_eq]
  push_cast
  rw [Finset.sum_mul]
  have he (c : Composition n) : ((wordsEquiv ⟨n,c⟩).map Nat.succ)=c.blocks := by
    change (c.blocks.map Nat.pred).map Nat.succ=c.blocks
    have eq := congrArg (fun p : Σ k, Composition k => p.2.blocks) (wordsEquiv.left_inv ⟨n,c⟩)
    exact eq
  have hh:= hasSum_fintype (fun c : Composition n => (closedWeight z ∘ wordsEquiv) ⟨n,c⟩)
  convert hh using 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Function.comp_apply,encoded_weight,he,decode_mass]
  split <;> simp_all

end CarlitzWords


namespace CarlitzWords
open Carlitz

private theorem uniformAtoms : Summable (fun n : ℕ => (3/4:ℝ)^(n+1)/(1-3/4)) := by
  simpa only [pow_succ] using ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)).mul_right (3/4)).div_const (1-3/4)

private theorem deriv_series {z : ℂ} (hz : ‖z‖<1/2) :
    HasSum (fun i : ℕ => (i+1:ℂ)*z^(i+1)/(1+z^(i+1))^2) (z*deriv complexProfile z) := by
  have hh:= Complex.hasSum_deriv_of_summable_norm uniformAtoms
    (atom_diff (by norm_num : (3/4:ℝ)<1)) Metric.isOpen_ball
    (fun n w hw => atom_est (by norm_num) (by simpa using hw) n)
    (z:=z) (by simpa using (show ‖z‖<(3/4:ℝ) by linarith))
  have he (i : ℕ) : deriv (fun w => complexAtom w i) z =
      (i+1:ℂ)*z^i/(1+z^(i+1))^2 := by
    have h:= hasDerivAt_pow (i+1) z
    exact (h.div (h.const_add 1) (nonzero_denom hz i)).congr_deriv (by push_cast; ring) |>.deriv
  apply (hh.mul_left z).congr_fun
  intro i
  rw [he,pow_succ]
  ring

private theorem weighted_series {z : ℂ} (hz : ‖z‖<1/2) :
    Summable (fun n : ℕ => (n+1:ℂ)*complexAtom z n) := by
  have h:=summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(3/4:ℝ)‖<1 by norm_num)
  have h':= (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)*(3/4)^n) 1).2 (by simpa using h)
  apply (h'.div_const (1-3/4)).of_norm_bounded
  intro n
  rw [norm_mul,show (n:ℂ)+1=((n+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
  have := atom_est (z:=z) (by norm_num : (3/4:ℝ)<1) (by linarith) n
  calc
    _ ≤ ((n+1:ℕ):ℝ) * ((3/4)^(n+1)/(1-3/4)) := by gcongr
    _ = _ := by ring

theorem closed_jet {z : ℂ} (hz : ‖z‖<1/2) : ∑' w, closedWeight z w = jet z := by
  have h := ((deriv_series hz).div_const (1-complexProfile z)).sub (weighted_series hz).hasSum
  have e : HasSum (fun i : ℕ => (i+1:ℂ)*(X z i i-1)) (jet z) := by
    apply h.congr_fun
    intro i; rw [diagonal hz]; ring
  exact (closed_trace hz).unique e

end CarlitzWords


namespace CarlitzWords
open Carlitz FormalMultilinearSeries
open scoped NNReal ENNReal

theorem full_H2 : HasFPowerSeriesAt jet (ofScalars ℂ fun n => (rooted n:ℂ)) 0 := by
  let R : ℝ≥0 := ⟨1/4,by norm_num⟩
  refine ⟨(R : ℝ≥0∞),?_,by exact_mod_cast (show 0<R by change (0:ℝ)<1/4; norm_num),?_⟩
  · apply le_radius_of_summable
    have hs := (mass_series (z:=((1/4:ℝ):ℂ)) (by norm_num)).summable.norm
    change Summable (fun n => ‖ofScalars ℂ (fun n => (rooted n:ℂ)) n‖*(1/4:ℝ)^n)
    simpa [ofScalars_norm,norm_mul,norm_pow] using hs
  · intro z hz
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right] at hz
    have hn : ‖z‖<1/2 := hz.trans (by change (1/4:ℝ)<1/2; norm_num)
    have hs := mass_series hn
    rw [closed_jet hn] at hs
    simpa only [zero_add,ofScalars_apply_eq,smul_eq_mul] using hs

end CarlitzWords


namespace CarlitzWords
open Function

def shift (w : List ℕ) := w.rotate 1
noncomputable def per (w : List ℕ) := minimalPeriod shift w

theorem iter_shift (j : ℕ) (w : List ℕ) : shift^[j] w = w.rotate j := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply',ih,shift,List.rotate_rotate]

theorem length_period (w : List ℕ) : IsPeriodicPt shift w.length w := by
  change shift^[w.length] w=w
  rw [iter_shift,List.rotate_length]

theorem per_pos {w : List ℕ} (h : 0<w.length) : 0<per w := (length_period w).minimalPeriod_pos h
theorem per_dvd (w : List ℕ) : per w ∣ w.length := (length_period w).minimalPeriod_dvd

noncomputable def orbitSet (w : List ℕ) := (Finset.range (per w)).image (fun j => w.rotate j)
theorem orbit_card (w : List ℕ) : (orbitSet w).card=per w := by
  unfold orbitSet; rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj he
  exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (by simpa only [iter_shift] using he : shift^[i] w=shift^[j] w)

theorem mem_orbit {w v : List ℕ} (hw : 0<w.length) : v∈orbitSet w ↔ w.IsRotated v := by
  constructor
  · intro h; obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h; exact ⟨j,hj⟩
  · rintro ⟨j,rfl⟩
    refine Finset.mem_image.mpr ⟨j%per w,Finset.mem_range.mpr (Nat.mod_lt _ (per_pos hw)),?_⟩
    simpa only [iter_shift,per] using (iterate_mod_minimalPeriod_eq (f:=shift) (x:=w) (n:=j))

def repeatBlock (k : ℕ) (u : List ℕ) := (List.replicate k u).flatten

theorem repeat_sum (k : ℕ) (u : List ℕ) : (repeatBlock k u).sum=k*u.sum := by
  induction k with
  | zero => simp [repeatBlock]
  | succ k ih => simp only [repeatBlock,List.replicate_succ,List.flatten_cons,List.sum_append] at ih ⊢
                 rw [ih,Nat.succ_mul,Nat.add_comm]

theorem repeat_eq {w : List ℕ} (_hw : 0<w.length) (k : ℕ) (hk : w.length=k*per w) :
    w = repeatBlock k (List.ofFn fun j : Fin (per w) => (w.rotate j.val).headD 0) := by
  let a (j : Fin (per w)) := (w.rotate j.val).headD 0
  change w=(List.replicate k (List.ofFn a)).flatten
  rw [←List.ofFn_fin_repeat]
  apply List.ext_getElem
  · simpa using hk
  intro i hi _
  rw [List.getElem_ofFn]
  change w[i]=(w.rotate (i%per w)).headD 0
  have hh : w.rotate (i%per w)=w.rotate i := by
    simpa only [iter_shift,per] using (iterate_mod_minimalPeriod_eq (f:=shift) (x:=w) (n:=i))
  rw [hh]
  have hd (w : List ℕ) : w.headD 0=w.head?.getD 0 := by cases w <;> rfl
  rw [hd,List.head?_rotate hi,List.getElem?_eq_getElem hi]; rfl

theorem repeat_witness {n : ℕ} (c : Composition n) (hc : 0<c.length)
    (hper : per c.blocks < c.length) :
    ∃ k ≤ n, ∃ m ≤ n/2, ∃ b : Composition m, c.blocks=repeatBlock k b.blocks := by
  obtain ⟨k,hk⟩ := per_dvd c.blocks
  rw [Nat.mul_comm] at hk
  have hper0 := per_pos hc
  have k2 : 2≤k := by by_contra! H; interval_cases k <;> simp_all [Composition.length]
  let u := List.ofFn (fun j : Fin (per c.blocks) => (c.blocks.rotate j.val).headD 0)
  have eq := repeat_eq hc k hk
  have sum : n=k*u.sum := c.blocks_sum.symm.trans ((congrArg List.sum eq).trans (repeat_sum k u))
  have positive {x} (hx : x∈u) : 0<x := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have rot_ne : c.blocks.rotate j.val ≠ [] := by
      intro e
      have h:=congrArg List.length e
      simp only [List.length_rotate,List.length_nil] at h
      exact (Nat.ne_of_gt hc) h
    have head_mem (w : List ℕ) (ne : w≠[]) : w.headD 0∈w := by cases w with | nil => exact (ne rfl).elim | cons a t => exact List.mem_cons_self
    exact c.blocks_pos (List.mem_rotate.mp (head_mem _ rot_ne))
  have km : k≤n := by
    have p : 1 ≤ per c.blocks := hper0
    have := Nat.mul_le_mul_left k p
    have := c.length_le
    change c.blocks.length≤n at this
    omega
  have dm : u.sum ≤ n/2 := by have := Nat.mul_le_mul_right u.sum k2; omega
  exact ⟨k,km,u.sum,dm,⟨u,positive,rfl⟩,eq⟩

end CarlitzWords

open Finset

namespace CarlitzWords

noncomputable def canon (w : List ℕ) :=
  (insert w (orbitSet w)).min' (Finset.insert_nonempty _ _)

theorem canon_rot (w : List ℕ) (h : 0<w.length) : w.IsRotated (canon w) := by
  rcases Finset.mem_insert.mp (Finset.min'_mem (insert w (orbitSet w)) (Finset.insert_nonempty _ _)) with eq|hm
  · change canon w=w at eq; rw [eq]
  · exact (mem_orbit h).mp hm

theorem canon_le {w v : List ℕ} (h : 0<w.length) (hr : w.IsRotated v) : canon w ≤ v :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem ((mem_orbit h).mpr hr))

theorem same_canon {w v : List ℕ} (hw : 0<w.length) (hr : w.IsRotated v) : canon w=canon v := by
  have hv : 0<v.length := hr.perm.length_eq ▸ hw
  exact le_antisymm (canon_le hw (hr.trans (canon_rot v hv)))
    (canon_le hv (hr.symm.trans (canon_rot w hw)))

theorem canon_self {w : List ℕ} (hw : 0<w.length) : canon w=w ↔ ∀ j : ℕ,w≤w.rotate j := by
  constructor
  · intro h j; have e := canon_le hw (v:=w.rotate j) ⟨j,rfl⟩; rwa [h] at e
  · intro h; obtain ⟨j,e⟩:=canon_rot w hw
    exact le_antisymm (canon_le hw (.refl _)) (e ▸ h j)

noncomputable def good (n : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Composition n)).image Composition.blocks).filter Proper

theorem mem_good {n : ℕ} {w : List ℕ} :
    w∈good n ↔ Proper w ∧ w.sum=n ∧ ∀ x∈w,0<x := by
  constructor
  · intro h; obtain ⟨hm,hp⟩:=Finset.mem_filter.mp h
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hm
    exact ⟨hp,c.blocks_sum,fun _ hx=>c.blocks_pos hx⟩
  · rintro ⟨hp,hs,hh⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨w,fun hx=>hh _ hx,hs⟩,Finset.mem_univ _,rfl⟩,hp⟩

noncomputable def reps (n : ℕ) := (good n).filter (fun w => canon w=w)

theorem good_rot {n : ℕ} {w v : List ℕ} (h : w∈good n) (hr : w.IsRotated v) : v∈good n := by
  obtain ⟨j,rfl⟩ := hr
  obtain ⟨hp,hs,ha⟩ := mem_good.mp h
  exact mem_good.mpr ⟨(proper_rotate w j).mpr hp,(w.rotate_perm j).sum_eq.trans hs,
    fun x hx=>ha x (List.mem_rotate.mp hx)⟩

theorem whole_source (n : ℕ) (hn : 0<n) : OMA.S_oeis_a106369.circularCarlitz n = (reps n).card+1 := by
  classical
  unfold OMA.S_oeis_a106369.circularCarlitz
  have single : [n] ∉ reps n := by
    intro h
    have q := (mem_good.mp (Finset.mem_filter.mp h).1).1.1
    simp at q
  have eq : {w : List ℕ | w ≠ [] ∧ w.sum=n ∧ (∀ i∈w,0 < i) ∧
      (w.length=1 ∨ (w++w.take 1).IsChain (· ≠ ·)) ∧ ∀ j : ℕ,w≤w.rotate j} = ↑(insert [n] (reps n)) := by
    ext w
    change (_ ∧ _) ↔ w∈insert [n] (reps n)
    rw [Finset.mem_insert]
    constructor
    · rintro ⟨ne,hs,hp,hc,hm⟩
      have wl := List.length_pos_iff.mpr ne
      by_cases one : w.length=1
      · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
        left; simpa using hs
      · exact Or.inr (Finset.mem_filter.mpr ⟨mem_good.mpr ⟨⟨by omega,hc.resolve_left one⟩,hs,hp⟩,(canon_self wl).mpr hm⟩)
    · rintro (rfl|h)
      · simp [hn]
      · obtain ⟨hg,eq⟩:=Finset.mem_filter.mp h
        obtain ⟨⟨hl,hc⟩,hs,hp⟩:=mem_good.mp hg
        exact ⟨List.length_pos_iff.mp (by omega),hs,hp,Or.inr hc,(canon_self (by omega)).mp eq⟩
  rw [eq,Set.ncard_coe_finset,Finset.card_insert_of_notMem single]

theorem rooted_orbit (n : ℕ) : Carlitz.rooted n =
    ∑ w ∈ reps n, (per w:ℝ)*((n:ℝ)/w.length) := by
  classical
  have mass : Carlitz.rooted n = ∑ w ∈ good n, (n:ℝ)/w.length := by
    rw [rooted_eq,←average_first]
    unfold good
    rw [Finset.sum_filter,Finset.sum_image (by intro c _ d _ he; exact Composition.ext he)]
  rw [mass]
  have maps (w : List ℕ) (hw : w∈good n) : canon w ∈ reps n := by
    have hp : 0<w.length := (by have := (mem_good.mp hw).1.1; omega)
    have hr := canon_rot w hp
    exact Finset.mem_filter.mpr ⟨good_rot hw hr,(same_canon hp hr).symm⟩
  rw [←Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hg,hc⟩:=Finset.mem_filter.mp hw
  have hp : 0<w.length := by have := (mem_good.mp hg).1.1; omega
  have eq : ((good n).filter (fun v => canon v=w))=orbitSet w := by
    ext v
    rw [Finset.mem_filter,mem_orbit hp]
    constructor
    · rintro ⟨hv,he⟩
      have hvp : 0<v.length := by have := (mem_good.mp hv).1.1; omega
      exact he ▸ (canon_rot v hvp).symm
    · intro h
      exact ⟨good_rot hg h,(same_canon hp h).symm.trans hc⟩
  rw [eq]
  calc
    _ = ∑ _v ∈ orbitSet w, (n:ℝ)/w.length := Finset.sum_congr rfl (fun v hv => by rw [((mem_orbit hp).mp hv).perm.length_eq])
    _ = _ := by rw [Finset.sum_const,orbit_card,nsmul_eq_mul]

end CarlitzWords

namespace CarlitzWords
open Finset

noncomputable def bad (n : ℕ) := (reps n).filter (fun w => per w<w.length)

theorem bad_bound (n : ℕ) : (bad n).card ≤ (n+1)^2*2^(n/2) := by
  classical
  let pool (k m : ℕ) := (Finset.univ : Finset (Composition m)).image (fun b => repeatBlock k b.blocks)
  let U := (Finset.range (n+1)).biUnion (fun k => (Finset.range (n/2+1)).biUnion (pool k))
  have sub : bad n ⊆ U := by
    intro w hw
    obtain ⟨hr,hper⟩:=Finset.mem_filter.mp hw
    obtain ⟨hp,hs,ha⟩ := mem_good.mp (Finset.mem_filter.mp hr).1
    let c : Composition n := ⟨w,fun h=>ha _ h,hs⟩
    obtain ⟨k,hkn,m,hm,b,eq⟩:=repeat_witness c (by change 0<w.length; have := hp.1; omega) hper
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨m,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨b,Finset.mem_univ _,eq.symm⟩⟩⟩
  calc
    _ ≤ U.card := Finset.card_le_card sub
    _ ≤ ∑ k ∈ Finset.range (n+1), ((Finset.range (n/2+1)).biUnion (pool k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (n+1), ∑ _m ∈ Finset.range (n/2+1), 2^(n/2) := by
      apply Finset.sum_le_sum; intro k _
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum; intro m hm
      have hs : (pool k m).card ≤ 2^(m-1) := by
        have hh:=Finset.card_image_le (s:=(Finset.univ : Finset (Composition m))) (f:=fun b => repeatBlock k b.blocks)
        simpa only [Finset.card_univ,composition_card,pool] using hh
      exact hs.trans (Nat.pow_le_pow_right (by decide) (by have:=Finset.mem_range.mp hm; omega))
    _ = (n+1)*((n/2+1)*2^(n/2)) := by simp
    _ ≤ _ := by rw [sq,mul_assoc]; gcongr; omega

set_option maxHeartbeats 1200000 in
theorem orbit_error (n : ℕ) (hn : 0<n) :
    0 ≤ (OMA.S_oeis_a106369.circularCarlitz n:ℝ)*n-Carlitz.rooted n ∧
    (OMA.S_oeis_a106369.circularCarlitz n:ℝ)*n-Carlitz.rooted n ≤
        (n:ℝ)+(n:ℝ)*((n+1:ℝ)^2*2^(n/2)) := by
  classical
  let d (w : List ℕ) := (n:ℝ)-(per w:ℝ)*((n:ℝ)/w.length)
  have eq : (OMA.S_oeis_a106369.circularCarlitz n:ℝ)*n-Carlitz.rooted n =
      (n:ℝ)+∑ w ∈ reps n,d w := by
    rw [whole_source n hn,rooted_orbit]
    simp only [Nat.cast_add,Nat.cast_one,d,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  have bounds (w : List ℕ) (hw : w ∈ reps n) : 0≤d w ∧ d w≤(if per w<w.length then (n:ℝ) else 0) := by
    have hl := (mem_good.mp (Finset.mem_filter.mp hw).1).1.1
    have hpos : 0<(w.length:ℝ) := by exact_mod_cast (show 0<w.length by omega)
    have hdn := Nat.le_of_dvd (show 0<w.length by omega) (per_dvd w)
    have le : (per w:ℝ)≤w.length := by exact_mod_cast hdn
    have e : (w.length:ℝ)*((n:ℝ)/w.length)=n := by field_simp
    have hmul := mul_le_mul_of_nonneg_right le (show 0≤(n:ℝ)/w.length by positivity)
    dsimp [d]
    constructor
    · linarith
    · split
      · have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (per w)) (show 0≤(n:ℝ)/w.length by positivity); linarith
      · rename_i h; rw [show per w=w.length by omega,e,sub_self]
  rw [eq]
  refine ⟨add_nonneg (by positivity) (Finset.sum_nonneg (fun w hw=>(bounds w hw).1)),add_le_add_right ?_ _⟩
  calc
    _ ≤ ∑ w ∈ reps n, (if per w<w.length then (n:ℝ) else 0) := Finset.sum_le_sum (fun w hw=>(bounds w hw).2)
    _ = ((bad n).card:ℝ)*n := by rw [←Finset.sum_filter]; simp [bad]
    _ ≤ _ := by
      rw [mul_comm]
      gcongr
      exact_mod_cast bad_bound n
end CarlitzWords


namespace CarlitzWords
open Filter Topology Carlitz

theorem small_rotations {r : ℝ} (hr : 0<r) (hu : r<2/3) :
    Tendsto (fun n : ℕ => ((OMA.S_oeis_a106369.circularCarlitz n:ℝ)*n-rooted n)*r^n) atTop (𝓝 0) := by
  have hg : |(3/2:ℝ)*r|<1 := by rw [abs_of_pos (by positivity)]; linarith
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hg).const_mul 5
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hlim)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_nonneg (orbit_error n hn).1 (pow_nonneg hr.le _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have exp : (2:ℝ)^(n/2)≤(3/2:ℝ)^n := calc
      _ ≤ ((3/2:ℝ)^2)^(n/2) := by gcongr; norm_num
      _ = (3/2:ℝ)^(2*(n/2)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : (1:ℝ)≤2^(n/2) := one_le_pow₀ (by norm_num)
    have a : (n:ℝ)^2≥1 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    have b : (n+1:ℝ)^2≤4*n^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    have small : (n:ℝ)+n*((n+1:ℝ)^2*2^(n/2)) ≤ 5*n^3*(2:ℝ)^(n/2) := calc
      (n:ℝ)+n*((n+1:ℝ)^2*2^(n/2)) ≤ (n:ℝ)*(n^2*2^(n/2)) + (n:ℝ)*(4*(n:ℝ)^2*2^(n/2)) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le a e1)
        · gcongr
      _ = _ := by ring
    calc
      _ ≤ (5*(n:ℝ)^3*2^(n/2))*r^n := mul_le_mul_of_nonneg_right ((orbit_error n hn).2.trans small) (pow_nonneg hr.le _)
      _ ≤ (5*(n:ℝ)^3*(3/2)^n)*r^n := by gcongr
      _ = 5*((n:ℝ)^3*((3/2)*r)^n) := by rw [mul_pow]; ring

theorem full_source : type_of% @OMA.S_oeis_a106369.main := by
  obtain ⟨r,lo,hi,eq⟩ := root_exists
  have hr : 0<r := by linarith
  have hu : r<1 := by linarith
  have root := analytic_transfer hr full_H2 (jet_extension hr hu eq)
  have err := small_rotations hr (show r<2/3 by linarith)
  refine ⟨r,hr,hu,eq,?_⟩
  convert root.add err using 1
  · funext n; ring
  · simp

end CarlitzWords

theorem OMA.solution : type_of% @OMA.S_oeis_a106369.main := CarlitzWords.full_source
