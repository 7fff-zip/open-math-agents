import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1
import Mathlib

/-!
A polynomial interpolation count gives a finite upper bound on sample sizes.
Same-sign integer approximation preserves every finite Morse sample.
Maximizing among finitely many attainable sizes, then minimizing over
attainable conditioning thresholds, gives the required integral witness.

The signed-distance count and integral approximation adapt the project's
formal proofs of the sign-average bound and of integer sample transfer.
-/

namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl


end OMA.MaxwellTransfer

/- Persistence of a finite sample under insertion of a small point charge. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellPersistence

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The derivative of a parametrized field in the spatial variable. -/
private lemma spatialDeriv {F : ℝ × E → E} {p : ℝ × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ ℝ E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : ℝ × E → E} {x : E}
    (hs : ContDiffAt ℝ 1 F (0,x)) (hzero : F (0,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (0,y)) x).IsInvertible) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 0, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : ℝ × E := (0,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 0) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : ℝ × E =>
      (fderiv ℝ F q).comp (.inr ℝ ℝ E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 0) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩



end MaxwellPersistence


/- Signed distances encode the force equations on disjoint sheets. -/

namespace OMA.MaxwellTransfer

noncomputable def signedDistance {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool)
    (x : E) (j : Fin n) : ℝ :=
  if σ j then ‖x - a j‖ else -‖x - a j‖

noncomputable def signedCharge {n : ℕ} (m : Fin n → ℝ) (σ : Fin n → Bool) (j : Fin n) : ℝ :=
  if σ j then m j else -m j

lemma signedDistance_ne_zero {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool) {x : E}
    (hx : ∀ j, x ≠ a j) (j : Fin n) : signedDistance a σ x j ≠ 0 := by
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j))
  simp only [signedDistance]
  split <;> simp [h]

lemma signedDistance_sq {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool)
    (x : E) (j : Fin n) : signedDistance a σ x j ^ 2 = ‖x - a j‖ ^ 2 := by
  simp only [signedDistance]
  split <;> simp

lemma signedDistance_pos_iff {n : ℕ} (a : Fin n → E) (σ : Fin n → Bool) {x : E}
    (hx : ∀ j, x ≠ a j) (j : Fin n) : 0 < signedDistance a σ x j ↔ σ j = true := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (hx j))
  cases hs : σ j <;> simp [signedDistance, hs, h, h.not_gt]

lemma signedDistance_injOn {n : ℕ} (a : Fin n → E) :
    Set.InjOn (fun p : (Fin n → Bool) × E => (signedDistance a p.1 p.2, p.2))
      {p | ∀ j, p.2 ≠ a j} := by
  rintro ⟨σ, x⟩ hx ⟨τ, y⟩ hy h
  have he : x = y := congrArg Prod.snd h
  subst y
  refine Prod.ext ?_ rfl
  funext j
  have hj : signedDistance a σ x j = signedDistance a τ x j :=
    congrFun (congrArg Prod.fst h) j
  have ht := (signedDistance_pos_iff a σ hx j).symm.trans
    ((congrArg (0 < ·) hj).to_iff.trans (signedDistance_pos_iff a τ hy j))
  cases hσ : σ j <;> cases hτ : τ j <;> simp_all

private lemma signedDistance_smul {n : ℕ} (a : Fin n → E) (m : Fin n → ℝ)
    (σ : Fin n → Bool) (x : E) (j : Fin n) :
    (m j / signedDistance a σ x j ^ 3) • (x - a j) =
      signedCharge m σ j • coulomb (x - a j) := by
  have hneg (u : ℝ) : (-u) ^ 3 = -(u ^ 3) := by ring
  cases hs : σ j <;>
    simp [signedDistance, signedCharge, hs, coulomb, hneg, smul_smul, div_eq_mul_inv]

/-- Clearing the signed denominators expresses the numerator as the force
rescaled by their common product. -/
lemma cleared_signed_force {n : ℕ} (a : Fin n → E) (m : Fin n → ℝ)
    (σ : Fin n → Bool) (x : E) (hx : ∀ j, x ≠ a j) :
    (∑ j, (m j * ∏ i ∈ Finset.univ.erase j, signedDistance a σ x i ^ 3) • (x - a j)) =
      (∏ i, signedDistance a σ x i ^ 3) • force (signedCharge m σ) a x := by
  classical
  rw [force, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← signedDistance_smul, smul_smul]
  let r := signedDistance a σ x
  change (m j * ∏ i ∈ Finset.univ.erase j, r i ^ 3) • (x - a j) =
    ((∏ i, r i ^ 3) * (m j / r j ^ 3)) • (x - a j)
  have hprod : (∏ i ∈ Finset.univ.erase j, r i ^ 3) * r j ^ 3 = ∏ i, r i ^ 3 :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have hr : r j ≠ 0 := signedDistance_ne_zero a σ hx j
  rw [← hprod]
  congr 1
  rw [mul_assoc, mul_comm (r j ^ 3), div_mul_cancel₀ _ (pow_ne_zero 3 hr), mul_comm]


end OMA.MaxwellTransfer


/- Simultaneous perturbation of finitely many Morse roots on labelled real sheets. -/
open Filter
open scoped Topology
namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197»

def powerVector (d : ℕ) (x : E) : E := WithLp.toLp 2 (fun j => (x j)^d)

lemma powerVector_smooth (d : ℕ) : ContDiff ℝ 1 (powerVector d) :=
  (contDiff_piLp 2).2 (fun _ => (contDiff_piLp_apply 2).pow d)

lemma perturbSheet {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (D : E → ℝ) (d : ℕ)
    {x : E} (hx : x ∈ nondegenerateEquilibria q a)
    (hs : ContDiffAt ℝ 1 D x) (hD : D x ≠ 0) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 0, (∀ j, g t ≠ a j) ∧
        D (g t) • force q a (g t) = t • powerVector d (g t) := by
  obtain ⟨ha, hz⟩ := (mem_eq q a x).mp hx.1
  let F : ℝ × E → E := fun p => force q a p.2 - p.1 • ((D p.2)⁻¹ • powerVector d p.2)
  have hF0 : (fun y => F (0,y)) = force q a := by funext y; simp [F]
  have hdiff : ContDiffAt ℝ 1 F (0,x) :=
    ((force_smooth q a ha).comp (0,x) contDiffAt_snd).sub
      (contDiffAt_fst.smul (((hs.inv hD).smul (powerVector_smooth d).contDiffAt).comp (0,x)
        contDiffAt_snd))
  have hinj := (hessian_iff_inj q a ha).mp hx.2
  let L := fderiv ℝ (force q a) x
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp hinj
  have hi : (fderiv ℝ (fun y => F (0,y)) x).IsInvertible := by
    rw [hF0]
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur), rfl⟩
  obtain ⟨g, hg, he⟩ := MaxwellPersistence.fieldBranch hdiff (congrFun hF0 x |>.trans hz) hi
  refine ⟨g, hg, ?_⟩
  have hav : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ a j :=
    eventually_all.mpr fun j => isOpen_compl_singleton.mem_nhds (ha j)
  have hn : ∀ᶠ y in 𝓝 x, D y ≠ 0 := hs.continuousAt.eventually_ne hD
  filter_upwards [he, hg hav, hg hn] with t ht haway hden
  refine ⟨haway, ?_⟩
  have heq : force q a (g t) = t • ((D (g t))⁻¹ • powerVector d (g t)) := sub_eq_zero.mp ht.1
  rw [heq, smul_comm (D (g t)) t]
  congr 1
  rw [smul_smul, mul_inv_cancel₀ hden, one_smul]

/-- Separate limits of finitely many labelled branches stay separate for one common parameter. -/
lemma finiteBranches {α Y : Type*} [Finite α] [TopologicalSpace Y] [T2Space Y]
    (g : α → ℝ → Y) (v : α → Y) (hv : Function.Injective v)
    (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (v i))) :
    ∀ᶠ t in 𝓝 0, Function.Injective (fun i => g i t) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  · have hn : (v i,v j) ∈ (Set.diagonal Y)ᶜ := fun e => h (hv e)
    filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
      with t ht
    exact fun e => (ht e).elim

end OMA.MaxwellTransfer


/- A single perturbation retains a finite sample across every selected sign sheet. -/
open Filter
open scoped Topology
namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197»

lemma signedDenom_smooth {n : ℕ} (a : Fin n → E) (s : Fin n → Bool) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (fun y => ∏ j, signedDistance a s y j ^ 3) x := by
  apply contDiffAt_prod
  intro j _
  have hdiff : ContDiffAt ℝ 1 (fun y : E => ‖y - a j‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr (hx j))
  cases hs : s j
  · simpa only [signedDistance, hs, Bool.false_eq_true, ↓reduceIte] using hdiff.neg.pow 3
  · simpa only [signedDistance, hs, ↓reduceIte] using hdiff.pow 3

def perturbedLifts {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E) (d : ℕ) (t : ℝ) :
    Set ((Fin n → ℝ) × E) :=
  {p | (∀ j, p.1 j ^ 2 = ‖p.2 - a j‖ ^ 2) ∧
    (∑ j, (m j * ∏ i ∈ Finset.univ.erase j, p.1 i ^ 3) • (p.2 - a j)) =
      t • powerVector d p.2}

lemma sampleToLift {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E) (d : ℕ)
    (S : Set ((Fin n → Bool) × E)) (hS : S.Finite)
    (hs : ∀ p ∈ S, p.2 ∈ nondegenerateEquilibria (signedCharge m p.1) a) :
    ∃ t : ℝ, 0 < t ∧ Nonempty (S ↪ perturbedLifts m a d t) := by
  classical
  let := hS.fintype
  let D (s : Fin n → Bool) (y : E) := ∏ j, signedDistance a s y j ^ 3
  have hbr (i : S) :=
    let q := signedCharge m i.val.1
    let h := hs i.val i.property
    let ha := ((mem_eq q a _).mp h.1).1
    perturbSheet q a (D i.val.1) d h (signedDenom_smooth a i.val.1 ha)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (signedDistance_ne_zero a _ ha j)))
  choose g hg he using hbr
  let tag (i : S) (t : ℝ) := (i.val.1, g i t)
  have htend (i : S) : Tendsto (tag i) (𝓝 0) (𝓝 i.val) :=
    tendsto_const_nhds.prodMk_nhds (hg i)
  have hall := (finiteBranches tag Subtype.val Subtype.val_injective htend).and (eventually_all.mpr he)
  obtain ⟨r, hr, hrall⟩ := Metric.eventually_nhds_iff.mp hall
  let t := r/2
  have ht : 0 < t := half_pos hr
  have hball : dist t 0 < r := by simpa [t, Real.dist_eq, abs_of_pos hr] using half_lt_self hr
  obtain ⟨hinj, hmem⟩ := hrall hball
  let lift (i : S) := (signedDistance a i.val.1 (g i t), g i t)
  have hl (i : S) : lift i ∈ perturbedLifts m a d t := by
    refine ⟨signedDistance_sq a i.val.1 _ , ?_⟩
    exact (cleared_signed_force a m i.val.1 (g i t) (hmem i).1).trans (hmem i).2
  refine ⟨t, ht, ⟨⟨fun i => ⟨lift i, hl i⟩, ?_⟩⟩⟩
  intro i j hij
  apply hinj
  exact @signedDistance_injOn n a (tag i t) (hmem i).1 (tag j t) (hmem j).1
    (congrArg Subtype.val hij)

end OMA.MaxwellTransfer


/- Polynomial equations for signed distances and the perturbed coordinate force. -/

namespace OMA.MaxwellTransfer

open MvPolynomial
open scoped Pointwise

abbrev ChartVars (n : ℕ) := Fin n ⊕ Fin 3

def chartWeight {n : ℕ} : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 1)

def chartPower (n : ℕ) : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 6 * n)

noncomputable def chartRHS {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ) (t : ℝ) :
    ChartVars n → MvPolynomial (ChartVars n) ℝ
  | .inl j => ∑ k : Fin 3, (X (.inr k) - C (a j k)) ^ 2
  | .inr k => C (t⁻¹) * ∑ j, C (m j) * (X (.inr k) - C (a j k)) *
      ∏ i ∈ Finset.univ.erase j, X (.inl i) ^ 3

private def EWeightLE {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℝ) (N : ℕ) : Prop :=
  ∀ d ∈ p.support, Finsupp.weight w d ≤ N

private lemma weightLE_C {ι : Type*} (w : ι → ℕ) (c : ℝ) :
    EWeightLE w (C c) 0 := by
  classical
  intro d hd
  have he : d = 0 := Finset.mem_singleton.mp (support_monomial_subset hd)
  simp [he]

private lemma weightLE_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    EWeightLE w (X i) (w i) := by
  intro d hd
  rw [support_X, Finset.mem_singleton] at hd
  simp [hd, Finsupp.weight_single]

private lemma weightLE_sub {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {N : ℕ}
    (hp : EWeightLE w p N) (hq : EWeightLE w q N) : EWeightLE w (p - q) N := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_sub ι p q hd) with h | h
  · exact hp _ h
  · exact hq _ h

private lemma weightLE_mul {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {M N : ℕ}
    (hp : EWeightLE w p M) (hq : EWeightLE w q N) : EWeightLE w (p * q) (M + N) := by
  classical
  intro d hd
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp _ hu) (hq _ hv)

private lemma weightLE_pow {ι : Type*} (w : ι → ℕ) {p : MvPolynomial ι ℝ} {N : ℕ}
    (hp : EWeightLE w p N) (k : ℕ) : EWeightLE w (p ^ k) (k * N) := by
  induction k with
  | zero => simpa using weightLE_C w 1
  | succ k ih => simpa [pow_succ, Nat.succ_mul] using weightLE_mul w ih hp

private lemma weightLE_sum {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, EWeightLE w (f j) N) :
    EWeightLE w (∑ j ∈ s, f j) N := by
  classical
  intro d hd
  obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf j hj d hdj

private lemma weightLE_prod {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, EWeightLE w (f j) N) :
    EWeightLE w (∏ j ∈ s, f j) (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightLE_C w 1
  | @insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have hs := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, Nat.add_comm] using
      weightLE_mul w h1 hs

private lemma chartOffset_weight {n : ℕ} (a : Fin n → Fin 3 → ℝ) (j : Fin n) (k : Fin 3) :
    EWeightLE (chartWeight (n := n)) (X (.inr k) - C (a j k)) 1 := by
  apply weightLE_sub
  · exact weightLE_X chartWeight (.inr k)
  · intro d hd
    exact (weightLE_C chartWeight (a j k) d hd).trans (by decide)

lemma chartRHS_weight_lt {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3 → ℝ)
    (m : Fin n → ℝ) (t : ℝ) (j : ChartVars n) {d : ChartVars n →₀ ℕ}
    (hd : d ∈ (chartRHS a m t j).support) :
    Finsupp.weight chartWeight d < chartWeight j * chartPower n j := by
  classical
  cases j with
  | inl j =>
    have hb : EWeightLE chartWeight (chartRHS a m t (.inl j)) 2 := by
      apply weightLE_sum
      intro k _
      simpa using weightLE_pow chartWeight (chartOffset_weight a j k) 2
    exact (hb d hd).trans_lt (by change 2 < 4; decide)
  | inr k =>
    have hp (j : Fin n) :
        EWeightLE chartWeight
          (∏ i ∈ Finset.univ.erase j, X (Sum.inl i : ChartVars n) ^ 3) ((n - 1) * 6) := by
      have hh :
          EWeightLE chartWeight
            (∏ i ∈ Finset.univ.erase j, X (Sum.inl i : ChartVars n) ^ 3)
            ((Finset.univ.erase j).card * 6) := by
        apply weightLE_prod
        intro i _
        exact weightLE_pow chartWeight (weightLE_X chartWeight (.inl i)) 3
      simpa using hh
    have hs :
        EWeightLE chartWeight
          (∑ j, C (m j) * (X (.inr k) - C (a j k)) *
            ∏ i ∈ Finset.univ.erase j, X (.inl i) ^ 3) (1 + (n - 1) * 6) := by
      apply weightLE_sum
      intro j _
      exact weightLE_mul chartWeight
        (weightLE_mul chartWeight (weightLE_C chartWeight (m j)) (chartOffset_weight a j k))
        (hp j)
    have hb : EWeightLE chartWeight (chartRHS a m t (.inr k)) (1 + (n - 1) * 6) :=
      by simpa only [chartRHS, Nat.zero_add] using
        weightLE_mul chartWeight (weightLE_C chartWeight (t⁻¹)) hs
    refine (hb d hd).trans_lt ?_
    change 1 + (n - 1) * 6 < 1 * (6 * n)
    omega

lemma eval_chartRHS_inl {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ)
    (t : ℝ) (r : Fin n → ℝ) (x : Fin 3 → ℝ) (j : Fin n) :
    eval (Sum.elim r x) (chartRHS a m t (.inl j)) = ∑ k, (x k - a j k) ^ 2 := by
  simp [chartRHS, eval_pow, eval_sub]

lemma eval_chartRHS_inr {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ)
    (t : ℝ) (r : Fin n → ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    eval (Sum.elim r x) (chartRHS a m t (.inr k)) =
      t⁻¹ * ∑ j, m j * (x k - a j k) * ∏ i ∈ Finset.univ.erase j, r i ^ 3 := by
  simp [chartRHS, eval_pow, eval_mul, eval_sub]

lemma chart_root_of_equations {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ)
    (t : ℝ) (ht : t ≠ 0) (r : Fin n → ℝ) (x : Fin 3 → ℝ)
    (hDistance : ∀ j, r j ^ 2 = ∑ k, (x k - a j k) ^ 2)
    (hForce : ∀ k, (∑ j, m j * (x k - a j k) *
      ∏ i ∈ Finset.univ.erase j, r i ^ 3) = t * (x k) ^ (6 * n))
    (i : ChartVars n) :
    (Sum.elim r x i) ^ chartPower n i = eval (Sum.elim r x) (chartRHS a m t i) := by
  cases i with
  | inl j =>
    rw [eval_chartRHS_inl]
    exact hDistance j
  | inr k =>
    rw [eval_chartRHS_inr, hForce, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    rfl

end OMA.MaxwellTransfer


/- Aggregating finite bounds across a family indexed by sign choices. -/

open scoped BigOperators

namespace MaxwellSignAggregate

theorem sum_encard_le_of_finite_samples {σ E : Type*} [Fintype σ]
    (f : σ → Set E) (B : ℕ)
    (h : ∀ S : Set (σ × E), S.Finite → S ⊆ {p | p.2 ∈ f p.1} → S.encard ≤ (B : ℕ∞)) :
    (∑ s, (f s).encard) ≤ (B : ℕ∞) := by
  classical
  let U : Set (σ × E) := {p | p.2 ∈ f p.1}
  have hU : U.encard ≤ (B : ℕ∞) := by
    by_contra! hlarge
    have hB : ((B + 1 : ℕ) : ℕ∞) ≤ U.encard := by
      exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
    obtain ⟨S, hSU, hScard⟩ := Set.exists_subset_encard_eq hB
    have hSfin : S.Finite := Set.finite_of_encard_le_coe hScard.le
    have hSB := h S hSfin hSU
    rw [hScard] at hSB
    exact (Nat.not_succ_le_self B) (by exact_mod_cast hSB)
  have hUfin := Set.finite_of_encard_le_coe hU
  have hF (s : σ) : (f s).Finite := by
    let e : f s ↪ U :=
      ⟨fun x => ⟨(s, x.val), x.property⟩, fun _ _ hxy =>
        Subtype.ext (congrArg (fun p : U => p.val.2) hxy)⟩
    exact Set.finite_of_encard_le_coe (e.encard_le.trans hU)
  let _ : Fintype U := hUfin.fintype
  let _ : ∀ s, Fintype (f s) := fun s => (hF s).fintype
  have hcard : U.encard = ∑ s, (f s).encard := by
    let e : U ≃ Σ s, f s := Equiv.subtypeProdEquivSigmaSubtype (fun s x => x ∈ f s)
    simp only [Set.encard, ENat.card_eq_coe_fintype_card, Fintype.card_congr e, Fintype.card_sigma,
      Nat.cast_sum]
  exact hcard ▸ hU

end MaxwellSignAggregate


/- Interpolation on an arbitrary finite set of distinct vectors over a field. -/
namespace MaxwellInterpolation

open MvPolynomial

lemma eval_surjective {K ι : Type*} [Field K] (s : Finset (ι → K)) :
    Function.Surjective (fun p : MvPolynomial ι K => fun x : s => eval x.val p) := by
  classical
  have factor (v u : s) (h : v ≠ u) : ∃ p : MvPolynomial ι K,
      eval v.val p = 1 ∧ eval u.val p = 0 := by
    have hh : ∃ i, v.val i ≠ u.val i := by
      by_contra! hh
      exact h (Subtype.ext (funext hh))
    obtain ⟨i, hi⟩ := hh
    refine ⟨C ((v.val i - u.val i)⁻¹) * (X i - C (u.val i)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  have delta (v : s) : ∃ p : MvPolynomial ι K, ∀ u : s, eval u.val p = if u = v then 1 else 0 := by
    let f (u : s) := if h : v = u then (1 : MvPolynomial ι K) else (factor v u h).choose
    refine ⟨∏ u : s, f u, ?_⟩
    intro u
    rw [map_prod]
    by_cases hu : u = v
    · subst u
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro w _
      by_cases hw : v = w
      · simp [f, hw]
      · simpa only [f, dif_neg hw] using (factor v w hw).choose_spec.1
    · rw [if_neg hu]
      apply Finset.prod_eq_zero (Finset.mem_univ u)
      simpa only [f, dif_neg (Ne.symm hu)] using (factor v u (Ne.symm hu)).choose_spec.2
  choose p hp using delta
  intro y
  refine ⟨∑ v : s, C (y v) * p v, ?_⟩
  funext u
  simp [hp]

lemma eq_top_of_contains_monomials {K ι : Type*} [Field K] (s : Finset (ι → K))
    (V : Submodule K (s → K))
    (hm : ∀ e : ι →₀ ℕ, (fun x : s => eval x.val (monomial e (1 : K))) ∈ V) :
    V = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨p, rfl⟩ := eval_surjective s y
  have expand : (fun x : s => eval x.val p) =
      ∑ e ∈ p.support, p.coeff e • (fun x : s => eval x.val (monomial e (1 : K))) := by
    funext x
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  change (fun x : s => eval x.val p) ∈ V
  rw [expand]
  exact V.sum_mem (fun e _ => V.smul_mem _ (hm e))

end MaxwellInterpolation


/- Linear-algebraic counting principle for finite sets of common polynomial zeros. -/

noncomputable section

open scoped BigOperators

/-- A finite-dimensional function space spanned by `m` functions has at most `m` points. -/
lemma cardinal_le_of_spanning_functions {K A B : Type*} [Field K]
    [Fintype A] [Fintype B] (f : B → A → K)
    (hspan : Submodule.span K (Set.range f) = ⊤) :
    Fintype.card A ≤ Fintype.card B := by
  have h := finrank_range_le_card (R := K) f
  change Module.finrank K (Submodule.span K (Set.range f)) ≤ _ at h
  rw [hspan, finrank_top, Module.finrank_pi] at h
  simpa using h

/-- A rewriting rule that strictly decreases a natural-number measure puts every
    generator into the span of the irreducible generators. -/
lemma span_of_decreasing_rewrites {K I V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (w : I → ℕ) (f : I → V) (base : Set I)
    (step : ∀ i, i ∉ base → ∃ s : Finset I,
      (∀ j ∈ s, w j < w i) ∧ f i ∈ Submodule.span K (f '' (s : Set I))) :
    ∀ i, f i ∈ Submodule.span K (f '' base) := by
  intro i
  induction h : w i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hi : i ∈ base
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · obtain ⟨s, hs, hf⟩ := step i hi
      apply (Submodule.span_le.mpr ?_) hf
      rintro _ ⟨j, hj, rfl⟩
      apply ih (w j) (by simpa [h] using hs j hj) j rfl

/-- Replacing a full coordinate power by a lower weighted-degree monomial
    strictly decreases the weight. -/
lemma weight_rewrite_decreases {ι : Type*} [DecidableEq ι]
    (w d : ι → ℕ) (e u : ι →₀ ℕ) (i : ι)
    (he : d i ≤ e i) (hu : Finsupp.weight w u < w i * d i) :
    Finsupp.weight w (e - Finsupp.single i (d i) + u) < Finsupp.weight w e := by
  have hle : Finsupp.single i (d i) ≤ e := Finsupp.single_le_iff.mpr he
  have heq : e - Finsupp.single i (d i) + Finsupp.single i (d i) = e := tsub_add_cancel_of_le hle
  have hw := congrArg (Finsupp.weight w) heq
  simp only [map_add, Finsupp.weight_single, nsmul_eq_mul] at hw ⊢
  change Finsupp.weight w (e - Finsupp.single i (d i)) + d i * w i = Finsupp.weight w e at hw
  rw [Nat.mul_comm (d i) (w i)] at hw
  omega

/-- Strictly weighted triangular rewrites span all monomials by the bounded ones.
    The rewrite membership is the algebraic consequence of the equations
    `x i ^ d i = eval x (p i)`. -/
lemma span_of_weighted_monomial_rewrites {K ι V : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
    (w d : ι → ℕ) (p : ι → MvPolynomial ι K) (f : (ι →₀ ℕ) → V)
    (hdeg : ∀ i u, u ∈ (p i).support → Finsupp.weight w u < w i * d i)
    (hrewrite : ∀ e i, d i ≤ e i → f e ∈ Submodule.span K
      (f '' (((p i).support.image (fun u => e - Finsupp.single i (d i) + u)) : Set (ι →₀ ℕ)))) :
    ∀ e, f e ∈ Submodule.span K (f '' {e | ∀ i, e i < d i}) := by
  apply span_of_decreasing_rewrites (Finsupp.weight w) f
  intro e he
  simp only [Set.mem_setOf_eq, not_forall, not_lt] at he
  obtain ⟨i, hi⟩ := he
  refine ⟨(p i).support.image (fun u => e - Finsupp.single i (d i) + u), ?_, hrewrite e i hi⟩
  intro j hj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
  exact weight_rewrite_decreases w d e u i hi (hdeg i u hu)

/-- A polynomial equation rewrites each divisible monomial as a linear combination
    of the monomials obtained by replacing that coordinate power. -/
lemma evaluation_rewrite {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (s : Finset (ι → K)) (p : MvPolynomial ι K) (i : ι) (d : ℕ)
    (hroot : ∀ x ∈ s, x i ^ d = MvPolynomial.eval x p)
    (e : ι →₀ ℕ) (he : d ≤ e i) :
    (fun x : s => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ∈
      Submodule.span K ((fun e : ι →₀ ℕ => fun x : s =>
        MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ''
        ((p.support.image (fun u => e - Finsupp.single i d + u)) : Set (ι →₀ ℕ))) := by
  classical
  let m : (ι →₀ ℕ) → (s → K) := fun e x => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))
  have hdecomp : e - Finsupp.single i d + Finsupp.single i d = e :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr he)
  have hm : m e = ∑ u ∈ p.support, (MvPolynomial.coeff u p) • m (e - Finsupp.single i d + u) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m]
    conv_lhs => rw [← hdecomp, MvPolynomial.monomial_add_single]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, hroot x.val x.property]
    conv_lhs => rw [p.as_sum]
    simp only [MvPolynomial.eval_sum, Finset.mul_sum, MvPolynomial.eval_monomial, one_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hp : ((e - Finsupp.single i d) + u).prod (fun j k => x.val j ^ k) =
        (e - Finsupp.single i d).prod (fun j k => x.val j ^ k) * u.prod (fun j k => x.val j ^ k) := by
      have hm : (MvPolynomial.monomial ((e - Finsupp.single i d) + u) (1 : K)) =
          MvPolynomial.monomial (e - Finsupp.single i d) 1 * MvPolynomial.monomial u 1 := by
        rw [MvPolynomial.monomial_mul, one_mul]
      have hv := congrArg (MvPolynomial.eval x.val) hm
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_monomial, one_mul] using hv
    rw [hp]
    ring
  change m e ∈ _
  rw [hm]
  apply Submodule.sum_mem
  intro u hu
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩

/-- Conditional final counting step: interpolation plus weighted monomial reduction. -/
lemma weighted_root_count_of_interpolation {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (w d : ι → ℕ)
    (p : ι → MvPolynomial ι K) (s : Finset (ι → K))
    (hdeg : ∀ i u, u ∈ (p i).support → Finsupp.weight w u < w i * d i)
    (hroot : ∀ x ∈ s, ∀ i, x i ^ d i = MvPolynomial.eval x (p i))
    (hinterp : ∀ V : Submodule K (s → K),
      (∀ e : ι →₀ ℕ, (fun x : s => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ∈ V) → V = ⊤) :
    s.card ≤ ∏ i, d i := by
  classical
  let f : (ι →₀ ℕ) → (s → K) := fun e x => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))
  let E : ((i : ι) → Fin (d i)) → (ι →₀ ℕ) := fun b =>
    Finsupp.equivFunOnFinite.symm (fun i => (b i).val)
  let V : Submodule K (s → K) := Submodule.span K (Set.range (f ∘ E))
  have hall := span_of_weighted_monomial_rewrites w d p f hdeg (fun e i hi =>
    evaluation_rewrite s (p i) i (d i) (fun x hx => hroot x hx i) e hi)
  have hbounded : ∀ e ∈ {e : ι →₀ ℕ | ∀ i, e i < d i}, f e ∈ V := by
    intro e he
    let b : (i : ι) → Fin (d i) := fun i => ⟨e i, he i⟩
    have hE : E b = e := by
      apply Finsupp.ext
      intro i
      rfl
    apply Submodule.subset_span
    exact ⟨b, by simp only [Function.comp_apply, hE]⟩
  have htop : V = ⊤ := by
    apply hinterp
    intro e
    apply (Submodule.span_le.mpr ?_) (hall e)
    rintro _ ⟨e, he, rfl⟩
    exact hbounded e he
  have hcard := cardinal_le_of_spanning_functions (f ∘ E) htop
  simpa [Fintype.card_pi] using hcard


/- Apply a weighted polynomial root count to the joint perturbation of all sheets. -/
namespace OMA.MaxwellTransfer
open Arxiv.«2607.27197» MvPolynomial

private def flatten {n : ℕ} (z : (Fin n → ℝ) × E) : ChartVars n → ℝ :=
  Sum.elim z.1 (fun k => z.2 k)

private lemma flatten_injective {n : ℕ} : Function.Injective (flatten (n := n)) := by
  intro u v h
  apply Prod.ext
  · exact funext fun i => congrFun h (.inl i)
  · ext k
    exact congrFun h (.inr k)

lemma eqs_of_mem {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E) (t : ℝ) (ht : t ≠ 0)
    {p : (Fin n → ℝ) × E} (hp : p ∈ perturbedLifts m a (6*n) t) (i : ChartVars n) :
    flatten p i ^ chartPower n i = eval (flatten p) (chartRHS (fun j k => a j k) m t i) := by
  refine chart_root_of_equations (fun j k => a j k) m t ht p.1 (fun k => p.2 k) ?_ ?_ i
  · intro j
    simpa [EuclideanSpace.real_norm_sq_eq] using hp.1 j
  · intro k
    have he := congrArg (fun v : E => v k) hp.2
    change (WithLp.ofLp (∑ j, (m j * ∏ i ∈ Finset.univ.erase j, p.1 i ^ 3) • (p.2 - a j))) k =
      (WithLp.ofLp (t • powerVector (6*n) p.2)) k at he
    simpa [WithLp.ofLp_sum, powerVector, Finset.sum_apply, mul_comm, mul_left_comm, mul_assoc] using he

lemma average_of_root_count {n : ℕ} (m : Fin n → ℝ) (a : Fin n → E)
    (hroot : ∀ (t : ℝ), 0 < t → ∀ s : Finset (ChartVars n → ℝ),
      (∀ x ∈ s, ∀ i, x i ^ chartPower n i = eval x (chartRHS (fun j k => a j k) m t i)) →
      s.card ≤ 2 ^ n * (6*n)^3) :
    (∑ σ : Fin n → Bool, (nondegenerateEquilibria (signedCharge m σ) a).encard) ≤
      ((2 ^ n * (6*n)^3 : ℕ) : ℕ∞) := by
  classical
  apply MaxwellSignAggregate.sum_encard_le_of_finite_samples
  intro S hS hsub
  let := hS.fintype
  obtain ⟨t, ht, ⟨e⟩⟩ := sampleToLift m a (6*n) S hS (fun p hp => hsub hp)
  let f (i : S) := flatten (e i).val
  have hfi : Function.Injective f := flatten_injective.comp (Subtype.val_injective.comp e.injective)
  let s : Finset (ChartVars n → ℝ) := Finset.univ.image f
  have hs : s.card ≤ 2 ^ n * (6*n)^3 := by
    apply hroot t ht
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact eqs_of_mem m a t ht.ne' (e i).property
  have hcard : s.card = Fintype.card S := by
    simp [s, Finset.card_image_of_injective _ hfi]
  rw [hcard] at hs
  rw [← Set.coe_fintypeCard]
  exact_mod_cast hs

end OMA.MaxwellTransfer

open OMA.MaxwellTransfer



/- Persistence of a finite sample under joint perturbation of the inserted charge strength and position. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellMovingInsertion

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of a parametrized field in the spatial variable. -/
private lemma spatialDeriv {F : P × E → E} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

variable [CompleteSpace P]

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : P × E → E} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀,x)) (hzero : F (p₀,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀,y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : P × E := (p₀,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 p₀) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : P × E =>
      (fderiv ℝ F q).comp (.inr ℝ P E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    exact hf.clm_comp continuousAt_const
  have hopen : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩



end MaxwellMovingInsertion

/- A finite sample of Morse equilibria persists when strengths and sites vary together. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellRationalPersistence

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

private theorem force_smooth_joint {n : ℕ} (p : Params n) {x : E}
    (ha : ∀ i, x ≠ p.2 i) :
    ContDiffAt ℝ 1 (fun z : Params n × E => force z.1.1 z.1.2 z.2) (p,x) := by
  apply ContDiffAt.sum
  intro j _
  have hq : ContDiffAt ℝ 1 (fun z : Params n × E => z.1.1 j) (p,x) :=
    (contDiffAt_apply ℝ ℝ j p.1).comp (p,x)
      (contDiffAt_fst.comp (p,x) contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (fun z : Params n × E => z.1.2 j) (p,x) :=
    (contDiffAt_apply ℝ E j p.2).comp (p,x)
      (contDiffAt_snd.comp (p,x) contDiffAt_fst)
  have hc : ContDiffAt ℝ 1 (fun z : Params n × E => coulomb (z.2 - z.1.2 j)) (p,x) :=
    (coulomb_smooth (sub_ne_zero.mpr (ha j))).comp (g := coulomb)
      (f := fun z : Params n × E => z.2 - z.1.2 j) (p,x) (contDiffAt_snd.sub hs)
  exact hq.smul hc

private theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  obtain ⟨ha, hz⟩ := (mem_eq p.1 p.2 x).mp hx.1
  let F : Params n × E → E := fun z => force z.1.1 z.1.2 z.2
  let L := fderiv ℝ (force p.1 p.2) x
  have hi := (hessian_iff_inj p.1 p.2 ha).mp hx.2
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hi
  have hinv : (fderiv ℝ (fun y => F (p,y)) x).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  obtain ⟨g, hg, he⟩ := MaxwellMovingInsertion.fieldBranch (force_smooth_joint p ha) hz hinv
  refine ⟨g, hg, ?_⟩
  have haway : ∀ᶠ z in 𝓝 p, ∀ j, g z ≠ z.2 j := by
    apply eventually_all.mpr
    intro j
    have hv : Continuous (fun z : Params n => z.2 j) :=
      (continuous_apply j).comp continuous_snd
    have ht : Tendsto (fun z => (g z, z.2 j)) (𝓝 p) (𝓝 (x,p.2 j)) :=
      hg.prodMk_nhds hv.continuousAt
    exact ht (isClosed_diagonal.isOpen_compl.mem_nhds (ha j))
  filter_upwards [he, haway] with z hz hza
  have heq := (mem_eq z.1 z.2 (g z)).mpr ⟨hza, hz.1⟩
  refine ⟨heq, (hessian_iff_inj z.1 z.2 hza).mpr ?_⟩
  obtain ⟨D, hD⟩ := hz.2
  change (D : E →L[ℝ] E) = fderiv ℝ (force z.1 z.2) (g z) at hD
  rw [← hD]
  exact D.injective

theorem sampleEventually {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => pointBranch p (hs i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : S => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  exact ⟨⟨fun i => ⟨g i z, hmem i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩

theorem sampleOpenNeighborhood {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∃ U : Set (Params n), IsOpen U ∧ p ∈ U ∧ U ∈ 𝓝 p ∧
      ∀ z ∈ U, S.encard ≤ (nondegenerateEquilibria z.1 z.2).encard := by
  have h : ∀ᶠ z in 𝓝 p, S.encard ≤ (nondegenerateEquilibria z.1 z.2).encard :=
    (sampleEventually p S hS hs).mono fun _ ⟨e⟩ => e.encard_le
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp h
  exact ⟨U, hUopen, hpU, hUopen.mem_nhds hpU, fun _ hz => hU hz⟩

end MaxwellRationalPersistence

/- Rational charge strengths and site coordinates are dense in parameter space. -/

namespace OMA.MaxwellRational

open Filter
open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

noncomputable def castCharges {n : ℕ} (q : Fin n → ℚ) : Fin n → ℝ :=
  fun j => q j

noncomputable def castSites {n : ℕ} (a : Fin n → Fin 3 → ℚ) : Fin n → E :=
  fun j => WithLp.toLp 2 (fun k => (a j k : ℝ))

noncomputable def castParameters {n : ℕ}
    (p : (Fin n → ℚ) × (Fin n → Fin 3 → ℚ)) : P n :=
  (castCharges p.1, castSites p.2)

theorem castParameters_dense (n : ℕ) : DenseRange (castParameters (n := n)) := by
  have hrat : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast
  have hq : DenseRange (castCharges (n := n)) :=
    DenseRange.piMap (fun _ : Fin n => hrat)
  have hcoord : DenseRange (fun a : Fin 3 → ℚ => WithLp.toLp 2
      (fun k => (a k : ℝ))) := by
    let e := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm
    exact e.surjective.denseRange.comp (DenseRange.piMap (fun _ : Fin 3 => hrat)) e.continuous
  have ha : DenseRange (castSites (n := n)) :=
    DenseRange.piMap (fun _ : Fin n => hcoord)
  exact hq.prodMap ha

/-- The distinct-site and nonzero-strength constraints are open. -/
theorem admissible_isOpen (n : ℕ) :
    IsOpen {p : P n | Function.Injective p.2 ∧ (∀ j, p.1 j ≠ 0)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hsites : ∀ᶠ s : P n in 𝓝 p, Function.Injective s.2 := by
    apply Eventually.mono
      (eventually_all.mpr (fun i : Fin n =>
        eventually_all.mpr (fun j : Fin n => ?_)) :
        ∀ᶠ s : P n in 𝓝 p, ∀ i j : Fin n, i ≠ j → s.2 i ≠ s.2 j)
      (fun _ hs i j hij => by
        by_contra hn
        exact hs i j hn hij)
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hi : Continuous (fun s : P n => s.2 i) :=
        (continuous_apply i).comp continuous_snd
      have hj : Continuous (fun s : P n => s.2 j) :=
        (continuous_apply j).comp continuous_snd
      exact ((hi.continuousAt.ne_iff_eventually_ne hj.continuousAt).mp (hp.1.ne h)).mono
        (fun _ hne _ => hne)
  have hcharges : ∀ᶠ s : P n in 𝓝 p, ∀ j, s.1 j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    have hj : Continuous (fun s : P n => s.1 j) :=
      (continuous_apply j).comp continuous_fst
    exact hj.continuousAt.eventually_ne (hp.2 j)
  exact hsites.and hcharges

theorem admissible_mem_nhds {n : ℕ} {p : P n} (ha : Function.Injective p.2)
    (hq : ∀ j, p.1 j ≠ 0) :
    {s : P n | Function.Injective s.2 ∧ (∀ j, s.1 j ≠ 0)} ∈ 𝓝 p :=
  (admissible_isOpen n).mem_nhds ⟨ha, hq⟩

theorem exists_rat_mem_nhds {n : ℕ} {p : P n} {U : Set (P n)} (hU : U ∈ 𝓝 p) :
    ∃ (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ), (castCharges q, castSites a) ∈ U := by
  obtain ⟨⟨q, a⟩, h⟩ := (castParameters_dense n).mem_nhds hU
  exact ⟨q, a, h⟩

theorem exists_admissible_rat_mem_nhds {n : ℕ} {p : P n} {U : Set (P n)}
    (hU : U ∈ 𝓝 p) (ha : Function.Injective p.2) (hq : ∀ j, p.1 j ≠ 0) :
    ∃ (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ),
      (castCharges q, castSites a) ∈ U ∧ Function.Injective (castSites a) ∧
        (∀ j, castCharges q j ≠ 0) := by
  exact exists_rat_mem_nhds (Filter.inter_mem hU (admissible_mem_nhds ha hq))

theorem chargeSigns_mem_nhds {n : ℕ} {p : P n} (hq : ∀ j, p.1 j ≠ 0) :
    {s : P n | ∀ j, 0 < s.1 j ↔ 0 < p.1 j} ∈ 𝓝 p := by
  apply eventually_all.mpr
  intro j
  have hj : Continuous (fun s : P n => s.1 j) :=
    (continuous_apply j).comp continuous_fst
  rcases lt_or_gt_of_ne (hq j) with hn | hp
  · filter_upwards [hj.continuousAt.eventually_lt continuousAt_const hn] with s hs
    exact iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge hn.le)
  · filter_upwards [continuousAt_const.eventually_lt hj.continuousAt hp] with s hs
    exact iff_of_true hs hp

theorem exists_admissible_sign_preserving_rat_mem_nhds {n : ℕ} {p : P n} {U : Set (P n)}
    (hU : U ∈ 𝓝 p) (ha : Function.Injective p.2) (hq : ∀ j, p.1 j ≠ 0) :
    ∃ (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ),
      (castCharges q, castSites a) ∈ U ∧ Function.Injective (castSites a) ∧
        (∀ j, castCharges q j ≠ 0) ∧ (∀ j, 0 < castCharges q j ↔ 0 < p.1 j) := by
  obtain ⟨q, a, ⟨hu, hs⟩, hinj, hne⟩ :=
    exists_admissible_rat_mem_nhds (Filter.inter_mem hU (chargeSigns_mem_nhds hq)) ha hq
  exact ⟨q, a, hu, hinj, hne, hs⟩

end OMA.MaxwellRational

/- Scaling all charge strengths preserves nondegenerate equilibria. -/

namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197»

lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

lemma nondegenerateEquilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    nondegenerateEquilibria (fun j => r * q j) a = nondegenerateEquilibria q a := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [equilibria_scale r hr]
  exact and_congr_right fun hx => hessian_scale_iff r hr q a ((mem_eq q a x).mp hx).1


end OMA.MaxwellTransfer

/- Scaling arguments for rational Maxwell configurations. -/
namespace OMA.MaxwellRational
open OMA.MaxwellTransfer Arxiv.«2607.27197»
open scoped BigOperators RealInnerProductSpace

lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv_rev, smul_smul]
  congr 1
  field_simp

lemma force_dilate {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q (fun j => r • a j) (r • x) = (r ^ 2)⁻¹ • force q a x := by
  simp only [force, ← smul_sub, coulomb_positive_smul r hr, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

lemma equilibrium_dilate {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    r • x ∈ equilibria q (fun j => r • a j) ↔ x ∈ equilibria q a := by
  rw [mem_eq, mem_eq, force_dilate r hr]
  have hs : Function.Injective (fun y : E => r • y) := smul_right_injective E (ne_of_gt hr)
  simp [hs.eq_iff, pow_ne_zero 2 (ne_of_gt hr)]

lemma hessian_dilate_iff {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ)
    (a : Fin n → E) (x : E) (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q (fun j => r • a j)) (r • x) ↔
    HasNondegenerateHessianAt (potential q a) x := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr2 : (r ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hr0)
  have hs : Function.Injective (fun y : E => r • y) := smul_right_injective E hr0
  have hx' : ∀ j, r • x ≠ r • a j := fun j h => hx j (hs h)
  have hd1 := (((force_smooth q (fun j => r • a j) hx').differentiableAt one_ne_zero).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul r)
  have hd2 := (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hfun : (fun y : E => force q (fun j => r • a j) (r • y)) = fun y => (r ^ 2)⁻¹ • force q a y := funext (force_dilate r hr q a)
  change HasFDerivAt (fun y : E => force q (fun j => r • a j) (r • y)) _ x at hd1
  rw [hfun] at hd1
  have he := hd1.unique hd2
  have hder (v : E) : fderiv ℝ (force q (fun j => r • a j)) (r • x) (r • v) =
      (r ^ 2)⁻¹ • fderiv ℝ (force q a) x v := by
    have hv := congrArg (fun L : E →L[ℝ] E => L v) he
    simpa using hv
  rw [hessian_iff_inj q (fun j => r • a j) hx', hessian_iff_inj q a hx]
  constructor
  · intro h v w hvw
    apply hs
    apply h
    rw [hder v, hder w, hvw]
  · intro h v w hvw
    have hv : r • (r⁻¹ • v) = v := by simp [smul_smul, hr0]
    have hw : r • (r⁻¹ • w) = w := by simp [smul_smul, hr0]
    have h' : fderiv ℝ (force q a) x (r⁻¹ • v) = fderiv ℝ (force q a) x (r⁻¹ • w) := by
      apply (smul_right_injective E hr2)
      change (r ^ 2)⁻¹ • fderiv ℝ (force q a) x (r⁻¹ • v) = (r ^ 2)⁻¹ • fderiv ℝ (force q a) x (r⁻¹ • w)
      rw [← hder, ← hder, hv, hw, hvw]
    have heq := h h'
    have := congrArg (fun y : E => r • y) heq
    simpa [hv, hw] using this

/-- A finite family of rational numbers has one positive integer denominator. -/
lemma rational_common_multiple {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  classical
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  refine ⟨D, hD, ?_⟩
  intro i
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  change (D : ℚ) * q i = _
  rw [hk]
  push_cast
  calc
    ((q i).den : ℚ) * k * q i = k * (q i * (q i).den) := by ring
    _ = k * (q i).num := by rw [Rat.mul_den_eq_num]

/-- Positive spatial and charge scaling injects the old nondegenerate equilibria into the new ones. -/
lemma nondegenerate_count_scaled {n : ℕ} (r c : ℝ) (hr : 0 < r) (hc : c ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    (nondegenerateEquilibria q a).encard ≤
      (nondegenerateEquilibria (fun j => c * q j) (fun j => r • a j)).encard := by
  have hs : Function.Injective (fun x : E => r • x) := smul_right_injective E (ne_of_gt hr)
  refine Set.encard_le_encard_of_injOn ?_ hs.injOn
  intro x hx
  rw [OMA.MaxwellTransfer.nondegenerateEquilibria_scale c hc]
  change (r • x ∈ equilibria q (fun j => r • a j)) ∧ _
  have heq := hx.1
  refine ⟨(equilibrium_dilate r hr q a x).mpr heq, ?_⟩
  exact (hessian_dilate_iff r hr q a x ((mem_eq q a x).mp heq).1).mpr hx.2

/-- Rational data admit integer representatives with at least as many nondegenerate equilibria. -/
lemma rational_to_integer {n : ℕ} (q : Fin n → ℚ) (a : Fin n → Fin 3 → ℚ)
    (ha : Function.Injective (castSites a)) (hq : ∀ j, castCharges q j ≠ 0) :
    ∃ (Q : Fin n → ℤ) (A : Fin n → Fin 3 → ℤ),
      Function.Injective A ∧ (∀ j, Q j ≠ 0) ∧ (∀ j, 0 < Q j ↔ 0 < q j) ∧
      (nondegenerateEquilibria (castCharges q) (castSites a)).encard ≤
        (nondegenerateEquilibria (fun j => (Q j : ℝ))
          (fun j => WithLp.toLp 2 (fun k => (A j k : ℝ)))).encard := by
  classical
  obtain ⟨Dq, hDq, hQ⟩ := rational_common_multiple q
  choose Q hQ using hQ
  obtain ⟨Da, hDa, hA⟩ := rational_common_multiple (fun jk : Fin n × Fin 3 => a jk.1 jk.2)
  choose A hA using hA
  let A' : Fin n → Fin 3 → ℤ := fun j k => A (j, k)
  have hq' : (fun j => (Q j : ℝ)) = fun j => (Dq : ℝ) * castCharges q j := by
    funext j
    have h := congrArg (fun v : ℚ => (v : ℝ)) (hQ j).symm
    simpa [castCharges] using h
  have ha' : (fun j => WithLp.toLp 2 (fun k => (A' j k : ℝ))) = fun j => (Da : ℝ) • castSites a j := by
    funext j
    ext k
    change (A' j k : ℝ) = (Da : ℝ) * (a j k : ℝ)
    have h := congrArg (fun v : ℚ => (v : ℝ)) (hA (j, k)).symm
    simpa [A'] using h
  have hq0 : (Dq : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDq)
  have ha0 : (0 : ℝ) < Da := by exact_mod_cast hDa
  have hAinj : Function.Injective A' := by
    intro i j hij
    apply ha
    apply (smul_right_injective E (ne_of_gt ha0))
    change (Da : ℝ) • castSites a i = (Da : ℝ) • castSites a j
    rw [← congrFun ha' i, ← congrFun ha' j]
    exact congrArg (fun z : Fin 3 → ℤ => WithLp.toLp 2 (fun k => (z k : ℝ))) hij
  have hQnz (j : Fin n) : Q j ≠ 0 := by
    intro h
    have hs := congrFun hq' j
    have hz : (Dq : ℝ) * castCharges q j = 0 := by rw [← hs]; exact_mod_cast h
    exact (mul_ne_zero hq0 (hq j)) hz
  have hsign (j : Fin n) : 0 < Q j ↔ 0 < q j := by
    have hp : (0 : ℚ) < Dq := by exact_mod_cast hDq
    have he : (0 : ℚ) < (Q j : ℚ) ↔ 0 < q j := by rw [← hQ j, mul_pos_iff_of_pos_left hp]
    exact_mod_cast he
  refine ⟨Q, A', hAinj, hQnz, hsign, ?_⟩
  rw [hq', ha']
  exact nondegenerate_count_scaled _ _ ha0 hq0 (castCharges q) (castSites a)

end OMA.MaxwellRational


namespace OMA.MaxwellRational
open Arxiv.«2607.27197»

/-- Integer witnesses can retain the sign assigned to every labelled site. -/
theorem integer_sample_same_sign {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (S : Set E) (hS : S.Finite) (hs : S ⊆ nondegenerateEquilibria q a) :
    ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      Function.Injective b ∧ (∀ j, p j ≠ 0) ∧ (∀ j, 0 < p j ↔ 0 < q j) ∧
      S.encard ≤ (nondegenerateEquilibria (fun j => (p j : ℝ))
         (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))).encard := by
  obtain ⟨U, _, _, hU, hcount⟩ :=
    MaxwellRationalPersistence.sampleOpenNeighborhood (q,a) S hS hs
  obtain ⟨s, v, hmem, hv, hs0, hsign⟩ :=
    exists_admissible_sign_preserving_rat_mem_nhds hU ha hq
  obtain ⟨p, b, hb, hp, hps, hscaled⟩ := rational_to_integer s v hv hs0
  refine ⟨p, b, hb, hp, ?_, (hcount _ hmem).trans hscaled⟩
  intro j
  have hc : (0 < s j) ↔ 0 < castCharges s j := by
    simp [castCharges]
  exact (hps j).trans (hc.trans (hsign j))

end OMA.MaxwellRational


namespace OMA.MaxwellTransfer

noncomputable def equivOfInj (L : E →L[ℝ] E) (h : Function.Injective L) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h))


end OMA.MaxwellTransfer

namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer (E)
noncomputable def absoluteForceScale {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : ℝ :=
  ∑ j, |q j| / dist x (a j) ^ 2
end OMA.MaxwellCondition

/- Every finite Morse sample has one finite conditioning threshold. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer Arxiv.«2607.27197»

theorem finite_threshold {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (T : Finset E)
    (ht : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a) :
    ∃ L : ℕ, ∀ x ∈ T, ∀ v : E, ∀ j : Fin n, absoluteForceScale q a x * ‖v‖ ≤
      (2:ℝ)^L * dist x (a j) * ‖fderiv ℝ (force q a) x v‖ := by
  classical
  have onePoint (x : T) (j : Fin n) : ∃ L : ℕ, ∀ v : E, absoluteForceScale q a x * ‖v‖ ≤
      (2:ℝ)^L * dist x.val (a j) * ‖fderiv ℝ (force q a) x.val v‖ := by
    obtain ⟨he,hh⟩ := ht x x.property
    have haway := ((mem_eq q a x).mp he).1
    have hJ := (hessian_iff_inj q a haway).mp hh
    let e := equivOfInj _ hJ
    let K := ‖(e.symm : E →L[ℝ] E)‖
    let A := absoluteForceScale q a x
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (sq_nonneg _)
    have hdist := dist_pos.mpr (haway j)
    obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (A*K/dist x.val (a j)) (show (1:ℝ)<2 by norm_num)
    refine ⟨L, fun v => ?_⟩
    have hinv : ‖v‖ ≤ K * ‖e v‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
        (e.symm : E →L[ℝ] E).le_opNorm (e v)
    calc
      A*‖v‖ ≤ A*(K*‖e v‖) := mul_le_mul_of_nonneg_left hinv hA
      _ = A*K*‖e v‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hdist).mp hL).le (norm_nonneg _)
  choose l hl using onePoint
  let L := ∑ x : T, ∑ j, l x j
  refine ⟨L,?_⟩
  intro x hx v j
  let i : T := ⟨x,hx⟩
  have hj : l i j ≤ ∑ k, l i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hi : ∑ k, l i k ≤ L := Finset.single_le_sum (f := fun z : T => ∑ k, l z k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (hl i j v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (hj.trans hi)) dist_nonneg) (norm_nonneg _))

/-- Taking a maximum of attainable finite sizes removes the dependence of the
threshold on the configuration and sample at each fixed number of charges. -/
theorem uniform_threshold_of_size_budget {W : Type*} (size : W → ℕ) (valid : W → Prop)
    (conditioned : ℕ → W → Prop) (K : ℕ) (hK : ∀ w, valid w → size w ≤ K)
    (hlocal : ∀ w, valid w → ∃ L, conditioned L w) :
    ∃ L, ∀ w, valid w → ∃ w', valid w' ∧ size w ≤ size w' ∧ conditioned L w' := by
  classical
  by_cases hex : ∃ w, valid w
  · let S := (Finset.range (K+1)).filter (fun k => ∃ w, valid w ∧ size w = k)
    have hmem (w : W) (hw : valid w) : size w ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hK w hw)),w,hw,rfl⟩
    obtain ⟨w,hw⟩ := hex
    have hne : S.Nonempty := ⟨size w,hmem w hw⟩
    obtain ⟨best,hb,hs⟩ := (Finset.mem_filter.mp (S.max'_mem hne)).2
    obtain ⟨L,hc⟩ := hlocal best hb
    refine ⟨L,fun z hz => ⟨best,hb,?_,hc⟩⟩
    rw [hs]
    exact S.le_max' _ (hmem z hz)
  · exact ⟨0,fun w hw => (hex ⟨w,hw⟩).elim⟩

end OMA.MaxwellCondition

/- At each fixed charge count a single finite conditioning threshold recovers the maximum. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer Arxiv.«2607.27197»

theorem sample_size_budget {n : ℕ} (hn : 0<n) (q : Fin n → ℝ) (a : Fin n → E)
    (T : Finset E) (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a) :
    T.card ≤ 2^n*(6*n)^3 := by
  classical
  have hs := average_of_root_count q a (fun t ht s h => by
    have hb := weighted_root_count_of_interpolation chartWeight (chartPower n)
      (chartRHS (fun j k => a j k) q t) s
      (fun j u hu => chartRHS_weight_lt hn _ _ _ j hu) h
      (MaxwellInterpolation.eq_top_of_contains_monomials s)
    simpa [chartPower,Fintype.prod_sum_type] using hb)
  have hsign : signedCharge q (fun _ => true) = q := by funext j; rfl
  have h1 := Finset.single_le_sum (s := Finset.univ)
    (f := fun σ : Fin n → Bool => (nondegenerateEquilibria (signedCharge q σ) a).encard)
    (fun _ _ => bot_le) (Finset.mem_univ (fun _ => true))
  rw [hsign] at h1
  have hsub : (T : Set E) ⊆ nondegenerateEquilibria q a := fun x hx => hT x hx
  have hc := (Set.encard_le_encard hsub).trans (h1.trans hs)
  rw [Set.encard_coe_eq_coe_finsetCard] at hc
  exact_mod_cast hc

structure MorseSample (n : ℕ) where
  q : Fin n → ℝ
  a : Fin n → E
  T : Finset E

def MorseSample.valid {n : ℕ} (w : MorseSample n) : Prop :=
  Function.Injective w.a ∧ (∀ j, w.q j ≠ 0) ∧ ∀ x ∈ w.T, x ∈ nondegenerateEquilibria w.q w.a

def MorseSample.good {n : ℕ} (w : MorseSample n) (L : ℕ) : Prop :=
  ∀ x ∈ w.T, ∀ v : E, ∀ j : Fin n, absoluteForceScale w.q w.a x * ‖v‖ ≤
    (2:ℝ)^L * dist x (w.a j) * ‖fderiv ℝ (force w.q w.a) x v‖

end OMA.MaxwellCondition

/- A fixed labelled sign pattern has an integer realization of its maximal sample size. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer Arxiv.«2607.27197»

noncomputable def MorseSample.pattern {n : ℕ} (w : MorseSample n) : Fin n → Bool := fun j => decide (0 < w.q j)

def MorseSample.integral {n : ℕ} (w : MorseSample n) : Prop :=
  ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ), w.q = (fun j => (p j : ℝ)) ∧
    w.a = (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))

lemma integer_representative {n : ℕ} (w : MorseSample n) (hw : w.valid) :
    ∃ z : MorseSample n, z.valid ∧ z.integral ∧ z.pattern = w.pattern ∧ z.T.card = w.T.card := by
  classical
  obtain ⟨p,b,hb,hp,hs,he⟩ := OMA.MaxwellRational.integer_sample_same_sign w.q w.a
    hw.1 hw.2.1 (w.T : Set E) w.T.finite_toSet (fun x hx => hw.2.2 x hx)
  rw [Set.encard_coe_eq_coe_finsetCard] at he
  obtain ⟨s, hsub, hcard⟩ := Set.exists_subset_encard_eq he
  let hf := Set.finite_of_encard_eq_coe hcard
  let z : MorseSample n := ⟨fun j => (p j : ℝ),
    fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)), hf.toFinset⟩
  refine ⟨z,⟨?_,?_,?_⟩,⟨p,b,rfl,rfl⟩,?_,?_⟩
  · intro i j h
    apply hb
    ext k
    have hk := congrArg (fun x : E => x k) h
    change (b i k : ℝ) = (b j k : ℝ) at hk
    exact_mod_cast hk
  · intro j
    change (p j : ℝ) ≠ 0
    exact_mod_cast hp j
  · intro x hx
    exact hsub (hf.mem_toFinset.mp hx)
  · funext j
    apply Bool.eq_iff_iff.mpr
    simpa [MorseSample.pattern,z] using hs j
  · change hf.toFinset.card = w.T.card
    exact_mod_cast (hf.encard_eq_coe_toFinset_card.symm.trans hcard)

theorem integer_optimum_threshold (n : ℕ) (hn : 0 < n) :
    ∃ L : ℕ, ∀ w : MorseSample n, w.valid →
      ∃ z : MorseSample n, z.valid ∧ z.integral ∧ z.pattern = w.pattern ∧
        w.T.card ≤ z.T.card ∧ z.good L := by
  classical
  have per (σ : Fin n → Bool) := uniform_threshold_of_size_budget
    (fun w : MorseSample n => w.T.card) (fun w => w.valid ∧ w.integral ∧ w.pattern = σ)
    (fun l w => w.good l) (2^n*(6*n)^3)
    (fun w h => sample_size_budget hn w.q w.a w.T h.1.2.2)
    (fun w h => finite_threshold w.q w.a w.T h.1.2.2)
  choose l hl using per
  let L := ∑ σ, l σ
  refine ⟨L,?_⟩
  intro w hw
  obtain ⟨z,hz,hi,hp,hcard⟩ := integer_representative w hw
  obtain ⟨best,⟨hv,hint,hs⟩,hsize,hcond⟩ := hl w.pattern z ⟨hz,hi,hp⟩
  refine ⟨best,hv,hint,hs,hcard ▸ hsize,?_⟩
  intro x hx v j
  have hle : l w.pattern ≤ L := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact (hcond x hx v j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hle) dist_nonneg) (norm_nonneg _))
end OMA.MaxwellCondition

namespace OMA.MaxwellCondition.IntegerDeconditioning
open OMA.MaxwellTransfer (E)

/-- A valid integral sample with largest cardinality among integral samples of this sign. -/
def IntegerMaximum {n : ℕ} (σ : Fin n → Bool) (w : MorseSample n) : Prop :=
  w.valid ∧ w.integral ∧ w.pattern = σ ∧
    ∀ z : MorseSample n, z.valid → z.integral → z.pattern = σ → z.T.card ≤ w.T.card

/-- All conditioning thresholds attainable at the integral maximum. -/
def OptimalThresholds {n : ℕ} (σ : Fin n → Bool) : Set ℕ :=
  {L | ∃ z : MorseSample n, IntegerMaximum σ z ∧ z.good L}

/-- A real sample is dominated by an integral maximum attaining the least available threshold. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ w : MorseSample n, w.valid →
    ∃ (L : ℕ) (z : MorseSample n),
      IsLeast (OptimalThresholds w.pattern) L ∧ IntegerMaximum w.pattern z ∧
        z.good L ∧ w.T.card ≤ z.T.card

private lemma exists_integer_maximum_above {n : ℕ} (hn : 0 < n)
    (w : MorseSample n) (hw : w.valid) :
    ∃ z, IntegerMaximum w.pattern z ∧ w.T.card ≤ z.T.card := by
  classical
  let N := 2 ^ n * (6 * n) ^ 3
  let C := (Finset.range (N + 1)).filter fun k =>
    ∃ z : MorseSample n, z.valid ∧ z.integral ∧ z.pattern = w.pattern ∧ z.T.card = k
  have mem_C (z : MorseSample n) (hz : z.valid) (hi : z.integral)
      (hp : z.pattern = w.pattern) : z.T.card ∈ C := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (sample_size_budget hn z.q z.a z.T hz.2.2)),
      z, hz, hi, hp, rfl⟩
  obtain ⟨z, hz, hi, hp, hc⟩ := integer_representative w hw
  have hzC := mem_C z hz hi hp
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image C id ⟨z.T.card, hzC⟩
  obtain ⟨z', hz', hi', hp', hc'⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨z', ⟨hz', hi', hp', ?_⟩, ?_⟩
  · intro y hy hyi hyp
    rw [hc']
    exact hmax y.T.card (mem_C y hy hyi hyp)
  · rw [← hc, hc']
    exact hmax z.T.card hzC

theorem integer_attainment : H1 := by
  classical
  intro n hn w hw
  obtain ⟨z, hz, habove⟩ := exists_integer_maximum_above hn w hw
  have hExists : ∃ L, L ∈ OptimalThresholds w.pattern := by
    obtain ⟨L, hL⟩ := integer_optimum_threshold n hn
    obtain ⟨z', hv, hi, hp, hc, hg⟩ := hL z hz.1
    have hps : z'.pattern = w.pattern := hp.trans hz.2.2.1
    exact ⟨L, z', ⟨hv, hi, hps, fun y hy hyi hyp =>
      (hz.2.2.2 y hy hyi hyp).trans hc⟩, hg⟩
  obtain ⟨z', hz', hg⟩ := Nat.find_spec hExists
  refine ⟨Nat.find hExists, z', ⟨Nat.find_spec hExists, ?_⟩, hz', hg, ?_⟩
  · intro k hk
    exact Nat.find_min' hExists hk
  · exact habove.trans (hz'.2.2.2 z hz.1 hz.2.1 hz.2.2.1)


end OMA.MaxwellCondition.IntegerDeconditioning

open OMA.MaxwellCondition
open OMA.MaxwellCondition.IntegerDeconditioning

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1.H1 := by
  intro n hn
  dsimp only
  intro w hw
  let w' : MorseSample n := ⟨w.1,w.2.1,w.2.2⟩
  obtain ⟨L,z,hL,hz,hg,hs⟩ := integer_attainment n hn w' hw
  refine ⟨L, (z.q,z.a,z.T), ⟨?_,?_⟩, ?_, hg, hs⟩
  · refine ⟨(z.q,z.a,z.T), ⟨hz.1,hz.2.1,hz.2.2.1,?_⟩, hg⟩
    intro u hu hui hus
    exact hz.2.2.2 ⟨u.1,u.2.1,u.2.2⟩ hu hui hus
  · intro K hK
    obtain ⟨u,hu,hug⟩ := hK
    apply hL.2
    refine ⟨⟨u.1,u.2.1,u.2.2⟩, ⟨hu.1,hu.2.1,hu.2.2.1,?_⟩, hug⟩
    intro v hv hvi hvs
    exact hu.2.2.2 (v.q,v.a,v.T) hv hvi hvs
  · refine ⟨hz.1,hz.2.1,hz.2.2.1,?_⟩
    intro u hu hui hus
    exact hz.2.2.2 ⟨u.1,u.2.1,u.2.2⟩ hu hui hus
