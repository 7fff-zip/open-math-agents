import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1
import Mathlib

/-!
# Counting simple zeros on a single signed-distance chart

Three polynomials in the spatial coordinates and the distance to a fixed
site define a field on three-dimensional Euclidean space. A finite sample
of regular zeros persists after subtracting a common small multiple of
pure powers in the three spatial coordinates. The radius square can be
replaced by a quadratic in the spatial coordinates. The three perturbed
equations replace the spatial powers by polynomials of lower weight.
Interpolation bounds the sample by the number of surviving monomials.
-/

namespace OMA.MaxwellTransfer
abbrev E := EuclideanSpace ℝ (Fin 3)
end OMA.MaxwellTransfer


/- Persistence of a finite sample under insertion of a small point charge. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellPersistence

open OMA.MaxwellTransfer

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

/- Simultaneous perturbation of finitely many Morse roots on labelled real sheets. -/
open Filter
open scoped Topology
namespace OMA.MaxwellTransfer


def powerVector (d : ℕ) (x : E) : E := WithLp.toLp 2 (fun j => (x j)^d)

lemma powerVector_smooth (d : ℕ) : ContDiff ℝ 1 (powerVector d) :=
  (contDiff_piLp 2).2 (fun _ => (contDiff_piLp_apply 2).pow d)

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


end OMA.MaxwellTransfer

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


/- A four-variable triangular chart has at most `2 * D^3` real roots. -/
namespace OMA.MaxwellTransfer
open MvPolynomial
open scoped BigOperators

abbrev OneRadiusVars := ChartVars 1

def oneRadiusPower (D : ℕ) : OneRadiusVars → ℕ := Sum.elim (fun _ => 2) (fun _ => D)

noncomputable def oneRadiusRHS (a : Fin 3 → ℝ) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) :
    OneRadiusVars → MvPolynomial OneRadiusVars ℝ
  | .inl _ => chartRHS (fun _ => a) (fun _ => 0) 0 (.inl 0)
  | .inr k => p k

/-- Count finite samples of the radius equation and three weighted pure-power equations. -/
theorem one_radius_pure_power_count (D : ℕ) (a : Fin 3 → ℝ)
    (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) (s : Finset (OneRadiusVars → ℝ))
    (hp : ∀ k u, u ∈ (p k).support → Finsupp.weight (chartWeight (n := 1)) u < D)
    (hRadius : ∀ z ∈ s, (z (.inl 0)) ^ 2 = ∑ k : Fin 3, (z (.inr k) - a k) ^ 2)
    (hPure : ∀ z ∈ s, ∀ k, (z (.inr k)) ^ D = MvPolynomial.eval z (p k)) :
    s.card ≤ 2 * D ^ 3 := by
  classical
  have hdeg : ∀ i u, u ∈ (oneRadiusRHS a p i).support →
      Finsupp.weight (chartWeight (n := 1)) u < chartWeight i * oneRadiusPower D i := by
    intro i u hu
    cases i with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change u ∈ (chartRHS (fun _ => a) (fun _ => 0) 0 (.inl 0)).support at hu
      have h := chartRHS_weight_lt (n := 1) (by decide) (fun _ => a) (fun _ => 0) 0 (.inl 0) hu
      simpa [chartWeight, chartPower, oneRadiusPower] using h
    | inr k =>
      simpa [oneRadiusRHS, chartWeight, oneRadiusPower] using hp k u hu
  have hroot : ∀ z ∈ s, ∀ i, z i ^ oneRadiusPower D i = eval z (oneRadiusRHS a p i) := by
    intro z hz i
    cases i with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [oneRadiusRHS, oneRadiusPower, chartRHS, eval_pow, eval_sub] using hRadius z hz
    | inr k => exact hPure z hz k
  have h := weighted_root_count_of_interpolation (chartWeight (n := 1)) (oneRadiusPower D)
    (oneRadiusRHS a p) s hdeg hroot (fun V hV => MaxwellInterpolation.eq_top_of_contains_monomials s V hV)
  simpa [oneRadiusPower, Fin.prod_univ_succ, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

end OMA.MaxwellTransfer


/- A finite set of simple zeros of a polynomial field on a single radius graph. -/
open Filter
open scoped Topology
namespace OMA.MaxwellTransfer
open MvPolynomial

noncomputable def radiusLift (a x : E) : OneRadiusVars → ℝ :=
  Sum.elim (fun _ => ‖x - a‖) (fun k => x k)

noncomputable def radiusField (a : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun k => eval (radiusLift a x) (p k))

theorem radius_regular_count (D : ℕ) (a : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ)
    (T : Finset E) (hp : ∀ k u, u ∈ (p k).support → Finsupp.weight chartWeight u < D)
    (hs : ∀ x ∈ T, ContDiffAt ℝ 1 (radiusField a p) x)
    (hz : ∀ x ∈ T, radiusField a p x = 0)
    (hi : ∀ x ∈ T, (fderiv ℝ (radiusField a p) x).IsInvertible) :
    T.card ≤ 2 * D^3 := by
  classical
  let F : ℝ × E → E := fun z => radiusField a p z.2 - z.1 • powerVector D z.2
  have hF0 : (fun y => F (0,y)) = radiusField a p := by funext y; simp [F]
  have branch (i : T) : ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 i.val) ∧
      ∀ᶠ t in 𝓝 0, radiusField a p (g t) = t • powerVector D (g t) := by
    have hdiff : ContDiffAt ℝ 1 F (0,i.val) :=
      ((hs i.val i.property).comp (0,i.val) contDiffAt_snd).sub
        (contDiffAt_fst.smul ((powerVector_smooth D).contDiffAt.comp (0,i.val) contDiffAt_snd))
    have hinv : (fderiv ℝ (fun y => F (0,y)) i.val).IsInvertible := by
      rw [hF0]; exact hi i i.property
    obtain ⟨g,hg,he⟩ := MaxwellPersistence.fieldBranch hdiff ((congrFun hF0 i.val).trans (hz i i.property)) hinv
    exact ⟨g,hg,he.mono fun _ h => sub_eq_zero.mp h.1⟩
  choose g hg he using branch
  have hall := (finiteBranches g Subtype.val Subtype.val_injective hg).and (eventually_all.mpr he)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let t := r/2
  have ht : 0 < t := half_pos hr
  have hdist : dist t 0 < r := by simpa [t,Real.dist_eq,abs_of_pos hr] using half_lt_self hr
  obtain ⟨hinj, hroot⟩ := hball hdist
  let f (i : T) := radiusLift a (g i t)
  have hfi : Function.Injective f := by
    intro i j h
    apply hinj
    ext k
    exact congrFun h (.inr k)
  let s := Finset.univ.image f
  have hc := one_radius_pure_power_count D (fun k => a k) (fun k => C t⁻¹ * p k) s
  have hsmall : s.card ≤ 2 * D^3 := by
    apply hc
    · intro k u hu
      apply hp
      by_contra h
      have hc0 : coeff u (p k) = 0 := notMem_support_iff.mp h
      exact (mem_support_iff.mp hu) (by simp [coeff_C_mul, hc0])
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      simp [f, radiusLift, EuclideanSpace.real_norm_sq_eq]
    · intro z hz k
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hk := congrArg (fun v : E => v k) (hroot i)
      change eval (f i) (p k) = t * (g i t k)^D at hk
      change (g i t k)^D = eval _ _
      rw [eval_mul, eval_C, hk, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  simpa [s, Finset.card_image_of_injective _ hfi] using hsmall

end OMA.MaxwellTransfer

open OMA.MaxwellTransfer

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1.H2 := by
  intro D a p S hp hS
  apply radius_regular_count D a p S hp
  · exact fun x hx => (hS x hx).1
  · exact fun x hx => (hS x hx).2.1
  · exact fun x hx => (hS x hx).2.2
