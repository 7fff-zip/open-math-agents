import OMAStatements.S_mo_492198
import Mathlib

/-!
Disproof of the claim of MathOverflow question 492198.

Counterexample.  Let `K = ℚ(θ)` with `θ^3 - 6 θ^2 + 7 θ - 1 = 0` (the totally real cubic field of
discriminant 257) and `L = K(√(-θ))`.  The three roots of the cubic are real and positive, so `K` is
totally real, `θ` is a totally positive unit and `L` is totally complex of degree 2 over `K`: a CM
field with `L⁺ = K`.  Since `[K : ℚ] = 3` is odd, the unit `-1` of `K` has norm `-1`.

The unit `ε = √(-θ)` of `L` is not in `μ(L) · U_K`.  Indeed, if `ε = ζ v` with `ζ` a root of unity
and `v` a unit of `K`, then `ζ^2 = -θ / v^2` is a root of unity of the totally real field `K`; a real
embedding sends it to a non-positive real number of finite multiplicative order, so `ζ^2 = -1` and
`θ = v^2`.  But `θ` is not a square in `K`: if `θ = v^2`, let `v₁, v₂, v₃` be the images of `v`
under the three real embeddings and `s = v₁ + v₂ + v₃`, a rational number (Newton sums).  From
`v₁^2 + v₂^2 + v₃^2 = 6`, `∑ v_i^2 v_j^2 = 7` and `v₁ v₂ v₃ = ±1` one gets
`s^4 - 12 s^2 ∓ 8 s + 8 = 0`, which has no rational root (a rational root is an integer, and the
polynomial has no root modulo 16).  Hence the unit index `[U_L : μ(L) U_K]` is not `1`.
-/

open Polynomial NumberField

/-- The cubic `X^3 - 6 X^2 + 7 X - 1`. -/
noncomputable def OMA.cf : ℚ[X] := X ^ 3 - 6 * X ^ 2 + 7 * X - 1

lemma OMA.cf_monic : OMA.cf.Monic := by unfold OMA.cf; monicity!

lemma OMA.cf_natDegree : OMA.cf.natDegree = 3 := by unfold OMA.cf; compute_degree!

lemma OMA.cf_no_root (q : ℚ) : q ^ 3 - 6 * q ^ 2 + 7 * q - 1 ≠ 0 := by
  intro h
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ 3 - 6 * X ^ 2 + 7 * X - 1, by monicity!, ?_⟩
    simpa using h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h2 : (n : ℤ) ^ 3 - 6 * n ^ 2 + 7 * n - 1 = 0 := by
    have h' : ((n ^ 3 - 6 * n ^ 2 + 7 * n - 1 : ℤ) : ℚ) = 0 := by push_cast; simpa using h
    exact_mod_cast h'
  have h3 : ((n : ZMod 2)) ^ 3 - 6 * (n : ZMod 2) ^ 2 + 7 * (n : ZMod 2) - 1 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 2) h2
    push_cast at this
    exact this
  revert h3
  generalize (n : ZMod 2) = t
  revert t
  decide

lemma OMA.cf_irred : Irreducible OMA.cf := by
  rw [OMA.cf_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [OMA.cf_natDegree]; norm_num) (by rw [OMA.cf_natDegree])]
  refine Multiset.eq_zero_of_forall_notMem (fun q hq => ?_)
  rw [mem_roots OMA.cf_monic.ne_zero, IsRoot.def] at hq
  have : q ^ 3 - 6 * q ^ 2 + 7 * q - 1 = 0 := by simpa [OMA.cf] using hq
  exact OMA.cf_no_root q this

lemma OMA.cf_real_roots : ∃ r1 r2 r3 : ℝ, 0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧
    r1 ^ 3 - 6 * r1 ^ 2 + 7 * r1 - 1 = 0 ∧ r2 ^ 3 - 6 * r2 ^ 2 + 7 * r2 - 1 = 0 ∧
    r3 ^ 3 - 6 * r3 ^ 2 + 7 * r3 - 1 = 0 := by
  have hc : Continuous (fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) := by fun_prop
  obtain ⟨r1, ⟨h1a, h1b⟩, h1⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) 0)
      ((fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) 1) by norm_num)
  obtain ⟨r2, ⟨h2a, h2b⟩, h2⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 2 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) 2)
      ((fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) 1) by norm_num)
  obtain ⟨r3, ⟨h3a, h3b⟩, h3⟩ := intermediate_value_Icc (show (2:ℝ) ≤ 5 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) 2)
      ((fun x : ℝ => x ^ 3 - 6 * x ^ 2 + 7 * x - 1) 5) by norm_num)
  simp only at h1 h2 h3
  refine ⟨r1, r2, r3, ?_, ?_, ?_, h1, h2, h3⟩
  · rcases h1a.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; norm_num at h1
  · have hne : r1 ≠ 1 := by rintro rfl; norm_num at h1
    have hlt : r1 < 1 := lt_of_le_of_ne h1b hne
    linarith
  · have hne : r2 ≠ 2 := by rintro rfl; norm_num at h2
    have hlt : r2 < 2 := lt_of_le_of_ne h2b hne
    linarith

lemma OMA.vieta {r1 r2 r3 : ℝ} (h12 : r1 < r2) (h23 : r2 < r3)
    (h1 : r1 ^ 3 - 6 * r1 ^ 2 + 7 * r1 - 1 = 0) (h2 : r2 ^ 3 - 6 * r2 ^ 2 + 7 * r2 - 1 = 0)
    (h3 : r3 ^ 3 - 6 * r3 ^ 2 + 7 * r3 - 1 = 0) :
    r1 + r2 + r3 = 6 ∧ r1 * r2 + r1 * r3 + r2 * r3 = 7 ∧ r1 * r2 * r3 = 1 := by
  have E12 : r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6 * (r1 + r2) + 7 = 0 := by
    have hm : (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6 * (r1 + r2) + 7) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · exact h
  have E13 : r1 ^ 2 + r1 * r3 + r3 ^ 2 - 6 * (r1 + r3) + 7 = 0 := by
    have hm : (r1 - r3) * (r1 ^ 2 + r1 * r3 + r3 ^ 2 - 6 * (r1 + r3) + 7) = 0 := by
      linear_combination h1 - h3
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · exact h
  have e1 : r1 + r2 + r3 = 6 := by
    have hm : (r2 - r3) * (r1 + r2 + r3 - 6) = 0 := by linear_combination E12 - E13
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · linarith
  have e2 : r1 * r2 + r1 * r3 + r2 * r3 = 7 := by
    linear_combination (-1 : ℝ) * E12 + (r1 + r2) * e1
  have e3 : r1 * r2 * r3 = 1 := by
    linear_combination h1 - r1 ^ 2 * e1 + r1 * e2
  exact ⟨e1, e2, e3⟩

lemma OMA.power_sums {r1 r2 r3 : ℝ}
    (h1 : r1 ^ 3 - 6 * r1 ^ 2 + 7 * r1 - 1 = 0) (h2 : r2 ^ 3 - 6 * r2 ^ 2 + 7 * r2 - 1 = 0)
    (h3 : r3 ^ 3 - 6 * r3 ^ 2 + 7 * r3 - 1 = 0)
    (e1 : r1 + r2 + r3 = 6) (e2 : r1 * r2 + r1 * r3 + r2 * r3 = 7) (n : ℕ) :
    ∃ q : ℚ, r1 ^ n + r2 ^ n + r3 ^ n = (q : ℝ) := by
  have key : ∀ n : ℕ, (∃ q : ℚ, r1 ^ n + r2 ^ n + r3 ^ n = (q : ℝ)) ∧
      (∃ q : ℚ, r1 ^ (n + 1) + r2 ^ (n + 1) + r3 ^ (n + 1) = (q : ℝ)) ∧
      (∃ q : ℚ, r1 ^ (n + 2) + r2 ^ (n + 2) + r3 ^ (n + 2) = (q : ℝ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨3, by norm_num⟩, ⟨6, by simpa using e1⟩, ⟨22, ?_⟩⟩
      push_cast
      linear_combination (r1 + r2 + r3 + 6) * e1 - 2 * e2
    | succ n ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := ih
      refine ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨6 * c - 7 * b + a, ?_⟩⟩
      push_cast
      rw [← ha, ← hb, ← hc]
      linear_combination r1 ^ n * h1 + r2 ^ n * h2 + r3 ^ n * h3
  exact (key n).1

lemma OMA.sum_eval_rat {r1 r2 r3 : ℝ}
    (hps : ∀ n : ℕ, ∃ q : ℚ, r1 ^ n + r2 ^ n + r3 ^ n = (q : ℝ)) (p : ℚ[X]) :
    ∃ q : ℚ, eval₂ (algebraMap ℚ ℝ) r1 p + eval₂ (algebraMap ℚ ℝ) r2 p
      + eval₂ (algebraMap ℚ ℝ) r3 p = (q : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    simp only [eval₂_add]
    push_cast
    linarith
  | monomial n c =>
    obtain ⟨q, hq⟩ := hps n
    refine ⟨c * q, ?_⟩
    simp only [eval₂_monomial]
    push_cast
    rw [← hq]
    simp
    ring

lemma OMA.no_rat_root (q : ℚ) : q ^ 4 - 12 * q ^ 2 - 8 * q + 8 ≠ 0 := by
  intro h
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ 4 - 12 * X ^ 2 - 8 * X + 8, by monicity!, ?_⟩
    simpa using h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h2 : (n : ℤ) ^ 4 - 12 * n ^ 2 - 8 * n + 8 = 0 := by
    have h' : ((n ^ 4 - 12 * n ^ 2 - 8 * n + 8 : ℤ) : ℚ) = 0 := by push_cast; simpa using h
    exact_mod_cast h'
  have h3 : ((n : ZMod 16)) ^ 4 - 12 * (n : ZMod 16) ^ 2 - 8 * (n : ZMod 16) + 8 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 16) h2
    push_cast at this
    exact this
  revert h3
  generalize (n : ZMod 16) = t
  revert t
  decide

instance OMA.cf_fact : Fact (Irreducible OMA.cf) := ⟨OMA.cf_irred⟩

/-- The totally real cubic field `ℚ(θ)`, `θ^3 - 6 θ^2 + 7 θ - 1 = 0`. -/
abbrev OMA.CK : Type := AdjoinRoot OMA.cf

lemma OMA.theta_rel : (AdjoinRoot.root OMA.cf) ^ 3 - 6 * (AdjoinRoot.root OMA.cf) ^ 2
    + 7 * (AdjoinRoot.root OMA.cf) - 1 = 0 := by
  have h' : eval₂ (AdjoinRoot.of OMA.cf) (AdjoinRoot.root OMA.cf)
      (X ^ 3 - 6 * X ^ 2 + 7 * X - 1) = 0 := AdjoinRoot.eval₂_root OMA.cf
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one] at h'
  exact h'

/-- Any ring homomorphism out of `ℚ(θ)` sends `θ` to a root of the cubic. -/
lemma OMA.map_rel {S : Type*} [CommRing S] (φ : OMA.CK →+* S) :
    (φ (AdjoinRoot.root OMA.cf)) ^ 3 - 6 * (φ (AdjoinRoot.root OMA.cf)) ^ 2
      + 7 * (φ (AdjoinRoot.root OMA.cf)) - 1 = 0 := by
  have h := congrArg φ OMA.theta_rel
  rw [map_zero, map_sub, map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_one,
    map_ofNat, map_ofNat] at h
  exact h

/-- The real embedding of `ℚ(θ)` attached to a real root of the cubic. -/
noncomputable def OMA.rho (r : ℝ) (hr : r ^ 3 - 6 * r ^ 2 + 7 * r - 1 = 0) : OMA.CK →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
    have h' : eval₂ (algebraMap ℚ ℝ) r (X ^ 3 - 6 * X ^ 2 + 7 * X - 1) = 0 := by
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one]
      exact hr
    exact h')

lemma OMA.rho_root (r : ℝ) (hr : r ^ 3 - 6 * r ^ 2 + 7 * r - 1 = 0) :
    OMA.rho r hr (AdjoinRoot.root OMA.cf) = r := AdjoinRoot.lift_root _

lemma OMA.ck_hom_ext (φ ψ : OMA.CK →+* ℂ)
    (h : φ (AdjoinRoot.root OMA.cf) = ψ (AdjoinRoot.root OMA.cf)) : φ = ψ := by
  ext x
  · exact DFunLike.congr_fun (Subsingleton.elim (φ.comp (AdjoinRoot.of OMA.cf))
      (ψ.comp (AdjoinRoot.of OMA.cf))) x
  · exact h

lemma OMA.ck_embedding_real (φ : OMA.CK →+* ℂ) : ComplexEmbedding.IsReal φ := by
  obtain ⟨r1, r2, r3, h0, h12, h23, h1, h2, h3⟩ := OMA.cf_real_roots
  obtain ⟨e1, e2, e3⟩ := OMA.vieta h12 h23 h1 h2 h3
  have hz := OMA.map_rel φ
  have key : (φ (AdjoinRoot.root OMA.cf) - r1) * (φ (AdjoinRoot.root OMA.cf) - r2)
      * (φ (AdjoinRoot.root OMA.cf) - r3) = 0 := by
    have e1' : (r1 : ℂ) + r2 + r3 = 6 := by exact_mod_cast e1
    have e2' : (r1 : ℂ) * r2 + r1 * r3 + r2 * r3 = 7 := by exact_mod_cast e2
    have e3' : (r1 : ℂ) * r2 * r3 = 1 := by exact_mod_cast e3
    linear_combination hz - (φ (AdjoinRoot.root OMA.cf)) ^ 2 * e1'
      + (φ (AdjoinRoot.root OMA.cf)) * e2' - e3'
  have real_of : ∀ (r : ℝ) (hr : r ^ 3 - 6 * r ^ 2 + 7 * r - 1 = 0),
      φ (AdjoinRoot.root OMA.cf) = r → ComplexEmbedding.IsReal φ := by
    intro r hr hφ
    have hcomp : φ = Complex.ofRealHom.comp (OMA.rho r hr) :=
      OMA.ck_hom_ext _ _ (by simp [hφ, OMA.rho_root])
    rw [ComplexEmbedding.isReal_iff]
    refine RingHom.ext fun x => ?_
    rw [ComplexEmbedding.conjugate_coe_eq, hcomp]
    simp
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact real_of r1 h1 (sub_eq_zero.mp h)
    · exact real_of r2 h2 (sub_eq_zero.mp h)
  · exact real_of r3 h3 (sub_eq_zero.mp h)

lemma OMA.ck_totallyReal : IsTotallyReal OMA.CK :=
  ⟨fun _ => InfinitePlace.isReal_iff.mpr (OMA.ck_embedding_real _)⟩

lemma OMA.ck_finrank : Module.finrank ℚ OMA.CK = 3 := by
  rw [(AdjoinRoot.powerBasis OMA.cf_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    OMA.cf_natDegree]

lemma OMA.norm_neg_one : Algebra.norm ℚ (-1 : OMA.CK) = -1 := by
  have h : (-1 : OMA.CK) = algebraMap ℚ OMA.CK (-1) := by simp
  rw [h, Algebra.norm_algebraMap, OMA.ck_finrank]
  norm_num

lemma OMA.trace_rat (r1 r2 r3 : ℝ)
    (h1 : r1 ^ 3 - 6 * r1 ^ 2 + 7 * r1 - 1 = 0) (h2 : r2 ^ 3 - 6 * r2 ^ 2 + 7 * r2 - 1 = 0)
    (h3 : r3 ^ 3 - 6 * r3 ^ 2 + 7 * r3 - 1 = 0)
    (e1 : r1 + r2 + r3 = 6) (e2 : r1 * r2 + r1 * r3 + r2 * r3 = 7) (v : OMA.CK) :
    ∃ q : ℚ, OMA.rho r1 h1 v + OMA.rho r2 h2 v + OMA.rho r3 h3 v = (q : ℝ) := by
  induction v using AdjoinRoot.induction_on with
  | ih p =>
    simp only [OMA.rho]
    exact OMA.sum_eval_rat (OMA.power_sums h1 h2 h3 e1 e2) p

/-- `θ` is not a square in `ℚ(θ)`. -/
lemma OMA.theta_not_sq (v : OMA.CK) : v ^ 2 ≠ AdjoinRoot.root OMA.cf := by
  intro hv
  obtain ⟨r1, r2, r3, h0, h12, h23, h1, h2, h3⟩ := OMA.cf_real_roots
  obtain ⟨e1, e2, e3⟩ := OMA.vieta h12 h23 h1 h2 h3
  have hv1 : (OMA.rho r1 h1 v) ^ 2 = r1 := by
    have h := congrArg (OMA.rho r1 h1) hv
    rwa [map_pow, OMA.rho_root] at h
  have hv2 : (OMA.rho r2 h2 v) ^ 2 = r2 := by
    have h := congrArg (OMA.rho r2 h2) hv
    rwa [map_pow, OMA.rho_root] at h
  have hv3 : (OMA.rho r3 h3 v) ^ 2 = r3 := by
    have h := congrArg (OMA.rho r3 h3) hv
    rwa [map_pow, OMA.rho_root] at h
  obtain ⟨q, hq⟩ := OMA.trace_rat r1 r2 r3 h1 h2 h3 e1 e2 v
  generalize OMA.rho r1 h1 v = v1 at hv1 hq
  generalize OMA.rho r2 h2 v = v2 at hv2 hq
  generalize OMA.rho r3 h3 v = v3 at hv3 hq
  have hs3 : (v1 * v2 * v3) ^ 2 = 1 := by
    calc (v1 * v2 * v3) ^ 2 = v1 ^ 2 * v2 ^ 2 * v3 ^ 2 := by ring
      _ = r1 * r2 * r3 := by rw [hv1, hv2, hv3]
      _ = 1 := e3
  have hsq : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 6 := by rw [hv1, hv2, hv3]; exact e1
  have hsq2 : v1 ^ 2 * v2 ^ 2 + v1 ^ 2 * v3 ^ 2 + v2 ^ 2 * v3 ^ 2 = 7 := by
    rw [hv1, hv2, hv3]; exact e2
  have hquartic : ((q : ℝ) ^ 2 - 6) ^ 2 - 8 * (v1 * v2 * v3) * q - 28 = 0 := by
    rw [← hq]
    linear_combination ((v1 ^ 2 + v2 ^ 2 + v3 ^ 2 - 6) + 4 * (v1 * v2 + v1 * v3 + v2 * v3)) * hsq
      + 4 * hsq2
  have hpm : v1 * v2 * v3 = 1 ∨ v1 * v2 * v3 = -1 := by
    have hm : (v1 * v2 * v3 - 1) * (v1 * v2 * v3 + 1) = 0 := by linear_combination hs3
    rcases mul_eq_zero.mp hm with h | h
    · left; linarith
    · right; linarith
  rcases hpm with h | h
  · rw [h] at hquartic
    have hr : (q : ℝ) ^ 4 - 12 * (q : ℝ) ^ 2 - 8 * (q : ℝ) + 8 = 0 := by
      linear_combination hquartic
    have hq' : q ^ 4 - 12 * q ^ 2 - 8 * q + 8 = 0 := by exact_mod_cast hr
    exact OMA.no_rat_root q hq'
  · rw [h] at hquartic
    have hr : ((-q : ℚ) : ℝ) ^ 4 - 12 * ((-q : ℚ) : ℝ) ^ 2 - 8 * ((-q : ℚ) : ℝ) + 8 = 0 := by
      push_cast
      linear_combination hquartic
    have hq' : (-q) ^ 4 - 12 * (-q) ^ 2 - 8 * (-q) + 8 = 0 := by exact_mod_cast hr
    exact OMA.no_rat_root (-q) hq'

/-- The quadratic `X^2 + θ` over `ℚ(θ)`. -/
noncomputable def OMA.cg : OMA.CK[X] := X ^ 2 + C (AdjoinRoot.root OMA.cf)

lemma OMA.cg_monic : OMA.cg.Monic := by unfold OMA.cg; monicity!

lemma OMA.cg_natDegree : OMA.cg.natDegree = 2 := by unfold OMA.cg; compute_degree!

lemma OMA.cg_irred : Irreducible OMA.cg := by
  rw [OMA.cg_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [OMA.cg_natDegree]) (by rw [OMA.cg_natDegree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem (fun t ht => ?_)
  rw [mem_roots OMA.cg_monic.ne_zero, IsRoot.def] at ht
  have ht' : t ^ 2 + AdjoinRoot.root OMA.cf = 0 := by simpa [OMA.cg] using ht
  obtain ⟨r1, r2, r3, h0, h12, h23, h1, h2, h3⟩ := OMA.cf_real_roots
  have h := congrArg (OMA.rho r1 h1) ht'
  rw [map_add, map_pow, OMA.rho_root, map_zero] at h
  nlinarith [sq_nonneg (OMA.rho r1 h1 t)]

instance OMA.cg_fact : Fact (Irreducible OMA.cg) := ⟨OMA.cg_irred⟩

/-- The CM field `ℚ(θ)(√(-θ))`. -/
abbrev OMA.CL : Type := AdjoinRoot OMA.cg

instance OMA.cl_finite : Module.Finite OMA.CK OMA.CL :=
  (AdjoinRoot.powerBasis OMA.cg_monic.ne_zero).finite

instance OMA.cl_numberField : NumberField OMA.CL := NumberField.of_module_finite OMA.CK OMA.CL

lemma OMA.cl_finrank : Module.finrank OMA.CK OMA.CL = 2 := by
  rw [(AdjoinRoot.powerBasis OMA.cg_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    OMA.cg_natDegree]

lemma OMA.eps_rel : (AdjoinRoot.root OMA.cg) ^ 2
    + algebraMap OMA.CK OMA.CL (AdjoinRoot.root OMA.cf) = 0 := by
  have h' : eval₂ (AdjoinRoot.of OMA.cg) (AdjoinRoot.root OMA.cg)
      (X ^ 2 + C (AdjoinRoot.root OMA.cf)) = 0 := AdjoinRoot.eval₂_root OMA.cg
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h'
  rw [AdjoinRoot.algebraMap_eq]
  exact h'

lemma OMA.cl_embedding_not_real (ψ : OMA.CL →+* ℂ) : ¬ ComplexEmbedding.IsReal ψ := by
  intro hψ
  rw [ComplexEmbedding.isReal_iff] at hψ
  have hconj : ∀ x, (starRingEnd ℂ) (ψ x) = ψ x := fun x => by
    rw [← ComplexEmbedding.conjugate_coe_eq, hψ]
  have him : (ψ (AdjoinRoot.root OMA.cg)).im = 0 := Complex.conj_eq_iff_im.mp (hconj _)
  have h1 : (ψ (AdjoinRoot.root OMA.cg)) ^ 2
      + ψ (algebraMap OMA.CK OMA.CL (AdjoinRoot.root OMA.cf)) = 0 := by
    have h := congrArg ψ OMA.eps_rel
    rwa [map_add, map_pow, map_zero] at h
  have h2 := OMA.map_rel (ψ.comp (algebraMap OMA.CK OMA.CL))
  rw [RingHom.comp_apply] at h2
  generalize ψ (algebraMap OMA.CK OMA.CL (AdjoinRoot.root OMA.cf)) = z at h1 h2
  generalize ψ (AdjoinRoot.root OMA.cg) = e at him h1
  have he' : e = (e.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hz' : z = ((-(e.re ^ 2) : ℝ) : ℂ) := by
    have hz0 : z = -e ^ 2 := by linear_combination h1
    rw [hz0]
    push_cast
    rw [← he']
  rw [hz'] at h2
  have h3 : (-(e.re ^ 2)) ^ 3 - 6 * (-(e.re ^ 2)) ^ 2 + 7 * (-(e.re ^ 2)) - 1 = (0 : ℝ) := by
    exact_mod_cast h2
  nlinarith [sq_nonneg e.re, sq_nonneg (e.re ^ 2), sq_nonneg (e.re ^ 3)]

lemma OMA.cl_totallyComplex : IsTotallyComplex OMA.CL :=
  ⟨fun _ => InfinitePlace.isComplex_iff.mpr (OMA.cl_embedding_not_real _)⟩

lemma OMA.theta_integral : IsIntegral ℤ (AdjoinRoot.root OMA.cf : OMA.CK) := by
  refine ⟨X ^ 3 - 6 * X ^ 2 + 7 * X - 1, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one]
  exact OMA.theta_rel

lemma OMA.eps_integral : IsIntegral ℤ (AdjoinRoot.root OMA.cg : OMA.CL) := by
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  have h : (AdjoinRoot.root OMA.cg : OMA.CL) ^ 2
      = -algebraMap OMA.CK OMA.CL (AdjoinRoot.root OMA.cf) := by
    linear_combination OMA.eps_rel
  rw [h]
  exact (OMA.theta_integral.algebraMap).neg

/-- The inverse of `√(-θ)`. -/
noncomputable def OMA.epsInv : OMA.CL :=
  -(AdjoinRoot.root OMA.cg) * algebraMap OMA.CK OMA.CL
    ((AdjoinRoot.root OMA.cf) ^ 2 - 6 * (AdjoinRoot.root OMA.cf) + 7)

lemma OMA.eps_mul_inv : (AdjoinRoot.root OMA.cg : OMA.CL) * OMA.epsInv = 1 := by
  unfold OMA.epsInv
  have h1 := OMA.eps_rel
  have h2 : algebraMap OMA.CK OMA.CL ((AdjoinRoot.root OMA.cf) *
      ((AdjoinRoot.root OMA.cf) ^ 2 - 6 * (AdjoinRoot.root OMA.cf) + 7)) = 1 := by
    have h : (AdjoinRoot.root OMA.cf) *
        ((AdjoinRoot.root OMA.cf) ^ 2 - 6 * (AdjoinRoot.root OMA.cf) + 7) = 1 := by
      linear_combination OMA.theta_rel
    rw [h, map_one]
  rw [map_mul] at h2
  generalize algebraMap OMA.CK OMA.CL
    ((AdjoinRoot.root OMA.cf) ^ 2 - 6 * (AdjoinRoot.root OMA.cf) + 7) = w at h2 ⊢
  linear_combination (-w) * h1 + h2

lemma OMA.epsInv_integral : IsIntegral ℤ OMA.epsInv := by
  unfold OMA.epsInv
  refine (OMA.eps_integral.neg).mul (IsIntegral.algebraMap ?_)
  have h6 : IsIntegral ℤ (6 : OMA.CK) := by
    have h := isIntegral_algebraMap (R := ℤ) (A := OMA.CK) (x := 6)
    rwa [map_ofNat] at h
  have h7 : IsIntegral ℤ (7 : OMA.CK) := by
    have h := isIntegral_algebraMap (R := ℤ) (A := OMA.CK) (x := 7)
    rwa [map_ofNat] at h
  exact ((OMA.theta_integral.pow 2).sub (h6.mul OMA.theta_integral)).add h7

/-- The unit `√(-θ)` of the ring of integers of the CM field. -/
noncomputable def OMA.epsU : (𝓞 OMA.CL)ˣ :=
  Units.mkOfMulEqOne (⟨AdjoinRoot.root OMA.cg, OMA.eps_integral⟩ : 𝓞 OMA.CL)
    (⟨OMA.epsInv, OMA.epsInv_integral⟩ : 𝓞 OMA.CL)
    (RingOfIntegers.ext OMA.eps_mul_inv)

lemma OMA.epsU_coe : ((OMA.epsU : 𝓞 OMA.CL) : OMA.CL) = AdjoinRoot.root OMA.cg := rfl

lemma OMA.coe_algebraMap (a : 𝓞 OMA.CK) :
    ((algebraMap (𝓞 OMA.CK) (𝓞 OMA.CL) a : 𝓞 OMA.CL) : OMA.CL)
      = algebraMap OMA.CK OMA.CL (a : OMA.CK) := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492198.main) := by
  intro hmain
  have hidx := hmain OMA.CK OMA.CL OMA.ck_totallyReal OMA.cl_totallyComplex OMA.cl_finrank
    ⟨-1, by simp; exact OMA.norm_neg_one⟩
  rw [Subgroup.index_eq_one] at hidx
  have hmem : OMA.epsU ∈ OMA.S_mo_492198.muTimesUnits OMA.CK OMA.CL := by
    rw [hidx]; exact Subgroup.mem_top _
  unfold OMA.S_mo_492198.muTimesUnits at hmem
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hmem
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hy
  obtain ⟨n, hn, hyn⟩ := hy
  obtain ⟨v0, rfl⟩ := MonoidHom.mem_range.mp hz
  have hc : ((v0 : 𝓞 OMA.CK) : OMA.CK) * (((v0⁻¹ : (𝓞 OMA.CK)ˣ) : 𝓞 OMA.CK) : OMA.CK) = 1 := by
    have h : (v0 : 𝓞 OMA.CK) * ((v0⁻¹ : (𝓞 OMA.CK)ˣ) : 𝓞 OMA.CK) = 1 := Units.mul_inv v0
    have h' := congrArg (algebraMap (𝓞 OMA.CK) OMA.CK) h
    rw [map_mul, map_one] at h'
    exact h'
  have hL : ((y : 𝓞 OMA.CL) : OMA.CL) * algebraMap OMA.CK OMA.CL ((v0 : 𝓞 OMA.CK) : OMA.CK)
      = AdjoinRoot.root OMA.cg := by
    have h := congrArg (fun u : (𝓞 OMA.CL)ˣ => ((u : 𝓞 OMA.CL) : OMA.CL)) hyz
    simp at h
    exact h
  have hY : ((y : 𝓞 OMA.CL) : OMA.CL) ^ n = 1 := by
    have h := congrArg (fun u : (𝓞 OMA.CL)ˣ => ((u : 𝓞 OMA.CL) : OMA.CL)) hyn
    simp at h
    exact h
  generalize ((y : 𝓞 OMA.CL) : OMA.CL) = Y at hL hY
  generalize ((v0 : 𝓞 OMA.CK) : OMA.CK) = c at hc hL
  generalize (((v0⁻¹ : (𝓞 OMA.CK)ˣ) : 𝓞 OMA.CK) : OMA.CK) = d at hc
  -- `Y ^ 2` lies in the real subfield
  have hY2 : Y ^ 2 = algebraMap OMA.CK OMA.CL (-(AdjoinRoot.root OMA.cf) * d ^ 2) := by
    have hAc : algebraMap OMA.CK OMA.CL c * algebraMap OMA.CK OMA.CL d = 1 := by
      rw [← map_mul, hc, map_one]
    have hYe : Y = AdjoinRoot.root OMA.cg * algebraMap OMA.CK OMA.CL d := by
      calc Y = Y * (algebraMap OMA.CK OMA.CL c * algebraMap OMA.CK OMA.CL d) := by
            rw [hAc, mul_one]
        _ = (Y * algebraMap OMA.CK OMA.CL c) * algebraMap OMA.CK OMA.CL d := by ring
        _ = AdjoinRoot.root OMA.cg * algebraMap OMA.CK OMA.CL d := by rw [hL]
    rw [hYe, map_mul, map_neg, map_pow]
    linear_combination (algebraMap OMA.CK OMA.CL d) ^ 2 * OMA.eps_rel
  -- hence `-θ d^2` is a root of unity of the totally real field
  have hw : (-(AdjoinRoot.root OMA.cf) * d ^ 2) ^ n = 1 := by
    apply (algebraMap OMA.CK OMA.CL).injective
    rw [map_pow, ← hY2, map_one, ← pow_mul, mul_comm, pow_mul, hY, one_pow]
  obtain ⟨r1, r2, r3, h0, h12, h23, h1, h2, h3⟩ := OMA.cf_real_roots
  have hwr : (OMA.rho r1 h1 (-(AdjoinRoot.root OMA.cf) * d ^ 2)) ^ n = 1 := by
    rw [← map_pow, hw, map_one]
  have hrw : OMA.rho r1 h1 (-(AdjoinRoot.root OMA.cf) * d ^ 2)
      = -(r1 * (OMA.rho r1 h1 d) ^ 2) := by
    rw [map_mul, map_neg, map_pow, OMA.rho_root]
    ring
  rw [hrw] at hwr
  have hx : r1 * (OMA.rho r1 h1 d) ^ 2 = 1 := by
    have hnn : 0 ≤ r1 * (OMA.rho r1 h1 d) ^ 2 := mul_nonneg h0.le (sq_nonneg _)
    have habs : |-(r1 * (OMA.rho r1 h1 d) ^ 2)| ^ n = 1 := by rw [← abs_pow, hwr, abs_one]
    rw [abs_neg, abs_of_nonneg hnn] at habs
    exact (pow_eq_one_iff_of_nonneg hnn hn.ne').mp habs
  have hθd : AdjoinRoot.root OMA.cf * d ^ 2 = 1 := by
    apply (OMA.rho r1 h1).injective
    rw [map_mul, map_pow, OMA.rho_root, map_one, hx]
  have hsq : c ^ 2 = AdjoinRoot.root OMA.cf := by
    linear_combination (-(c ^ 2)) * hθd + (AdjoinRoot.root OMA.cf) * (c * d + 1) * hc
  exact OMA.theta_not_sq c hsq
