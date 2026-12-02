import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Proof of Hasse's theorem for elliptic curves over finite fields in all characteristics
(including characteristics 2 and 3), via the Dedekind-domain product formula on the
function field `K(E)`, the exact characteristic-free parallelogram law for the pole-degree
height on `E(K(E))`, and the height evaluation of the Frobenius difference `Q - P`. -/

namespace HasseTheorem

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain
open scoped Classical Polynomial Polynomial.Bivariate

noncomputable section

section AbstractQuadForm

theorem quad_form_of_parallelogram {G : Type*} [AddCommGroup G] (h : G → ℕ)
    (h0 : h 0 = 0)
    (hneg : ∀ P, h (-P) = h P)
    (hpar : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (P Q : G) :
    ∀ m n : ℤ,
      (h (m • P + n • Q) : ℤ) =
        m ^ 2 * (h P : ℤ) + m * n * ((h P : ℤ) + (h Q : ℤ) - (h (Q - P) : ℤ)) +
          n ^ 2 * (h Q : ℤ) := by
  have hpar_z (A B : G) :
      (h (A + B) : ℤ) + (h (A - B) : ℤ) = 2 * (h A : ℤ) + 2 * (h B : ℤ) := by
    exact_mod_cast hpar A B
  have hline_nat (A B : G) : ∀ n : ℕ,
      (h ((n : ℤ) • A + B) : ℤ) =
        (n : ℤ) ^ 2 * (h A : ℤ) + (n : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) +
          (h B : ℤ) := by
    have hpair : ∀ n : ℕ,
        ((h ((n : ℤ) • A + B) : ℤ) =
          (n : ℤ) ^ 2 * (h A : ℤ) + (n : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) +
            (h B : ℤ)) ∧
        ((h (((n + 1 : ℕ) : ℤ) • A + B) : ℤ) =
          ((n + 1 : ℕ) : ℤ) ^ 2 * (h A : ℤ) +
            ((n + 1 : ℕ) : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) + (h B : ℤ)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by simp, by simp; ring⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hstep := hpar_z (((k + 1 : ℕ) : ℤ) • A + B) A
        have h1 : ((k + 1 : ℕ) : ℤ) • A + B + A = ((k + 2 : ℕ) : ℤ) • A + B := by
          rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega, add_smul, one_smul]; abel
        have h2 : ((k + 1 : ℕ) : ℤ) • A + B - A = (k : ℤ) • A + B := by
          rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, add_smul, one_smul]; abel
        rw [h1, h2, ih.1, ih.2] at hstep
        have hstep' : (h (((k + 1 + 1 : ℕ) : ℤ) • A + B) : ℤ) =
            2 * (((k + 1 : ℕ) : ℤ) ^ 2 * (h A : ℤ) +
              ((k + 1 : ℕ) : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) + (h B : ℤ)) +
            2 * (h A : ℤ) -
            ((k : ℤ) ^ 2 * (h A : ℤ) + (k : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) +
              (h B : ℤ)) := by
          linarith
        rw [hstep']
        push_cast
        ring
    exact fun n ↦ (hpair n).1
  have hline (A B : G) (k : ℤ) :
      (h (k • A + B) : ℤ) =
        k ^ 2 * (h A : ℤ) + k * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) + (h B : ℤ) := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hline_nat A B n
    · have h1 : (-(n : ℤ)) • A + B = (n : ℤ) • (-A) + B := by rw [neg_smul, smul_neg]
      rw [h1, hline_nat (-A) B n, hneg A]
      have hsub : -A + B = B - A := by abel
      have hadd : B + A = A + B := add_comm B A
      have hp := hpar_z B A
      rw [hadd] at hp
      rw [hsub]
      linear_combination (n : ℤ) * hp
  have hzero_mul (A : G) (k : ℤ) : (h (k • A) : ℤ) = k ^ 2 * (h A : ℤ) := by
    have := hline A 0 k
    simp [h0] at this
    exact this
  intro m n
  rw [hline P (n • Q) m, hzero_mul Q n]
  have hcross : (h (P + n • Q) : ℤ) - (h P : ℤ) - n ^ 2 * (h Q : ℤ) =
      n * ((h P : ℤ) + (h Q : ℤ) - (h (Q - P) : ℤ)) := by
    have hln := hline Q P n
    rw [add_comm (n • Q) P] at hln
    have hp := hpar_z Q P
    linear_combination hln + n * hp
  rw [hcross]
  ring

theorem hasse_of_quad_form {G : Type*} [AddCommGroup G] (h : G → ℕ)
    (h0 : h 0 = 0)
    (hneg : ∀ P, h (-P) = h P)
    (hpar : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (P Q : G) (q N : ℕ)
    (hP : h P = 2) (hQ : h Q = 2 * q) (hQP : h (Q - P) = 2 * N) :
    |(q : ℝ) + 1 - (N : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
  let t : ℤ := (q : ℤ) + 1 - (N : ℤ)
  have hge : (0 : ℤ) ≤ (h ((-t) • P + (2 : ℤ) • Q) : ℤ) := Nat.cast_nonneg _
  rw [quad_form_of_parallelogram h h0 hneg hpar P Q (-t) 2, hP, hQ, hQP] at hge
  push_cast at hge
  have ht2 : t ^ 2 ≤ 4 * (q : ℤ) := by dsimp [t] at hge ⊢; linarith
  have ht2_r : ((q : ℝ) + 1 - (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
    have h1 : ((t : ℝ)) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ht2
    have h2 : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
    rw [h2]
    have ht_r : (t : ℝ) = (q : ℝ) + 1 - (N : ℝ) := by dsimp [t]; push_cast; rfl
    rwa [← ht_r]
  exact abs_le_of_sq_le_sq ht2_r (by positivity)

end AbstractQuadForm

section CoordinateRingDedekind

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

private abbrev R (E : WeierstrassCurve.Affine Ω) := E.CoordinateRing
private abbrev K (E : WeierstrassCurve.Affine Ω) := E.FunctionField

private lemma eval_C_eq_zero_of_equation {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    (E.polynomial.eval (C y₀)).eval x₀ = 0 := by
  have heq := (Affine.equation_iff x₀ y₀).mp h
  simp only [Affine.polynomial, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination heq

private def evalPoint {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) : E.CoordinateRing →ₐ[Ω] Ω :=
  (CoordinateRing.quotientXYIdealEquiv (eval_C_eq_zero_of_equation E h)).toAlgHom.comp
    (Ideal.Quotient.mkₐ Ω (CoordinateRing.XYIdeal E x₀ (C y₀)))

private lemma ker_evalPoint {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    RingHom.ker (evalPoint E h : E.CoordinateRing →+* Ω) = CoordinateRing.XYIdeal E x₀ (C y₀) := by
  ext f
  change evalPoint E h f = 0 ↔ f ∈ CoordinateRing.XYIdeal E x₀ (C y₀)
  dsimp [evalPoint]
  rw [map_eq_zero_iff _ (CoordinateRing.quotientXYIdealEquiv (eval_C_eq_zero_of_equation E h)).injective]
  exact Ideal.Quotient.eq_zero_iff_mem

private lemma evalPoint_XClass {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) (x : Ω) :
    evalPoint E h (CoordinateRing.XClass E x) = x₀ - x := by
  have h1 : CoordinateRing.XClass E x =
      CoordinateRing.XClass E x₀ + algebraMap Ω E.CoordinateRing (x₀ - x) := by
    change CoordinateRing.mk E (C (X - C x)) =
      CoordinateRing.mk E (C (X - C x₀)) + CoordinateRing.mk E (C (C (x₀ - x)))
    rw [← map_add, ← map_add]
    congr 2
    rw [map_sub]; ring
  rw [h1, map_add, AlgHom.commutes]
  have hmem : CoordinateRing.XClass E x₀ ∈ CoordinateRing.XYIdeal E x₀ (C y₀) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hz : evalPoint E h (CoordinateRing.XClass E x₀) = 0 := by
    rw [← RingHom.mem_ker]; exact (ker_evalPoint E h).symm ▸ hmem
  rw [hz, zero_add]; rfl

private lemma evalPoint_YClass {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) (y : Ω) :
    evalPoint E h (CoordinateRing.YClass E (C y)) = y₀ - y := by
  have h1 : CoordinateRing.YClass E (C y) =
      CoordinateRing.YClass E (C y₀) + algebraMap Ω E.CoordinateRing (y₀ - y) := by
    change CoordinateRing.mk E (Y - C (C y)) =
      CoordinateRing.mk E (Y - C (C y₀)) + CoordinateRing.mk E (C (C (y₀ - y)))
    rw [← map_add]
    congr 1
    rw [map_sub, map_sub]; ring
  rw [h1, map_add, AlgHom.commutes]
  have hmem : CoordinateRing.YClass E (C y₀) ∈ CoordinateRing.XYIdeal E x₀ (C y₀) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hz : evalPoint E h (CoordinateRing.YClass E (C y₀)) = 0 := by
    rw [← RingHom.mem_ker]; exact (ker_evalPoint E h).symm ▸ hmem
  rw [hz, zero_add]; rfl

private lemma evalPoint_X {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    evalPoint E h (CoordinateRing.mk E (C X)) = x₀ := by
  have : CoordinateRing.mk E (C X) = CoordinateRing.XClass E 0 := by
    simp [CoordinateRing.XClass]
  rw [this, evalPoint_XClass, sub_zero]

private lemma evalPoint_Y {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    evalPoint E h (CoordinateRing.mk E Y) = y₀ := by
  have : CoordinateRing.mk E Y = CoordinateRing.YClass E (C 0) := by
    simp [CoordinateRing.YClass]
  rw [this, evalPoint_YClass, sub_zero]

private lemma XYIdeal_isMaximal {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    (CoordinateRing.XYIdeal E x₀ (C y₀)).IsMaximal := by
  rw [← ker_evalPoint E h]
  refine RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap Ω _ c, ?_⟩
  exact (evalPoint E h).commutes c

private lemma XYIdeal_injective {x₁ y₁ x₂ y₂ : Ω} (_h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂)
    (heq : CoordinateRing.XYIdeal E x₁ (C y₁) = CoordinateRing.XYIdeal E x₂ (C y₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx_mem : CoordinateRing.XClass E x₁ ∈ CoordinateRing.XYIdeal E x₂ (C y₂) :=
    heq ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hy_mem : CoordinateRing.YClass E (C y₁) ∈ CoordinateRing.XYIdeal E x₂ (C y₂) :=
    heq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [← ker_evalPoint E h₂, RingHom.mem_ker] at hx_mem hy_mem
  change evalPoint E h₂ (CoordinateRing.XClass E x₁) = 0 at hx_mem
  change evalPoint E h₂ (CoordinateRing.YClass E (C y₁)) = 0 at hy_mem
  rw [evalPoint_XClass] at hx_mem
  rw [evalPoint_YClass] at hy_mem
  exact ⟨(sub_eq_zero.mp hx_mem).symm, (sub_eq_zero.mp hy_mem).symm⟩

private lemma exists_conj_mul_eq_norm (f : E.CoordinateRing) :
    ∃ g : E.CoordinateRing, f * g = CoordinateRing.mk E (C (Algebra.norm (Polynomial Ω) f)) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  refine ⟨(p - q * (C E.a₁ * X + C E.a₃)) • (1 : E.CoordinateRing) + (-q) • CoordinateRing.mk E Y, ?_⟩
  rw [CoordinateRing.norm_smul_basis]
  have hY : CoordinateRing.mk E Y ^ 2 =
      CoordinateRing.mk E (C (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) -
        C (C E.a₁ * X + C E.a₃) * Y) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨1, by rw [Affine.polynomial]; ring1⟩
  have hY' : CoordinateRing.mk E Y ^ 2 =
      CoordinateRing.mk E (C X) ^ 3 + CoordinateRing.mk E (C (C E.a₂)) * CoordinateRing.mk E (C X) ^ 2 +
        CoordinateRing.mk E (C (C E.a₄)) * CoordinateRing.mk E (C X) + CoordinateRing.mk E (C (C E.a₆)) -
      (CoordinateRing.mk E (C (C E.a₁)) * CoordinateRing.mk E (C X) + CoordinateRing.mk E (C (C E.a₃))) *
        CoordinateRing.mk E Y := by
    simpa only [map_sub, map_mul, map_add, map_pow] using hY
  simp only [CoordinateRing.smul, mul_one, map_sub, map_mul, map_neg, map_add, map_pow]
  linear_combination -(CoordinateRing.mk E (C q)) ^ 2 * hY'

omit [IsAlgClosed Ω] [E.IsElliptic] in
private lemma norm_ne_zero_of_ne_zero {f : E.CoordinateRing} (hf : f ≠ 0) :
    Algebra.norm (Polynomial Ω) f ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    have ⟨hp, hq⟩ := not_or.mp h
    rw [not_ne_iff.mp hp, not_ne_iff.mp hq] at hf
    exact hf (by simp)
  intro h0
  have hd := CoordinateRing.degree_norm_smul_basis (W' := E) p q
  rw [h0, degree_zero] at hd
  rcases hne with hp | hq
  · have h1 : (2 • p.degree) ≤ (⊥ : WithBot ℕ) := hd ▸ le_max_left _ _
    rw [le_bot_iff] at h1
    rcases hp' : p.degree with _ | dp
    · exact hp (degree_eq_bot.mp hp')
    · rw [hp'] at h1; exact WithBot.coe_ne_bot h1
  · have h1 : (2 • q.degree + 3) ≤ (⊥ : WithBot ℕ) := hd ▸ le_max_right _ _
    rw [le_bot_iff] at h1
    rcases hq' : q.degree with _ | dq
    · exact hq (degree_eq_bot.mp hq')
    · rw [hq'] at h1; exact WithBot.coe_ne_bot h1

private lemma prime_ideal_eq_XYIdeal (P : Ideal E.CoordinateRing) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ x₀ y₀ : Ω, ∃ h : E.Nonsingular x₀ y₀, P = CoordinateRing.XYIdeal E x₀ (C y₀) := by
  obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨g, hfg⟩ := exists_conj_mul_eq_norm E f
  set N : (Polynomial Ω) := Algebra.norm (Polynomial Ω) f
  have hN0 : N ≠ 0 := norm_ne_zero_of_ne_zero E hf0
  have hNP : CoordinateRing.mk E (C N) ∈ P := hfg ▸ P.mul_mem_right g hfP
  have hN_deg : 0 < N.natDegree := by
    by_contra hle
    have hd0 : N.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hNC : N = C (N.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hc0 : N.coeff 0 ≠ 0 := fun hc ↦ hN0 (by rw [hNC, hc, map_zero])
    have hunit : IsUnit (CoordinateRing.mk E (C N)) := by
      rw [hNC]
      exact (IsUnit.mk0 (N.coeff 0) hc0).map ((CoordinateRing.mk E).comp (C.comp C))
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hNP hunit)
  have hsplit := IsAlgClosed.splits N
  have hfac := hsplit.eq_prod_roots
  have hprod_mem : CoordinateRing.mk E (C (N.roots.map fun a ↦ X - C a).prod) ∈ P := by
    have hlead_ne : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hN0
    have hlead_u : IsUnit (CoordinateRing.mk E (C (C N.leadingCoeff))) :=
      (IsUnit.mk0 _ hlead_ne).map ((CoordinateRing.mk E).comp (C.comp C))
    have hmul : CoordinateRing.mk E (C (C N.leadingCoeff)) *
        CoordinateRing.mk E (C (N.roots.map fun a ↦ X - C a).prod) ∈ P := by
      rw [← map_mul, ← map_mul, ← hfac]; exact hNP
    exact (hP.mem_or_mem hmul).resolve_left fun h ↦
      hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hlead_u)
  have hex_x : ∃ x₀ : Ω, CoordinateRing.XClass E x₀ ∈ P := by
    have hlist : ∀ s : Multiset Ω,
        CoordinateRing.mk E (C (s.map fun a ↦ X - C a).prod) ∈ P →
        ∃ x₀ ∈ s, CoordinateRing.XClass E x₀ ∈ P := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1
        simp only [Multiset.map_zero, Multiset.prod_zero, map_one] at h1
        exact absurd (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one) hP.ne_top
      | cons a s ih =>
        intro h1
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul] at h1
        rcases hP.mem_or_mem h1 with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨x₀, hx₀, hmem⟩ := ih hs
          exact ⟨x₀, Multiset.mem_cons_of_mem hx₀, hmem⟩
    obtain ⟨x₀, _, hx₀⟩ := hlist N.roots hprod_mem
    exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hex_x
  let quad : (Polynomial Ω) := X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)
  have hquad_deg : quad.degree ≠ 0 := by
    have h1 : quad.natDegree = 2 := by
      dsimp [quad]
      compute_degree!
    intro hd0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root quad hquad_deg
  have heq₀ : E.Equation x₀ y₀ := by
    rw [Affine.equation_iff]
    simp only [quad, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy₀
    linear_combination hy₀
  have hns₀ : E.Nonsingular x₀ y₀ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp heq₀
  have hmul_le : CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀)) *
      CoordinateRing.XYIdeal E x₀ (C y₀) ≤ P := by
    rw [CoordinateRing.XYIdeal_neg_mul hns₀, CoordinateRing.XIdeal, Ideal.span_singleton_le_iff_mem]
    exact hx₀
  rcases hP.mul_le.mp hmul_le with hle | hle
  · have hns_neg : E.Nonsingular x₀ (E.negY x₀ y₀) := (Affine.nonsingular_neg x₀ y₀).mpr hns₀
    have hmax := XYIdeal_isMaximal E hns_neg.1
    exact ⟨x₀, E.negY x₀ y₀, hns_neg, (hmax.eq_of_le hP.ne_top hle).symm⟩
  · have hmax := XYIdeal_isMaximal E heq₀
    exact ⟨x₀, y₀, hns₀, (hmax.eq_of_le hP.ne_top hle).symm⟩

private lemma two_torsion_tangent_identity {x₀ y₀ : Ω} (h : E.Nonsingular x₀ y₀)
    (hneg : y₀ = E.negY x₀ y₀) :
    let W_X : Ω := E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)
    let U : E.CoordinateRing := CoordinateRing.XClass E x₀ ^ 2 +
      (C (3 * x₀ + E.a₂)) • CoordinateRing.XClass E x₀ -
      algebraMap Ω E.CoordinateRing W_X -
      (C E.a₁) • CoordinateRing.YClass E (C y₀)
    W_X ≠ 0 ∧ U ∉ CoordinateRing.XYIdeal E x₀ (C y₀) ∧
      U * CoordinateRing.XClass E x₀ = CoordinateRing.YClass E (C y₀) ^ 2 := by
  intro W_X U
  have hWY : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
    rw [Affine.negY] at hneg; linear_combination hneg
  have hWX : W_X ≠ 0 := by
    rcases ((Affine.nonsingular_iff' x₀ y₀).mp h).2 with h1 | h2
    · exact h1
    · exact absurd hWY h2
  have hU_eval : evalPoint E h.1 U = -W_X := by
    dsimp [U]
    have h1 : evalPoint E h.1 (CoordinateRing.XClass E x₀) = 0 := by
      rw [evalPoint_XClass, sub_self]
    have h2 : evalPoint E h.1 (CoordinateRing.YClass E (C y₀)) = 0 := by
      rw [evalPoint_YClass, sub_self]
    have hsmul (c : Ω) (a : E.CoordinateRing) :
        evalPoint E h.1 ((C c : (Polynomial Ω)) • a) = c * evalPoint E h.1 a := by
      rw [CoordinateRing.smul, map_mul]
      have : CoordinateRing.mk E (C (C c)) = algebraMap Ω E.CoordinateRing c := rfl
      rw [this, AlgHom.commutes]; rfl
    rw [map_sub, map_sub, map_add, map_pow, hsmul, hsmul, AlgHom.commutes, h1, h2]
    change 0 ^ 2 + (3 * x₀ + E.a₂) * 0 - W_X - E.a₁ * 0 = -W_X
    ring
  have hU_not : U ∉ CoordinateRing.XYIdeal E x₀ (C y₀) := by
    intro hmem
    rw [← ker_evalPoint E h.1, RingHom.mem_ker] at hmem
    change evalPoint E h.1 U = 0 at hmem
    rw [hU_eval] at hmem
    exact hWX (neg_eq_zero.mp hmem)
  have hid : U * CoordinateRing.XClass E x₀ = CoordinateRing.YClass E (C y₀) ^ 2 := by
    dsimp [U, W_X]
    simp only [CoordinateRing.XClass, CoordinateRing.YClass, CoordinateRing.smul]
    change (CoordinateRing.mk E (C (X - C x₀)) ^ 2 +
        CoordinateRing.mk E (C (C (3 * x₀ + E.a₂))) * CoordinateRing.mk E (C (X - C x₀)) -
        CoordinateRing.mk E (C (C (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)))) -
        CoordinateRing.mk E (C (C E.a₁)) * CoordinateRing.mk E (Y - C (C y₀))) *
        CoordinateRing.mk E (C (X - C x₀)) =
      CoordinateRing.mk E (Y - C (C y₀)) ^ 2
    simp only [← map_pow, ← map_mul, ← map_add, ← map_sub]
    apply AdjoinRoot.mk_eq_mk.mpr
    refine ⟨-1, ?_⟩
    have heq0 := (Affine.equation_iff x₀ y₀).mp h.1
    rw [Affine.polynomial]
    have hCeq : (C (C (y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀)) : Polynomial (Polynomial Ω)) =
        C (C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)) :=
      congrArg (C ∘ C) heq0
    have hCWY : (C (C (2 * y₀ + E.a₁ * x₀ + E.a₃)) : Polynomial (Polynomial Ω)) = 0 := by
      rw [hWY, map_zero, map_zero]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hCeq hCWY ⊢
    linear_combination hCeq + (Y - C (C y₀)) * hCWY
  exact ⟨hWX, hU_not, hid⟩

private lemma localization_maximal_isPrincipal (P : Ideal E.CoordinateRing) [hP : P.IsMaximal] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
  have hP0 : P ≠ ⊥ := by
    intro hbot
    have hX0 : CoordinateRing.XClass E 0 ≠ 0 := CoordinateRing.XClass_ne_zero 0
    have htop : Ideal.span {CoordinateRing.XClass E 0} = ⊤ := by
      by_contra hntop
      have h1 := hP.eq_of_le hntop (by rw [hbot]; exact bot_le)
      rw [hbot] at h1
      exact hX0 (Ideal.span_singleton_eq_bot.mp h1.symm)
    have h1mem : (1 : E.CoordinateRing) ∈ Ideal.span {CoordinateRing.XClass E 0} := by
      rw [htop]; trivial
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h1mem
    have hg' : CoordinateRing.XClass E 0 * g = 1 := hg.symm
    have hnorm := congrArg (Algebra.norm (Polynomial Ω)) hg'
    rw [map_mul, map_one] at hnorm
    have hdeg1 : (Algebra.norm (Polynomial Ω) (CoordinateRing.XClass E 0)).degree = 2 := by
      have : CoordinateRing.XClass E 0 =
          (X : (Polynomial Ω)) • (1 : E.CoordinateRing) + (0 : (Polynomial Ω)) • CoordinateRing.mk E Y := by
        simp [CoordinateRing.XClass, CoordinateRing.smul]
      rw [this, CoordinateRing.degree_norm_smul_basis]
      simp [degree_X]
    have hdeg_mul := congrArg Polynomial.degree hnorm
    rw [degree_mul, degree_one, hdeg1] at hdeg_mul
    have hg_ne : Algebra.norm (Polynomial Ω) g ≠ 0 :=
      norm_ne_zero_of_ne_zero E (fun h0 ↦ by simp [h0] at hg')
    rcases hd : (Algebra.norm (Polynomial Ω) g).degree with _ | dg
    · exact hg_ne (degree_eq_bot.mp hd)
    · rw [hd] at hdeg_mul
      change ((2 + dg : ℕ) : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) at hdeg_mul
      have h0 : 2 + dg = 0 := WithBot.coe_eq_coe.mp hdeg_mul
      omega
  obtain ⟨x₀, y₀, hns, rfl⟩ := prime_ideal_eq_XYIdeal E P hP0
  let Rₚ := Localization.AtPrime (CoordinateRing.XYIdeal E x₀ (C y₀))
  let f : E.CoordinateRing →+* Rₚ := algebraMap E.CoordinateRing Rₚ
  have hmap : IsLocalRing.maximalIdeal Rₚ = Ideal.map f (CoordinateRing.XYIdeal E x₀ (C y₀)) :=
    (Localization.AtPrime.map_eq_maximalIdeal (I := CoordinateRing.XYIdeal E x₀ (C y₀))).symm
  by_cases hneg : y₀ = E.negY x₀ y₀
  · obtain ⟨_, hU_not, hU_eq⟩ := two_torsion_tangent_identity E hns hneg
    let U : E.CoordinateRing := CoordinateRing.XClass E x₀ ^ 2 +
      (C (3 * x₀ + E.a₂)) • CoordinateRing.XClass E x₀ -
      algebraMap Ω E.CoordinateRing (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) -
      (C E.a₁) • CoordinateRing.YClass E (C y₀)
    refine ⟨⟨f (CoordinateRing.YClass E (C y₀)), ?_⟩⟩
    rw [hmap]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      unfold CoordinateRing.XYIdeal
      rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · change f (CoordinateRing.XClass E x₀) ∈ Ideal.span {f (CoordinateRing.YClass E (C y₀))}
        have hU_unit : IsUnit (f U) :=
          IsLocalization.map_units Rₚ
            (⟨U, hU_not⟩ : (CoordinateRing.XYIdeal E x₀ (C y₀)).primeCompl)
        obtain ⟨u, hu⟩ := hU_unit
        have hmul : f U * f (CoordinateRing.XClass E x₀) = f (CoordinateRing.YClass E (C y₀)) ^ 2 := by
          rw [← map_mul, hU_eq, map_pow]
        rw [← hu] at hmul
        have hx_eq : f (CoordinateRing.XClass E x₀) =
            (u⁻¹ : Rₚˣ) * f (CoordinateRing.YClass E (C y₀)) * f (CoordinateRing.YClass E (C y₀)) := by
          have := congrArg (fun z : Rₚ ↦ (u⁻¹ : Rₚˣ) * z) hmul
          simpa [mul_assoc, sq] using this
        rw [hx_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.subset_span rfl
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · refine ⟨⟨f (CoordinateRing.XClass E x₀), ?_⟩⟩
    rw [hmap]
    apply le_antisymm
    · have hYn_not : CoordinateRing.YClass E (C (E.negY x₀ y₀)) ∉ CoordinateRing.XYIdeal E x₀ (C y₀) := by
        intro hmem
        rw [← ker_evalPoint E hns.1, RingHom.mem_ker] at hmem
        change evalPoint E hns.1 (CoordinateRing.YClass E (C (E.negY x₀ y₀))) = 0 at hmem
        rw [evalPoint_YClass] at hmem
        exact hneg (sub_eq_zero.mp hmem)
      have hYn_unit : IsUnit (f (CoordinateRing.YClass E (C (E.negY x₀ y₀)))) :=
        IsLocalization.map_units Rₚ
          (⟨CoordinateRing.YClass E (C (E.negY x₀ y₀)), hYn_not⟩ :
            (CoordinateRing.XYIdeal E x₀ (C y₀)).primeCompl)
      have hmul_map : Ideal.map f (CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀))) *
          Ideal.map f (CoordinateRing.XYIdeal E x₀ (C y₀)) =
          Ideal.span {f (CoordinateRing.XClass E x₀)} := by
        rw [← Ideal.map_mul, CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal,
          Ideal.map_span, Set.image_singleton]
      have htop : Ideal.map f (CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀))) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hYn_unit
      rw [htop, Ideal.top_mul] at hmul_map
      exact le_of_eq hmul_map
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert _ _))

private lemma isDedekindDomain_coordinateRing : IsDedekindDomain E.CoordinateRing := by
  have : Module.Finite (Polynomial Ω) E.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis E)
  have : Algebra.FiniteType (Polynomial Ω) E.CoordinateRing :=
    Module.Finite.finiteType E.CoordinateRing
  have : IsNoetherianRing E.CoordinateRing :=
    Algebra.FiniteType.isNoetherianRing (Polynomial Ω) E.CoordinateRing
  have hdim : Ring.DimensionLEOne E.CoordinateRing := ⟨fun {P} hP0 hP ↦ by
    obtain ⟨x₀, y₀, hns, rfl⟩ := prime_ideal_eq_XYIdeal E P hP0
    exact XYIdeal_isMaximal E hns.1⟩
  have hic : IsIntegrallyClosed E.CoordinateRing := by
    refine isIntegrallyClosed_ofLocalizationMaximal (R := E.CoordinateRing) fun P hP ↦ ?_
    have hprinc := localization_maximal_isPrincipal E P
    have : IsPrincipalIdealRing (Localization.AtPrime P) :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
        (R := Localization.AtPrime P)).out 4 0).mp hprinc
    exact inferInstance
  exact { maximalOfPrime := hdim.maximalOfPrime }

end CoordinateRingDedekind

section ValuationsAndProductFormula

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

private lemma map_ne_zero_K {f : E.CoordinateRing} (hf : f ≠ 0) :
    algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective E.CoordinateRing E.FunctionField)]

private lemma map_base_ne_zero_R {c : Ω} (hc : c ≠ 0) :
    algebraMap Ω E.CoordinateRing c ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective Ω E.CoordinateRing)]

private def degR (f : E.CoordinateRing) : ℕ := (Algebra.norm (Polynomial Ω) f).natDegree

private lemma degR_mul {f g : E.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    degR E (f * g) = degR E f + degR E g := by
  unfold degR
  rw [map_mul, Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero E hf)
    (norm_ne_zero_of_ne_zero E hg)]

private lemma degR_add_le (f g : E.CoordinateRing) :
    degR E (f + g) ≤ max (degR E f) (degR E g) := by
  obtain ⟨p₁, q₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  obtain ⟨p₂, q₂, rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  have hsum : (p₁ • (1 : E.CoordinateRing) + q₁ • CoordinateRing.mk E Y) +
      (p₂ • (1 : E.CoordinateRing) + q₂ • CoordinateRing.mk E Y) =
      (p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y := by
    rw [add_smul, add_smul]; abel
  unfold degR
  rw [hsum]
  by_cases hfg : (p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y = 0
  · have : Module.Finite (Polynomial Ω) E.CoordinateRing :=
      Module.Finite.of_basis (CoordinateRing.basis E)
    rw [hfg, Algebra.norm_zero, natDegree_zero]; exact Nat.zero_le _
  have hne : Algebra.norm (Polynomial Ω)
      ((p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y) ≠ 0 :=
    norm_ne_zero_of_ne_zero E hfg
  have hd_le : (Algebra.norm (Polynomial Ω)
      ((p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y)).degree ≤
      max (Algebra.norm (Polynomial Ω) (p₁ • (1 : E.CoordinateRing) + q₁ • CoordinateRing.mk E Y)).degree
        (Algebra.norm (Polynomial Ω) (p₂ • (1 : E.CoordinateRing) + q₂ • CoordinateRing.mk E Y)).degree := by
    rw [CoordinateRing.degree_norm_smul_basis, CoordinateRing.degree_norm_smul_basis,
      CoordinateRing.degree_norm_smul_basis]
    have hp : 2 • (p₁ + p₂).degree ≤ max (2 • p₁.degree) (2 • p₂.degree) := by
      have h := degree_add_le p₁ p₂
      rcases le_total p₁.degree p₂.degree with h12 | h21
      · calc 2 • (p₁ + p₂).degree ≤ 2 • p₂.degree :=
              nsmul_le_nsmul_right (h.trans (max_eq_right h12).le) 2
          _ ≤ max (2 • p₁.degree) (2 • p₂.degree) := le_max_right _ _
      · calc 2 • (p₁ + p₂).degree ≤ 2 • p₁.degree :=
              nsmul_le_nsmul_right (h.trans (max_eq_left h21).le) 2
          _ ≤ max (2 • p₁.degree) (2 • p₂.degree) := le_max_left _ _
    have hq : 2 • (q₁ + q₂).degree + 3 ≤ max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := by
      have h := degree_add_le q₁ q₂
      rcases le_total q₁.degree q₂.degree with h12 | h21
      · calc 2 • (q₁ + q₂).degree + 3 ≤ 2 • q₂.degree + 3 :=
              add_le_add (nsmul_le_nsmul_right (h.trans (max_eq_right h12).le) 2) le_rfl
          _ ≤ max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := le_max_right _ _
      · calc 2 • (q₁ + q₂).degree + 3 ≤ 2 • q₁.degree + 3 :=
              add_le_add (nsmul_le_nsmul_right (h.trans (max_eq_left h21).le) 2) le_rfl
          _ ≤ max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := le_max_left _ _
    exact max_le
      (hp.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      (hq.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))
  rw [degree_eq_natDegree hne] at hd_le
  rcases le_max_iff.mp hd_le with h1 | h2
  · exact le_trans (WithBot.coe_le_coe.mp (h1.trans degree_le_natDegree)) (le_max_left _ _)
  · exact le_trans (WithBot.coe_le_coe.mp (h2.trans degree_le_natDegree)) (le_max_right _ _)

private lemma degR_algebraMap_base {c : Ω} (hc : c ≠ 0) :
    degR E (algebraMap Ω E.CoordinateRing c) = 0 := by
  have h1 : algebraMap Ω E.CoordinateRing c =
      (C c : Polynomial Ω) • (1 : E.CoordinateRing) + (0 : Polynomial Ω) • CoordinateRing.mk E Y := by
    simp [CoordinateRing.smul]; rfl
  unfold degR
  rw [h1, CoordinateRing.norm_smul_basis]
  simp [← map_pow]

private lemma degR_X : degR E (CoordinateRing.mk E (C X)) = 2 := by
  have h1 : CoordinateRing.mk E (C X) =
      (X : Polynomial Ω) • (1 : E.CoordinateRing) + (0 : Polynomial Ω) • CoordinateRing.mk E Y := by
    simp [CoordinateRing.smul]
  unfold degR
  rw [h1, CoordinateRing.norm_smul_basis]
  simp

private lemma degR_Y : degR E (CoordinateRing.mk E Y) = 3 := by
  have h1 : CoordinateRing.mk E Y =
      (0 : Polynomial Ω) • (1 : E.CoordinateRing) + (1 : Polynomial Ω) • CoordinateRing.mk E Y := by
    simp
  unfold degR
  rw [h1, CoordinateRing.norm_smul_basis]
  simp only [zero_pow two_ne_zero, zero_mul, sub_zero, one_pow, one_mul, zero_sub, natDegree_neg]
  compute_degree!

private def ordInf (u : E.FunctionField) : ℤ :=
  if hu : u = 0 then 0
  else
    let p := (IsLocalization.surj (nonZeroDivisors E.CoordinateRing) u).choose
    (degR E p.2.1 : ℤ) - (degR E p.1 : ℤ)

private lemma ordInf_div {f g : E.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf E (algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g) = (degR E g : ℤ) - (degR E f : ℤ) := by
  have hfg : algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g ≠ 0 :=
    div_ne_zero (map_ne_zero_K E hf) (map_ne_zero_K E hg)
  unfold ordInf
  rw [dif_neg hfg]
  set p := (IsLocalization.surj (nonZeroDivisors E.CoordinateRing)
    (algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g)).choose
  have hp : (algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g) *
      algebraMap E.CoordinateRing E.FunctionField p.2.1 =
      algebraMap E.CoordinateRing E.FunctionField p.1 :=
    (IsLocalization.surj (nonZeroDivisors E.CoordinateRing)
      (algebraMap E.CoordinateRing E.FunctionField f /
        algebraMap E.CoordinateRing E.FunctionField g)).choose_spec
  have hgK : algebraMap E.CoordinateRing E.FunctionField g ≠ 0 := map_ne_zero_K E hg
  have heqK : algebraMap E.CoordinateRing E.FunctionField (f * p.2.1) =
      algebraMap E.CoordinateRing E.FunctionField (g * p.1) := by
    rw [map_mul, map_mul]
    have hmul := congrArg (· * algebraMap E.CoordinateRing E.FunctionField g) hp
    change (algebraMap E.CoordinateRing E.FunctionField f /
        algebraMap E.CoordinateRing E.FunctionField g) *
        algebraMap E.CoordinateRing E.FunctionField p.2.1 *
        algebraMap E.CoordinateRing E.FunctionField g =
      algebraMap E.CoordinateRing E.FunctionField p.1 *
        algebraMap E.CoordinateRing E.FunctionField g at hmul
    rw [mul_right_comm, div_mul_cancel₀ _ hgK] at hmul
    rw [mul_comm (algebraMap _ _ g)]; exact hmul
  have heqR : f * p.2.1 = g * p.1 := IsFractionRing.injective E.CoordinateRing E.FunctionField heqK
  have hp2 : p.2.1 ≠ 0 := nonZeroDivisors.ne_zero p.2.2
  have hp1 : p.1 ≠ 0 := fun h0 ↦ mul_ne_zero hf hp2 (by rw [heqR, h0, mul_zero])
  have hd := congrArg (degR E) heqR
  rw [degR_mul E hf hp2, degR_mul E hg hp1] at hd
  change (degR E p.2.1 : ℤ) - (degR E p.1 : ℤ) = (degR E g : ℤ) - (degR E f : ℤ)
  omega

private lemma ordInf_algebraMap {f : E.CoordinateRing} (hf : f ≠ 0) :
    ordInf E (algebraMap E.CoordinateRing E.FunctionField f) = -(degR E f : ℤ) := by
  have h1 : algebraMap E.CoordinateRing E.FunctionField f =
      algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField 1 := by simp
  rw [h1, ordInf_div E hf one_ne_zero]
  have hd1 : degR E 1 = 0 := by unfold degR; simp
  rw [hd1]; omega

private lemma ordInf_algebraMap_base {c : Ω} (hc : c ≠ 0) :
    ordInf E (algebraMap Ω E.FunctionField c) = 0 := by
  rw [IsScalarTower.algebraMap_apply Ω E.CoordinateRing E.FunctionField]
  have hcR : algebraMap Ω E.CoordinateRing c ≠ 0 := map_base_ne_zero_R E hc
  rw [ordInf_algebraMap E hcR, degR_algebraMap_base E hc]
  rfl

private lemma ordInf_mul {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordInf E (u * w) = ordInf E u + ordInf E w := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) w
  have hg₁' : g₁ ≠ 0 := nonZeroDivisors.ne_zero hg₁
  have hg₂' : g₂ ≠ 0 := nonZeroDivisors.ne_zero hg₂
  have hf₁ : f₁ ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ hw (by simp [h0])
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    ordInf_div E (mul_ne_zero hf₁ hf₂) (mul_ne_zero hg₁' hg₂'),
    ordInf_div E hf₁ hg₁', ordInf_div E hf₂ hg₂',
    degR_mul E hf₁ hf₂, degR_mul E hg₁' hg₂']
  push_cast; ring

private lemma ordInf_add_ge {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) (huw : u + w ≠ 0) :
    min (ordInf E u) (ordInf E w) ≤ ordInf E (u + w) := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) w
  have hg₁' : g₁ ≠ 0 := nonZeroDivisors.ne_zero hg₁
  have hg₂' : g₂ ≠ 0 := nonZeroDivisors.ne_zero hg₂
  have hf₁ : f₁ ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ hw (by simp [h0])
  have hsum : algebraMap E.CoordinateRing E.FunctionField f₁ / algebraMap _ _ g₁ +
      algebraMap E.CoordinateRing E.FunctionField f₂ / algebraMap _ _ g₂ =
      algebraMap E.CoordinateRing E.FunctionField (f₁ * g₂ + f₂ * g₁) /
        algebraMap E.CoordinateRing E.FunctionField (g₁ * g₂) := by
    have h1 : algebraMap E.CoordinateRing E.FunctionField g₁ ≠ 0 := map_ne_zero_K E hg₁'
    have h2 : algebraMap E.CoordinateRing E.FunctionField g₂ ≠ 0 := map_ne_zero_K E hg₂'
    rw [div_add_div _ _ h1 h2, ← map_mul, ← map_mul, ← map_add, ← map_mul, mul_comm g₁ f₂]
  have hnum : f₁ * g₂ + f₂ * g₁ ≠ 0 := fun h0 ↦ huw (by rw [hsum, h0, map_zero, zero_div])
  rw [hsum, ordInf_div E hnum (mul_ne_zero hg₁' hg₂'), ordInf_div E hf₁ hg₁', ordInf_div E hf₂ hg₂',
    degR_mul E hg₁' hg₂']
  have hle := degR_add_le E (f₁ * g₂) (f₂ * g₁)
  rw [degR_mul E hf₁ hg₂', degR_mul E hf₂ hg₁'] at hle
  omega

private lemma ordInf_neg (u : E.FunctionField) : ordInf E (-u) = ordInf E u := by
  by_cases hu : u = 0
  · simp [hu]
  · have h1 : -u = algebraMap Ω E.FunctionField (-1) * u := by simp
    rw [h1, ordInf_mul E (by simp) hu, ordInf_algebraMap_base E (by norm_num), zero_add]

private lemma ordInf_inv {u : E.FunctionField} (hu : u ≠ 0) : ordInf E u⁻¹ = -ordInf E u := by
  have h1 := ordInf_mul E hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, show (1 : E.FunctionField) = algebraMap Ω E.FunctionField 1 from
    (map_one _).symm, ordInf_algebraMap_base E one_ne_zero] at h1
  omega

private lemma ordInf_div_field {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordInf E (u / w) = ordInf E u - ordInf E w := by
  rw [div_eq_mul_inv, ordInf_mul E hu (inv_ne_zero hw), ordInf_inv E hw]; ring

private lemma ordInf_pow {u : E.FunctionField} (hu : u ≠ 0) (n : ℕ) :
    ordInf E (u ^ n) = (n : ℤ) * ordInf E u := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : E.FunctionField) = algebraMap Ω E.FunctionField 1 from (map_one _).symm,
      ordInf_algebraMap_base E one_ne_zero]
  | succ k ih =>
    rw [pow_succ, ordInf_mul E (pow_ne_zero k hu) hu, ih]
    push_cast; ring

section FinitePlaces

local instance instDedekindCoord : IsDedekindDomain E.CoordinateRing :=
  isDedekindDomain_coordinateRing E

private def ordFin (v : HeightOneSpectrum E.CoordinateRing) (u : E.FunctionField) : ℤ :=
  if u = 0 then 0 else -((v.valuation E.FunctionField u).log)

private lemma ordFin_algebraMap (v : HeightOneSpectrum E.CoordinateRing)
    {f : E.CoordinateRing} (hf : f ≠ 0) :
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) =
      (multiplicity v.asIdeal (Ideal.span {f}) : ℤ) := by
  have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf
  unfold ordFin
  rw [if_neg hfK, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hf, WithZero.log_exp, neg_neg]

private lemma ordFin_mul (v : HeightOneSpectrum E.CoordinateRing)
    {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordFin E v (u * w) = ordFin E v u + ordFin E v w := by
  unfold ordFin
  rw [if_neg (mul_ne_zero hu hw), if_neg hu, if_neg hw, map_mul,
    WithZero.log_mul (by simp [hu]) (by simp [hw])]
  ring

private lemma ordFin_inv (v : HeightOneSpectrum E.CoordinateRing)
    {u : E.FunctionField} (hu : u ≠ 0) :
    ordFin E v u⁻¹ = -ordFin E v u := by
  unfold ordFin
  rw [if_neg (inv_ne_zero hu), if_neg hu, map_inv₀, WithZero.log_inv, neg_neg]

private lemma ordFin_div (v : HeightOneSpectrum E.CoordinateRing)
    {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordFin E v (u / w) = ordFin E v u - ordFin E v w := by
  rw [div_eq_mul_inv, ordFin_mul E v hu (inv_ne_zero hw), ordFin_inv E v hw]; ring

private lemma ordFin_pow (v : HeightOneSpectrum E.CoordinateRing)
    {u : E.FunctionField} (hu : u ≠ 0) (n : ℕ) :
    ordFin E v (u ^ n) = (n : ℤ) * ordFin E v u := by
  unfold ordFin
  rw [if_neg (pow_ne_zero n hu), if_neg hu, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma ordFin_algebraMap_base (v : HeightOneSpectrum E.CoordinateRing)
    {c : Ω} (hc : c ≠ 0) :
    ordFin E v (algebraMap Ω E.FunctionField c) = 0 := by
  rw [IsScalarTower.algebraMap_apply Ω E.CoordinateRing E.FunctionField]
  have hcR : algebraMap Ω E.CoordinateRing c ≠ 0 := map_base_ne_zero_R E hc
  unfold ordFin
  rw [if_neg (map_ne_zero_K E hcR), HeightOneSpectrum.valuation_of_algebraMap]
  have hu : IsUnit (algebraMap Ω E.CoordinateRing c) := (IsUnit.mk0 c hc).map _
  have hnot : algebraMap Ω E.CoordinateRing c ∉ v.asIdeal :=
    fun hm ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
  rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot]
  simp

private lemma ordFin_neg (v : HeightOneSpectrum E.CoordinateRing) (u : E.FunctionField) :
    ordFin E v (-u) = ordFin E v u := by
  by_cases hu : u = 0
  · simp [hu]
  · have h1 : -u = algebraMap Ω E.FunctionField (-1) * u := by simp
    rw [h1, ordFin_mul E v (by simp) hu, ordFin_algebraMap_base E v (by norm_num), zero_add]

private lemma ordFin_add_ge (v : HeightOneSpectrum E.CoordinateRing)
    {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) (huw : u + w ≠ 0) :
    min (ordFin E v u) (ordFin E v w) ≤ ordFin E v (u + w) := by
  unfold ordFin
  rw [if_neg hu, if_neg hw, if_neg huw]
  have hle := (v.valuation E.FunctionField).map_add_le_max' u w
  have hu0 : v.valuation E.FunctionField u ≠ 0 := by simp [hu]
  have hw0 : v.valuation E.FunctionField w ≠ 0 := by simp [hw]
  have huw0 : v.valuation E.FunctionField (u + w) ≠ 0 := by simp [huw]
  rcases le_max_iff.mp hle with h1 | h2
  · have hlog := (WithZero.log_le_log huw0 hu0).mpr h1
    exact le_trans (min_le_left _ _) (neg_le_neg hlog)
  · have hlog := (WithZero.log_le_log huw0 hw0).mpr h2
    exact le_trans (min_le_right _ _) (neg_le_neg hlog)

private lemma ordFin_algebraMap_support_finite {f : E.CoordinateRing} (hf : f ≠ 0) :
    (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
      ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)).Finite := by
  have hI0 : Ideal.span {f} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hf
  have hfin : {v : HeightOneSpectrum E.CoordinateRing | v.asIdeal ∣ Ideal.span {f}}.Finite := by
    let s : Finset (Ideal E.CoordinateRing) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {f})).toFinset
    refine (s.finite_toSet.preimage (HeightOneSpectrum.asIdeal_injective.injOn)).subset ?_
    intro v hv
    simp only [Set.mem_setOf_eq] at hv
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, s]
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI0 v.irreducible hv
    rw [associated_iff_eq.mp hq_assoc]
    exact hq_mem
  refine hfin.subset fun v hv ↦ ?_
  simp only [Function.mem_support, ne_eq, ordFin_algebraMap E v hf] at hv
  simp only [Set.mem_ofPred_eq]
  have hpos : 1 ≤ multiplicity v.asIdeal (Ideal.span {f}) := by omega
  have hd : v.asIdeal ^ 1 ∣ Ideal.span {f} :=
    pow_dvd_iff_le_emultiplicity.mpr (by
      rw [(FiniteMultiplicity.of_prime_left v.prime hI0).emultiplicity_eq_multiplicity]
      exact_mod_cast hpos)
  rwa [pow_one] at hd

private lemma ordFin_support_finite {u : E.FunctionField} (hu : u ≠ 0) :
    (Function.support (fun v : HeightOneSpectrum E.CoordinateRing ↦ ordFin E v u)).Finite := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  have hg' : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf : f ≠ 0 := fun h0 ↦ hu (by simp [h0])
  refine ((ordFin_algebraMap_support_finite E hf).union
    (ordFin_algebraMap_support_finite E hg')).subset fun v hv ↦ ?_
  simp only [Function.mem_support, ne_eq,
    ordFin_div E v (map_ne_zero_K E hf) (map_ne_zero_K E hg')] at hv
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
  exact hv (by rw [hnot.1, hnot.2, sub_self])

private lemma finrank_quotient_prime_pow (v : HeightOneSpectrum E.CoordinateRing) (e : ℕ) :
    Module.Finite Ω (E.CoordinateRing ⧸ v.asIdeal ^ e) ∧
      Module.finrank Ω (E.CoordinateRing ⧸ v.asIdeal ^ e) = e := by
  induction e with
  | zero =>
    have htop : v.asIdeal ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    rw [htop]
    have hsub : Subsingleton (E.CoordinateRing ⧸ (⊤ : Ideal E.CoordinateRing)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact ⟨⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩, Module.finrank_zero_of_subsingleton⟩
  | succ k ih =>
    obtain ⟨hfin_k, hrk_k⟩ := ih
    have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let π : (E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) →ₗ[Ω] (E.CoordinateRing ⧸ v.asIdeal ^ k) :=
      (Submodule.factor hle).restrictScalars Ω
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
    have hlt : v.asIdeal ^ (k + 1) < v.asIdeal ^ k := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have h1 : v.asIdeal ^ k * v.asIdeal = v.asIdeal ^ k * ⊤ := by
        rw [← pow_succ, heq, Ideal.mul_top]
      have hne0 : v.asIdeal ^ k ≠ ⊥ := pow_ne_zero k v.ne_bot
      exact v.isPrime.ne_top ((mul_left_cancel₀ hne0 h1).symm ▸ rfl)
    obtain ⟨a, ha_mem, ha_nmem⟩ := SetLike.exists_of_lt hlt
    have ha0 : a ≠ 0 := fun h0 ↦ ha_nmem (h0 ▸ Ideal.zero_mem _)
    have hmult_a : multiplicity v.asIdeal (Ideal.span {a}) = k := by
      have hge : k ≤ multiplicity v.asIdeal (Ideal.span {a}) := by
        have hd : v.asIdeal ^ k ∣ Ideal.span {a} :=
          Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr ha_mem)
        exact (FiniteMultiplicity.of_prime_left v.prime
          (mt Ideal.span_singleton_eq_bot.mp ha0)).le_multiplicity_of_pow_dvd hd
      have hlt' : ¬ (k + 1 ≤ multiplicity v.asIdeal (Ideal.span {a})) := by
        intro hle1
        have hd : v.asIdeal ^ (k + 1) ∣ Ideal.span {a} :=
          pow_dvd_iff_le_emultiplicity.mpr (by
            rw [(FiniteMultiplicity.of_prime_left v.prime
              (mt Ideal.span_singleton_eq_bot.mp ha0)).emultiplicity_eq_multiplicity]
            exact_mod_cast hle1)
        exact ha_nmem ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd))
      omega
    have hsup : Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) = v.asIdeal ^ k := by
      have hle_sup : Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha_mem) hle
      have hne_bot : Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) ≠ ⊥ :=
        fun h0 ↦ ha0 (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (le_sup_left.trans h0.le)))
      have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hne_bot
      rw [← hfac]
      have hmul_eq : ∀ w : HeightOneSpectrum E.CoordinateRing,
          multiplicity w.asIdeal (Ideal.span {a} ⊔ v.asIdeal ^ (k + 1)) =
            if w = v then k else 0 := by
        intro w
        by_cases hw : w = v
        · subst hw
          rw [if_pos rfl]
          have hge1 : k ≤ multiplicity w.asIdeal (Ideal.span {a} ⊔ w.asIdeal ^ (k + 1)) :=
            (FiniteMultiplicity.of_prime_left w.prime hne_bot).le_multiplicity_of_pow_dvd
              (Ideal.dvd_iff_le.mpr hle_sup)
          have hle1 : multiplicity w.asIdeal (Ideal.span {a} ⊔ w.asIdeal ^ (k + 1)) ≤ k := by
            by_contra hgt
            have hge2 : k + 1 ≤ multiplicity w.asIdeal (Ideal.span {a} ⊔ w.asIdeal ^ (k + 1)) := by omega
            have hd2 : w.asIdeal ^ (k + 1) ∣ Ideal.span {a} ⊔ w.asIdeal ^ (k + 1) :=
              pow_dvd_iff_le_emultiplicity.mpr (by
                rw [(FiniteMultiplicity.of_prime_left w.prime hne_bot).emultiplicity_eq_multiplicity]
                exact_mod_cast hge2)
            exact ha_nmem ((Ideal.dvd_iff_le.mp hd2) (Ideal.mem_sup_left (Ideal.subset_span rfl)))
          omega
        · rw [if_neg hw]
          by_contra hne0
          have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span {a} ⊔ v.asIdeal ^ (k + 1)) := by omega
          have hd1 : w.asIdeal ^ 1 ∣ Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) :=
            pow_dvd_iff_le_emultiplicity.mpr (by
              rw [(FiniteMultiplicity.of_prime_left w.prime hne_bot).emultiplicity_eq_multiplicity]
              exact_mod_cast hge1)
          rw [pow_one, Ideal.dvd_iff_le] at hd1
          have hvle : v.asIdeal ^ (k + 1) ≤ w.asIdeal := le_sup_right.trans hd1
          have hvle' : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le hvle
          exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hvle').symm)
      have hterm : (fun w : HeightOneSpectrum E.CoordinateRing ↦
          w.asIdeal ^ multiplicity w.asIdeal (Ideal.span {a} ⊔ v.asIdeal ^ (k + 1))) =
          (fun w ↦ if w = v then v.asIdeal ^ k else (1 : Ideal E.CoordinateRing)) := by
        funext w
        rw [hmul_eq w]
        split_ifs with hw
        · subst hw; rfl
        · exact pow_zero _
      rw [hterm, finprod_eq_single _ v (fun w hw ↦ if_neg hw), if_pos rfl]
    let ψ : E.CoordinateRing →ₗ[Ω] LinearMap.ker π :=
      { toFun := fun r ↦ ⟨Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r), by
          change Ideal.Quotient.mk (v.asIdeal ^ k) (a * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right r _ ha_mem⟩
        map_add' := fun r₁ r₂ ↦ by ext; simp [mul_add]
        map_smul' := fun c r ↦ by ext; simp [Algebra.smul_def, mul_left_comm] }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨x, hx⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ v.asIdeal ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rw [← hsup, Submodule.mem_sup] at hb
      obtain ⟨y, hy, z, hz, rfl⟩ := hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      refine ⟨r, Subtype.ext ?_⟩
      change Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r) =
        Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r + z)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
    have hψ_ker : LinearMap.ker ψ = v.asIdeal.restrictScalars Ω := by
      ext r
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r) = 0 ↔ r ∈ v.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_cases hr : r = 0
      · simp [hr]
      constructor
      · intro har
        have h1 : ordFin E v (algebraMap E.CoordinateRing E.FunctionField (a * r)) ≥ k + 1 := by
          rw [ordFin_algebraMap E v (mul_ne_zero ha0 hr)]
          have hd : v.asIdeal ^ (k + 1) ∣ Ideal.span {a * r} :=
            Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr har)
          exact_mod_cast (FiniteMultiplicity.of_prime_left v.prime
            (mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero ha0 hr))).le_multiplicity_of_pow_dvd hd
        rw [map_mul, ordFin_mul E v (map_ne_zero_K E ha0) (map_ne_zero_K E hr),
          ordFin_algebraMap E v ha0, ordFin_algebraMap E v hr, hmult_a] at h1
        have hge1 : 1 ≤ multiplicity v.asIdeal (Ideal.span {r}) := by omega
        have hd1 : v.asIdeal ^ 1 ∣ Ideal.span {r} :=
          pow_dvd_iff_le_emultiplicity.mpr (by
            rw [(FiniteMultiplicity.of_prime_left v.prime
              (mt Ideal.span_singleton_eq_bot.mp hr)).emultiplicity_eq_multiplicity]
            exact_mod_cast hge1)
        rw [pow_one, Ideal.dvd_iff_le] at hd1
        exact (Ideal.span_singleton_le_iff_mem _).mp hd1
      · intro hr_mem
        rw [pow_succ]
        exact Ideal.mul_mem_mul ha_mem hr_mem
    have hker_iso : (E.CoordinateRing ⧸ v.asIdeal) ≃ₗ[Ω] LinearMap.ker π :=
      (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
    obtain ⟨x₀, y₀, hns, hv_eq⟩ := prime_ideal_eq_XYIdeal E v.asIdeal v.ne_bot
    have hquot_iso : (E.CoordinateRing ⧸ v.asIdeal) ≃ₗ[Ω] Ω :=
      (Ideal.quotientEquivAlgOfEq Ω hv_eq).toLinearEquiv.trans
        (CoordinateRing.quotientXYIdealEquiv (eval_C_eq_zero_of_equation E hns.1)).toLinearEquiv
    have hker_iso_Ω : LinearMap.ker π ≃ₗ[Ω] Ω := hker_iso.symm.trans hquot_iso
    have : Module.Finite Ω (LinearMap.ker π) := Module.Finite.equiv hker_iso_Ω.symm
    have : Module.Finite Ω ((E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) ⧸ LinearMap.ker π) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm
    have hfin_succ : Module.Finite Ω (E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker π)
    have hrk_ker : Module.finrank Ω (LinearMap.ker π) = 1 := by
      rw [hker_iso_Ω.finrank_eq, Module.finrank_self]
    have hrk_succ : Module.finrank Ω (E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) = k + 1 := by
      have hadd := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hrk_k, hrk_ker] at hadd
      omega
    exact ⟨hfin_succ, hrk_succ⟩

private lemma prod_eq_inf_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (I : ι → Ideal E.CoordinateRing) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (I i) (I j)) :
    ∏ i ∈ s, I i = s.inf I := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.inf_insert, ih (hcop.mono (by simp))]
    have ha_cop : IsCoprime (I a) (∏ i ∈ s, I i) :=
      IsCoprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [← ih (hcop.mono (by simp))]
    exact Ideal.mul_eq_inf_of_isCoprime ha_cop

private lemma sum_ordFin_eq_degR {f : E.CoordinateRing} (hf : f ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum E.CoordinateRing,
      ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)) = (degR E f : ℤ) := by
  have hI0 : Ideal.span {f} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hf
  have hfin_supp : (Function.mulSupport fun v : HeightOneSpectrum E.CoordinateRing ↦
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f})).Finite := by
    refine (ordFin_algebraMap_support_finite E hf).subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport, ne_eq] at hv
    simp only [Function.mem_support, ne_eq, ordFin_algebraMap E v hf]
    intro h0
    apply hv
    have hm0 : multiplicity v.asIdeal (Ideal.span {f}) = 0 := by omega
    rw [hm0, pow_zero]
  let S : Finset (HeightOneSpectrum E.CoordinateRing) := hfin_supp.toFinset
  have hprod : Ideal.span {f} = ∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f}) := by
    conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI0]
    rw [finprod_eq_prod_of_mulSupport_subset]
    intro v hv; exact hfin_supp.mem_toFinset.mpr hv
  have hcop : Pairwise fun v₁ v₂ : S ↦
      IsCoprime (v₁.1.asIdeal ^ multiplicity v₁.1.asIdeal (Ideal.span {f}))
        (v₂.1.asIdeal ^ multiplicity v₂.1.asIdeal (Ideal.span {f})) := by
    intro v₁ v₂ hne
    have hne' : v₁.1 ≠ v₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 : IsCoprime v₁.1.asIdeal v₂.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (v₁.1.isMaximal.coprime_of_ne v₂.1.isMaximal (mt HeightOneSpectrum.ext hne'))
    exact h1.pow
  have hprod_inf : (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f})) =
      ∏ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f}) :=
    (Finset.prod_coe_sort S _).symm
  have hinf_eq : (⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) =
      ∏ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f}) := by
    rw [← Finset.inf_univ_eq_iInf]
    exact (prod_eq_inf_of_pairwise_coprime E Finset.univ _ (fun a _ b _ hab ↦ hcop hab)).symm
  let eRing := Ideal.quotientInfRingEquivPiQuotient
    (fun v : S ↦ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) hcop
  let ePi : (E.CoordinateRing ⧸ ⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) ≃ₗ[Ω]
      (∀ v : S, E.CoordinateRing ⧸ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) :=
    { __ := eRing.toAddEquiv
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext v
        have h1 : c • Ideal.Quotient.mk
            (⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) r =
            Ideal.Quotient.mk _ (algebraMap Ω E.CoordinateRing c * r) := by
          rw [Algebra.smul_def]; rfl
        have h2 : c • Ideal.Quotient.mk
            (v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) r =
            Ideal.Quotient.mk _ (algebraMap Ω E.CoordinateRing c * r) := by
          rw [Algebra.smul_def]; rfl
        simp only [AddEquiv.toFun_eq_coe, RingEquiv.coe_toAddEquiv, RingHom.id_apply,
          Pi.smul_apply, h1]
        simp only [eRing, Ideal.quotientInfRingEquivPiQuotient, RingEquiv.ofBijective_apply]
        change Ideal.Quotient.mk _ (algebraMap Ω E.CoordinateRing c * r) =
          c • Ideal.Quotient.mk _ r
        rw [h2] }
  have heq_I : Ideal.span {f} =
      ⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f}) := by
    rw [hinf_eq, ← hprod_inf, ← hprod]
  let eCRT : (E.CoordinateRing ⧸ Ideal.span {f}) ≃ₗ[Ω]
      (∀ v : S, E.CoordinateRing ⧸ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) :=
    (Ideal.quotientEquivAlgOfEq Ω heq_I).toLinearEquiv.trans ePi
  have : ∀ v : S, Module.Finite Ω
      (E.CoordinateRing ⧸ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) :=
    fun v ↦ (finrank_quotient_prime_pow E v.1 _).1
  have hrk : Module.finrank Ω (E.CoordinateRing ⧸ Ideal.span {f}) =
      ∑ v ∈ S, multiplicity v.asIdeal (Ideal.span {f}) := by
    rw [eCRT.finrank_eq, Module.finrank_pi_fintype]
    rw [Finset.sum_congr rfl fun v _ ↦ (finrank_quotient_prime_pow E v.1 _).2]
    exact Finset.sum_coe_sort S (fun v ↦ multiplicity v.asIdeal (Ideal.span {f}))
  have hnorm : Module.finrank Ω (E.CoordinateRing ⧸ Ideal.span {f}) = degR E f :=
    finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis E) hf
  have hsum_nat : (∑ v ∈ S, (multiplicity v.asIdeal (Ideal.span {f}) : ℤ)) = (degR E f : ℤ) := by
    rw [← Nat.cast_sum, ← hrk, hnorm]
  rw [finsum_eq_sum_of_support_subset _ (fun v hv ↦ by
    simp only [Function.mem_support, ne_eq, ordFin_algebraMap E v hf] at hv
    refine hfin_supp.mem_toFinset.mpr ?_
    simp only [Function.mem_mulSupport, ne_eq]
    intro hpow1
    have hpos : 0 < multiplicity v.asIdeal (Ideal.span {f}) := by omega
    have hle : v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f}) ≤ v.asIdeal :=
      Ideal.pow_le_self hpos.ne'
    rw [hpow1, Ideal.one_eq_top] at hle
    exact v.isPrime.ne_top (top_le_iff.mp hle))]
  simpa only [ordFin_algebraMap E _ hf] using hsum_nat

private lemma product_formula {u : E.FunctionField} (hu : u ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v u) + ordInf E u = 0 := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  have hg' : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf : f ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf
  have hgK : algebraMap E.CoordinateRing E.FunctionField g ≠ 0 := map_ne_zero_K E hg'
  have hdiv : (fun v : HeightOneSpectrum E.CoordinateRing ↦
      ordFin E v (algebraMap E.CoordinateRing E.FunctionField f /
        algebraMap E.CoordinateRing E.FunctionField g)) =
      (fun v ↦ ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) -
        ordFin E v (algebraMap E.CoordinateRing E.FunctionField g)) :=
    funext fun v ↦ ordFin_div E v hfK hgK
  rw [hdiv, finsum_sub_distrib (ordFin_algebraMap_support_finite E hf)
      (ordFin_algebraMap_support_finite E hg'),
    sum_ordFin_eq_degR E hf, sum_ordFin_eq_degR E hg', ordInf_div E hf hg']
  ring

private lemma emultiplicity_prime_self (v : HeightOneSpectrum E.CoordinateRing) :
    emultiplicity v.asIdeal v.asIdeal = 1 := by
  refine le_antisymm ?_ (pow_dvd_iff_le_emultiplicity.mp (by rw [pow_one]))
  by_contra hgt
  have hge2 : (2 : ℕ∞) ≤ emultiplicity v.asIdeal v.asIdeal := by
    cases hm : emultiplicity v.asIdeal v.asIdeal with
    | top => exact le_top
    | coe n =>
      rw [hm] at hgt
      have hn : 1 < n := by exact_mod_cast lt_of_not_ge hgt
      exact_mod_cast (show 2 ≤ n by omega)
  have hd2 : v.asIdeal ^ 2 ∣ v.asIdeal := pow_dvd_iff_le_emultiplicity.mpr hge2
  rw [Ideal.dvd_iff_le, pow_two] at hd2
  have heq : v.asIdeal * v.asIdeal = v.asIdeal * ⊤ :=
    le_antisymm (Ideal.mul_mono le_rfl le_top) (by rw [Ideal.mul_top]; exact hd2)
  exact v.isPrime.ne_top (mul_left_cancel₀ v.ne_bot heq)

private lemma ordFin_XClass_of_ne_negY (v : HeightOneSpectrum E.CoordinateRing)
    {x₀ y₀ : Ω} (hns : E.Nonsingular x₀ y₀) (hv : v.asIdeal = CoordinateRing.XYIdeal E x₀ (C y₀))
    (hneg : y₀ ≠ E.negY x₀ y₀) :
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) = 1 := by
  have hx0 : CoordinateRing.XClass E x₀ ≠ 0 := CoordinateRing.XClass_ne_zero x₀
  rw [ordFin_algebraMap E v hx0]
  have hmul : CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀)) * v.asIdeal =
      Ideal.span {CoordinateRing.XClass E x₀} := by
    rw [hv, CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal]
  have hne : CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀)) ≠ v.asIdeal := by
    intro heq
    rw [hv] at heq
    have hns_neg := (Affine.nonsingular_neg x₀ y₀).mpr hns
    exact hneg (XYIdeal_injective E hns_neg.1 hns.1 heq).2.symm
  have hnot_dvd : ¬ (v.asIdeal ∣ CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀))) := by
    intro hdvd
    rw [Ideal.dvd_iff_le] at hdvd
    have hns_neg := (Affine.nonsingular_neg x₀ y₀).mpr hns
    exact hne ((XYIdeal_isMaximal E hns_neg.1).eq_of_le v.isPrime.ne_top hdvd)
  have h1 : emultiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 1 := by
    rw [← hmul, emultiplicity_mul v.prime,
      emultiplicity_prime_self E v,
      emultiplicity_eq_zero.mpr hnot_dvd, zero_add]
  have hfin := (FiniteMultiplicity.of_prime_left v.prime (mt Ideal.span_singleton_eq_bot.mp hx0)).emultiplicity_eq_multiplicity
  rw [h1] at hfin
  have hm1 : multiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 1 := by
    exact_mod_cast hfin.symm
  rw [hm1]; rfl

private lemma ordFin_YClass_and_XClass_of_eq_negY (v : HeightOneSpectrum E.CoordinateRing)
    {x₀ y₀ : Ω} (hns : E.Nonsingular x₀ y₀) (hv : v.asIdeal = CoordinateRing.XYIdeal E x₀ (C y₀))
    (hneg : y₀ = E.negY x₀ y₀) :
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀))) = 1 ∧
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) = 2 := by
  have hx0 : CoordinateRing.XClass E x₀ ≠ 0 := CoordinateRing.XClass_ne_zero x₀
  have hy0 : CoordinateRing.YClass E (C y₀) ≠ 0 := CoordinateRing.YClass_ne_zero (C y₀)
  have hX2 : ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) = 2 := by
    rw [ordFin_algebraMap E v hx0]
    have hmul : v.asIdeal * v.asIdeal = Ideal.span {CoordinateRing.XClass E x₀} := by
      rw [hv]; nth_rw 1 [hneg]; rw [CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal]
    have h2 : emultiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 2 := by
      rw [← hmul, emultiplicity_mul v.prime, emultiplicity_prime_self E v]
      rfl
    have hfin := (FiniteMultiplicity.of_prime_left v.prime (mt Ideal.span_singleton_eq_bot.mp hx0)).emultiplicity_eq_multiplicity
    rw [h2] at hfin
    have hm2 : multiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 2 := by
      exact_mod_cast hfin.symm
    rw [hm2]; rfl
  obtain ⟨_, hU_not, hU_eq⟩ := two_torsion_tangent_identity E hns hneg
  let U : E.CoordinateRing := CoordinateRing.XClass E x₀ ^ 2 +
    (C (3 * x₀ + E.a₂)) • CoordinateRing.XClass E x₀ -
    algebraMap Ω E.CoordinateRing (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) -
    (C E.a₁) • CoordinateRing.YClass E (C y₀)
  have hU_not' : U ∉ v.asIdeal := hv ▸ hU_not
  have hU0 : U ≠ 0 := fun h0 ↦ hU_not' (h0 ▸ Ideal.zero_mem _)
  have hU_ord : ordFin E v (algebraMap E.CoordinateRing E.FunctionField U) = 0 := by
    unfold ordFin
    rw [if_neg (map_ne_zero_K E hU0),
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.mpr hU_not']
    simp
  have hmul_ord := congrArg (fun z ↦ ordFin E v (algebraMap E.CoordinateRing E.FunctionField z)) hU_eq
  change ordFin E v (algebraMap E.CoordinateRing E.FunctionField (U * CoordinateRing.XClass E x₀)) =
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀) ^ 2)) at hmul_ord
  rw [map_mul, map_pow,
    ordFin_mul E v (map_ne_zero_K E hU0) (map_ne_zero_K E hx0),
    ordFin_pow E v (map_ne_zero_K E hy0) 2,
    hU_ord, hX2] at hmul_ord
  exact ⟨by omega, hX2⟩

end FinitePlaces

end ValuationsAndProductFormula

-- ### Section 3: Exact Parallelogram Law on E(K)

section ParallelogramLaw

open WeierstrassCurve

private structure ValOrd (Ω K : Type*) [Field Ω] [Field K] [Algebra Ω K] where
  ord : K → ℤ
  ord_zero : ord 0 = 0
  ord_mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  ord_add_ge : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_base : ∀ {c : Ω}, c ≠ 0 → ord (algebraMap Ω K c) = 0

namespace ValOrd

variable {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K] (v : ValOrd Ω K)

private def pole (x : K) : ℤ :=
  if x = 0 then 0 else max 0 (-v.ord x)

private def leOrd (m : ℤ) (x : K) : Prop :=
  x = 0 ∨ m ≤ v.ord x

private lemma pole_zero : v.pole 0 = 0 := if_pos rfl

private lemma pole_nonneg (x : K) : 0 ≤ v.pole x := by
  unfold pole
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

private lemma ord_one : v.ord 1 = 0 := by
  simpa only [map_one] using v.ord_base (one_ne_zero (α := Ω))

private lemma ord_neg (x : K) : v.ord (-x) = v.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : (-1 : Ω) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hmul : -x = algebraMap Ω K (-1) * x := by simp
    rw [hmul, v.ord_mul (by simp) hx, v.ord_base h1, zero_add]

private lemma ord_pow {x : K} (hx : x ≠ 0) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by
  induction n with
  | zero => simp [v.ord_one]
  | succ k ih =>
    rw [pow_succ, v.ord_mul (pow_ne_zero k hx) hx, ih]
    push_cast; ring

private lemma ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ord (x / y) = v.ord x - v.ord y := by
  have h := v.ord_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

private lemma ord_sub_ge {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (v.ord x) (v.ord y) ≤ v.ord (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢
  simpa only [v.ord_neg] using v.ord_add_ge hx (neg_ne_zero.mpr hy) hxy

private lemma ord_add_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.ord x < v.ord y) :
    x + y ≠ 0 ∧ v.ord (x + y) = v.ord x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hyx, v.ord_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    have hlt2 : v.ord x < v.ord (x + y) := lt_of_not_ge hgt
    have h1 : x = (x + y) - y := by ring
    have hge := v.ord_sub_ge hxy hy (by rw [← h1]; exact hx)
    rw [← h1] at hge
    omega
  · have hge := v.ord_add_ge hx hy hxy
    omega

private lemma ord_sub_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.ord x < v.ord y) :
    x - y ≠ 0 ∧ v.ord (x - y) = v.ord x := by
  rw [sub_eq_add_neg]
  exact v.ord_add_eq_left hx (neg_ne_zero.mpr hy) (by rwa [v.ord_neg])

private lemma pole_base (c : Ω) : v.pole (algebraMap Ω K c) = 0 := by
  by_cases hc : c = 0
  · simp [hc, pole_zero]
  · unfold pole
    rw [if_neg (by simpa only [map_eq_zero] using hc), v.ord_base hc]
    simp

private lemma leOrd_zero (m : ℤ) : v.leOrd m 0 := Or.inl rfl

private lemma leOrd_of_le {m₁ m₂ : ℤ} {x : K} (h : m₁ ≤ m₂) (hx : v.leOrd m₂ x) :
    v.leOrd m₁ x :=
  hx.elim Or.inl fun hx' ↦ Or.inr (le_trans h hx')

private lemma leOrd_base (c : Ω) : v.leOrd 0 (algebraMap Ω K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [v.ord_base hc]

private lemma leOrd_intCast (n : ℤ) : v.leOrd 0 (n : K) := by
  simpa only [map_intCast] using v.leOrd_base (n : Ω)

private lemma leOrd_natCast (n : ℕ) : v.leOrd 0 (n : K) := by
  simpa only [map_natCast] using v.leOrd_base (n : Ω)

private lemma leOrd_neg_pole (x : K) : v.leOrd (-v.pole x) x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    unfold pole
    rw [if_neg hx]
    omega

private lemma pole_le_of_leOrd {m : ℤ} {x : K} (hm : 0 ≤ m) (hx : v.leOrd (-m) x) :
    v.pole x ≤ m := by
  unfold pole
  split_ifs with h0
  · exact hm
  · rcases hx with rfl | hx'
    · exact absurd rfl h0
    · omega

private lemma leOrd_neg {m : ℤ} {x : K} (hx : v.leOrd m x) : v.leOrd m (-x) := by
  rcases hx with rfl | hx'
  · left; simp
  · right; rwa [v.ord_neg]

private lemma leOrd_add {m : ℤ} {x y : K} (hx : v.leOrd m x) (hy : v.leOrd m y) :
    v.leOrd m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx'
    · simpa using hy
    · rcases hy with rfl | hy'
      · exact Or.inr (by simpa using hx')
      · by_cases hx0 : x = 0
        · subst hx0; exact Or.inr (by simpa using hy')
        · by_cases hy0 : y = 0
          · subst hy0; exact Or.inr (by simpa using hx')
          · right; exact le_trans (le_min hx' hy') (v.ord_add_ge hx0 hy0 hxy)

private lemma leOrd_sub {m : ℤ} {x y : K} (hx : v.leOrd m x) (hy : v.leOrd m y) :
    v.leOrd m (x - y) := by
  rw [sub_eq_add_neg]
  exact v.leOrd_add hx (v.leOrd_neg hy)

private lemma leOrd_mul {m₁ m₂ : ℤ} {x y : K} (hx : v.leOrd m₁ x) (hy : v.leOrd m₂ y) :
    v.leOrd (m₁ + m₂) (x * y) := by
  by_cases hxy : x * y = 0
  · exact Or.inl hxy
  · have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
    rcases hx with rfl | hx'
    · exact absurd rfl hx0
    · rcases hy with rfl | hy'
      · exact absurd rfl hy0
      · right; rw [v.ord_mul hx0 hy0]; omega

private lemma leOrd_pow {m : ℤ} {x : K} (hx : v.leOrd m x) (n : ℕ) :
    v.leOrd (n * m) (x ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact Or.inr (by rw [v.ord_one])
  | succ k ih =>
    rw [pow_succ]
    have h := v.leOrd_mul ih hx
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h

private lemma leOrd_div_of_mul {m : ℤ} {d q c : K} (hd : d ≠ 0) (hc : c = d * q)
    (h : v.leOrd (v.ord d + m) c) : v.leOrd m q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · rcases h with hc0 | hord
    · exfalso; exact mul_ne_zero hd hq (hc.symm.trans hc0)
    · right; rw [hc, v.ord_mul hd hq] at hord; omega

private lemma leOrd_mul_of_div {m : ℤ} {d q c : K} (hd : d ≠ 0) (hc : c = d * q)
    (h : v.leOrd m q) : v.leOrd (v.ord d + m) c := by
  rw [hc]
  exact v.leOrd_mul (Or.inr le_rfl) h

private lemma ord_add_eq_of_leOrd {x y : K} (hx : x ≠ 0) (hy : v.leOrd (v.ord x + 1) y) :
    x + y ≠ 0 ∧ v.ord (x + y) = v.ord x := by
  rcases hy with rfl | hy'
  · exact ⟨by simpa using hx, by simp⟩
  · by_cases hy0 : y = 0
    · subst hy0; exact ⟨by simpa using hx, by simp⟩
    · exact v.ord_add_eq_left hx hy0 (by omega)

private lemma not_leOrd_of_lt {m : ℤ} {x : K} (hx : x ≠ 0) (hlt : v.ord x < m) :
    ¬ v.leOrd m x := by
  rintro (rfl | hge)
  · exact hx rfl
  · omega

private lemma newton_pair (u w : K) :
    v.pole u + v.pole w = max (v.pole (u + w)) (v.pole (u * w)) := by
  by_cases hu : u = 0
  · subst hu; simp [pole_zero, v.pole_nonneg w]
  · by_cases hw : w = 0
    · subst hw; simp [pole_zero, v.pole_nonneg u]
    · have hpu : v.pole u = max 0 (-v.ord u) := if_neg hu
      have hpw : v.pole w = max 0 (-v.ord w) := if_neg hw
      have hpuw : v.pole (u * w) = max 0 (-(v.ord u + v.ord w)) := by
        unfold pole
        rw [if_neg (mul_ne_zero hu hw), v.ord_mul hu hw]
      by_cases ha : 0 ≤ v.ord u
      · by_cases hb : 0 ≤ v.ord w
        · have hs : v.pole (u + w) ≤ 0 :=
            v.pole_le_of_leOrd le_rfl (v.leOrd_add (Or.inr ha) (Or.inr hb))
          have hs0 : v.pole (u + w) = 0 := le_antisymm hs (v.pole_nonneg _)
          rw [hpu, hpw, hpuw, hs0]
          omega
        · have hb' : v.ord w < 0 := lt_of_not_ge hb
          have hadd := v.ord_add_eq_left hw hu (by omega)
          rw [add_comm] at hadd
          have hs : v.pole (u + w) = -v.ord w := by
            unfold pole; rw [if_neg hadd.1, hadd.2]; omega
          rw [hpu, hpw, hpuw, hs]
          omega
      · have ha' : v.ord u < 0 := lt_of_not_ge ha
        by_cases hb : 0 ≤ v.ord w
        · have hadd := v.ord_add_eq_left hu hw (by omega)
          have hs : v.pole (u + w) = -v.ord u := by
            unfold pole; rw [if_neg hadd.1, hadd.2]; omega
          rw [hpu, hpw, hpuw, hs]
          omega
        · have hb' : v.ord w < 0 := lt_of_not_ge hb
          have hs : v.pole (u + w) ≤ max (-v.ord u) (-v.ord w) := by
            refine v.pole_le_of_leOrd (by omega) ?_
            exact v.leOrd_add
              (v.leOrd_of_le (by omega) (Or.inr le_rfl))
              (v.leOrd_of_le (by omega) (Or.inr le_rfl))
          rw [hpu, hpw, hpuw]
          omega

end ValOrd

section LocalEllipticIdentities

variable {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K]
variable (E : WeierstrassCurve.Affine Ω)

private def Phi2 (W : WeierstrassCurve.Affine K) (x : K) : K :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

private def Psi2 (W : WeierstrassCurve.Affine K) (x : K) : K :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

private def C1 (W : WeierstrassCurve.Affine K) (x₁ x₂ : K) : K :=
  2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆

private def C2 (W : WeierstrassCurve.Affine K) (x₁ x₂ : K) : K :=
  x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈

private def Fd (W : WeierstrassCurve.Affine K) (x : K) : K :=
  -48 * x ^ 2 - 8 * W.b₂ * x + (W.b₂ ^ 2 - 32 * W.b₄)

private def Gd (W : WeierstrassCurve.Affine K) (x : K) : K :=
  12 * x ^ 3 - W.b₂ * x ^ 2 - 10 * W.b₄ * x + (W.b₂ * W.b₄ - 27 * W.b₆)

private lemma bezout_doubling (W : WeierstrassCurve.Affine K) (x : K) :
    Fd W x * Phi2 W x + Gd W x * Psi2 W x = W.Δ := by
  unfold Fd Gd Phi2 Psi2 WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

private lemma bezout_add_sub (W : WeierstrassCurve.Affine K) (x₁ x₂ : K) :
    Fd W x₁ * C2 W x₁ x₂ + Gd W x₁ * C1 W x₁ x₂ -
      (x₂ - x₁) * (Fd W x₁ * (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) +
        Gd W x₁ * (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄)) = W.Δ := by
  have h1 : C1 W x₁ x₂ = Psi2 W x₁ + (x₂ - x₁) * (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄) := by
    unfold C1 Psi2; ring
  have h2 : C2 W x₁ x₂ = Phi2 W x₁ + (x₂ - x₁) * (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) := by
    unfold C2 Phi2; ring
  rw [h1, h2]
  linear_combination bezout_doubling W x₁

private lemma psi2_eq_sq (W : WeierstrassCurve.Affine K) {x y : K} (h : W.Equation x y) :
    Psi2 W x = (y - W.negY x y) ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  unfold Psi2 WeierstrassCurve.Affine.negY WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  linear_combination -4 * h

private lemma doubling_x_formula [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x y : K} (h : W.Equation x y) (hy : y ≠ W.negY x y) :
    Psi2 W x * W.addX x x (W.slope x x y y) = Phi2 W x := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, psi2_eq_sq W h]
  have hne : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hy
  unfold WeierstrassCurve.Affine.negY at hne
  unfold WeierstrassCurve.Affine.addX Phi2 WeierstrassCurve.Affine.negY
    WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  rw [WeierstrassCurve.Affine.equation_iff] at h
  field_simp [hne]
  linear_combination -(8 * x + W.a₁ ^ 2 + 4 * W.a₂) * h

private lemma add_sub_sum_prod [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
      W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) = C1 W x₁ x₂ ∧
    (x₁ - x₂) ^ 2 * (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) *
      W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) = C2 W x₁ x₂ := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
  constructor
  · unfold WeierstrassCurve.Affine.addX C1 WeierstrassCurve.Affine.negY
      WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    field_simp [hne]
    linear_combination 2 * h₁ + 2 * h₂
  · set P := (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) +
      (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) - (x₁ + x₂ + W.a₂) * (x₁ - x₂) ^ 2
    set Q := y₁ * (W.a₁ * x₂ + W.a₃) + y₂ * (W.a₁ * x₁ + W.a₃) + 2 * y₁ * y₂
    set R := (W.a₁ * x₁ + W.a₃) * (W.a₁ * x₂ + W.a₃)
    have hN1 : (x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)) = P - Q := by
      unfold WeierstrassCurve.Affine.addX
      field_simp [hne]
      linear_combination h₁ + h₂
    have hN2 : (x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂)) = P + R + Q := by
      unfold WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.negY
      field_simp [hne]
      linear_combination h₁ + h₂
    have hQ : Q * (Q + R) =
        (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) * (W.a₁ * x₂ + W.a₃) ^ 2 +
        (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) * (W.a₁ * x₁ + W.a₃) ^ 2 +
        4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) * (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) := by
      have h1' : y₁ ^ 2 = (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) - (W.a₁ * x₁ + W.a₃) * y₁ := by
        linear_combination h₁
      have h2' : y₂ ^ 2 = (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) - (W.a₁ * x₂ + W.a₃) * y₂ := by
        linear_combination h₂
      calc Q * (Q + R)
          = (W.a₁ * x₂ + W.a₃) ^ 2 * y₁ ^ 2 + (W.a₁ * x₁ + W.a₃) ^ 2 * y₂ ^ 2 +
            4 * y₁ ^ 2 * y₂ ^ 2 +
            (W.a₁ * x₁ + W.a₃) * (W.a₁ * x₂ + W.a₃) ^ 2 * y₁ +
            (W.a₁ * x₁ + W.a₃) ^ 2 * (W.a₁ * x₂ + W.a₃) * y₂ +
            4 * (W.a₁ * x₂ + W.a₃) * y₁ ^ 2 * y₂ +
            4 * (W.a₁ * x₁ + W.a₃) * y₁ * y₂ ^ 2 +
            4 * (W.a₁ * x₁ + W.a₃) * (W.a₁ * x₂ + W.a₃) * y₁ * y₂ := by ring
        _ = _ := by rw [h1', h2']; ring
    have hprod : (P - Q) * (P + R + Q) = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := by
      calc (P - Q) * (P + R + Q)
          = P * (P + R) - Q * (Q + R) := by ring
        _ = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := by
            rw [hQ]; unfold C2 WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈; ring
    have hmul : (x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)) *
        W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂)))) = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := by
      calc _ = ((x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂))) *
            ((x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂))) := by ring
        _ = (P - Q) * (P + R + Q) := by rw [hN1, hN2]
        _ = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := hprod
    exact mul_left_cancel₀ (pow_ne_zero 2 hne) hmul

private lemma addX_sub_numerator [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) =
      x₁ ^ 2 * x₂ + (2 * y₁ * y₂ + W.a₁ * x₂ * y₁ + W.a₃ * y₁ +
        W.a₁ * x₁ * y₂ + W.a₃ * y₂ +
        (W.a₁ ^ 2 + 2 * W.a₂) * x₁ * x₂ +
        W.a₁ * W.a₃ * (x₁ + x₂) +
        W.a₄ * (x₁ + x₂) + W.a₃ ^ 2 + 2 * W.a₆ + x₁ * x₂ ^ 2) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
  unfold WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.negY
  field_simp [hne]
  linear_combination h₁ + h₂

private lemma baseChange_b₂_eq : (E.baseChange K).b₂ = algebraMap Ω K E.b₂ := by
  unfold WeierstrassCurve.b₂
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rfl

private lemma baseChange_b₄_eq : (E.baseChange K).b₄ = algebraMap Ω K E.b₄ := by
  unfold WeierstrassCurve.b₄
  simp only [map_add, map_mul, map_ofNat]
  rfl

private lemma baseChange_b₆_eq : (E.baseChange K).b₆ = algebraMap Ω K E.b₆ := by
  unfold WeierstrassCurve.b₆
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rfl

private lemma baseChange_b₈_eq : (E.baseChange K).b₈ = algebraMap Ω K E.b₈ := by
  unfold WeierstrassCurve.b₈
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  rfl

private lemma baseChange_Δ_eq : (E.baseChange K).Δ = algebraMap Ω K E.Δ := by
  unfold WeierstrassCurve.Δ
  rw [baseChange_b₂_eq, baseChange_b₄_eq, baseChange_b₆_eq, baseChange_b₈_eq]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma leOrd_b₂ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₂ := by
  rw [baseChange_b₂_eq]; exact v.leOrd_base _

private lemma leOrd_b₄ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₄ := by
  rw [baseChange_b₄_eq]; exact v.leOrd_base _

private lemma leOrd_b₆ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₆ := by
  rw [baseChange_b₆_eq]; exact v.leOrd_base _

private lemma leOrd_b₈ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₈ := by
  rw [baseChange_b₈_eq]; exact v.leOrd_base _

private lemma ord_baseChange_Δ [E.IsElliptic] (v : ValOrd Ω K) :
    (E.baseChange K).Δ ≠ 0 ∧ v.ord (E.baseChange K).Δ = 0 := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  rw [baseChange_Δ_eq]
  exact ⟨(map_ne_zero_iff (algebraMap Ω K) (RingHom.injective _)).mpr hΔ, v.ord_base hΔ⟩

private lemma leOrd_Phi2 (v : ValOrd Ω K) (x : K) :
    v.leOrd (-4 * v.pole x) (Phi2 (E.baseChange K) x) := by
  have hp : 0 ≤ v.pole x := v.pole_nonneg x
  have hx : v.leOrd (-v.pole x) x := v.leOrd_neg_pole x
  unfold Phi2
  have h4 : v.leOrd (-4 * v.pole x) (x ^ 4) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_pow hx 4)
  have h2 : v.leOrd (-4 * v.pole x) ((E.baseChange K).b₄ * x ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (leOrd_b₄ E v) (v.leOrd_pow hx 2))
  have h1 : v.leOrd (-4 * v.pole x) (2 * (E.baseChange K).b₆ * x) :=
    v.leOrd_of_le (by omega)
      (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) (leOrd_b₆ E v)) hx)
  have h0 : v.leOrd (-4 * v.pole x) (E.baseChange K).b₈ :=
    v.leOrd_of_le (by omega) (leOrd_b₈ E v)
  exact v.leOrd_sub (v.leOrd_sub (v.leOrd_sub h4 h2) h1) h0

private lemma leOrd_Psi2 (v : ValOrd Ω K) (x : K) :
    v.leOrd (-4 * v.pole x) (Psi2 (E.baseChange K) x) := by
  have hp : 0 ≤ v.pole x := v.pole_nonneg x
  have hx : v.leOrd (-v.pole x) x := v.leOrd_neg_pole x
  unfold Psi2
  have h3 : v.leOrd (-4 * v.pole x) (4 * x ^ 3) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (v.leOrd_natCast 4) (v.leOrd_pow hx 3))
  have h2 : v.leOrd (-4 * v.pole x) ((E.baseChange K).b₂ * x ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (leOrd_b₂ E v) (v.leOrd_pow hx 2))
  have h1 : v.leOrd (-4 * v.pole x) (2 * (E.baseChange K).b₄ * x) :=
    v.leOrd_of_le (by omega)
      (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) (leOrd_b₄ E v)) hx)
  have h0 : v.leOrd (-4 * v.pole x) (E.baseChange K).b₆ :=
    v.leOrd_of_le (by omega) (leOrd_b₆ E v)
  exact v.leOrd_add (v.leOrd_add (v.leOrd_add h3 h2) h1) h0

private lemma leOrd_C1 (v : ValOrd Ω K) (x₁ x₂ : K) :
    v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (C1 (E.baseChange K) x₁ x₂) := by
  have hp₁ : 0 ≤ v.pole x₁ := v.pole_nonneg x₁
  have hp₂ : 0 ≤ v.pole x₂ := v.pole_nonneg x₂
  have hx₁ : v.leOrd (-v.pole x₁) x₁ := v.leOrd_neg_pole x₁
  have hx₂ : v.leOrd (-v.pole x₂) x₂ := v.leOrd_neg_pole x₂
  unfold C1
  have hsum : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ + x₂) :=
    v.leOrd_add (v.leOrd_of_le (by omega) hx₁) (v.leOrd_of_le (by omega) hx₂)
  have hmul : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ * x₂) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul hx₁ hx₂)
  have ht1 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (2 * x₁ * x₂ * (x₁ + x₂)) := by
    have h2m : v.leOrd (-v.pole x₁ - v.pole x₂) (2 * x₁ * x₂) := by
      have := v.leOrd_mul (v.leOrd_natCast 2) hmul
      simpa only [zero_add, Nat.cast_ofNat, ← mul_assoc] using this
    exact v.leOrd_of_le (by omega) (v.leOrd_mul h2m hsum)
  have ht2 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₂ * x₁ * x₂) := by
    have h2' : v.leOrd (-v.pole x₁ - v.pole x₂) ((E.baseChange K).b₂ * x₁ * x₂) := by
      have := v.leOrd_mul (leOrd_b₂ E v) hmul
      simpa only [zero_add, ← mul_assoc] using this
    exact v.leOrd_of_le (by omega) h2'
  have ht3 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₄ * (x₁ + x₂)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (leOrd_b₄ E v) hsum)
  have ht4 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (E.baseChange K).b₆ :=
    v.leOrd_of_le (by omega) (leOrd_b₆ E v)
  exact v.leOrd_add (v.leOrd_add (v.leOrd_add ht1 ht2) ht3) ht4

private lemma leOrd_C2 (v : ValOrd Ω K) (x₁ x₂ : K) :
    v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (C2 (E.baseChange K) x₁ x₂) := by
  have hp₁ : 0 ≤ v.pole x₁ := v.pole_nonneg x₁
  have hp₂ : 0 ≤ v.pole x₂ := v.pole_nonneg x₂
  have hx₁ : v.leOrd (-v.pole x₁) x₁ := v.leOrd_neg_pole x₁
  have hx₂ : v.leOrd (-v.pole x₂) x₂ := v.leOrd_neg_pole x₂
  unfold C2
  have hsum : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ + x₂) :=
    v.leOrd_add (v.leOrd_of_le (by omega) hx₁) (v.leOrd_of_le (by omega) hx₂)
  have hmul : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ * x₂) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul hx₁ hx₂)
  have ht1 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (x₁ ^ 2 * x₂ ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (v.leOrd_pow hx₁ 2) (v.leOrd_pow hx₂ 2))
  have ht2 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₄ * x₁ * x₂) := by
    have h2' : v.leOrd (-v.pole x₁ - v.pole x₂) ((E.baseChange K).b₄ * x₁ * x₂) := by
      have := v.leOrd_mul (leOrd_b₄ E v) hmul
      simpa only [zero_add, ← mul_assoc] using this
    exact v.leOrd_of_le (by omega) h2'
  have ht3 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₆ * (x₁ + x₂)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (leOrd_b₆ E v) hsum)
  have ht4 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (E.baseChange K).b₈ :=
    v.leOrd_of_le (by omega) (leOrd_b₈ E v)
  exact v.leOrd_sub (v.leOrd_sub (v.leOrd_sub ht1 ht2) ht3) ht4

private lemma leOrd_Fd (v : ValOrd Ω K) {x : K} (hx : v.leOrd 0 x) :
    v.leOrd 0 (Fd (E.baseChange K) x) := by
  unfold Fd
  have h1 : v.leOrd 0 (-48 * x ^ 2) := by
    simpa using v.leOrd_mul (v.leOrd_intCast (-48)) (v.leOrd_pow hx 2)
  have h2 : v.leOrd 0 (8 * (E.baseChange K).b₂ * x) := by
    have h82 := v.leOrd_mul (v.leOrd_natCast 8) (leOrd_b₂ E v)
    simpa using v.leOrd_mul h82 hx
  have h3 : v.leOrd 0 ((E.baseChange K).b₂ ^ 2 - 32 * (E.baseChange K).b₄) :=
    v.leOrd_sub (by simpa using v.leOrd_pow (leOrd_b₂ E v) 2)
      (by simpa using v.leOrd_mul (v.leOrd_natCast 32) (leOrd_b₄ E v))
  exact v.leOrd_add (v.leOrd_sub h1 h2) h3

private lemma leOrd_Gd (v : ValOrd Ω K) {x : K} (hx : v.leOrd 0 x) :
    v.leOrd 0 (Gd (E.baseChange K) x) := by
  unfold Gd
  have h1 : v.leOrd 0 (12 * x ^ 3) := by
    simpa using v.leOrd_mul (v.leOrd_natCast 12) (v.leOrd_pow hx 3)
  have h2 : v.leOrd 0 ((E.baseChange K).b₂ * x ^ 2) := by
    simpa using v.leOrd_mul (leOrd_b₂ E v) (v.leOrd_pow hx 2)
  have h3 : v.leOrd 0 (10 * (E.baseChange K).b₄ * x) := by
    have h104 := v.leOrd_mul (v.leOrd_natCast 10) (leOrd_b₄ E v)
    simpa using v.leOrd_mul h104 hx
  have h4 : v.leOrd 0 ((E.baseChange K).b₂ * (E.baseChange K).b₄ - 27 * (E.baseChange K).b₆) :=
    v.leOrd_sub (by simpa using v.leOrd_mul (leOrd_b₂ E v) (leOrd_b₄ E v))
      (by simpa using v.leOrd_mul (v.leOrd_natCast 27) (leOrd_b₆ E v))
  exact v.leOrd_add (v.leOrd_sub (v.leOrd_sub h1 h2) h3) h4

private lemma local_doubling_pole [E.IsElliptic] [DecidableEq K] (v : ValOrd Ω K)
    {x y : K} (h : (E.baseChange K).Equation x y) (hy : y ≠ (E.baseChange K).negY x y) :
    v.pole ((E.baseChange K).addX x x ((E.baseChange K).slope x x y y)) =
      v.ord (Psi2 (E.baseChange K) x) + 4 * v.pole x := by
  set W := E.baseChange K
  set x₂ := W.addX x x (W.slope x x y y)
  set d := Psi2 W x
  set p := v.pole x
  have hd : d ≠ 0 := by
    rw [show d = (y - W.negY x y) ^ 2 from psi2_eq_sq W h]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
  have hmul : Phi2 W x = d * x₂ := (doubling_x_formula W h hy).symm
  have hd_ge : -4 * p ≤ v.ord d := by
    rcases leOrd_Psi2 E v x with h0 | hle
    · exact absurd h0 hd
    · exact hle
  have hB_nonneg : 0 ≤ v.ord d + 4 * p := by omega
  refine le_antisymm ?_ ?_
  · refine v.pole_le_of_leOrd hB_nonneg ?_
    refine v.leOrd_div_of_mul hd hmul ?_
    have hle := leOrd_Phi2 E v x
    simpa [show v.ord d + -(v.ord d + 4 * p) = -4 * p by ring] using hle
  · by_contra hlt
    have hlt' : v.pole x₂ + 1 ≤ v.ord d + 4 * p := by omega
    have hPhi : v.leOrd (-4 * p + 1) (Phi2 W x) :=
      v.leOrd_of_le (by omega) (v.leOrd_mul_of_div hd hmul (v.leOrd_neg_pole x₂))
    have hPsi : v.leOrd (-4 * p + 1) d := Or.inr (by
      have := v.pole_nonneg x₂; omega)
    by_cases hp0 : p = 0
    · have hx0 : v.leOrd 0 x := by
        have := v.leOrd_neg_pole x
        change v.leOrd (-p) x at this
        simpa [hp0] using this
      rw [hp0] at hPhi hPsi; simp only [mul_zero, neg_zero, zero_add] at hPhi hPsi
      have hΔ1 : v.leOrd 1 W.Δ := by
        rw [← bezout_doubling W x]
        exact v.leOrd_add
          (by simpa [zero_add] using v.leOrd_mul (leOrd_Fd E v hx0) hPhi)
          (by simpa [zero_add] using v.leOrd_mul (leOrd_Gd E v hx0) hPsi)
      obtain ⟨hΔ0, hΔord⟩ := ord_baseChange_Δ E v
      exact v.not_leOrd_of_lt hΔ0 (by omega) hΔ1
    · have hp_pos : 0 < p := lt_of_le_of_ne (v.pole_nonneg x) (Ne.symm hp0)
      have hx0 : x ≠ 0 := by intro h0; subst h0; exact hp0 v.pole_zero
      have hordx : v.ord x = -p := by
        have : p = max 0 (-v.ord x) := if_neg hx0
        omega
      have hx4_ne : x ^ 4 ≠ 0 := pow_ne_zero 4 hx0
      have hx4_ord : v.ord (x ^ 4) = -4 * p := by rw [v.ord_pow hx0 4, hordx]; ring
      have hrest : v.leOrd (-4 * p + 1) (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) := by
        have hx : v.leOrd (-p) x := v.leOrd_neg_pole x
        have h2 : v.leOrd (-4 * p + 1) (-(W.b₄ * x ^ 2)) :=
          v.leOrd_neg (v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
            (v.leOrd_mul (leOrd_b₄ E v) (v.leOrd_pow hx 2)))
        have h1 : v.leOrd (-4 * p + 1) (2 * W.b₆ * x) :=
          v.leOrd_of_le (by omega)
            (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) (leOrd_b₆ E v)) hx)
        have h0 : v.leOrd (-4 * p + 1) W.b₈ :=
          v.leOrd_of_le (by omega) (leOrd_b₈ E v)
        exact v.leOrd_sub (v.leOrd_sub h2 h1) h0
      have hPhi_eq : Phi2 W x = x ^ 4 + (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) := by
        unfold Phi2; ring
      have hord_Phi := v.ord_add_eq_of_leOrd hx4_ne (by simpa [hx4_ord] using hrest)
      rw [← hPhi_eq] at hord_Phi
      exact v.not_leOrd_of_lt hord_Phi.1 (by omega) hPhi

private lemma local_add_sub_pole [E.IsElliptic] [DecidableEq K] (v : ValOrd Ω K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : (E.baseChange K).Equation x₁ y₁)
    (h₂ : (E.baseChange K).Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    v.pole ((E.baseChange K).addX x₁ x₂ ((E.baseChange K).slope x₁ x₂ y₁ y₂)) +
      v.pole ((E.baseChange K).addX x₁ x₂ ((E.baseChange K).slope x₁ x₂ y₁ ((E.baseChange K).negY x₂ y₂))) =
      2 * v.ord (x₁ - x₂) + 2 * v.pole x₁ + 2 * v.pole x₂ := by
  set W := E.baseChange K
  set x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
  set x₄ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))
  set d := (x₁ - x₂) ^ 2
  set p₁ := v.pole x₁
  set p₂ := v.pole x₂
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hd : d ≠ 0 := pow_ne_zero 2 hne
  have hord_d : v.ord d = 2 * v.ord (x₁ - x₂) := by
    simpa only [Nat.cast_ofNat] using v.ord_pow hne 2
  obtain ⟨hsum, hprod⟩ := add_sub_sum_prod W h₁ h₂ hx
  rw [v.newton_pair x₃ x₄]
  have hp₁ : 0 ≤ p₁ := v.pole_nonneg x₁
  have hp₂ : 0 ≤ p₂ := v.pole_nonneg x₂
  have hd_ge : -2 * p₁ - 2 * p₂ ≤ v.ord d := by
    have hsub : v.leOrd (-p₁ - p₂) (x₁ - x₂) :=
      v.leOrd_sub (v.leOrd_of_le (by omega) (v.leOrd_neg_pole x₁))
        (v.leOrd_of_le (by omega) (v.leOrd_neg_pole x₂))
    have hsq := v.leOrd_pow hsub 2
    rcases hsq with h0 | hle
    · exact absurd h0 hd
    · simp only [Nat.cast_ofNat] at hle; change 2 * (-p₁ - p₂) ≤ v.ord d at hle; omega
  have hB_nonneg : 0 ≤ v.ord d + 2 * p₁ + 2 * p₂ := by omega
  rw [← hord_d]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · refine v.pole_le_of_leOrd hB_nonneg ?_
      refine v.leOrd_div_of_mul hd hsum.symm ?_
      have hc1 : v.leOrd (-2 * p₁ - 2 * p₂) (C1 W x₁ x₂) := leOrd_C1 E v x₁ x₂
      exact v.leOrd_of_le (by omega) hc1
    · refine v.pole_le_of_leOrd hB_nonneg ?_
      refine v.leOrd_div_of_mul hd hprod.symm ?_
      have hc2 : v.leOrd (-2 * p₁ - 2 * p₂) (C2 W x₁ x₂) := leOrd_C2 E v x₁ x₂
      exact v.leOrd_of_le (by omega) hc2
  · by_contra hlt
    set M := max (v.pole (x₃ + x₄)) (v.pole (x₃ * x₄))
    have hlt' : M < v.ord d + 2 * p₁ + 2 * p₂ := lt_of_not_ge hlt
    have hM0 : 0 ≤ M := le_trans (v.pole_nonneg _) (le_max_left _ _)
    have hM1 : v.pole (x₃ + x₄) ≤ M := le_max_left _ _
    have hM2 : v.pole (x₃ * x₄) ≤ M := le_max_right _ _
    have hC1 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (C1 W x₁ x₂) :=
      v.leOrd_of_le (by omega)
        (v.leOrd_mul_of_div hd hsum.symm (v.leOrd_of_le (m₁ := -M) (by omega) (v.leOrd_neg_pole (x₃ + x₄))))
    have hC2 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (C2 W x₁ x₂) :=
      v.leOrd_of_le (by omega)
        (v.leOrd_mul_of_div hd hprod.symm (v.leOrd_of_le (m₁ := -M) (by omega) (v.leOrd_neg_pole (x₃ * x₄))))
    have hd1 : -2 * p₁ - 2 * p₂ + 1 ≤ v.ord d := by omega
    by_cases hp1_0 : p₁ = 0
    · by_cases hp2_0 : p₂ = 0
      · have hx1_0 : v.leOrd 0 x₁ := by
          have := v.leOrd_neg_pole x₁; change v.leOrd (-p₁) x₁ at this; simpa [hp1_0] using this
        have hx2_0 : v.leOrd 0 x₂ := by
          have := v.leOrd_neg_pole x₂; change v.leOrd (-p₂) x₂ at this; simpa [hp2_0] using this
        rw [hp1_0, hp2_0] at hC1 hC2 hd1
        simp only [mul_zero, neg_zero, sub_zero, zero_add] at hC1 hC2 hd1
        have hsub1 : v.leOrd 1 (x₂ - x₁) := by
          have : 1 ≤ v.ord (x₁ - x₂) := by omega
          right; rw [show x₂ - x₁ = -(x₁ - x₂) by ring, v.ord_neg]; exact this
        have hA : v.leOrd 0 (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) :=
          v.leOrd_sub (v.leOrd_sub
            (by simpa using v.leOrd_mul (v.leOrd_pow hx1_0 2) (v.leOrd_add hx2_0 hx1_0))
            (by simpa using v.leOrd_mul (leOrd_b₄ E v) hx1_0))
            (leOrd_b₆ E v)
        have hB : v.leOrd 0 (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄) :=
          v.leOrd_add (v.leOrd_add
            (by
              have h2x1 : v.leOrd 0 (2 * x₁) := by simpa using v.leOrd_mul (v.leOrd_natCast 2) hx1_0
              simpa using v.leOrd_mul h2x1 (v.leOrd_add hx2_0 h2x1))
            (by simpa using v.leOrd_mul (leOrd_b₂ E v) hx1_0))
            (leOrd_b₄ E v)
        have hH : v.leOrd 0 (Fd W x₁ * (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) +
            Gd W x₁ * (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄)) :=
          v.leOrd_add
            (by simpa using v.leOrd_mul (leOrd_Fd E v hx1_0) hA)
            (by simpa using v.leOrd_mul (leOrd_Gd E v hx1_0) hB)
        have hΔ1 : v.leOrd 1 W.Δ := by
          rw [← bezout_add_sub W x₁ x₂]
          exact v.leOrd_sub
            (v.leOrd_add
              (by simpa [zero_add] using v.leOrd_mul (leOrd_Fd E v hx1_0) hC2)
              (by simpa [zero_add] using v.leOrd_mul (leOrd_Gd E v hx1_0) hC1))
            (by simpa [add_zero] using v.leOrd_mul hsub1 hH)
        obtain ⟨hΔ0, hΔord⟩ := ord_baseChange_Δ E v
        exact v.not_leOrd_of_lt hΔ0 (by omega) hΔ1
      · have hp2_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp2_0)
        have hx2_ne : x₂ ≠ 0 := by intro h0; subst h0; exact hp2_0 v.pole_zero
        have hord2 : v.ord x₂ = -p₂ := by
          have : p₂ = max 0 (-v.ord x₂) := if_neg hx2_ne; omega
        have hx1_ge : v.leOrd 0 x₁ := by
          have := v.leOrd_neg_pole x₁; change v.leOrd (-p₁) x₁ at this; simpa [hp1_0] using this
        have hsub_ord : v.ord (x₁ - x₂) = -p₂ := by
          have h1 : x₁ - x₂ = -x₂ + x₁ := by ring
          rw [h1]
          have h := v.ord_add_eq_of_leOrd (neg_ne_zero.mpr hx2_ne)
            (v.leOrd_of_le (by rw [v.ord_neg, hord2]; omega) hx1_ge)
          rw [h.2, v.ord_neg, hord2]
        omega
    · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm hp1_0)
      have hx1_ne : x₁ ≠ 0 := by intro h0; subst h0; exact hp1_0 v.pole_zero
      have hord1 : v.ord x₁ = -p₁ := by
        have : p₁ = max 0 (-v.ord x₁) := if_neg hx1_ne; omega
      by_cases hp2_0 : p₂ = 0
      · have hx2_ge : v.leOrd 0 x₂ := by
          have := v.leOrd_neg_pole x₂; change v.leOrd (-p₂) x₂ at this; simpa [hp2_0] using this
        have hsub_ord : v.ord (x₁ - x₂) = -p₁ := by
          have h1 : x₁ - x₂ = x₁ + (-x₂) := by ring
          rw [h1]
          have h := v.ord_add_eq_of_leOrd hx1_ne
            (v.leOrd_neg (v.leOrd_of_le (by rw [hord1]; omega) hx2_ge))
          rw [h.2, hord1]
        omega
      · have hp2_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp2_0)
        have hx2_ne : x₂ ≠ 0 := by intro h0; subst h0; exact hp2_0 v.pole_zero
        have hord2 : v.ord x₂ = -p₂ := by
          have : p₂ = max 0 (-v.ord x₂) := if_neg hx2_ne; omega
        have hlead_ne : x₁ ^ 2 * x₂ ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hx1_ne) (pow_ne_zero 2 hx2_ne)
        have hlead_ord : v.ord (x₁ ^ 2 * x₂ ^ 2) = -2 * p₁ - 2 * p₂ := by
          rw [v.ord_mul (pow_ne_zero 2 hx1_ne) (pow_ne_zero 2 hx2_ne),
            v.ord_pow hx1_ne 2, v.ord_pow hx2_ne 2, hord1, hord2]
          ring
        have hrest : v.leOrd (-2 * p₁ - 2 * p₂ + 1)
            (-(W.b₄ * x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) := by
          have hx₁ : v.leOrd (-p₁) x₁ := v.leOrd_neg_pole x₁
          have hx₂ : v.leOrd (-p₂) x₂ := v.leOrd_neg_pole x₂
          have hsum' : v.leOrd (-p₁ - p₂) (x₁ + x₂) :=
            v.leOrd_add (v.leOrd_of_le (by omega) hx₁) (v.leOrd_of_le (by omega) hx₂)
          have hmul' : v.leOrd (-p₁ - p₂) (x₁ * x₂) :=
            v.leOrd_of_le (by omega) (v.leOrd_mul hx₁ hx₂)
          have ht2 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (-(W.b₄ * x₁ * x₂)) := by
            have h2' : v.leOrd (-p₁ - p₂) (W.b₄ * x₁ * x₂) := by
              have := v.leOrd_mul (leOrd_b₄ E v) hmul'
              simpa only [zero_add, ← mul_assoc] using this
            exact v.leOrd_neg (v.leOrd_of_le (by omega) h2')
          have ht3 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (W.b₆ * (x₁ + x₂)) :=
            v.leOrd_of_le (by omega) (v.leOrd_mul (leOrd_b₆ E v) hsum')
          have ht4 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) W.b₈ :=
            v.leOrd_of_le (by omega) (leOrd_b₈ E v)
          exact v.leOrd_sub (v.leOrd_sub ht2 ht3) ht4
        have hC2_eq : C2 W x₁ x₂ = x₁ ^ 2 * x₂ ^ 2 +
            (-(W.b₄ * x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) := by
          unfold C2; ring
        have hord_C2 := v.ord_add_eq_of_leOrd hlead_ne (by simpa [hlead_ord] using hrest)
        rw [← hC2_eq] at hord_C2
        exact v.not_leOrd_of_lt hord_C2.1 (by omega) hC2

end LocalEllipticIdentities

section GlobalHeight

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
variable (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

private noncomputable def valInf : ValOrd Ω E.FunctionField where
  ord := ordInf E
  ord_zero := by unfold ordInf; simp
  ord_mul := fun hx hy ↦ ordInf_mul E hx hy
  ord_add_ge := fun hx hy hxy ↦ ordInf_add_ge E hx hy hxy
  ord_base := fun hc ↦ ordInf_algebraMap_base E hc

private noncomputable def valFin (v : HeightOneSpectrum E.CoordinateRing) :
    ValOrd Ω E.FunctionField where
  ord := ordFin E v
  ord_zero := by unfold ordFin; simp
  ord_mul := fun hx hy ↦ ordFin_mul E v hx hy
  ord_add_ge := fun hx hy hxy ↦ ordFin_add_ge E v hx hy hxy
  ord_base := fun hc ↦ ordFin_algebraMap_base E v hc

private lemma pole_fin_support_finite (u : E.FunctionField) :
    (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦ (valFin E v).pole u).Finite := by
  by_cases hu : u = 0
  · subst hu; simp [ValOrd.pole_zero]
  · refine (ordFin_support_finite E hu).subset fun v hv ↦ ?_
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0
    apply hv
    unfold ValOrd.pole
    rw [if_neg hu]
    change max 0 (-ordFin E v u) = 0
    rw [h0]; simp

private noncomputable def poleDeg (u : E.FunctionField) : ℤ :=
  (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole u) + (valInf E).pole u

private lemma poleDeg_nonneg (u : E.FunctionField) : 0 ≤ poleDeg E u :=
  add_nonneg (finsum_nonneg fun v ↦ (valFin E v).pole_nonneg u) ((valInf E).pole_nonneg u)

private lemma poleDeg_base (c : Ω) : poleDeg E (algebraMap Ω E.FunctionField c) = 0 := by
  unfold poleDeg
  simp only [ValOrd.pole_base, finsum_zero, add_zero]

private noncomputable def ptHInt : (E.baseChange E.FunctionField).Point → ℤ
  | .zero => 0
  | .some x _ _ => poleDeg E x

private noncomputable def ptH (P : (E.baseChange E.FunctionField).Point) : ℕ :=
  (ptHInt E P).toNat

private lemma ptHInt_nonneg (P : (E.baseChange E.FunctionField).Point) : 0 ≤ ptHInt E P := by
  cases P with
  | zero => exact le_rfl
  | some x y h => exact poleDeg_nonneg E x

private lemma ptH_coe (P : (E.baseChange E.FunctionField).Point) :
    (ptH E P : ℤ) = ptHInt E P :=
  Int.toNat_of_nonneg (ptHInt_nonneg E P)

private lemma ptHInt_zero : ptHInt E 0 = 0 := rfl

private lemma ptHInt_neg (P : (E.baseChange E.FunctionField).Point) :
    ptHInt E (-P) = ptHInt E P := by
  cases P with
  | zero => change ptHInt E (-0) = ptHInt E 0; rw [neg_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

private lemma psi2_zero_mem_base {x : E.FunctionField}
    (h : Psi2 (E.baseChange E.FunctionField) x = 0) :
    ∃ r : Ω, x = algebraMap Ω E.FunctionField r := by
  let P : Polynomial Ω :=
    Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C E.b₂ * Polynomial.X ^ 2 +
    Polynomial.C (2 * E.b₄) * Polynomial.X + Polynomial.C E.b₆
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 : E.b₆ = 0 := by
      have := congrArg (fun q ↦ Polynomial.coeff q 0) h0
      simpa [P, Polynomial.coeff_X_pow] using this
    have hc1 : 2 * E.b₄ = 0 := by
      have := congrArg (fun q ↦ Polynomial.coeff q 1) h0
      simpa [P, Polynomial.coeff_X_pow] using this
    have hc2 : E.b₂ = 0 := by
      have := congrArg (fun q ↦ Polynomial.coeff q 2) h0
      simpa [P, Polynomial.coeff_X_pow] using this
    have hΔ0 : E.Δ = 0 := by
      unfold WeierstrassCurve.Δ
      have h8 : 8 * E.b₄ ^ 3 = (2 * E.b₄) ^ 3 := by ring
      rw [h8, hc0, hc1, hc2]
      ring
    exact E.isUnit_Δ.ne_zero hΔ0
  have haeval : Polynomial.aeval x P = 0 := by
    simpa [P, Psi2, baseChange_b₂_eq, baseChange_b₄_eq, baseChange_b₆_eq, map_mul, map_ofNat] using h
  have hsplit := IsAlgClosed.splits P
  have hprod := hsplit.eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hev := congrArg (Polynomial.aeval x) hprod
  rw [haeval, map_mul, Polynomial.aeval_C, map_multiset_prod] at hev
  have hlcK : algebraMap Ω E.FunctionField P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap Ω E.FunctionField) (RingHom.injective _)).mpr hlc
  have hprod0 : (Multiset.map (Polynomial.aeval x)
      (Multiset.map (fun a : Ω ↦ Polynomial.X - Polynomial.C a) P.roots)).prod = 0 := by
    rcases mul_eq_zero.mp hev.symm with h1 | h2
    · exact absurd h1 hlcK
    · exact h2
  rw [Multiset.prod_eq_zero_iff] at hprod0
  simp only [Multiset.mem_map] at hprod0
  obtain ⟨_, ⟨r, _, rfl⟩, hr⟩ := hprod0
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

private lemma ptHInt_add_self (P : (E.baseChange E.FunctionField).Point) :
    ptHInt E (P + P) = 4 * ptHInt E P := by
  classical
  cases P with
  | zero => change ptHInt E (0 + 0) = 4 * ptHInt E 0; rw [add_zero, ptHInt_zero]; ring
  | some x y h =>
    by_cases hy : y = (E.baseChange E.FunctionField).negY x y
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
      have hpsi : Psi2 (E.baseChange E.FunctionField) x = 0 := by
        rw [psi2_eq_sq _ h.1, ← hy, sub_self, zero_pow two_ne_zero]
      obtain ⟨r, rfl⟩ := psi2_zero_mem_base E hpsi
      simp [ptHInt_zero, ptHInt, poleDeg_base]
    · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
      change poleDeg E ((E.baseChange E.FunctionField).addX x x
          ((E.baseChange E.FunctionField).slope x x y y)) = 4 * poleDeg E x
      set d := Psi2 (E.baseChange E.FunctionField) x
      have hd : d ≠ 0 := by
        rw [show d = (y - (E.baseChange E.FunctionField).negY x y) ^ 2 from psi2_eq_sq _ h.1]
        exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
      have hfin : (fun v : HeightOneSpectrum E.CoordinateRing ↦
          (valFin E v).pole ((E.baseChange E.FunctionField).addX x x
            ((E.baseChange E.FunctionField).slope x x y y))) =
          (fun v ↦ ordFin E v d + 4 * (valFin E v).pole x) :=
        funext fun v ↦ local_doubling_pole E (valFin E v) h.1 hy
      have hinf := local_doubling_pole E (valInf E) h.1 hy
      have hsupp4 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
          4 * (valFin E v).pole x).Finite :=
        (pole_fin_support_finite E x).subset fun v hv ↦ by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by rw [h0, mul_zero])
      unfold poleDeg
      rw [hfin, finsum_add_distrib (ordFin_support_finite E hd) hsupp4,
        ← mul_finsum, hinf]
      have hpf := product_formula E hd
      change (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v d) +
        4 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x) +
        (ordInf E d + 4 * (valInf E).pole x) =
        4 * ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x) + (valInf E).pole x)
      linear_combination hpf

private lemma ptHInt_parallelogram (P Q : (E.baseChange E.FunctionField).Point) :
    ptHInt E (P + Q) + ptHInt E (P - Q) = 2 * ptHInt E P + 2 * ptHInt E Q := by
  classical
  cases P with
  | zero =>
    change ptHInt E (0 + Q) + ptHInt E (0 - Q) = 2 * ptHInt E 0 + 2 * ptHInt E Q
    rw [zero_add, zero_sub, ptHInt_neg, ptHInt_zero]; ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change ptHInt E (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) +
        ptHInt E (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - 0) =
        2 * ptHInt E (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 2 * ptHInt E 0
      rw [add_zero, sub_zero, ptHInt_zero]; ring
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        have heq1 := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
        have heq2 := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
        have hfac : (y₁ - y₂) * (y₁ - (E.baseChange E.FunctionField).negY x₁ y₂) = 0 := by
          unfold WeierstrassCurve.Affine.negY
          linear_combination heq1 - heq2
        rcases mul_eq_zero.mp hfac with hy1 | hy2
        · have hy : y₁ = y₂ := sub_eq_zero.mp hy1
          subst hy
          have hPQ : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ := rfl
          rw [← hPQ, sub_self, ptHInt_add_self, ptHInt_zero]; ring
        · have hy : y₁ = (E.baseChange E.FunctionField).negY x₁ y₂ := sub_eq_zero.mp hy2
          have hQneg : WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ =
              -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1
            unfold WeierstrassCurve.Affine.negY at hy ⊢
            linear_combination hy
          rw [hQneg, add_neg_cancel, sub_neg_eq_add, ptHInt_add_self, ptHInt_neg, ptHInt_zero]
          ring
      · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, sub_eq_add_neg,
          WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        set x₃ := (E.baseChange E.FunctionField).addX x₁ x₂
            ((E.baseChange E.FunctionField).slope x₁ x₂ y₁ y₂)
        set x₄ := (E.baseChange E.FunctionField).addX x₁ x₂
            ((E.baseChange E.FunctionField).slope x₁ x₂ y₁ ((E.baseChange E.FunctionField).negY x₂ y₂))
        change poleDeg E x₃ + poleDeg E x₄ = 2 * poleDeg E x₁ + 2 * poleDeg E x₂
        have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hfin : (fun v : HeightOneSpectrum E.CoordinateRing ↦
            (valFin E v).pole x₃ + (valFin E v).pole x₄) =
            (fun v ↦ 2 * ordFin E v (x₁ - x₂) + (2 * (valFin E v).pole x₁ + 2 * (valFin E v).pole x₂)) :=
          funext fun v ↦ by
            have := local_add_sub_pole E (valFin E v) h₁.1 h₂.1 hx
            change (valFin E v).pole x₃ + (valFin E v).pole x₄ =
              2 * ordFin E v (x₁ - x₂) + 2 * (valFin E v).pole x₁ + 2 * (valFin E v).pole x₂ at this
            omega
        have hinf := local_add_sub_pole E (valInf E) h₁.1 h₂.1 hx
        have hsupp_d : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * ordFin E v (x₁ - x₂)).Finite :=
          (ordFin_support_finite E hne).subset fun v hv ↦ by
            simp only [Function.mem_support, ne_eq] at hv ⊢
            intro h0; exact hv (by rw [h0, mul_zero])
        have hsupp1 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * (valFin E v).pole x₁).Finite :=
          (pole_fin_support_finite E x₁).subset fun v hv ↦ by
            simp only [Function.mem_support, ne_eq] at hv ⊢
            intro h0; exact hv (by rw [h0, mul_zero])
        have hsupp2 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * (valFin E v).pole x₂).Finite :=
          (pole_fin_support_finite E x₂).subset fun v hv ↦ by
            simp only [Function.mem_support, ne_eq] at hv ⊢
            intro h0; exact hv (by rw [h0, mul_zero])
        have hsupp12 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * (valFin E v).pole x₁ + 2 * (valFin E v).pole x₂).Finite :=
          (hsupp1.union hsupp2).subset fun v hv ↦ by
            simp only [Set.mem_union, Function.mem_support, ne_eq] at hv ⊢
            by_contra hnot
            simp only [not_or, not_not] at hnot
            exact hv (by rw [hnot.1, hnot.2, add_zero])
        have hsum_fin : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₃) +
            (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₄) =
            2 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v (x₁ - x₂)) +
            2 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₁) +
            2 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₂) := by
          rw [← finsum_add_distrib (pole_fin_support_finite E x₃) (pole_fin_support_finite E x₄),
            hfin, finsum_add_distrib hsupp_d hsupp12, finsum_add_distrib hsupp1 hsupp2,
            ← mul_finsum, ← mul_finsum, ← mul_finsum]
          ring
        unfold poleDeg
        have hpf := product_formula E hne
        change (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₃) + (valInf E).pole x₃ +
          ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₄) + (valInf E).pole x₄) =
          2 * ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₁) + (valInf E).pole x₁) +
          2 * ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₂) + (valInf E).pole x₂)
        change (valInf E).pole x₃ + (valInf E).pole x₄ =
          2 * ordInf E (x₁ - x₂) + 2 * (valInf E).pole x₁ + 2 * (valInf E).pole x₂ at hinf
        linear_combination hsum_fin + hinf + 2 * hpf

private lemma ptH_parallelogram (P Q : (E.baseChange E.FunctionField).Point) :
    ptH E (P + Q) + ptH E (P - Q) = 2 * ptH E P + 2 * ptH E Q := by
  have h := ptHInt_parallelogram E P Q
  rw [← ptH_coe E (P + Q), ← ptH_coe E (P - Q), ← ptH_coe E P, ← ptH_coe E Q] at h
  exact_mod_cast h

end GlobalHeight

end ParallelogramLaw

-- ### Section 4: Frobenius Height Evaluation and Hasse's Theorem

section HasseProof

open Polynomial WeierstrassCurve

section GenericPoint

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
variable (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

private noncomputable def xR : E.CoordinateRing :=
  CoordinateRing.mk E (C X)

private noncomputable def yR : E.CoordinateRing :=
  CoordinateRing.mk E Y

private noncomputable def xK : E.FunctionField :=
  algebraMap E.CoordinateRing E.FunctionField (xR E)

private noncomputable def yK : E.FunctionField :=
  algebraMap E.CoordinateRing E.FunctionField (yR E)

private lemma xR_eq_XClass_zero : xR E = CoordinateRing.XClass E 0 := by
  unfold xR CoordinateRing.XClass; simp

private lemma yR_eq_YClass_zero : yR E = CoordinateRing.YClass E (C 0) := by
  unfold yR CoordinateRing.YClass; simp

private lemma xR_sub_base (x₀ : Ω) :
    xR E - algebraMap Ω E.CoordinateRing x₀ = CoordinateRing.XClass E x₀ := by
  change CoordinateRing.mk E (C X) - CoordinateRing.mk E (C (C x₀)) =
    CoordinateRing.mk E (C (X - C x₀))
  rw [← map_sub, ← map_sub]

private lemma yR_sub_base (y₀ : Ω) :
    yR E - algebraMap Ω E.CoordinateRing y₀ = CoordinateRing.YClass E (C y₀) := by
  change CoordinateRing.mk E Y - CoordinateRing.mk E (C (C y₀)) =
    CoordinateRing.mk E (Y - C (C y₀))
  rw [← map_sub]

private lemma xR_ne_zero : xR E ≠ 0 := by
  rw [xR_eq_XClass_zero]; exact CoordinateRing.XClass_ne_zero 0

private lemma yR_ne_zero : yR E ≠ 0 := by
  rw [yR_eq_YClass_zero]; exact CoordinateRing.YClass_ne_zero (C 0)

private lemma xK_ne_zero : xK E ≠ 0 :=
  map_ne_zero_K E (xR_ne_zero E)

private lemma yK_ne_zero : yK E ≠ 0 :=
  map_ne_zero_K E (yR_ne_zero E)

private lemma generic_equation_R :
    yR E ^ 2 + algebraMap Ω E.CoordinateRing E.a₁ * xR E * yR E +
      algebraMap Ω E.CoordinateRing E.a₃ * yR E =
    xR E ^ 3 + algebraMap Ω E.CoordinateRing E.a₂ * xR E ^ 2 +
      algebraMap Ω E.CoordinateRing E.a₄ * xR E + algebraMap Ω E.CoordinateRing E.a₆ := by
  have hpoly : E.polynomial =
      X ^ 2 + (C (C E.a₁) * C X + C (C E.a₃)) * X -
      (C X ^ 3 + C (C E.a₂) * C X ^ 2 + C (C E.a₄) * C X + C (C E.a₆)) := by
    unfold Affine.polynomial; simp [map_add, map_mul, map_pow]
  have h0 : AdjoinRoot.mk E.polynomial
      (X ^ 2 + (C (C E.a₁) * C X + C (C E.a₃)) * X -
      (C X ^ 3 + C (C E.a₂) * C X ^ 2 + C (C E.a₄) * C X + C (C E.a₆))) = 0 := by
    rw [← hpoly]; exact AdjoinRoot.mk_self
  rw [map_sub, map_add, map_add, map_add, map_add, map_mul, map_add, map_mul,
    map_mul, map_mul, map_pow, map_pow, map_pow] at h0
  change yR E ^ 2 + (algebraMap Ω E.CoordinateRing E.a₁ * xR E + algebraMap Ω E.CoordinateRing E.a₃) * yR E -
    (xR E ^ 3 + algebraMap Ω E.CoordinateRing E.a₂ * xR E ^ 2 +
      algebraMap Ω E.CoordinateRing E.a₄ * xR E + algebraMap Ω E.CoordinateRing E.a₆) = 0 at h0
  linear_combination h0

private lemma generic_equation_K :
    (E.baseChange E.FunctionField).Equation (xK E) (yK E) := by
  rw [Affine.equation_iff]
  have h := congrArg (algebraMap E.CoordinateRing E.FunctionField) (generic_equation_R E)
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  exact h

private lemma generic_nonsingular_K :
    (E.baseChange E.FunctionField).Nonsingular (xK E) (yK E) := by
  have hΔ : (E.baseChange E.FunctionField).Δ ≠ 0 := (ord_baseChange_Δ E (valInf E)).1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (generic_equation_K E)

private lemma degR_xR : degR E (xR E) = 2 := by
  unfold degR
  have hx_alg : xR E = algebraMap (Polynomial Ω) E.CoordinateRing X := rfl
  rw [hx_alg, Algebra.norm_algebraMap_of_basis (CoordinateRing.basis E)]
  simp only [Fintype.card_fin, natDegree_pow, natDegree_X, mul_one]

private lemma ordInf_xK : ordInf E (xK E) = -2 := by
  unfold xK
  rw [ordInf_algebraMap E (xR_ne_zero E), degR_xR]
  norm_num

private lemma ordInf_yK : ordInf E (yK E) = -3 := by
  set v := valInf E
  have hx : xK E ≠ 0 := xK_ne_zero E
  have hy : yK E ≠ 0 := yK_ne_zero E
  have hox : v.ord (xK E) = -2 := ordInf_xK E
  have hle_x : v.leOrd (-2) (xK E) := Or.inr (by omega)
  have heq := (Affine.equation_iff (xK E) (yK E)).mp (generic_equation_K E)
  have hbase : ∀ c : Ω, v.leOrd 0 (algebraMap Ω E.FunctionField c) := fun c ↦ v.leOrd_base c
  have hrhs_ord : v.ord (xK E ^ 3 + (E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
      (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆) = -6 := by
    have hx3_ne : xK E ^ 3 ≠ 0 := pow_ne_zero 3 hx
    have hx3_ord : v.ord (xK E ^ 3) = -6 := by rw [v.ord_pow hx 3, hox]; ring
    have hrest : v.leOrd (-5) ((E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆) := by
      have t2 : v.leOrd (-5) ((E.baseChange E.FunctionField).a₂ * xK E ^ 2) :=
        v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
          (v.leOrd_mul (hbase E.a₂) (v.leOrd_pow hle_x 2))
      have t1 : v.leOrd (-5) ((E.baseChange E.FunctionField).a₄ * xK E) :=
        v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₄) hle_x)
      have t0 : v.leOrd (-5) (E.baseChange E.FunctionField).a₆ :=
        v.leOrd_of_le (by omega) (hbase E.a₆)
      exact v.leOrd_add (v.leOrd_add t2 t1) t0
    have hsum : xK E ^ 3 + (E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆ =
        xK E ^ 3 + ((E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆) := by ring
    rw [hsum]
    have h := v.ord_add_eq_of_leOrd hx3_ne (v.leOrd_of_le (by omega) hrest)
    rw [h.2, hx3_ord]
  have hy_lt : v.ord (yK E) ≤ -3 := by
    by_contra hgt
    have hge : -2 ≤ v.ord (yK E) := by omega
    have hle_y : v.leOrd (-2) (yK E) := Or.inr hge
    have hlhs : v.leOrd (-4) (yK E ^ 2 + (E.baseChange E.FunctionField).a₁ * xK E * yK E +
        (E.baseChange E.FunctionField).a₃ * yK E) := by
      have s2 : v.leOrd (-4) (yK E ^ 2) :=
        v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_pow hle_y 2)
      have s1 : v.leOrd (-4) ((E.baseChange E.FunctionField).a₁ * xK E * yK E) :=
        v.leOrd_of_le (by omega)
          (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hle_x) hle_y)
      have s0 : v.leOrd (-4) ((E.baseChange E.FunctionField).a₃ * yK E) :=
        v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hle_y)
      exact v.leOrd_add (v.leOrd_add s2 s1) s0
    rw [heq] at hlhs
    have hrhs_ne : xK E ^ 3 + (E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆ ≠ 0 := by
      intro h0; rw [h0, v.ord_zero] at hrhs_ord; omega
    exact v.not_leOrd_of_lt hrhs_ne (by omega) hlhs
  have hy2_ne : yK E ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hy2_ord : v.ord (yK E ^ 2) = 2 * v.ord (yK E) := by
    simpa only [Nat.cast_ofNat] using v.ord_pow hy 2
  have hle_y : v.leOrd (v.ord (yK E)) (yK E) := Or.inr le_rfl
  have hlhs_rest : v.leOrd (2 * v.ord (yK E) + 1)
      ((E.baseChange E.FunctionField).a₁ * xK E * yK E +
        (E.baseChange E.FunctionField).a₃ * yK E) := by
    have s1 : v.leOrd (2 * v.ord (yK E) + 1)
        ((E.baseChange E.FunctionField).a₁ * xK E * yK E) :=
      v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hle_x) hle_y)
    have s0 : v.leOrd (2 * v.ord (yK E) + 1) ((E.baseChange E.FunctionField).a₃ * yK E) :=
      v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hle_y)
    exact v.leOrd_add s1 s0
  have hlhs_eq : yK E ^ 2 + (E.baseChange E.FunctionField).a₁ * xK E * yK E +
      (E.baseChange E.FunctionField).a₃ * yK E =
      yK E ^ 2 + ((E.baseChange E.FunctionField).a₁ * xK E * yK E +
      (E.baseChange E.FunctionField).a₃ * yK E) := by ring
  have hlhs_ord := v.ord_add_eq_of_leOrd hy2_ne (v.leOrd_of_le (by omega) hlhs_rest)
  rw [← hlhs_eq, heq, hrhs_ord, hy2_ord] at hlhs_ord
  change v.ord (yK E) = -3
  omega

private lemma pole_fin_algebraMap (v : HeightOneSpectrum E.CoordinateRing) (f : E.CoordinateRing) :
    (valFin E v).pole (algebraMap E.CoordinateRing E.FunctionField f) = 0 := by
  by_cases hf : f = 0
  · simp [hf, ValOrd.pole_zero]
  · unfold ValOrd.pole
    rw [if_neg (map_ne_zero_K E hf)]
    change max 0 (-ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)) = 0
    rw [ordFin_algebraMap E v hf]
    omega

private lemma leOrd_fin_algebraMap (v : HeightOneSpectrum E.CoordinateRing) (f : E.CoordinateRing) :
    (valFin E v).leOrd 0 (algebraMap E.CoordinateRing E.FunctionField f) := by
  have := (valFin E v).leOrd_neg_pole (algebraMap E.CoordinateRing E.FunctionField f)
  rwa [pole_fin_algebraMap E v f, neg_zero] at this

private lemma ptH_generic_pow (m : ℕ) (hm : 1 ≤ m)
    (hns : (E.baseChange E.FunctionField).Nonsingular (xK E ^ m) (yK E ^ m)) :
    ptH E (Affine.Point.some (xK E ^ m) (yK E ^ m) hns) = 2 * m := by
  have hfin : ∀ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole (xK E ^ m) = 0 := fun v ↦ by
    have : xK E ^ m = algebraMap E.CoordinateRing E.FunctionField (xR E ^ m) := by
      unfold xK; rw [map_pow]
    rw [this]; exact pole_fin_algebraMap E v (xR E ^ m)
  have hinf : (valInf E).pole (xK E ^ m) = 2 * (m : ℤ) := by
    unfold ValOrd.pole
    rw [if_neg (pow_ne_zero m (xK_ne_zero E))]
    change max 0 (-ordInf E (xK E ^ m)) = 2 * (m : ℤ)
    rw [ordInf_pow E (xK_ne_zero E) m, ordInf_xK E]
    omega
  have hint : ptHInt E (Affine.Point.some (xK E ^ m) (yK E ^ m) hns) = 2 * (m : ℤ) := by
    change poleDeg E (xK E ^ m) = 2 * (m : ℤ)
    unfold poleDeg
    simp only [hfin, finsum_zero, zero_add, hinf]
  have hcoe := ptH_coe E (Affine.Point.some (xK E ^ m) (yK E ^ m) hns)
  rw [hint] at hcoe
  exact_mod_cast hcoe

end GenericPoint

section FiniteFieldFrobenius

private lemma sub_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [Fact (Nat.Prime p)] [CharP R p]
    (n : ℕ) (x y : R) : (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  have h := add_pow_char_pow (x - y) y p n
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma mem_range_iff_pow_card_eq (F : Type) [Field F] [Fintype F]
    (z : AlgebraicClosure F) :
    z ^ Fintype.card F = z ↔ z ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  constructor
  · intro hz
    let P : Polynomial (AlgebraicClosure F) := X ^ q - X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f ↦ f.coeff q) h0
      simp only [P, coeff_sub, coeff_X_pow, coeff_X, coeff_zero, ↓reduceIte] at hc
      have hq1 : 1 ≠ q := by omega
      rw [if_neg hq1, sub_zero] at hc
      exact one_ne_zero hc
    have hdeg : P.natDegree = q := by
      have hlt : (X : Polynomial (AlgebraicClosure F)).natDegree <
          (X ^ q : Polynomial (AlgebraicClosure F)).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; omega
      rw [show P = X ^ q - X from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    let S : Finset (AlgebraicClosure F) := Finset.univ.image (algebraMap F (AlgebraicClosure F))
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨a, rfl⟩ := hw
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      simp only [P, eval_sub, eval_pow, eval_X, ← map_pow]
      change algebraMap F (AlgebraicClosure F) (a ^ Fintype.card F) -
        algebraMap F (AlgebraicClosure F) a = 0
      rw [FiniteField.pow_card, sub_self]
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ]
    have hR_card : P.roots.toFinset.card ≤ q := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = q := hdeg
    have hS_eq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hz_mem : z ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      simp only [P, eval_sub, eval_pow, eval_X]
      change z ^ Fintype.card F - z = 0
      rw [hz, sub_self]
    have hmem' : ∃ a : F, algebraMap F (AlgebraicClosure F) a = z := by
      simpa only [S, Finset.mem_image, Finset.mem_univ, true_and] using hz_mem
    exact Set.mem_range.mpr hmem'
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

private lemma valInf_pole_xMinus {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] [DecidableEq E.FunctionField]
    {q : ℕ} (hq : 2 ≤ q)
    (hQ_eq : (E.baseChange E.FunctionField).Equation (xK E ^ q) (yK E ^ q)) :
    (valInf E).pole ((E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))) = 2 := by
  set v := valInf E
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  have hne : xK E ^ q - xK E ≠ 0 := sub_ne_zero.mpr hxq_ne
  have hox : v.ord (xK E) = -2 := ordInf_xK E
  have hoy : v.ord (yK E) = -3 := ordInf_yK E
  have hoxq : v.ord (xK E ^ q) = -2 * (q : ℤ) := by rw [v.ord_pow (xK_ne_zero E) q, hox]; ring
  have hoyq : v.ord (yK E ^ q) = -3 * (q : ℤ) := by rw [v.ord_pow (yK_ne_zero E) q, hoy]; ring
  have hden_ord : v.ord ((xK E ^ q - xK E) ^ 2) = -4 * (q : ℤ) := by
    have hsub := v.ord_sub_eq_left (pow_ne_zero q (xK_ne_zero E)) (xK_ne_zero E) (by omega)
    rw [v.ord_pow hne 2, hsub.2, hoxq]; norm_num; ring
  have hnum_eq : (xK E ^ q - xK E) ^ 2 * xMinus =
      (xK E ^ q) ^ 2 * xK E +
      (2 * yK E ^ q * yK E + (E.baseChange E.FunctionField).a₁ * xK E * yK E ^ q +
        (E.baseChange E.FunctionField).a₃ * yK E ^ q +
        (E.baseChange E.FunctionField).a₁ * xK E ^ q * yK E +
        (E.baseChange E.FunctionField).a₃ * yK E +
        ((E.baseChange E.FunctionField).a₁ ^ 2 + 2 * (E.baseChange E.FunctionField).a₂) *
          xK E ^ q * xK E +
        (E.baseChange E.FunctionField).a₁ * (E.baseChange E.FunctionField).a₃ * (xK E ^ q + xK E) +
        (E.baseChange E.FunctionField).a₄ * (xK E ^ q + xK E) +
        (E.baseChange E.FunctionField).a₃ ^ 2 + 2 * (E.baseChange E.FunctionField).a₆ +
        xK E ^ q * xK E ^ 2) :=
    addX_sub_numerator (E.baseChange E.FunctionField) hQ_eq (generic_equation_K E) hxq_ne
  have hlead_ne : (xK E ^ q) ^ 2 * xK E ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero q (xK_ne_zero E))) (xK_ne_zero E)
  have hlead_ord : v.ord ((xK E ^ q) ^ 2 * xK E) = -4 * (q : ℤ) - 2 := by
    rw [v.ord_mul (pow_ne_zero 2 (pow_ne_zero q (xK_ne_zero E))) (xK_ne_zero E),
      v.ord_pow (pow_ne_zero q (xK_ne_zero E)) 2, hoxq, hox]
    norm_num; ring
  have hbase : ∀ c : Ω, v.leOrd 0 (algebraMap Ω E.FunctionField c) := fun c ↦ v.leOrd_base c
  have hlx : v.leOrd (-2) (xK E) := Or.inr (by omega)
  have hly : v.leOrd (-3) (yK E) := Or.inr (by omega)
  have hlxq : v.leOrd (-2 * (q : ℤ)) (xK E ^ q) := Or.inr (by omega)
  have hlyq : v.leOrd (-3 * (q : ℤ)) (yK E ^ q) := Or.inr (by omega)
  have hsumx : v.leOrd (-2 * (q : ℤ)) (xK E ^ q + xK E) :=
    v.leOrd_add hlxq (v.leOrd_of_le (by omega) hlx)
  set M : ℤ := -4 * (q : ℤ) - 1
  have ht1 : v.leOrd M (2 * yK E ^ q * yK E) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) hlyq) hly)
  have ht2 : v.leOrd M ((E.baseChange E.FunctionField).a₁ * xK E * yK E ^ q) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hlx) hlyq)
  have ht3 : v.leOrd M ((E.baseChange E.FunctionField).a₃ * yK E ^ q) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hlyq)
  have ht4 : v.leOrd M ((E.baseChange E.FunctionField).a₁ * xK E ^ q * yK E) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hlxq) hly)
  have ht5 : v.leOrd M ((E.baseChange E.FunctionField).a₃ * yK E) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hly)
  have ht6 : v.leOrd M (((E.baseChange E.FunctionField).a₁ ^ 2 +
      2 * (E.baseChange E.FunctionField).a₂) * xK E ^ q * xK E) := by
    have hc : v.leOrd 0 ((E.baseChange E.FunctionField).a₁ ^ 2 +
        2 * (E.baseChange E.FunctionField).a₂) :=
      v.leOrd_add (by simpa using v.leOrd_pow (hbase E.a₁) 2)
        (by simpa using v.leOrd_mul (v.leOrd_natCast 2) (hbase E.a₂))
    exact v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul hc hlxq) hlx)
  have ht7 : v.leOrd M ((E.baseChange E.FunctionField).a₁ * (E.baseChange E.FunctionField).a₃ *
      (xK E ^ q + xK E)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) (hbase E.a₃)) hsumx)
  have ht8 : v.leOrd M ((E.baseChange E.FunctionField).a₄ * (xK E ^ q + xK E)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₄) hsumx)
  have ht9 : v.leOrd M ((E.baseChange E.FunctionField).a₃ ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_pow (hbase E.a₃) 2)
  have ht10 : v.leOrd M (2 * (E.baseChange E.FunctionField).a₆) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_natCast 2) (hbase E.a₆))
  have ht11 : v.leOrd M (xK E ^ q * xK E ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_mul hlxq (v.leOrd_pow hlx 2))
  have htail := v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add
    (v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add ht1 ht2) ht3) ht4) ht5)
    ht6) ht7) ht8) ht9) ht10) ht11
  have hnum_ord := v.ord_add_eq_of_leOrd hlead_ne (v.leOrd_of_le (by omega) htail)
  rw [← hnum_eq] at hnum_ord
  have hxM_ne : xMinus ≠ 0 := right_ne_zero_of_mul hnum_ord.1
  have hmul_ord := v.ord_mul (pow_ne_zero 2 hne) hxM_ne
  rw [hnum_ord.2, hden_ord, hlead_ord] at hmul_ord
  unfold ValOrd.pole
  rw [if_neg hxM_ne]
  omega

private lemma valFin_pole_xMinus {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] [DecidableEq E.FunctionField]
    {q : ℕ} (hq : 2 ≤ q)
    (hsub_q : ∀ x y : E.CoordinateRing, (x - y) ^ q = x ^ q - y ^ q)
    (hEq_frob : ∀ {x₀ y₀ : Ω}, E.Equation x₀ y₀ → E.Equation (x₀ ^ q) (y₀ ^ q))
    (v : HeightOneSpectrum E.CoordinateRing) {x₀ y₀ : Ω}
    (hns : E.Nonsingular x₀ y₀) (hv : v.asIdeal = CoordinateRing.XYIdeal E x₀ (C y₀)) :
    (valFin E v).pole ((E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))) =
      if (x₀ ^ q = x₀ ∧ y₀ ^ q = y₀) then 2 else 0 := by
  have : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  set D_R : E.CoordinateRing := xR E ^ q - xR E
  set N_R : E.CoordinateRing := yR E ^ q + yR E + algebraMap Ω E.CoordinateRing E.a₁ * xR E +
      algebraMap Ω E.CoordinateRing E.a₃
  set D_K : E.FunctionField := algebraMap E.CoordinateRing E.FunctionField D_R
  set N_K : E.FunctionField := algebraMap E.CoordinateRing E.FunctionField N_R
  have hDK_eq : D_K = xK E ^ q - xK E := by
    simp only [D_K, D_R, xK, map_sub, map_pow]
  have hNK_eq : N_K = yK E ^ q - (E.baseChange E.FunctionField).negY (xK E) (yK E) := by
    unfold Affine.negY
    simp only [N_K, N_R, xK, yK, map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    change yK E ^ q + yK E + (E.baseChange E.FunctionField).a₁ * xK E +
        (E.baseChange E.FunctionField).a₃ =
      yK E ^ q - (-yK E - (E.baseChange E.FunctionField).a₁ * xK E -
        (E.baseChange E.FunctionField).a₃)
    ring
  have hDK_ne : D_K ≠ 0 := by rw [hDK_eq]; exact sub_ne_zero.mpr hxq_ne
  set L : E.FunctionField := N_K / D_K
  have hxMinus_eq : xMinus = L ^ 2 + (E.baseChange E.FunctionField).a₁ * L -
      (E.baseChange E.FunctionField).a₂ - xK E ^ q - xK E := by
    unfold xMinus Affine.addX
    rw [Affine.slope_of_X_ne hxq_ne, ← hDK_eq, ← hNK_eq]
  have hpole_of_le0 : (valFin E v).leOrd 0 L → (valFin E v).pole xMinus = 0 := by
    intro hL
    have hle : (valFin E v).leOrd 0 xMinus := by
      rw [hxMinus_eq]
      have h1 : (valFin E v).leOrd 0 (L ^ 2) := by simpa using (valFin E v).leOrd_pow hL 2
      have h2 : (valFin E v).leOrd 0 ((E.baseChange E.FunctionField).a₁ * L) := by
        simpa using (valFin E v).leOrd_mul ((valFin E v).leOrd_base E.a₁) hL
      have h3 : (valFin E v).leOrd 0 (E.baseChange E.FunctionField).a₂ :=
        (valFin E v).leOrd_base E.a₂
      have h4 : (valFin E v).leOrd 0 (xK E ^ q) := by
        have : xK E ^ q = algebraMap E.CoordinateRing E.FunctionField (xR E ^ q) := by
          unfold xK; rw [map_pow]
        rw [this]; exact leOrd_fin_algebraMap E v _
      have h5 : (valFin E v).leOrd 0 (xK E) := leOrd_fin_algebraMap E v (xR E)
      exact (valFin E v).leOrd_sub ((valFin E v).leOrd_sub
        ((valFin E v).leOrd_sub ((valFin E v).leOrd_add h1 h2) h3) h4) h5
    exact le_antisymm ((valFin E v).pole_le_of_leOrd le_rfl (by simpa using hle))
      ((valFin E v).pole_nonneg xMinus)
  have hpole_of_neg1 : L ≠ 0 → (valFin E v).ord L = -1 → (valFin E v).pole xMinus = 2 := by
    intro hL0 hL_ord
    have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL0
    have hL2_ord : (valFin E v).ord (L ^ 2) = -2 := by
      rw [(valFin E v).ord_pow hL0 2, hL_ord]; norm_num
    have hrest : (valFin E v).leOrd (-1) ((E.baseChange E.FunctionField).a₁ * L -
        (E.baseChange E.FunctionField).a₂ - xK E ^ q - xK E) := by
      have hL : (valFin E v).leOrd (-1) L := Or.inr (by omega)
      have h2 : (valFin E v).leOrd (-1) ((E.baseChange E.FunctionField).a₁ * L) := by
        simpa using (valFin E v).leOrd_mul ((valFin E v).leOrd_base E.a₁) hL
      have h3 : (valFin E v).leOrd (-1) (E.baseChange E.FunctionField).a₂ :=
        (valFin E v).leOrd_of_le (by omega) ((valFin E v).leOrd_base E.a₂)
      have h4 : (valFin E v).leOrd (-1) (xK E ^ q) := by
        have : xK E ^ q = algebraMap E.CoordinateRing E.FunctionField (xR E ^ q) := by
          unfold xK; rw [map_pow]
        rw [this]; exact (valFin E v).leOrd_of_le (by omega) (leOrd_fin_algebraMap E v _)
      have h5 : (valFin E v).leOrd (-1) (xK E) :=
        (valFin E v).leOrd_of_le (by omega) (leOrd_fin_algebraMap E v (xR E))
      exact (valFin E v).leOrd_sub ((valFin E v).leOrd_sub ((valFin E v).leOrd_sub h2 h3) h4) h5
    have hsum : xMinus = L ^ 2 + ((E.baseChange E.FunctionField).a₁ * L -
        (E.baseChange E.FunctionField).a₂ - xK E ^ q - xK E) := by
      rw [hxMinus_eq]; ring
    have hord := (valFin E v).ord_add_eq_of_leOrd hL2_ne ((valFin E v).leOrd_of_le (by omega) hrest)
    rw [← hsum] at hord
    unfold ValOrd.pole
    rw [if_neg hord.1, hord.2, hL2_ord]
    omega
  have hord_eq_zero_of_eval_ne : ∀ f : E.CoordinateRing, evalPoint E hns.1 f ≠ 0 →
      f ≠ 0 ∧ (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField f) = 0 := by
    intro f hne
    have hnot : f ∉ v.asIdeal := by
      rw [hv, ← ker_evalPoint E hns.1, RingHom.mem_ker]; exact hne
    have hf0 : f ≠ 0 := fun h0 ↦ hnot (h0 ▸ Ideal.zero_mem _)
    refine ⟨hf0, ?_⟩
    change ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) = 0
    unfold ordFin
    rw [if_neg (map_ne_zero_K E hf0), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot]
    simp
  have hleOrd1_of_eval_eq : ∀ f : E.CoordinateRing, evalPoint E hns.1 f = 0 →
      (valFin E v).leOrd 1 (algebraMap E.CoordinateRing E.FunctionField f) := by
    intro f heq
    by_cases hf0 : f = 0
    · left; simp [hf0]
    · right
      have hmem : f ∈ v.asIdeal := by
        rw [hv, ← ker_evalPoint E hns.1, RingHom.mem_ker]; exact heq
      change 1 ≤ ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)
      rw [ordFin_algebraMap E v hf0]
      have hdvd : v.asIdeal ^ 1 ∣ Ideal.span {f} := by
        rw [pow_one, Ideal.dvd_iff_le]
        exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem
      have hge := (FiniteMultiplicity.of_prime_left v.prime
        (mt Ideal.span_singleton_eq_bot.mp hf0)).le_multiplicity_of_pow_dvd hdvd
      exact_mod_cast hge
  have hD_expand : D_R = CoordinateRing.XClass E x₀ ^ q - CoordinateRing.XClass E x₀ +
      algebraMap Ω E.CoordinateRing (x₀ ^ q - x₀) := by
    have hx := xR_sub_base E x₀
    have h1 : CoordinateRing.XClass E x₀ ^ q =
        xR E ^ q - algebraMap Ω E.CoordinateRing (x₀ ^ q) := by
      rw [← hx, hsub_q (xR E) (algebraMap Ω E.CoordinateRing x₀), map_pow]
    rw [h1, ← hx, map_sub]; ring
  by_cases hx0 : x₀ ^ q = x₀
  · have hD_simp : D_R = CoordinateRing.XClass E x₀ ^ q - CoordinateRing.XClass E x₀ := by
      rw [hD_expand, hx0, sub_self, map_zero, add_zero]
    have hDK_simp : D_K =
        algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q -
        algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) := by
      unfold D_K; rw [hD_simp, map_sub, map_pow]
    by_cases hy0 : y₀ ^ q = y₀
    · rw [if_pos ⟨hx0, hy0⟩]
      by_cases hneg : y₀ = E.negY x₀ y₀
      · obtain ⟨hY1, hX2⟩ := ordFin_YClass_and_XClass_of_eq_negY E v hns hv hneg
        have hXK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ≠ 0 :=
          map_ne_zero_K E (CoordinateRing.XClass_ne_zero x₀)
        have hYK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ≠ 0 :=
          map_ne_zero_K E (CoordinateRing.YClass_ne_zero (C y₀))
        have hD_ord : (valFin E v).ord D_K = 2 := by
          have h1 : D_K = -algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) +
              algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q := by
            rw [hDK_simp]; ring
          rw [h1]
          have hlt : (valFin E v).ord (-algebraMap E.CoordinateRing E.FunctionField
              (CoordinateRing.XClass E x₀)) <
              (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField
                (CoordinateRing.XClass E x₀) ^ q) := by
            rw [(valFin E v).ord_neg, (valFin E v).ord_pow hXK_ne q]
            change ordFin E v _ < q * ordFin E v _
            rw [hX2]; omega
          have h := (valFin E v).ord_add_eq_left (neg_ne_zero.mpr hXK_ne) (pow_ne_zero q hXK_ne) hlt
          rw [h.2, (valFin E v).ord_neg]; exact hX2
        have hN_expand : N_R = CoordinateRing.YClass E (C y₀) +
            (CoordinateRing.YClass E (C y₀) ^ q +
              algebraMap Ω E.CoordinateRing E.a₁ * CoordinateRing.XClass E x₀) := by
          have hx := xR_sub_base E x₀
          have hy := yR_sub_base E y₀
          have hyq : CoordinateRing.YClass E (C y₀) ^ q =
              yR E ^ q - algebraMap Ω E.CoordinateRing (y₀ ^ q) := by
            rw [← hy, hsub_q (yR E) (algebraMap Ω E.CoordinateRing y₀), map_pow]
          have h2y : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
            unfold Affine.negY at hneg; linear_combination hneg
          have h2yR : algebraMap Ω E.CoordinateRing (2 * y₀ + E.a₁ * x₀ + E.a₃) = 0 := by
            rw [h2y, map_zero]
          simp only [map_add, map_mul, map_ofNat] at h2yR
          rw [hyq, hy0, ← hy, ← hx]
          unfold N_R
          linear_combination h2yR
        have hNK_expand : N_K =
            algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) +
            (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ^ q +
              (E.baseChange E.FunctionField).a₁ *
                algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) := by
          unfold N_K
          rw [hN_expand, map_add, map_add, map_pow, map_mul, ← IsScalarTower.algebraMap_apply]
          rfl
        have hN_tail : (valFin E v).leOrd 2
            (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ^ q +
              (E.baseChange E.FunctionField).a₁ *
                algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) := by
          have t1 : (valFin E v).leOrd 2
              (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ^ q) := by
            right; rw [(valFin E v).ord_pow hYK_ne q]; change 2 ≤ q * ordFin E v _
            rw [hY1]; omega
          have t2 : (valFin E v).leOrd 2 ((E.baseChange E.FunctionField).a₁ *
              algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) := by
            have hX_le : (valFin E v).leOrd 2
                (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) :=
              Or.inr (by change 2 ≤ ordFin E v _; rw [hX2])
            simpa using (valFin E v).leOrd_mul ((valFin E v).leOrd_base E.a₁) hX_le
          exact (valFin E v).leOrd_add t1 t2
        have hN_ord := (valFin E v).ord_add_eq_of_leOrd hYK_ne
          (by change (valFin E v).leOrd (ordFin E v _ + 1) _; rw [hY1]; exact hN_tail)
        rw [← hNK_expand] at hN_ord
        have hL_ne : L ≠ 0 := div_ne_zero hN_ord.1 hDK_ne
        have hL_ord : (valFin E v).ord L = -1 := by
          rw [(valFin E v).ord_div hN_ord.1 hDK_ne, hN_ord.2, hD_ord]
          change ordFin E v _ - 2 = -1
          rw [hY1]; norm_num
        exact hpole_of_neg1 hL_ne hL_ord
      · have hX1 := ordFin_XClass_of_ne_negY E v hns hv hneg
        have hXK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ≠ 0 :=
          map_ne_zero_K E (CoordinateRing.XClass_ne_zero x₀)
        have hD_ord : (valFin E v).ord D_K = 1 := by
          have h1 : D_K = -algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) +
              algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q := by
            rw [hDK_simp]; ring
          rw [h1]
          have hlt : (valFin E v).ord (-algebraMap E.CoordinateRing E.FunctionField
              (CoordinateRing.XClass E x₀)) <
              (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField
                (CoordinateRing.XClass E x₀) ^ q) := by
            rw [(valFin E v).ord_neg, (valFin E v).ord_pow hXK_ne q]
            change ordFin E v _ < q * ordFin E v _
            rw [hX1]; omega
          have h := (valFin E v).ord_add_eq_left (neg_ne_zero.mpr hXK_ne) (pow_ne_zero q hXK_ne) hlt
          rw [h.2, (valFin E v).ord_neg]; exact hX1
        have hev_N : evalPoint E hns.1 N_R ≠ 0 := by
          unfold N_R
          rw [map_add, map_add, map_add, map_pow, map_mul,
            AlgHom.commutes, AlgHom.commutes]
          change evalPoint E hns.1 (yR E) ^ q + evalPoint E hns.1 (yR E) +
            E.a₁ * evalPoint E hns.1 (xR E) + E.a₃ ≠ 0
          unfold xR yR
          rw [evalPoint_X, evalPoint_Y, hy0]
          intro h0
          apply hneg
          unfold Affine.negY; linear_combination h0
        obtain ⟨hNR0, hN_ord⟩ := hord_eq_zero_of_eval_ne N_R hev_N
        have hNK0 : N_K ≠ 0 := map_ne_zero_K E hNR0
        have hL_ne : L ≠ 0 := div_ne_zero hNK0 hDK_ne
        have hL_ord : (valFin E v).ord L = -1 := by
          rw [(valFin E v).ord_div hNK0 hDK_ne, hN_ord, hD_ord]; norm_num
        exact hpole_of_neg1 hL_ne hL_ord
    · rw [if_neg (fun h ↦ hy0 h.2)]
      have heq_frob : E.Equation x₀ (y₀ ^ q) := by
        have := hEq_frob hns.1; rwa [hx0] at this
      have hfac : (y₀ ^ q - y₀) * (y₀ ^ q - E.negY x₀ y₀) = 0 := by
        have h1 := (Affine.equation_iff x₀ (y₀ ^ q)).mp heq_frob
        have h2 := (Affine.equation_iff x₀ y₀).mp hns.1
        unfold Affine.negY; linear_combination h1 - h2
      have hyq_neg : y₀ ^ q = E.negY x₀ y₀ := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) hy0
        · exact sub_eq_zero.mp h2
      have hneg : y₀ ≠ E.negY x₀ y₀ := fun h ↦ hy0 (hyq_neg.trans h.symm)
      have hX1 := ordFin_XClass_of_ne_negY E v hns hv hneg
      have hXK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ≠ 0 :=
        map_ne_zero_K E (CoordinateRing.XClass_ne_zero x₀)
      have hD_ord : (valFin E v).ord D_K = 1 := by
        have h1 : D_K = -algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) +
            algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q := by
          rw [hDK_simp]; ring
        rw [h1]
        have hlt : (valFin E v).ord (-algebraMap E.CoordinateRing E.FunctionField
            (CoordinateRing.XClass E x₀)) <
            (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField
              (CoordinateRing.XClass E x₀) ^ q) := by
          rw [(valFin E v).ord_neg, (valFin E v).ord_pow hXK_ne q]
          change ordFin E v _ < q * ordFin E v _
          rw [hX1]; omega
        have h := (valFin E v).ord_add_eq_left (neg_ne_zero.mpr hXK_ne) (pow_ne_zero q hXK_ne) hlt
        rw [h.2, (valFin E v).ord_neg]; exact hX1
      have hev_N : evalPoint E hns.1 N_R = 0 := by
        unfold N_R
        rw [map_add, map_add, map_add, map_pow, map_mul,
          AlgHom.commutes, AlgHom.commutes]
        change evalPoint E hns.1 (yR E) ^ q + evalPoint E hns.1 (yR E) +
          E.a₁ * evalPoint E hns.1 (xR E) + E.a₃ = 0
        unfold xR yR
        rw [evalPoint_X, evalPoint_Y, hyq_neg]
        unfold Affine.negY; ring
      have hN_le1 : (valFin E v).leOrd 1 N_K := hleOrd1_of_eval_eq N_R hev_N
      have hL_le0 : (valFin E v).leOrd 0 L :=
        (valFin E v).leOrd_div_of_mul hDK_ne (by unfold L; rw [mul_div_cancel₀ _ hDK_ne])
          (by simpa [hD_ord] using hN_le1)
      exact hpole_of_le0 hL_le0
  · rw [if_neg (fun h ↦ hx0 h.1)]
    have hev_D : evalPoint E hns.1 D_R ≠ 0 := by
      unfold D_R
      rw [map_sub, map_pow]
      change evalPoint E hns.1 (xR E) ^ q - evalPoint E hns.1 (xR E) ≠ 0
      unfold xR
      rw [evalPoint_X]
      exact sub_ne_zero.mpr hx0
    obtain ⟨_, hD_ord⟩ := hord_eq_zero_of_eval_ne D_R hev_D
    have hD_ord' : (valFin E v).ord D_K = 0 := hD_ord
    have hN_le0 : (valFin E v).leOrd 0 N_K := leOrd_fin_algebraMap E v N_R
    have hL_le0 : (valFin E v).leOrd 0 L :=
      (valFin E v).leOrd_div_of_mul hDK_ne (by unfold L; rw [mul_div_cancel₀ _ hDK_ne])
        (by simpa [hD_ord'] using hN_le0)
    exact hpole_of_le0 hL_le0

theorem hasse_theorem (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  let Ω := AlgebraicClosure F
  let E : WeierstrassCurve.Affine Ω := (W.baseChange Ω).toAffine
  have hE_Δ : E.Δ = algebraMap F Ω W.Δ := by
    change (W.baseChange Ω).Δ = algebraMap F Ω W.Δ
    unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rfl
  have : E.IsElliptic := ⟨by rw [hE_Δ]; exact W.isUnit_Δ.map (algebraMap F Ω)⟩
  set p := ringChar F
  have : CharP F p := ringChar.charP F
  obtain ⟨n, hp_prime, hcard_eq⟩ := FiniteField.card F p
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  set q : ℕ := Fintype.card F
  have hq_nat : Nat.card F = q := Nat.card_eq_fintype_card
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hadd_q : ∀ {R : Type} [CommRing R] [CharP R p] (x y : R), (x + y) ^ q = x ^ q + y ^ q := by
    intro R _ _ x y; rw [hcard_eq]; exact add_pow_char_pow x y p n
  have hsub_q : ∀ x y : E.CoordinateRing, (x - y) ^ q = x ^ q - y ^ q := by
    intro x y; rw [hcard_eq]; exact sub_pow_prime_pow n x y
  have hcoeff_Ω : ∀ c : F, (algebraMap F Ω c) ^ q = algebraMap F Ω c := fun c ↦ by
    rw [← map_pow, FiniteField.pow_card]
  have ha1_q : E.a₁ ^ q = E.a₁ := hcoeff_Ω W.a₁
  have ha2_q : E.a₂ ^ q = E.a₂ := hcoeff_Ω W.a₂
  have ha3_q : E.a₃ ^ q = E.a₃ := hcoeff_Ω W.a₃
  have ha4_q : E.a₄ ^ q = E.a₄ := hcoeff_Ω W.a₄
  have ha6_q : E.a₆ ^ q = E.a₆ := hcoeff_Ω W.a₆
  have hEq_frob_Ω : ∀ {x₀ y₀ : Ω}, E.Equation x₀ y₀ → E.Equation (x₀ ^ q) (y₀ ^ q) := by
    intro x₀ y₀ h
    rw [Affine.equation_iff] at h ⊢
    have hq' := congrArg (· ^ q) h
    simp only [hadd_q, mul_pow, ha1_q, ha2_q, ha3_q, ha4_q, ha6_q] at hq'
    have hpow2 : ∀ u : Ω, (u ^ 2) ^ q = (u ^ q) ^ 2 := fun u ↦ by rw [← pow_mul, mul_comm 2 q, pow_mul]
    have hpow3 : ∀ u : Ω, (u ^ 3) ^ q = (u ^ q) ^ 3 := fun u ↦ by rw [← pow_mul, mul_comm 3 q, pow_mul]
    rwa [hpow2, hpow2, hpow3] at hq'
  have hQ_eq : (E.baseChange E.FunctionField).Equation (xK E ^ q) (yK E ^ q) := by
    rw [Affine.equation_iff]
    have h := (Affine.equation_iff (xK E) (yK E)).mp (generic_equation_K E)
    have hq' := congrArg (· ^ q) h
    have hK_a : ∀ c : Ω, c ^ q = c → (algebraMap Ω E.FunctionField c) ^ q =
        algebraMap Ω E.FunctionField c := fun c hc ↦ by rw [← map_pow, hc]
    have ha1K : (E.baseChange E.FunctionField).a₁ ^ q = (E.baseChange E.FunctionField).a₁ :=
      hK_a E.a₁ ha1_q
    have ha2K : (E.baseChange E.FunctionField).a₂ ^ q = (E.baseChange E.FunctionField).a₂ :=
      hK_a E.a₂ ha2_q
    have ha3K : (E.baseChange E.FunctionField).a₃ ^ q = (E.baseChange E.FunctionField).a₃ :=
      hK_a E.a₃ ha3_q
    have ha4K : (E.baseChange E.FunctionField).a₄ ^ q = (E.baseChange E.FunctionField).a₄ :=
      hK_a E.a₄ ha4_q
    have ha6K : (E.baseChange E.FunctionField).a₆ ^ q = (E.baseChange E.FunctionField).a₆ :=
      hK_a E.a₆ ha6_q
    simp only [hadd_q, mul_pow, ha1K, ha2K, ha3K, ha4K, ha6K] at hq'
    have hpow2 : ∀ u : E.FunctionField, (u ^ 2) ^ q = (u ^ q) ^ 2 := fun u ↦ by
      rw [← pow_mul, mul_comm 2 q, pow_mul]
    have hpow3 : ∀ u : E.FunctionField, (u ^ 3) ^ q = (u ^ q) ^ 3 := fun u ↦ by
      rw [← pow_mul, mul_comm 3 q, pow_mul]
    rwa [hpow2, hpow2, hpow3] at hq'
  have hQ_ns : (E.baseChange E.FunctionField).Nonsingular (xK E ^ q) (yK E ^ q) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero (ord_baseChange_Δ E (valInf E)).1).mp hQ_eq
  let P : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
  let Q : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ q) (yK E ^ q) hQ_ns
  have hP_ht : ptH E P = 2 := by
    have h := ptH_generic_pow E 1 le_rfl (by simpa only [pow_one] using generic_nonsingular_K E)
    simpa only [pow_one, mul_one] using h
  have hQ_ht : ptH E Q = 2 * q :=
    ptH_generic_pow E q (by omega) hQ_ns
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  have hQP_htInt : ptHInt E (Q - P) = poleDeg E xMinus := by
    change ptHInt E (Q + -P) = poleDeg E xMinus
    dsimp only [Q, P]
    rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hxq_ne]
    rfl
  have hinf_xMinus : (valInf E).pole xMinus = 2 :=
    valInf_pole_xMinus E hq_ge hQ_eq
  have hFin_pt : Finite W.toAffine.Point := by
    let f : W.toAffine.Point → Option (F × F)
      | .zero => none
      | .some x y _ => some (x, y)
    have hf : Function.Injective f := by
      intro P₁ P₂ h
      cases P₁ with
      | zero => cases P₂ with | zero => rfl | some _ _ _ => simp [f] at h
      | some x₁ y₁ h₁ =>
        cases P₂ with
        | zero => simp [f] at h
        | some x₂ y₂ h₂ =>
          simp only [f, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
    exact Finite.of_injective f hf
  letI : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let embedPt : {P : W.toAffine.Point // P ≠ 0} → HeightOneSpectrum E.CoordinateRing := fun P ↦
    match hP : P.1 with
    | .zero => absurd hP P.2
    | .some x y h =>
      have hEqΩ : E.Equation (algebraMap F Ω x) (algebraMap F Ω y) := by
        rw [Affine.equation_iff]
        have h1 := congrArg (algebraMap F Ω) ((Affine.equation_iff x y).mp h.1)
        simp only [map_add, map_mul, map_pow] at h1
        exact h1
      { asIdeal := CoordinateRing.XYIdeal E (algebraMap F Ω x) (C (algebraMap F Ω y))
        isPrime := (XYIdeal_isMaximal E hEqΩ).isPrime
        ne_bot := fun hbot ↦ by
          have hmem : CoordinateRing.XClass E (algebraMap F Ω x) ∈ (⊥ : Ideal E.CoordinateRing) := by
            rw [← hbot]; exact Ideal.subset_span (Set.mem_insert _ _)
          exact CoordinateRing.XClass_ne_zero (algebraMap F Ω x) (Ideal.mem_bot.mp hmem) }
  have hembed_inj : Function.Injective embedPt := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
    cases P₁ with
    | zero => exact absurd rfl hP₁
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => exact absurd rfl hP₂
      | some x₂ y₂ h₂ =>
        have hEqΩ1 : E.Equation (algebraMap F Ω x₁) (algebraMap F Ω y₁) := by
          rw [Affine.equation_iff]
          have h := congrArg (algebraMap F Ω) ((Affine.equation_iff x₁ y₁).mp h₁.1)
          simp only [map_add, map_mul, map_pow] at h; exact h
        have hEqΩ2 : E.Equation (algebraMap F Ω x₂) (algebraMap F Ω y₂) := by
          rw [Affine.equation_iff]
          have h := congrArg (algebraMap F Ω) ((Affine.equation_iff x₂ y₂).mp h₂.1)
          simp only [map_add, map_mul, map_pow] at h; exact h
        have hideal : CoordinateRing.XYIdeal E (algebraMap F Ω x₁) (C (algebraMap F Ω y₁)) =
            CoordinateRing.XYIdeal E (algebraMap F Ω x₂) (C (algebraMap F Ω y₂)) :=
          congrArg HeightOneSpectrum.asIdeal heq
        obtain ⟨hx, hy⟩ := XYIdeal_injective E hEqΩ1 hEqΩ2 hideal
        have hx' : x₁ = x₂ := (algebraMap F Ω).injective hx
        have hy' : y₁ = y₂ := (algebraMap F Ω).injective hy
        subst hx'; subst hy'; rfl
  let S_fix : Finset (HeightOneSpectrum E.CoordinateRing) := Finset.univ.image embedPt
  have hval_S_fix : ∀ v : HeightOneSpectrum E.CoordinateRing,
      (valFin E v).pole xMinus = if v ∈ S_fix then 2 else 0 := by
    intro v
    have : v.asIdeal.IsPrime := v.isPrime
    obtain ⟨x₀, y₀, hns, hv⟩ := prime_ideal_eq_XYIdeal E v.asIdeal v.ne_bot
    rw [valFin_pole_xMinus E hq_ge hsub_q hEq_frob_Ω v hns hv]
    have hiff : (x₀ ^ q = x₀ ∧ y₀ ^ q = y₀) ↔ v ∈ S_fix := by
      constructor
      · rintro ⟨hx0, hy0⟩
        obtain ⟨x, rfl⟩ := (mem_range_iff_pow_card_eq F x₀).mp hx0
        obtain ⟨y, rfl⟩ := (mem_range_iff_pow_card_eq F y₀).mp hy0
        have hEqF : W.toAffine.Equation x y := by
          rw [Affine.equation_iff]
          apply (algebraMap F Ω).injective
          have h := (Affine.equation_iff (algebraMap F Ω x) (algebraMap F Ω y)).mp hns.1
          simp only [map_add, map_mul, map_pow]
          exact h
        have hnsF : W.toAffine.Nonsingular x y :=
          (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEqF
        have hne0 : Affine.Point.some x y hnsF ≠ (0 : W.toAffine.Point) := by
          intro h0; cases h0
        refine Finset.mem_image.mpr ⟨⟨Affine.Point.some x y hnsF, hne0⟩, Finset.mem_univ _, ?_⟩
        ext : 1
        exact hv.symm
      · intro hmem
        obtain ⟨⟨P', hP'⟩, _, hv_eq⟩ := Finset.mem_image.mp hmem
        cases P' with
        | zero => exact absurd rfl hP'
        | some x y h =>
          have hEqΩ : E.Equation (algebraMap F Ω x) (algebraMap F Ω y) := by
            rw [Affine.equation_iff]
            have h1 := congrArg (algebraMap F Ω) ((Affine.equation_iff x y).mp h.1)
            simp only [map_add, map_mul, map_pow] at h1; exact h1
          have hideal : CoordinateRing.XYIdeal E (algebraMap F Ω x) (C (algebraMap F Ω y)) =
              CoordinateRing.XYIdeal E x₀ (C y₀) := by
            rw [← hv]; exact congrArg HeightOneSpectrum.asIdeal hv_eq
          obtain ⟨rfl, rfl⟩ := XYIdeal_injective E hEqΩ hns.1 hideal
          exact ⟨hcoeff_Ω x, hcoeff_Ω y⟩
    by_cases h : x₀ ^ q = x₀ ∧ y₀ ^ q = y₀
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hsum_fin : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole xMinus) =
      2 * (S_fix.card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (fun v hv ↦ by
      simp only [Function.mem_support, ne_eq, hval_S_fix v] at hv
      by_contra hnot
      have hnot' : v ∉ S_fix := hnot
      rw [if_neg hnot'] at hv
      exact hv rfl)]
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hval_S_fix v, if_pos hv]]
    simp only [Finset.sum_const, smul_eq_mul]
    ring
  have hcard_pts : S_fix.card + 1 = Nat.card W.toAffine.Point := by
    have h1 : S_fix.card = Fintype.card {P : W.toAffine.Point // P ≠ 0} := by
      rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ]
    have eOpt : W.toAffine.Point ≃ Option {P : W.toAffine.Point // P ≠ 0} :=
      { toFun := fun P ↦ if h : P = 0 then none else some ⟨P, h⟩
        invFun := fun o ↦ match o with | none => 0 | some P => P.1
        left_inv := fun P ↦ by by_cases h : P = 0 <;> simp [h]
        right_inv := fun o ↦ by cases o with | none => simp | some P => simp [P.2] }
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_congr eOpt, Fintype.card_option]
  have hQP_ht : ptH E (Q - P) = 2 * Nat.card W.toAffine.Point := by
    have hcoe := ptH_coe E (Q - P)
    rw [hQP_htInt] at hcoe
    unfold poleDeg at hcoe
    rw [hsum_fin, hinf_xMinus] at hcoe
    have hcard_z : (S_fix.card : ℤ) + 1 = (Nat.card W.toAffine.Point : ℤ) := by
      exact_mod_cast hcard_pts
    have h2 : (ptH E (Q - P) : ℤ) = 2 * (Nat.card W.toAffine.Point : ℤ) := by omega
    exact_mod_cast h2
  have h0 : ptH E 0 = 0 := by unfold ptH; rw [ptHInt_zero]; rfl
  have hneg : ∀ R : (E.baseChange E.FunctionField).Point, ptH E (-R) = ptH E R := fun R ↦ by
    unfold ptH; rw [ptHInt_neg]
  rw [hq_nat]
  exact hasse_of_quad_form (ptH E) h0 hneg (ptH_parallelogram E) P Q q
    (Nat.card W.toAffine.Point) hP_ht hQ_ht hQP_ht

end FiniteFieldFrobenius

end HasseProof

end

end HasseTheorem

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  HasseTheorem.hasse_theorem
