import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3
import Mathlib

/-! Level-3 moduli parametrization and `Ψ₃` quadratic factorization for short Weierstrass curves over `ℚ`. -/

namespace Level3Moduli

open WeierstrassCurve Polynomial

/- ### Part 1: Finite `GL₂(𝔽₃)` Orbit Dichotomy (Decidable) -/

abbrev Mat3 := Matrix (Fin 2) (Fin 2) (ZMod 3)

def lineVec : Fin 4 → (Fin 2 → ZMod 3)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]

def vecToLine (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 0 = 0 then 1
  else if v 1 = 0 then 0
  else if v 0 = v 1 then 2
  else 3

def actLine (g : Mat3) (i : Fin 4) : Fin 4 :=
  vecToLine (g.mulVec (lineVec i))

def permSign4 (f : Fin 4 → Fin 4) : ℤ :=
  (if f 0 < f 1 then 1 else -1) *
  (if f 0 < f 2 then 1 else -1) *
  (if f 0 < f 3 then 1 else -1) *
  (if f 1 < f 2 then 1 else -1) *
  (if f 1 < f 3 then 1 else -1) *
  (if f 2 < f 3 then 1 else -1)

private lemma vecToLine_spec (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
    v = lineVec (vecToLine v) ∨ v = -(lineVec (vecToLine v)) := by
  have : ∀ a b : ZMod 3, ¬ (a = 0 ∧ b = 0) →
      (![a, b] = lineVec (vecToLine ![a, b]) ∨ ![a, b] = -(lineVec (vecToLine ![a, b]))) := by
    decide
  have hne : ¬ (v 0 = 0 ∧ v 1 = 0) := by
    intro ⟨h0, h1⟩; apply hv; ext i; fin_cases i <;> assumption
  have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv_eq]
  exact this (v 0) (v 1) hne

private lemma vecToLine_lineVec (i : Fin 4) : vecToLine (lineVec i) = i := by
  fin_cases i <;> decide

private lemma vecToLine_neg (v : Fin 2 → ZMod 3) : vecToLine (-v) = vecToLine v := by
  have : ∀ a b : ZMod 3, vecToLine (-(![a, b] : Fin 2 → ZMod 3)) = vecToLine ![a, b] := by decide
  have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv_eq]
  exact this (v 0) (v 1)

private lemma actLine_mul (g₁ g₂ : Mat3) (hg₂ : g₂.det ≠ 0) (i : Fin 4) :
    actLine (g₁ * g₂) i = actLine g₁ (actLine g₂ i) := by
  unfold actLine
  rw [← Matrix.mulVec_mulVec]
  have hv_ne : g₂.mulVec (lineVec i) ≠ 0 := by
    have hne_l : lineVec i ≠ 0 := by fin_cases i <;> decide
    intro h0
    have h1 : g₂.adjugate.mulVec (g₂.mulVec (lineVec i)) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact hne_l ((smul_eq_zero.mp h1).resolve_left hg₂)
  rcases vecToLine_spec (g₂.mulVec (lineVec i)) hv_ne with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [Matrix.mulVec_neg, vecToLine_neg]

private lemma actLine_one (i : Fin 4) : actLine 1 i = i := by
  fin_cases i <;> decide

private lemma actLine_neg_one (i : Fin 4) : actLine (-1) i = i := by
  fin_cases i <;> decide

private abbrev M4 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def m4Of (g : Mat3) : M4 := (g 0 0, g 0 1, g 1 0, g 1 1)

private def m4Det (m : M4) : ZMod 3 := m.1 * m.2.2.2 - m.2.1 * m.2.2.1

private def m4Mul (x y : M4) : M4 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def m4Act (m : M4) (i : Fin 4) : Fin 4 :=
  let v := lineVec i
  vecToLine ![m.1 * v 0 + m.2.1 * v 1, m.2.2.1 * v 0 + m.2.2.2 * v 1]

private def allZ3 : List (ZMod 3) := [0, 1, 2]

private def allM4 : List M4 :=
  allZ3.flatMap fun a ↦ allZ3.flatMap fun b ↦ allZ3.flatMap fun c ↦ allZ3.map fun d ↦ (a, b, c, d)

private def slList : List M4 := allM4.filter fun m ↦ decide (m4Det m = 1)

private def invList : List M4 :=
  allM4.filter fun m ↦ decide (m4Det m = 2 ∧ m4Mul m m = (1, 0, 0, 1))

private def ord4List : List M4 :=
  slList.filter fun m ↦ decide (m4Mul m m = (2, 0, 0, 2))

private def nonOrd4List : List M4 :=
  slList.filter fun m ↦ decide (m ≠ (1, 0, 0, 1) ∧ m ≠ (2, 0, 0, 2) ∧ m4Mul m m ≠ (2, 0, 0, 2))

private lemma m4Det_m4Of (g : Mat3) : m4Det (m4Of g) = g.det := by
  simp [m4Det, m4Of, Matrix.det_fin_two]

private lemma m4Of_mul (g h : Mat3) : m4Of (g * h) = m4Mul (m4Of g) (m4Of h) := by
  simp [m4Of, m4Mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m4Of_one : m4Of 1 = (1, 0, 0, 1) := by decide

private lemma m4Of_neg_one : m4Of (-1) = (2, 0, 0, 2) := by decide

private lemma m4Of_inj {g h : Mat3} (heq : m4Of g = m4Of h) : g = h := by
  have h1 : g 0 0 = h 0 0 := congrArg Prod.fst heq
  have h2 : g 0 1 = h 0 1 := congrArg (fun x ↦ x.2.1) heq
  have h3 : g 1 0 = h 1 0 := congrArg (fun x ↦ x.2.2.1) heq
  have h4 : g 1 1 = h 1 1 := congrArg (fun x ↦ x.2.2.2) heq
  ext r k; fin_cases r <;> fin_cases k <;> assumption

private lemma m4Act_m4Of (g : Mat3) (i : Fin 4) : m4Act (m4Of g) i = actLine g i := by
  unfold m4Act actLine m4Of
  dsimp only
  congr 1
  funext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_allM4 (m : M4) : m ∈ allM4 := by
  have h : ∀ a b c d : ZMod 3, (a, b, c, d) ∈ allM4 := by decide
  exact h m.1 m.2.1 m.2.2.1 m.2.2.2

private lemma permSign4_eq_det (g : Mat3) (hg : g.det ≠ 0) :
    (g.det = 1 → permSign4 (actLine g) = 1) ∧
    (g.det = 2 → permSign4 (actLine g) = -1) := by
  have h : allM4.all (fun m ↦
      !decide (m4Det m ≠ 0) ||
      ((!decide (m4Det m = 1) || decide (permSign4 (m4Act m) = 1)) &&
       (!decide (m4Det m = 2) || decide (permSign4 (m4Act m) = -1)))) = true := by
    decide
  have hm := List.all_eq_true.mp h (m4Of g) (mem_allM4 (m4Of g))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, m4Det_m4Of] at hm
  have hact : m4Act (m4Of g) = actLine g := funext (m4Act_m4Of g)
  rw [hact] at hm
  rcases hm with h0 | ⟨h1, h2⟩
  · exact (h0 hg).elim
  · exact ⟨fun hdet ↦ h1.resolve_left (by simp [hdet]),
           fun hdet ↦ h2.resolve_left (by simp [hdet])⟩

private lemma det_eq_one_or_two (g : Mat3) (hg : g.det ≠ 0) : g.det = 1 ∨ g.det = 2 := by
  have : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
  exact this g.det hg

private lemma inv_det2_fix_card (c : Mat3) (hdet : c.det = 2) (hsq : c * c = 1) :
    (Finset.univ.filter fun i : Fin 4 ↦ actLine c i = i).card = 2 := by
  have h : invList.all (fun m ↦
      decide ((Finset.univ.filter fun i : Fin 4 ↦ m4Act m i = i).card = 2)) = true := by
    decide
  have hmem : m4Of c ∈ invList := by
    simp only [invList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of, ← m4Of_mul, ← m4Of_one]
    exact ⟨mem_allM4 _, hdet, congrArg m4Of hsq⟩
  have hm := List.all_eq_true.mp h (m4Of c) hmem
  simp only [decide_eq_true_eq, m4Act_m4Of] at hm
  exact hm

private lemma sl_non_ord4_fixes_unique (h₀ : Mat3)
    (hdet : h₀.det = 1) (hne1 : h₀ ≠ 1) (hnen1 : h₀ ≠ -1) (hnsq : h₀ * h₀ ≠ -1) :
    ∃ i₀ : Fin 4,
      (∀ h : Mat3, h.det = 1 → h₀ * h = h * h₀ → actLine h i₀ = i₀) ∧
      (∀ c : Mat3, c.det = 2 → c * c = 1 → (c * h₀ * c) * h₀ = h₀ * (c * h₀ * c) → actLine c i₀ = i₀) := by
  have hcheck : nonOrd4List.all (fun m₀ ↦
      (List.finRange 4).any fun i₀ ↦
        (slList.all fun h ↦ !decide (m4Mul m₀ h = m4Mul h m₀) || decide (m4Act h i₀ = i₀)) &&
        (invList.all fun c ↦
          !decide (m4Mul (m4Mul (m4Mul c m₀) c) m₀ = m4Mul m₀ (m4Mul (m4Mul c m₀) c)) ||
          decide (m4Act c i₀ = i₀))) = true := by
    decide
  have hmem0 : m4Of h₀ ∈ nonOrd4List := by
    simp only [nonOrd4List, slList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of,
      ← m4Of_mul, ← m4Of_one, ← m4Of_neg_one]
    exact ⟨⟨mem_allM4 _, hdet⟩, fun h ↦ hne1 (m4Of_inj h), fun h ↦ hnen1 (m4Of_inj h),
      fun h ↦ hnsq (m4Of_inj h)⟩
  have hm0 := List.all_eq_true.mp hcheck (m4Of h₀) hmem0
  obtain ⟨i₀, _, hi₀⟩ := List.any_eq_true.mp hm0
  simp only [Bool.and_eq_true] at hi₀
  refine ⟨i₀, ?_, ?_⟩
  · intro h hhdet hhcomm
    have hmem : m4Of h ∈ slList := by
      simp only [slList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of]
      exact ⟨mem_allM4 _, hhdet⟩
    have hh := List.all_eq_true.mp hi₀.1 (m4Of h) hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      ← m4Of_mul, m4Act_m4Of] at hh
    exact hh.resolve_left (by simp [hhcomm])
  · intro c hcdet hcsq hccomm
    have hmem : m4Of c ∈ invList := by
      simp only [invList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of, ← m4Of_mul, ← m4Of_one]
      exact ⟨mem_allM4 _, hcdet, congrArg m4Of hcsq⟩
    have hc := List.all_eq_true.mp hi₀.2 (m4Of c) hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      ← m4Of_mul, m4Act_m4Of] at hc
    exact hc.resolve_left (by simp [hccomm])

private lemma sl_ord4_preserves_fix_c (h₀ c : Mat3)
    (hdet : h₀.det = 1) (hsq : h₀ * h₀ = -1)
    (hcdet : c.det = 2) (hcsq : c * c = 1)
    (hcomm : (c * h₀ * c) * h₀ = h₀ * (c * h₀ * c)) :
    ∀ h : Mat3, h.det = 1 → h₀ * h = h * h₀ →
      ∀ i : Fin 4, actLine c i = i → actLine c (actLine h i) = actLine h i := by
  have hcheck : ord4List.all (fun m₀ ↦
      invList.all fun mc ↦
        !decide (m4Mul (m4Mul (m4Mul mc m₀) mc) m₀ = m4Mul m₀ (m4Mul (m4Mul mc m₀) mc)) ||
        slList.all fun mh ↦
          !decide (m4Mul m₀ mh = m4Mul mh m₀) ||
          (List.finRange 4).all fun i ↦
            !decide (m4Act mc i = i) || decide (m4Act mc (m4Act mh i) = m4Act mh i)) = true := by
    decide
  have hmem0 : m4Of h₀ ∈ ord4List := by
    simp only [ord4List, slList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of,
      ← m4Of_mul, ← m4Of_neg_one]
    exact ⟨⟨mem_allM4 _, hdet⟩, congrArg m4Of hsq⟩
  have hmemc : m4Of c ∈ invList := by
    simp only [invList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of, ← m4Of_mul, ← m4Of_one]
    exact ⟨mem_allM4 _, hcdet, congrArg m4Of hcsq⟩
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck (m4Of h₀) hmem0) (m4Of c) hmemc
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← m4Of_mul] at hc
  have hc' := hc.resolve_left (by simp [hcomm])
  intro h hhdet hhcomm i hi
  have hmemh : m4Of h ∈ slList := by
    simp only [slList, List.mem_filter, decide_eq_true_eq, m4Det_m4Of]
    exact ⟨mem_allM4 _, hhdet⟩
  have hh := List.all_eq_true.mp hc' (m4Of h) hmemh
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← m4Of_mul] at hh
  have hh' := hh.resolve_left (by simp [hhcomm])
  have hi' := List.all_eq_true.mp hh' i (List.mem_finRange i)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    m4Act_m4Of] at hi'
  exact hi'.resolve_left (by simp [hi])

private lemma gl2_f3_stable_pair (G : Set Mat3)
    (hmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G)
    (hdet : ∀ g ∈ G, g.det ≠ 0)
    (hnofix : ∀ i : Fin 4, ∃ g ∈ G, actLine g i ≠ i)
    (hcomm : ∀ a ∈ G, ∀ b ∈ G, a.det = 1 → b.det = 1 → a * b = b * a)
    (hconj : ∃ c ∈ G, c.det = 2 ∧ c * c = 1) :
    ∃ S : Finset (Fin 4), S.card = 2 ∧ ∀ g ∈ G, ∀ i ∈ S, actLine g i ∈ S := by
  obtain ⟨c, hcG, hcdet, hcsq⟩ := hconj
  have hdecomp : ∀ g ∈ G, g.det = 2 → ∃ h ∈ G, h.det = 1 ∧ g = h * c := by
    intro g hgG hgdet
    refine ⟨g * c, hmul g hgG c hcG, ?_, ?_⟩
    · rw [Matrix.det_mul, hgdet, hcdet]; decide
    · rw [Matrix.mul_assoc, hcsq, Matrix.mul_one]
  by_cases hall_triv : ∀ h ∈ G, h.det = 1 → h = 1 ∨ h = -1
  · exfalso
    have hcard := inv_det2_fix_card c hcdet hcsq
    have hne : (Finset.univ.filter fun i : Fin 4 ↦ actLine c i = i).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    have hci₀ : actLine c i₀ = i₀ := (Finset.mem_filter.mp hi₀).2
    obtain ⟨g, hgG, hne_i⟩ := hnofix i₀
    rcases det_eq_one_or_two g (hdet g hgG) with h1 | h2
    · rcases hall_triv g hgG h1 with rfl | rfl
      · exact hne_i (actLine_one i₀)
      · exact hne_i (actLine_neg_one i₀)
    · obtain ⟨h, hhG, hh1, rfl⟩ := hdecomp g hgG h2
      rw [actLine_mul h c (by rw [hcdet]; decide), hci₀] at hne_i
      rcases hall_triv h hhG hh1 with rfl | rfl
      · exact hne_i (actLine_one i₀)
      · exact hne_i (actLine_neg_one i₀)
  · push Not at hall_triv
    obtain ⟨h₀, hh₀G, hh₀det, hh₀_ne1, hh₀_nen1⟩ := hall_triv
    have hchcG : c * h₀ * c ∈ G := hmul _ (hmul c hcG h₀ hh₀G) c hcG
    have hchcdet : (c * h₀ * c).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hcdet, hh₀det]; decide
    have hchc_comm : (c * h₀ * c) * h₀ = h₀ * (c * h₀ * c) :=
      hcomm _ hchcG _ hh₀G hchcdet hh₀det
    by_cases hord4 : h₀ * h₀ = -1
    · refine ⟨Finset.univ.filter fun i : Fin 4 ↦ actLine c i = i,
        inv_det2_fix_card c hcdet hcsq, ?_⟩
      intro g hgG i hi
      have hci : actLine c i = i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases det_eq_one_or_two g (hdet g hgG) with h1 | h2
      · exact sl_ord4_preserves_fix_c h₀ c hh₀det hord4 hcdet hcsq hchc_comm g h1
          (hcomm h₀ hh₀G g hgG hh₀det h1) i hci
      · obtain ⟨h, hhG, hh1, rfl⟩ := hdecomp g hgG h2
        rw [actLine_mul h c (by rw [hcdet]; decide), hci]
        exact sl_ord4_preserves_fix_c h₀ c hh₀det hord4 hcdet hcsq hchc_comm h hh1
          (hcomm h₀ hh₀G h hhG hh₀det hh1) i hci
    · exfalso
      obtain ⟨i₀, hfix_sl, hfix_c⟩ := sl_non_ord4_fixes_unique h₀ hh₀det hh₀_ne1 hh₀_nen1 hord4
      have hci₀ : actLine c i₀ = i₀ := hfix_c c hcdet hcsq hchc_comm
      obtain ⟨g, hgG, hne_i⟩ := hnofix i₀
      rcases det_eq_one_or_two g (hdet g hgG) with h1 | h2
      · exact hne_i (hfix_sl g h1 (hcomm h₀ hh₀G g hgG hh₀det h1))
      · obtain ⟨h, hhG, hh1, rfl⟩ := hdecomp g hgG h2
        rw [actLine_mul h c (by rw [hcdet]; decide), hci₀] at hne_i
        exact hne_i (hfix_sl h hh1 (hcomm h₀ hh₀G h hhG hh₀det hh1))

/- ### Part 2: Complex Conjugation on `AlgebraicClosure ℚ` -/

private lemma exists_complex_conj_algEquiv :
    ∃ c : Field.absoluteGaloisGroup ℚ,
      (∀ x : AlgebraicClosure ℚ, c.toAlgHom (c.toAlgHom x) = x) ∧
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → c.toAlgHom w = -w) := by
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ
    · rfl
    · exact Subsingleton.elim _ _
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
    IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  have hconj_range : ∀ x : AlgebraicClosure ℚ, ∃ y : AlgebraicClosure ℚ,
      ι y = starRingEnd ℂ (ι x) := by
    intro x
    let p : Polynomial ℚ := minpoly ℚ x
    have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hp_splits : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    have hprod_K : p.map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.map
          (fun r : AlgebraicClosure ℚ ↦ X - C r)).prod :=
      hp_splits.eq_prod_roots_of_monic (hp_monic.map (algebraMap ℚ (AlgebraicClosure ℚ)))
    have hprod_C : p.map (algebraMap ℚ ℂ) =
        ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.map
          (fun r : AlgebraicClosure ℚ ↦ X - C (ι r))).prod := by
      have hmap := congrArg (Polynomial.map ι.toRingHom) hprod_K
      have hcomp : ι.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) = algebraMap ℚ ℂ := by
        ext; simp
      rw [Polynomial.map_map, hcomp] at hmap
      simpa [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def] using hmap
    have heval0 : Polynomial.eval (starRingEnd ℂ (ι x)) (p.map (algebraMap ℚ ℂ)) = 0 := by
      have h1 : Polynomial.eval₂ (algebraMap ℚ ℂ) (ι x) p = 0 := by
        have hmx : Polynomial.aeval x p = 0 := minpoly.aeval ℚ x
        have := congrArg ι hmx
        rw [← Polynomial.aeval_algHom_apply, map_zero] at this
        simpa [Polynomial.aeval_def] using this
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [map_zero, Polynomial.hom_eval₂] at h2
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by
        ext; simp
      rw [hcomp, Polynomial.eval₂_eq_eval_map] at h2
      exact h2
    rw [hprod_C, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at heval0
    obtain ⟨q, hq_mem, hq0⟩ := heval0
    rw [Multiset.mem_map] at hq_mem
    obtain ⟨y, _, rfl⟩ := hq_mem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨y, hq0.symm⟩
  choose cf hcf using hconj_range
  have hcf_inv : ∀ x, cf (cf x) = x := fun x ↦ hι_inj (by rw [hcf, hcf]; simp)
  have hcf_add : ∀ x y, cf (x + y) = cf x + cf y := fun x y ↦
    hι_inj (by rw [hcf, map_add, map_add, map_add, hcf, hcf])
  have hcf_mul : ∀ x y, cf (x * y) = cf x * cf y := fun x y ↦
    hι_inj (by rw [hcf, map_mul, map_mul, map_mul, hcf, hcf])
  have hcf_rat : ∀ q : ℚ, cf (algebraMap ℚ (AlgebraicClosure ℚ) q) =
      algebraMap ℚ (AlgebraicClosure ℚ) q := fun q ↦
    hι_inj (by rw [hcf, ι.commutes]; simp)
  let c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := cf
      invFun := cf
      left_inv := hcf_inv
      right_inv := hcf_inv
      map_mul' := hcf_mul
      map_add' := hcf_add
      commutes' := hcf_rat }
  refine ⟨c, hcf_inv, fun w hw ↦ ?_⟩
  apply hι_inj
  change ι (cf w) = ι (-w)
  rw [hcf, map_neg]
  have hwC : (ι w) ^ 2 = -3 := by
    have := congrArg ι hw
    simpa only [map_pow, map_neg, map_ofNat] using this
  have hre : (ι w).re ^ 2 - (ι w).im ^ 2 = -3 := by
    have := congrArg Complex.re hwC
    simpa [pow_two, Complex.mul_re] using this
  have him : 2 * (ι w).re * (ι w).im = 0 := by
    have := congrArg Complex.im hwC
    have : (ι w).re * (ι w).im + (ι w).im * (ι w).re = 0 := by
      simpa [pow_two, Complex.mul_im] using this
    linarith
  have hre0 : (ι w).re = 0 := by
    rcases mul_eq_zero.mp him with h1 | him0
    · exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    · exfalso; rw [him0] at hre; nlinarith [sq_nonneg (ι w).re]
  apply Complex.ext
  · simp [hre0]
  · simp

/- ### Part 3: Short-Weierstrass 3-Torsion & `Ψ₃` Identities -/

private lemma short_j_formula (A B : ℚ)
    [(WeierstrassCurve.mk 0 0 0 A B).toAffine.IsElliptic] :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      (WeierstrassCurve.mk 0 0 0 A B).toAffine.j =
        1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) := by
  let W : WeierstrassCurve ℚ := WeierstrassCurve.mk 0 0 0 A B
  have hΔ : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hc₄ : W.c₄ = -48 * A := by
    simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hΔ0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hD0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0; apply hΔ0; rw [hΔ, h0, mul_zero]
  refine ⟨hD0, ?_⟩
  change W.j = _
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, inv_mul_eq_div, WeierstrassCurve.coe_Δ',
    hc₄, hΔ]
  field_simp [hD0]
  ring

private lemma short_equation_iff {F : Type*} [Field F] (A B x y : F) :
    (WeierstrassCurve.mk 0 0 0 A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  simp [WeierstrassCurve.Affine.equation_iff]

private lemma short_neg_some {F : Type*} [Field F] (A B x y : F)
    (h : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y)
        (by simpa [WeierstrassCurve.Affine.negY] using
          (WeierstrassCurve.Affine.nonsingular_neg ..).mpr h) := by
  simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.Point.neg_some]

private lemma short_double_x {F : Type*} [Field F] [CharZero F] [DecidableEq F] (A B x y : F)
    (h : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ (y₂ : F) (h₂ : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular
        ((x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B))) y₂),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some
          ((x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B))) y₂ h₂ := by
  let W : WeierstrassCurve.Affine F := (WeierstrassCurve.mk 0 0 0 A B).toAffine
  have heq : y ^ 2 = x ^ 3 + A * x + B := (short_equation_iff A B x y).mp h.left
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have hne : ¬ (x = x ∧ y = W.negY x y) := by
    intro ⟨_, hny⟩
    have hny' : y = -y := by simpa [W, WeierstrassCurve.Affine.negY] using hny
    apply h2y; linear_combination hny'
  have hadd := WeierstrassCurve.Affine.Point.add_some (W := W) hne (h₁ := h) (h₂ := h)
  have htwo : (2 : ℕ) • WeierstrassCurve.Affine.Point.some (W' := W) x y h =
      WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h :=
    two_nsmul _
  have hsl : W.slope x x y y = (3 * x ^ 2 + A) / (2 * y) := by
    simp [W, WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]
    split_ifs with h1
    · exfalso; apply h2y; linear_combination h1
    · ring
  have haddX : W.addX x x (W.slope x x y y) =
      (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B)) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have hden : 4 * (x ^ 3 + A * x + B) = 4 * y ^ 2 := by rw [heq]
    rw [hden]
    change ((3 * x ^ 2 + A) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + A) / (2 * y)) - 0 - x - x = _
    field_simp [hy]
    linear_combination -32 * x * heq
  refine ⟨W.addY x x y (W.slope x x y y), ?_, ?_⟩
  · rw [← haddX]; exact WeierstrassCurve.Affine.nonsingular_add h h hne
  · rw [htwo, hadd]; congr 1

private lemma short_three_torsion_iff {F : Type*} [Field F] [CharZero F] [DecidableEq F] (A B x y : F)
    (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (h : (WeierstrassCurve.mk 0 0 0 A B).toAffine.Nonsingular x y) :
    (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0 ↔
      3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 = 0 := by
  have heq : y ^ 2 = x ^ 3 + A * x + B := (short_equation_iff A B x y).mp h.left
  have hbez : (3 * x ^ 2 + 4 * A) * (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) -
      (9 * x ^ 3 + 21 * A * x + 27 * B) * (x ^ 3 + A * x + B) = -(4 * A ^ 3 + 27 * B ^ 2) := by
    ring
  have h3_iff : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0 ↔
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
        -(WeierstrassCurve.Affine.Point.some x y h) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, add_eq_zero_iff_eq_neg]
  rw [h3_iff]
  constructor
  · intro h2
    have hy : y ≠ 0 := by
      intro hy0
      have h20 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0 := by
        rw [two_nsmul, ← eq_neg_iff_add_eq_zero, short_neg_some]; congr 1; simp [hy0]
      rw [h20] at h2
      exact WeierstrassCurve.Affine.Point.some_ne_zero h (neg_eq_zero.mp h2.symm)
    obtain ⟨y₂, h₂, hdbl⟩ := short_double_x A B x y h hy
    rw [hdbl, short_neg_some] at h2
    have hx := (WeierstrassCurve.Affine.Point.some.inj h2).1
    have hden : 4 * (x ^ 3 + A * x + B) ≠ 0 := by
      rw [← heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    have hmul := (div_eq_iff hden).mp hx
    linear_combination -hmul
  · intro hpsi
    have hcub : x ^ 3 + A * x + B ≠ 0 := by
      intro h0; apply hD; linear_combination hbez - (3 * x ^ 2 + 4 * A) * hpsi +
        (9 * x ^ 3 + 21 * A * x + 27 * B) * h0
    have hy : y ≠ 0 := by intro hy0; apply hcub; rw [← heq, hy0]; norm_num
    obtain ⟨y₂, h₂, hdbl⟩ := short_double_x A B x y h hy
    have hden : 4 * (x ^ 3 + A * x + B) ≠ 0 := mul_ne_zero (by norm_num) hcub
    have hx : (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B)) = x := by
      apply (div_eq_iff hden).mpr; linear_combination -hpsi
    have heq₂ : y₂ ^ 2 = x ^ 3 + A * x + B := by
      have := (short_equation_iff A B _ y₂).mp h₂.left
      rwa [hx] at this
    have hsq : y₂ ^ 2 = y ^ 2 := heq₂.trans heq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy_eq | hy_eq
    · exfalso
      -- If 2 • P = P then P = 0, contradiction!
      have h2eq : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
          WeierstrassCurve.Affine.Point.some x y h := by
        rw [hdbl]; congr 1
      have hP0 : WeierstrassCurve.Affine.Point.some x y h = 0 := by
        rw [two_nsmul] at h2eq; exact add_right_cancel (h2eq.trans (zero_add _).symm)
      exact WeierstrassCurve.Affine.Point.some_ne_zero h hP0
    · rw [hdbl, short_neg_some]
      congr 1

private lemma level3_part1_algebra (A B x₁ : ℚ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hpsi : 3 * x₁ ^ 4 + 6 * A * x₁ ^ 2 + 12 * B * x₁ - A ^ 2 = 0) :
    ∃ u : ℚ, u ≠ 0 ∧ (u + 27) * (u + 3) ^ 3 / u =
      1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) := by
  by_cases hx0 : x₁ = 0
  · subst hx0
    have hA0 : A = 0 := by
      have : A ^ 2 = 0 := by linear_combination -hpsi
      exact sq_eq_zero_iff.mp this
    refine ⟨-27, by norm_num, ?_⟩
    rw [hA0]; norm_num
  · let t : ℚ := A / x₁ ^ 2
    have hAt : A = t * x₁ ^ 2 := by dsimp only [t]; field_simp [hx0]
    clear_value t
    have hBt : B = x₁ ^ 3 * (t ^ 2 - 6 * t - 3) / 12 := by
      have h1 : 12 * B * x₁ = x₁ ^ 4 * (t ^ 2 - 6 * t - 3) := by
        rw [hAt] at hpsi; linear_combination hpsi
      have h2 : 12 * B = x₁ ^ 3 * (t ^ 2 - 6 * t - 3) :=
        mul_right_cancel₀ hx0 (by linear_combination h1)
      linarith
    have hDt : 4 * A ^ 3 + 27 * B ^ 2 = x₁ ^ 6 * (t + 3) ^ 3 * (3 * t + 1) / 16 := by
      rw [hAt, hBt]; ring
    have ht3 : t + 3 ≠ 0 := by
      intro h0; apply hD; rw [hDt, h0]; ring
    have h3t1 : 3 * t + 1 ≠ 0 := by
      intro h0; apply hD; rw [hDt, h0]; ring
    let u : ℚ := -9 * (3 * t + 1) / (t + 3)
    have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h3t1) ht3
    refine ⟨u, hu0, ?_⟩
    dsimp only [u]
    rw [hDt, hAt]
    field_simp [hx0, ht3, h3t1]
    ring

private lemma quartic_disc_identity {F : Type*} [Field F] [CharZero F]
    (A B r₀ r₁ r₂ r₃ : F)
    (h1 : r₀ + r₁ + r₂ + r₃ = 0)
    (h2 : r₀ * r₁ + r₀ * r₂ + r₀ * r₃ + r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 2 * A)
    (h3 : r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃ = -4 * B)
    (h4 : r₀ * r₁ * r₂ * r₃ = -A ^ 2 / 3) :
    ((r₀ - r₁) * (r₀ - r₂) * (r₀ - r₃) * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 =
      -256 / 27 * (4 * A ^ 3 + 27 * B ^ 2) ^ 2 := by
  have hr3 : r₃ = -(r₀ + r₁ + r₂) := by linear_combination h1
  subst hr3
  have hsym : ((r₀ - r₁) * (r₀ - r₂) * (r₀ - -(r₀ + r₁ + r₂)) *
        (r₁ - r₂) * (r₁ - -(r₀ + r₁ + r₂)) * (r₂ - -(r₀ + r₁ + r₂))) ^ 2 =
      256 * (r₀ * r₁ * r₂ * -(r₀ + r₁ + r₂)) ^ 3 -
      128 * (r₀ * r₁ + r₀ * r₂ + r₀ * -(r₀ + r₁ + r₂) + r₁ * r₂ + r₁ * -(r₀ + r₁ + r₂) +
          r₂ * -(r₀ + r₁ + r₂)) ^ 2 * (r₀ * r₁ * r₂ * -(r₀ + r₁ + r₂)) ^ 2 +
      144 * (r₀ * r₁ + r₀ * r₂ + r₀ * -(r₀ + r₁ + r₂) + r₁ * r₂ + r₁ * -(r₀ + r₁ + r₂) +
          r₂ * -(r₀ + r₁ + r₂)) *
        (r₀ * r₁ * r₂ + r₀ * r₁ * -(r₀ + r₁ + r₂) + r₀ * r₂ * -(r₀ + r₁ + r₂) +
          r₁ * r₂ * -(r₀ + r₁ + r₂)) ^ 2 * (r₀ * r₁ * r₂ * -(r₀ + r₁ + r₂)) -
      27 * (r₀ * r₁ * r₂ + r₀ * r₁ * -(r₀ + r₁ + r₂) + r₀ * r₂ * -(r₀ + r₁ + r₂) +
          r₁ * r₂ * -(r₀ + r₁ + r₂)) ^ 4 +
      16 * (r₀ * r₁ + r₀ * r₂ + r₀ * -(r₀ + r₁ + r₂) + r₁ * r₂ + r₁ * -(r₀ + r₁ + r₂) +
          r₂ * -(r₀ + r₁ + r₂)) ^ 4 * (r₀ * r₁ * r₂ * -(r₀ + r₁ + r₂)) -
      4 * (r₀ * r₁ + r₀ * r₂ + r₀ * -(r₀ + r₁ + r₂) + r₁ * r₂ + r₁ * -(r₀ + r₁ + r₂) +
          r₂ * -(r₀ + r₁ + r₂)) ^ 3 *
        (r₀ * r₁ * r₂ + r₀ * r₁ * -(r₀ + r₁ + r₂) + r₀ * r₂ * -(r₀ + r₁ + r₂) +
          r₁ * r₂ * -(r₀ + r₁ + r₂)) ^ 2 := by
    ring
  rw [hsym, h2, h3, h4]
  ring

private def sign4 (a b c d : Fin 4) : ℤ :=
  (if a < b then 1 else -1) * (if a < c then 1 else -1) * (if a < d then 1 else -1) *
  (if b < c then 1 else -1) * (if b < d then 1 else -1) * (if c < d then 1 else -1)

private lemma perm_delta_eq {F : Type*} [CommRing F] (r : Fin 4 → F) (f : Fin 4 → Fin 4)
    (hf : Function.Injective f) :
    (r (f 0) - r (f 1)) * (r (f 0) - r (f 2)) * (r (f 0) - r (f 3)) *
    (r (f 1) - r (f 2)) * (r (f 1) - r (f 3)) * (r (f 2) - r (f 3)) =
      (permSign4 f : F) *
        ((r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 1 - r 2) * (r 1 - r 3) * (r 2 - r 3)) := by
  have hcases : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (r a - r b) * (r a - r c) * (r a - r d) * (r b - r c) * (r b - r d) * (r c - r d) =
        (sign4 a b c d : F) *
        ((r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 1 - r 2) * (r 1 - r 3) * (r 2 - r 3)) := by
    intro a b c d hab hac had hbc hbd hcd
    have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h4 a with rfl | rfl | rfl | rfl <;>
      rcases h4 b with rfl | rfl | rfl | rfl <;> (try contradiction) <;>
      rcases h4 c with rfl | rfl | rfl | rfl <;> (try contradiction) <;>
      rcases h4 d with rfl | rfl | rfl | rfl <;> (try contradiction) <;>
      (first
        | (rw [show sign4 _ _ _ _ = 1 from rfl]; push_cast; ring)
        | (rw [show sign4 _ _ _ _ = -1 from rfl]; push_cast; ring))
  simpa [permSign4, sign4] using hcases (f 0) (f 1) (f 2) (f 3)
    (fun h ↦ by have := hf h; omega) (fun h ↦ by have := hf h; omega)
    (fun h ↦ by have := hf h; omega) (fun h ↦ by have := hf h; omega)
    (fun h ↦ by have := hf h; omega) (fun h ↦ by have := hf h; omega)

private def pointCastEquiv {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

private lemma pointCastEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (x y : F) (hn : W₁.Nonsingular x y) :
    pointCastEquiv h (.some x y hn) = .some x y (h ▸ hn) := by
  subst h; rfl

private lemma psi3_polynomial_roots (A_K B_K : AlgebraicClosure ℚ)
    (hD_K : 4 * A_K ^ 3 + 27 * B_K ^ 2 ≠ 0) :
    ∃ r0 : Fin 4 → AlgebraicClosure ℚ,
      Function.Injective r0 ∧
      (∀ i : Fin 4, 3 * (r0 i) ^ 4 + 6 * A_K * (r0 i) ^ 2 + 12 * B_K * (r0 i) - A_K ^ 2 = 0) ∧
      (∀ x : AlgebraicClosure ℚ,
        3 * x ^ 4 + 6 * A_K * x ^ 2 + 12 * B_K * x - A_K ^ 2 = 0 → ∃ i : Fin 4, r0 i = x) ∧
      (∀ r : Fin 4 → AlgebraicClosure ℚ, Function.Injective r →
        (∀ k : Fin 4, 3 * (r k) ^ 4 + 6 * A_K * (r k) ^ 2 + 12 * B_K * (r k) - A_K ^ 2 = 0) →
        (Polynomial.X ^ 4 + Polynomial.C (2 * A_K) * Polynomial.X ^ 2 +
          Polynomial.C (4 * B_K) * Polynomial.X - Polynomial.C (A_K ^ 2 / 3) :
          Polynomial (AlgebraicClosure ℚ)) = ∏ k : Fin 4, (Polynomial.X - Polynomial.C (r k))) := by
  classical
  let ψ : Polynomial (AlgebraicClosure ℚ) :=
    Polynomial.X ^ 4 + Polynomial.C (2 * A_K) * Polynomial.X ^ 2 +
      Polynomial.C (4 * B_K) * Polynomial.X - Polynomial.C (A_K ^ 2 / 3)
  have hψ_eval : ∀ x : AlgebraicClosure ℚ,
      ψ.eval x = (3 * x ^ 4 + 6 * A_K * x ^ 2 + 12 * B_K * x - A_K ^ 2) / 3 := by
    intro x; simp [ψ]; ring
  have hψ_deg : ψ.natDegree = 4 := by
    dsimp [ψ]
    have h1 : (Polynomial.X ^ 4 + Polynomial.C (2 * A_K) * Polynomial.X ^ 2 +
        Polynomial.C (4 * B_K) * Polynomial.X : Polynomial (AlgebraicClosure ℚ)).natDegree = 4 := by
      compute_degree!
    have h2 : (Polynomial.C (A_K ^ 2 / 3) : Polynomial (AlgebraicClosure ℚ)).natDegree < 4 := by
      rw [Polynomial.natDegree_C]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
  have hψ_monic : ψ.Monic := by
    have hlt : (Polynomial.C (2 * A_K) * Polynomial.X ^ 2 + Polynomial.C (4 * B_K) * Polynomial.X -
        Polynomial.C (A_K ^ 2 / 3) : Polynomial (AlgebraicClosure ℚ)).natDegree <
        (Polynomial.X ^ 4 : Polynomial (AlgebraicClosure ℚ)).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.C (2 * A_K) * Polynomial.X ^ 2 +
          Polynomial.C (4 * B_K) * Polynomial.X : Polynomial (AlgebraicClosure ℚ)).natDegree ≤ 2 := by
        compute_degree!
      have h2 : (Polynomial.C (A_K ^ 2 / 3) : Polynomial (AlgebraicClosure ℚ)).natDegree = 0 :=
        Polynomial.natDegree_C _
      have h3 := Polynomial.natDegree_sub_le
        (Polynomial.C (2 * A_K) * Polynomial.X ^ 2 + Polynomial.C (4 * B_K) * Polynomial.X)
        (Polynomial.C (A_K ^ 2 / 3))
      omega
    have heq : ψ = Polynomial.X ^ 4 + (Polynomial.C (2 * A_K) * Polynomial.X ^ 2 +
        Polynomial.C (4 * B_K) * Polynomial.X - Polynomial.C (A_K ^ 2 / 3)) := by
      dsimp [ψ]; ring
    rw [heq]
    exact (Polynomial.monic_X_pow 4).add_of_left (Polynomial.degree_lt_degree hlt)
  have hψ_deriv : Polynomial.derivative ψ =
      Polynomial.C (4 : AlgebraicClosure ℚ) *
        (Polynomial.X ^ 3 + Polynomial.C A_K * Polynomial.X + Polynomial.C B_K) := by
    dsimp [ψ]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_mul, zero_add, mul_one, sub_zero, Nat.cast_ofNat]
    simp only [map_mul, map_ofNat]
    ring
  have hψ_sep : ψ.Separable := by
    rw [Polynomial.Separable]
    let uP : Polynomial (AlgebraicClosure ℚ) :=
      Polynomial.C (-3 / (4 * A_K ^ 3 + 27 * B_K ^ 2)) *
        (Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C (4 * A_K))
    let vP : Polynomial (AlgebraicClosure ℚ) :=
      Polynomial.C (1 / (4 * (4 * A_K ^ 3 + 27 * B_K ^ 2))) *
        (Polynomial.C 9 * Polynomial.X ^ 3 + Polynomial.C (21 * A_K) * Polynomial.X + Polynomial.C (27 * B_K))
    refine ⟨uP, vP, ?_⟩
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hψ_eval, hψ_deriv]
    simp only [vP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    field_simp [hD_K]
    ring
  have hψ_splits : ψ.Splits := IsAlgClosed.splits ψ
  have hroots_card : ψ.roots.card = 4 := by
    rw [Polynomial.splits_iff_card_roots.mp hψ_splits, hψ_deg]
  have hroots_nodup : ψ.roots.Nodup := Polynomial.nodup_roots hψ_sep
  have hfinset_card : ψ.roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  let eR : Fin 4 ≃ ψ.roots.toFinset :=
    Fintype.equivOfCardEq (by simp [hfinset_card])
  let r0 : Fin 4 → AlgebraicClosure ℚ := fun i ↦ (eR i).val
  refine ⟨r0, fun i j hij ↦ eR.injective (Subtype.ext hij), ?_, ?_, ?_⟩
  · intro i
    have hm : r0 i ∈ ψ.roots := Multiset.mem_toFinset.mp (eR i).property
    have hev : ψ.eval (r0 i) = 0 := (Polynomial.mem_roots hψ_monic.ne_zero).mp hm
    rw [hψ_eval] at hev
    exact (div_eq_zero_iff.mp hev).resolve_right (by norm_num)
  · intro x hx
    have hev : ψ.eval x = 0 := by rw [hψ_eval, hx, zero_div]
    have hm : x ∈ ψ.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hψ_monic.ne_zero).mpr hev)
    exact ⟨eR.symm ⟨x, hm⟩, by simp [r0]⟩
  · intro r hr_inj hr_root
    have h1 := hψ_splits.eq_prod_roots_of_monic hψ_monic
    have h2 : ψ.roots = (Finset.univ.image r).val := by
      have hnod : (Finset.univ.image r).val.Nodup := Finset.nodup _
      have hsub : (Finset.univ.image r).val ⊆ ψ.roots := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
        exact (Polynomial.mem_roots hψ_monic.ne_zero).mpr
          (by rw [Polynomial.IsRoot, hψ_eval, hr_root k, zero_div])
      have hcard_eq : (Finset.univ.image r).val.card = ψ.roots.card := by
        change (Finset.univ.image r).card = _
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin, hroots_card]
      exact (Multiset.eq_of_le_of_card_le (Multiset.le_iff_subset hnod |>.mpr hsub) hcard_eq.ge).symm
    change ψ = _
    rw [h1, h2]
    change (Finset.univ.image r).prod (fun a ↦ Polynomial.X - Polynomial.C a) = _
    rw [Finset.prod_image (fun a _ b _ h ↦ hr_inj h)]

private lemma level3_part1 (A B : ℤ)
    (W : WeierstrassCurve.Affine ℚ) (hW : W = (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine)
    [W.IsElliptic] :
    (∃ H : AddSubgroup W.galoisRepresentation.V,
      Nat.card H = 3 ∧
      ∀ (σ : Field.absoluteGaloisGroup ℚ) (x : W.galoisRepresentation.V),
        x ∈ H → W.galoisRepresentation.ρ σ x ∈ H) →
    ∃ u : ℚ, u ≠ 0 ∧ (u + 27) * (u + 3) ^ 3 / u = W.j := by
  subst hW
  classical
  let A_K : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (A : ℚ)
  let B_K : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (B : ℚ)
  have hWK_eq : ((WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine.baseChange (AlgebraicClosure ℚ)) =
      (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine := by
    ext <;> simp [A_K, B_K, WeierstrassCurve.baseChange]
  let eWK : (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine.galoisRepresentation.V ≃+
      (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine.Point :=
    pointCastEquiv hWK_eq
  obtain ⟨hD_rat, hj_rat⟩ := short_j_formula (A : ℚ) (B : ℚ)
  have hD_K : 4 * A_K ^ 3 + 27 * B_K ^ 2 ≠ 0 := by
    intro h0; apply hD_rat
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero, A_K, B_K] using h0
  have hAlg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ
    · rfl
    · exact Subsingleton.elim _ _
  have hAC : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, hAlg⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := hAC.normal
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  rintro ⟨H, hcard, hstab⟩
  have hfinH : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have h1lt : 1 < Nat.card H := by omega
  have hntH : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp h1lt
  obtain ⟨PH, hP_ne'⟩ := exists_ne (0 : H)
  let P : (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine.galoisRepresentation.V := PH.val
  have hPH : P ∈ H := PH.property
  have hP_ne : P ≠ 0 := fun h0 ↦ hP_ne' (Subtype.ext h0)
  have hordH : addOrderOf PH = 3 := by
    have hdvd : addOrderOf PH ∣ 3 := hcard ▸ addOrderOf_dvd_natCard PH
    have hne1 : addOrderOf PH ≠ 1 := fun h1 ↦
      hP_ne' (by simpa [h1] using addOrderOf_nsmul_eq_zero PH)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hord : addOrderOf P = 3 := by
    rw [← hordH]
    exact addOrderOf_injective H.subtype Subtype.val_injective PH
  have h3P : (3 : ℕ) • P = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero P
  have hH_elems : ∀ Q ∈ H, Q = 0 ∨ Q = P ∨ Q = -P := by
    let f : Fin 3 → H := fun i ↦ (i.val : ℕ) • (⟨P, hPH⟩ : H)
    have hfinj : Function.Injective f := by
      intro i j hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm (by omega)).symm
      have hval : (i.val : ℕ) • P = (j.val : ℕ) • P := congrArg Subtype.val hij
      by_cases heq : i.val = j.val
      · exact Fin.ext heq
      · exfalso
        have hsub : (j.val - i.val : ℕ) • P = 0 := by
          have : (j.val - i.val) • P + i.val • P = 0 + i.val • P := by
            rw [← add_nsmul, Nat.sub_add_cancel hle, zero_add, hval]
          exact add_right_cancel this
        have hdvd : 3 ∣ j.val - i.val := by
          have h3 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
          rwa [hord] at h3
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    have hfsurj : Function.Surjective f := by
      let : Fintype H := Fintype.ofFinite H
      have hcard_eq : Fintype.card (Fin 3) = Fintype.card H := by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
      exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hfinj
    intro Q hQH
    obtain ⟨i, hi⟩ := hfsurj ⟨Q, hQH⟩
    have hQ : Q = (i.val : ℕ) • P := (congrArg Subtype.val hi).symm
    fin_cases i
    · left; simpa using hQ
    · right; left; simpa using hQ
    · right; right
      rw [hQ]; apply eq_neg_of_add_eq_zero_left
      calc (2 : ℕ) • P + P = (2 + 1) • P := by rw [add_nsmul, one_nsmul]
        _ = 0 := h3P
  rcases hP_rc : P with _ | ⟨x₀, y₀, h₀⟩
  · exact (hP_ne hP_rc).elim
  have h₀' : (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine.Nonsingular x₀ y₀ := hWK_eq ▸ h₀
  have heWK_P : eWK P = .some x₀ y₀ h₀' := by
    rw [hP_rc]; exact pointCastEquiv_some hWK_eq x₀ y₀ h₀
  have h3P' : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (W' := (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine) x₀ y₀ h₀' = 0 := by
    rw [← heWK_P, ← map_nsmul, h3P, map_zero]
  have hpsi_K : 3 * x₀ ^ 4 + 6 * A_K * x₀ ^ 2 + 12 * B_K * x₀ - A_K ^ 2 = 0 :=
    (short_three_torsion_iff A_K B_K x₀ y₀ hD_K h₀').mp h3P'
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) x₁ = x₀ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed x₀).mpr fun σ ↦ by
      let σ' : Field.absoluteGaloisGroup ℚ := σ
      change σ'.toAlgHom x₀ = x₀
      have hσ : (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine.galoisRepresentation.ρ σ' (.some x₀ y₀ h₀) ∈ H :=
        hP_rc ▸ hstab σ' _ hPH
      have hσ_ne : (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine.galoisRepresentation.ρ σ' (.some x₀ y₀ h₀) ≠ 0 := by
        intro hz
        have : (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine.galoisRepresentation.ρ σ' (.some x₀ y₀ h₀) =
            .some (σ'.toAlgHom x₀) (σ'.toAlgHom y₀) _ := rfl
        rw [this] at hz; exact WeierstrassCurve.Affine.Point.some_ne_zero _ hz
      rcases hH_elems _ hσ with h0 | h | h
      · exact (hσ_ne h0).elim
      · rw [hP_rc] at h; exact (WeierstrassCurve.Affine.Point.some.inj h).1
      · rw [hP_rc] at h
        have h' : WeierstrassCurve.Affine.Point.some (σ'.toAlgHom x₀) (σ'.toAlgHom y₀) _ =
            -WeierstrassCurve.Affine.Point.some x₀ y₀ h₀ := h
        rw [WeierstrassCurve.Affine.Point.neg_some h₀] at h'
        exact (WeierstrassCurve.Affine.Point.some.inj h').1
  have hpsi_rat : 3 * x₁ ^ 4 + 6 * (A : ℚ) * x₁ ^ 2 + 12 * (B : ℚ) * x₁ - (A : ℚ) ^ 2 = 0 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hx₁, A_K, B_K] using hpsi_K
  rw [hj_rat]
  exact level3_part1_algebra (A : ℚ) (B : ℚ) x₁ hD_rat hpsi_rat

private lemma quartic_factor_coeffs {F : Type*} [Field F] [CharZero F]
    (A B a b c d : F)
    (h : (Polynomial.X ^ 4 + Polynomial.C (2 * A) * Polynomial.X ^ 2 +
        Polynomial.C (4 * B) * Polynomial.X - Polynomial.C (A ^ 2 / 3) : Polynomial F) =
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d)) :
    b + d - a ^ 2 = 2 * A ∧ a * (d - b) = 4 * B ∧ 3 * b * d = -A ^ 2 := by
  have hexp : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) =
      Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
      Polynomial.C (b + d + a * c) * Polynomial.X ^ 2 +
      Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at h
  have hc3 := congrArg (fun f : Polynomial F ↦ f.coeff 3) h
  have hc2 := congrArg (fun f : Polynomial F ↦ f.coeff 2) h
  have hc1 := congrArg (fun f : Polynomial F ↦ f.coeff 1) h
  have hc0 := congrArg (fun f : Polynomial F ↦ f.coeff 0) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc3 hc2 hc1 hc0
  norm_num at hc3 hc2 hc1 hc0
  have hca : c = -a := by linear_combination -hc3
  refine ⟨by linear_combination -hc2 - a * hca,
          by linear_combination -hc1 - b * hca,
          by linear_combination -3 * hc0⟩

end Level3Moduli

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H2 := by
  intro A B W hE
  constructor
  · exact Level3Moduli.level3_part1 A B W rfl
  · -- Part 2: No Galois-stable subgroup of order 3 & G_{ℚ(√-3)} acts commutatively on W[3]
    classical
    let A_K : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (A : ℚ)
    let B_K : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (B : ℚ)
    have hWK_eq : (W.baseChange (AlgebraicClosure ℚ)) = (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine := by
      ext <;> simp [W, A_K, B_K, WeierstrassCurve.baseChange]
    let eWK : W.galoisRepresentation.V ≃+ (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine.Point :=
      Level3Moduli.pointCastEquiv hWK_eq
    obtain ⟨hD_rat, _⟩ := Level3Moduli.short_j_formula (A : ℚ) (B : ℚ)
    have hD_K : 4 * A_K ^ 3 + 27 * B_K ^ 2 ≠ 0 := by
      intro h0; apply hD_rat
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero, A_K, B_K] using h0
    have hAlg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
      convert AlgebraicClosure.isAlgebraic ℚ
      · rfl
      · exact Subsingleton.elim _ _
    have hAC : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, hAlg⟩
    have : Normal ℚ (AlgebraicClosure ℚ) := hAC.normal
    have : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
    intro hno3 hcomm3
    let ψ : Polynomial (AlgebraicClosure ℚ) :=
      Polynomial.X ^ 4 + Polynomial.C (2 * A_K) * Polynomial.X ^ 2 +
        Polynomial.C (4 * B_K) * Polynomial.X - Polynomial.C (A_K ^ 2 / 3)
    obtain ⟨r0, hr0_inj, hr0_root, hroot_mem, hψ_prod_of⟩ :=
      Level3Moduli.psi3_polynomial_roots A_K B_K hD_K
    -- Lift each root r0 i to a 3-torsion point P0 i on WK
    have hlift : ∀ i : Fin 4, ∃ y : AlgebraicClosure ℚ, y ^ 2 = (r0 i) ^ 3 + A_K * (r0 i) + B_K ∧ y ≠ 0 := by
      intro i
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((r0 i) ^ 3 + A_K * (r0 i) + B_K) (by decide : 0 < 2)
      have hcub : (r0 i) ^ 3 + A_K * (r0 i) + B_K ≠ 0 := by
        intro h0; apply hD_K
        have hbez : (3 * (r0 i) ^ 2 + 4 * A_K) * (3 * (r0 i) ^ 4 + 6 * A_K * (r0 i) ^ 2 + 12 * B_K * (r0 i) - A_K ^ 2) -
            (9 * (r0 i) ^ 3 + 21 * A_K * (r0 i) + 27 * B_K) * ((r0 i) ^ 3 + A_K * (r0 i) + B_K) =
            -(4 * A_K ^ 3 + 27 * B_K ^ 2) := by ring
        linear_combination hbez - (3 * (r0 i) ^ 2 + 4 * A_K) * hr0_root i +
          (9 * (r0 i) ^ 3 + 21 * A_K * (r0 i) + 27 * B_K) * h0
      refine ⟨y, hy, fun hy0 ↦ hcub ?_⟩
      rw [← hy, hy0]; norm_num
    choose y0 hy0_eq hy0_ne using hlift
    let WK : WeierstrassCurve.Affine (AlgebraicClosure ℚ) := (WeierstrassCurve.mk 0 0 0 A_K B_K).toAffine
    have hWK_ell : WK.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      have hΔ : (WeierstrassCurve.mk 0 0 0 A_K B_K).Δ = -16 * (4 * A_K ^ 3 + 27 * B_K ^ 2) := by
        simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      exact isUnit_iff_ne_zero.mpr (by rw [hΔ]; exact mul_ne_zero (by norm_num) hD_K)
    let P0 : Fin 4 → WK.Point := fun i ↦
      WeierstrassCurve.Affine.Point.some (r0 i) (y0 i)
        (WK.equation_iff_nonsingular.mp ((Level3Moduli.short_equation_iff A_K B_K (r0 i) (y0 i)).mpr (hy0_eq i)))
    have hP0_3 : ∀ i : Fin 4, (3 : ℕ) • P0 i = 0 := fun i ↦
      (Level3Moduli.short_three_torsion_iff A_K B_K (r0 i) (y0 i) hD_K _).mpr (hr0_root i)
    have hP0_ne0 : ∀ i : Fin 4, P0 i ≠ 0 := fun i ↦ WeierstrassCurve.Affine.Point.some_ne_zero _
    have hW3_classify : ∀ Q : WK.Point, (3 : ℕ) • Q = 0 →
        Q = 0 ∨ ∃ i : Fin 4, Q = P0 i ∨ Q = -(P0 i) := by
      intro Q hQ3
      rcases Q with _ | ⟨x, y, hxy⟩
      · exact Or.inl rfl
      · right
        have hpsi_x := (Level3Moduli.short_three_torsion_iff A_K B_K x y hD_K hxy).mp hQ3
        obtain ⟨i, hi⟩ := hroot_mem x hpsi_x
        refine ⟨i, ?_⟩
        have he1 : y ^ 2 = x ^ 3 + A_K * x + B_K := (Level3Moduli.short_equation_iff A_K B_K x y).mp hxy.left
        have hsq : y ^ 2 = (y0 i) ^ 2 := by rw [he1, ← hi, hy0_eq i]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · left; dsimp [P0]; congr 1; exact hi.symm
        · right; dsimp [P0]; congr 1
          · exact hi.symm
          · simp [WK]
    -- Build AddEquiv (Fin 2 → ZMod 3) ≃+ W3 using basis (P0 0, P0 1)
    let W3 : AddSubgroup WK.Point :=
      { carrier := {Q : WK.Point | (3 : ℕ) • Q = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change (3 : ℕ) • (a + b) = 0; rw [nsmul_add, ha, hb, add_zero]
        zero_mem' := by change (3 : ℕ) • (0 : WK.Point) = 0; exact nsmul_zero 3
        neg_mem' := fun {a} ha ↦ by
          change (3 : ℕ) • (-a) = 0
          have h0 : (3 : ℕ) • (-a) + (3 : ℕ) • a = 0 := by
            rw [← nsmul_add, neg_add_cancel, nsmul_zero]
          rwa [ha, add_zero] at h0 }
    let e0 : WK.Point := P0 0
    let e1 : WK.Point := P0 1
    have hsmul_mod3 : ∀ (Q : WK.Point), (3 : ℕ) • Q = 0 → ∀ (a b : ZMod 3),
        (a + b).val • Q = a.val • Q + b.val • Q := by
      intro Q hQ3 a b
      have hmod : (a + b).val = (a.val + b.val) % 3 := ZMod.val_add a b
      rw [hmod, ← add_nsmul]
      have hdiv : a.val + b.val = 3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3 :=
        (Nat.div_add_mod (a.val + b.val) 3).symm
      conv_rhs =>
        rw [hdiv, add_nsmul, mul_nsmul, hQ3, nsmul_zero, zero_add]
    let bMap : (Fin 2 → ZMod 3) →+ W3 :=
      { toFun := fun v ↦ ⟨(v 0).val • e0 + (v 1).val • e1, by
          show (3 : ℕ) • ((v 0).val • e0 + (v 1).val • e1) = 0
          rw [nsmul_add, ← mul_nsmul, mul_comm _ 3, mul_nsmul, hP0_3 0, nsmul_zero,
            ← mul_nsmul, mul_comm _ 3, mul_nsmul, hP0_3 1, nsmul_zero, add_zero]⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun u v ↦ Subtype.ext (by
          change ((u 0 + v 0).val • e0 + (u 1 + v 1).val • e1) =
            ((u 0).val • e0 + (u 1).val • e1) + ((v 0).val • e0 + (v 1).val • e1)
          rw [hsmul_mod3 e0 (hP0_3 0), hsmul_mod3 e1 (hP0_3 1)]
          abel) }
    have hbMap_inj : Function.Injective bMap := by
      have hker : ∀ v : Fin 2 → ZMod 3, (v 0).val • e0 + (v 1).val • e1 = 0 → v = 0 := by
        intro v hv
        have he0_ne_pm_e1 : e0 ≠ e1 ∧ e0 ≠ -e1 := by
          constructor
          · intro h; have := (WeierstrassCurve.Affine.Point.some.inj h).1
            exact (by decide : (0 : Fin 4) ≠ 1) (hr0_inj this)
          · intro h; dsimp [e0, e1, P0] at h
            have := (WeierstrassCurve.Affine.Point.some.inj h).1
            exact (by decide : (0 : Fin 4) ≠ 1) (hr0_inj this)
        have h2e0 : (2 : ℕ) • e0 = -e0 := by
          apply eq_neg_of_add_eq_zero_left
          calc (2 : ℕ) • e0 + e0 = (2 + 1) • e0 := by rw [add_nsmul, one_nsmul]
            _ = 0 := hP0_3 0
        have h2e1 : (2 : ℕ) • e1 = -e1 := by
          apply eq_neg_of_add_eq_zero_left
          calc (2 : ℕ) • e1 + e1 = (2 + 1) • e1 := by rw [add_nsmul, one_nsmul]
            _ = 0 := hP0_3 1
        have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by
          have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          exact this (v 0)
        have hv1 : v 1 = 0 ∨ v 1 = 1 ∨ v 1 = 2 := by
          have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          exact this (v 1)
        have hval0 : (0 : ZMod 3).val = 0 := rfl
        have hval1 : (1 : ZMod 3).val = 1 := rfl
        have hval2 : (2 : ZMod 3).val = 2 := rfl
        rcases hv0 with h0 | h0 | h0 <;> rcases hv1 with h1 | h1 | h1
        · ext i; fin_cases i <;> assumption
        · exfalso; rw [h0, h1, hval0, hval1, zero_nsmul, one_nsmul, zero_add] at hv
          exact hP0_ne0 1 hv
        · exfalso; rw [h0, h1, hval0, hval2, zero_nsmul, zero_add, h2e1] at hv
          exact hP0_ne0 1 (neg_eq_zero.mp hv)
        · exfalso; rw [h0, h1, hval1, hval0, one_nsmul, zero_nsmul, add_zero] at hv
          exact hP0_ne0 0 hv
        · exfalso; rw [h0, h1, hval1, one_nsmul, one_nsmul] at hv
          exact he0_ne_pm_e1.2 (eq_neg_of_add_eq_zero_left hv)
        · exfalso; rw [h0, h1, hval1, hval2, one_nsmul, h2e1] at hv
          exact he0_ne_pm_e1.1 (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hv))
        · exfalso; rw [h0, h1, hval2, hval0, zero_nsmul, add_zero, h2e0] at hv
          exact hP0_ne0 0 (neg_eq_zero.mp hv)
        · exfalso; rw [h0, h1, hval2, hval1, one_nsmul, h2e0] at hv
          exact he0_ne_pm_e1.1 (by linear_combination (norm := abel) -hv)
        · exfalso; rw [h0, h1, hval2, h2e0, h2e1] at hv
          exact he0_ne_pm_e1.2 (by linear_combination (norm := abel) -hv)
      intro u v huv
      apply sub_eq_zero.mp
      apply hker (u - v)
      have hsub : bMap (u - v) = 0 := by rw [map_sub, huv, sub_self]
      exact congrArg Subtype.val hsub
    have hbMap_surj : Function.Surjective bMap := by
      -- W3 has at most 9 elements (0 and ±P0 i for i : Fin 4), while Fin 2 → ZMod 3 has 9 elements
      let S9 : Finset WK.Point :=
        insert 0 (Finset.univ.image P0 ∪ Finset.univ.image (fun i ↦ -(P0 i)))
      have hS9_card : S9.card ≤ 9 := by
        calc S9.card ≤ (Finset.univ.image P0 ∪ Finset.univ.image (fun i ↦ -(P0 i))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (Finset.univ.image P0).card + (Finset.univ.image (fun i ↦ -(P0 i))).card + 1 := by
              linarith [Finset.card_union_le (Finset.univ.image P0) (Finset.univ.image (fun i ↦ -(P0 i)))]
          _ ≤ 4 + 4 + 1 := by
              have h1 : (Finset.univ.image P0).card ≤ 4 :=
                (Finset.card_image_le).trans (by simp)
              have h2 : (Finset.univ.image (fun i ↦ -(P0 i))).card ≤ 4 :=
                (Finset.card_image_le).trans (by simp)
              omega
          _ = 9 := by norm_num
      let img : Finset WK.Point := Finset.univ.image (fun v ↦ (bMap v).val)
      have himg_sub : img ⊆ S9 := by
        intro Q hQ
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
        rcases hW3_classify (bMap v).val (bMap v).property with h0 | ⟨i, h | h⟩
        · simp [S9, h0]
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
      have himg_card : img.card = 9 := by
        rw [Finset.card_image_of_injective _ (fun u v h ↦ hbMap_inj (Subtype.ext h))]
        decide
      have himg_eq : img = S9 := Finset.eq_of_subset_of_card_le himg_sub (by omega)
      intro ⟨Q, hQ3⟩
      have hQ_S9 : Q ∈ S9 := by
        rcases hW3_classify Q hQ3 with h0 | ⟨i, h | h⟩
        · simp [S9, h0]
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
      rw [← himg_eq] at hQ_S9
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hQ_S9
      exact ⟨v, Subtype.ext hv⟩
    let bEquiv : (Fin 2 → ZMod 3) ≃+ W3 := AddEquiv.ofBijective bMap ⟨hbMap_inj, hbMap_surj⟩
    -- Re-index roots r k as the x-coordinate of bEquiv (lineVec k)
    have hline_ne0 : ∀ k : Fin 4, (bEquiv (Level3Moduli.lineVec k)).val ≠ 0 := by
      intro k h0
      have hvk : Level3Moduli.lineVec k = 0 := bEquiv.injective (Subtype.ext h0)
      fin_cases k <;> simp [Level3Moduli.lineVec] at hvk
    have hx_of_line : ∀ k : Fin 4, ∃ i : Fin 4,
        (bEquiv (Level3Moduli.lineVec k)).val = P0 i ∨ (bEquiv (Level3Moduli.lineVec k)).val = -(P0 i) := by
      intro k
      rcases hW3_classify (bEquiv (Level3Moduli.lineVec k)).val (bEquiv (Level3Moduli.lineVec k)).property with h0 | h
      · exact (hline_ne0 k h0).elim
      · exact h
    choose π0 hπ0 using hx_of_line
    let r : Fin 4 → AlgebraicClosure ℚ := fun k ↦ r0 (π0 k)
    have hπ0_inj : Function.Injective π0 := by
      intro k₁ k₂ h12
      have hpm : (bEquiv (Level3Moduli.lineVec k₁)).val = (bEquiv (Level3Moduli.lineVec k₂)).val ∨
          (bEquiv (Level3Moduli.lineVec k₁)).val = -((bEquiv (Level3Moduli.lineVec k₂)).val) := by
        rcases hπ0 k₁ with ha | ha <;> rcases hπ0 k₂ with hb | hb <;> rw [ha, hb, h12]
        · exact Or.inl rfl
        · exact Or.inr (neg_neg _).symm
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases hpm with h | h
      · have hv : Level3Moduli.lineVec k₁ = Level3Moduli.lineVec k₂ := bEquiv.injective (Subtype.ext h)
        have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
        rcases h4 k₁ with rfl | rfl | rfl | rfl <;> rcases h4 k₂ with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv (by decide)
      · have hv : Level3Moduli.lineVec k₁ = -(Level3Moduli.lineVec k₂) :=
          bEquiv.injective (Subtype.ext (by simpa [map_neg] using h))
        have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
        rcases h4 k₁ with rfl | rfl | rfl | rfl <;> rcases h4 k₂ with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv (by decide)
    have hr_inj : Function.Injective r := fun i j h ↦ hπ0_inj (hr0_inj h)
    -- Galois action on W3 as a homomorphism G_ℚ → Mat3
    let ρWK : Field.absoluteGaloisGroup ℚ → WK.Point →+ WK.Point := fun σ ↦
      { toFun := fun Q ↦ eWK (W.galoisRepresentation.ρ σ (eWK.symm Q))
        map_zero' := by simp
        map_add' := fun a b ↦ by simp }
    have hρWK_some : ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : AlgebraicClosure ℚ) (h : WK.Nonsingular x y),
        ∃ h' : WK.Nonsingular (σ.toAlgHom x) (σ.toAlgHom y),
          ρWK σ (.some x y h) = .some (σ.toAlgHom x) (σ.toAlgHom y) h' := by
      intro σ x y h
      have h0 : (W.baseChange (AlgebraicClosure ℚ)).Nonsingular x y := hWK_eq.symm ▸ h
      have he0 : eWK.symm (.some x y h) = .some x y h0 := by
        apply eWK.injective
        rw [eWK.apply_symm_apply]
        change _ = Level3Moduli.pointCastEquiv hWK_eq (.some x y h0)
        rw [Level3Moduli.pointCastEquiv_some hWK_eq x y h0]
      have hρ0 : ∃ h1, W.galoisRepresentation.ρ σ (.some x y h0) =
          .some (σ.toAlgHom x) (σ.toAlgHom y) h1 := ⟨_, rfl⟩
      obtain ⟨h1, hh1⟩ := hρ0
      refine ⟨by dsimp only [WK]; rw [← hWK_eq]; exact h1, ?_⟩
      change eWK (W.galoisRepresentation.ρ σ (eWK.symm (.some x y h))) = _
      rw [he0, hh1]
      exact Level3Moduli.pointCastEquiv_some hWK_eq (σ.toAlgHom x) (σ.toAlgHom y) h1
    have hρWK_mul : ∀ σ τ Q, ρWK (σ * τ) Q = ρWK σ (ρWK τ Q) := by
      intro σ τ Q
      change eWK (W.galoisRepresentation.ρ (σ * τ) (eWK.symm Q)) =
        eWK (W.galoisRepresentation.ρ σ (eWK.symm (eWK (W.galoisRepresentation.ρ τ (eWK.symm Q)))))
      rw [eWK.symm_apply_apply, map_mul]
      rfl
    have hρWK_one : ∀ Q, ρWK 1 Q = Q := by
      intro Q
      change eWK (W.galoisRepresentation.ρ 1 (eWK.symm Q)) = Q
      rw [map_one]
      exact eWK.apply_symm_apply Q
    let act3 : Field.absoluteGaloisGroup ℚ → (Fin 2 → ZMod 3) →+ (Fin 2 → ZMod 3) := fun σ ↦
      { toFun := fun v ↦ bEquiv.symm ⟨ρWK σ (bEquiv v).val, by
          show (3 : ℕ) • ρWK σ (bEquiv v).val = 0
          rw [← map_nsmul, (bEquiv v).property, map_zero]⟩
        map_zero' := by simp
        map_add' := fun u v ↦ by
          rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add] }
    let matOf : Field.absoluteGaloisGroup ℚ → Level3Moduli.Mat3 := fun σ ↦
      Matrix.of fun i j ↦ act3 σ (Pi.single j 1) i
    have hmat_mulVec : ∀ σ v, (matOf σ).mulVec v = act3 σ v := by
      intro σ v
      have hact_smul : ∀ (a : ZMod 3) (u : Fin 2 → ZMod 3), act3 σ (a • u) = a • act3 σ u := by
        intro a u
        have : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
        rcases this a with rfl | rfl | rfl
        · simp
        · simp
        · change act3 σ ((1 + 1 : ZMod 3) • u) = (1 + 1 : ZMod 3) • act3 σ u
          rw [add_smul, one_smul, map_add, add_smul, one_smul]
      have hv : v = v 0 • Pi.single 0 (1 : ZMod 3) + v 1 • Pi.single 1 (1 : ZMod 3) := by
        ext i; fin_cases i <;> simp
      conv_rhs => rw [hv, map_add, hact_smul, hact_smul]
      ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matOf]
      ring
    have hmat_mul : ∀ σ τ, matOf (σ * τ) = matOf σ * matOf τ := by
      intro σ τ
      apply Matrix.ext_col
      intro j
      have h1 : (matOf (σ * τ)).mulVec (Pi.single j 1) = (matOf σ * matOf τ).mulVec (Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec, hmat_mulVec, hmat_mulVec, hmat_mulVec]
        dsimp [act3]
        congr 1; apply Subtype.ext
        simpa using hρWK_mul σ τ (bEquiv (Pi.single j 1)).val
      simpa [Matrix.mulVec_single] using h1
    have hmat_one : matOf 1 = 1 := by
      apply Matrix.ext_col
      intro j
      have h1 : (matOf 1).mulVec (Pi.single j 1) = (1 : Level3Moduli.Mat3).mulVec (Pi.single j 1) := by
        rw [hmat_mulVec, Matrix.one_mulVec]
        dsimp [act3]
        rw [show (⟨ρWK 1 (bEquiv (Pi.single j 1)).val, _⟩ : W3) = bEquiv (Pi.single j 1) from
          Subtype.ext (hρWK_one _), bEquiv.symm_apply_apply]
      simpa [Matrix.mulVec_single] using h1
    have hmat_det : ∀ σ, (matOf σ).det ≠ 0 := by
      intro σ h0
      have h1 : (matOf σ * matOf σ⁻¹).det = 1 := by
        rw [← hmat_mul, mul_inv_cancel, hmat_one, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    -- Compatibility: σ (r k) = r (actLine (matOf σ) k)
    have hσ_r : ∀ σ (k : Fin 4), σ.toAlgHom (r k) = r (Level3Moduli.actLine (matOf σ) k) := by
      intro σ k
      let v := act3 σ (Level3Moduli.lineVec k)
      have hv_eq : v = (matOf σ).mulVec (Level3Moduli.lineVec k) := (hmat_mulVec σ _).symm
      have hv_ne0 : v ≠ 0 := by
        intro h0
        have h1 : act3 σ⁻¹ v = 0 := by rw [h0, map_zero]
        have h2 : act3 σ⁻¹ v = Level3Moduli.lineVec k := by
          rw [← hmat_mulVec, hv_eq, Matrix.mulVec_mulVec, ← hmat_mul, inv_mul_cancel, hmat_one,
            Matrix.one_mulVec]
        rw [h2] at h1
        fin_cases k <;> simp [Level3Moduli.lineVec] at h1
      have hpm : v = Level3Moduli.lineVec (Level3Moduli.actLine (matOf σ) k) ∨
          v = -(Level3Moduli.lineVec (Level3Moduli.actLine (matOf σ) k)) := by
        simpa [Level3Moduli.actLine, ← hv_eq] using Level3Moduli.vecToLine_spec v hv_ne0
      have hpt_eq : ρWK σ (bEquiv (Level3Moduli.lineVec k)).val = (bEquiv v).val := by
        change ρWK σ (bEquiv (Level3Moduli.lineVec k)).val =
          (bEquiv (bEquiv.symm ⟨ρWK σ (bEquiv (Level3Moduli.lineVec k)).val, _⟩)).val
        rw [bEquiv.apply_symm_apply]
      have hQ_pm : (bEquiv v).val = P0 (π0 (Level3Moduli.actLine (matOf σ) k)) ∨
          (bEquiv v).val = -(P0 (π0 (Level3Moduli.actLine (matOf σ) k))) := by
        rcases hpm with h | h
        · rw [h]; exact hπ0 _
        · rw [h, map_neg]
          rcases hπ0 (Level3Moduli.actLine (matOf σ) k) with ha | ha
          · exact Or.inr (by simp [ha])
          · exact Or.inl (by simp [ha])
      have hlhs_x : ∃ y' h', ρWK σ (bEquiv (Level3Moduli.lineVec k)).val = .some (σ.toAlgHom (r k)) y' h' := by
        rcases hπ0 k with ha | ha
        · rw [ha]
          obtain ⟨h', hh'⟩ := hρWK_some σ (r0 (π0 k)) (y0 (π0 k)) _
          exact ⟨σ.toAlgHom (y0 (π0 k)), h', hh'⟩
        · rw [ha, map_neg]
          obtain ⟨h', hh'⟩ := hρWK_some σ (r0 (π0 k)) (y0 (π0 k)) _
          rw [hh', Level3Moduli.short_neg_some]
          exact ⟨-(σ.toAlgHom (y0 (π0 k))), _, rfl⟩
      obtain ⟨y', h', hlhs⟩ := hlhs_x
      rw [hpt_eq] at hlhs
      rcases hQ_pm with h | h
      · rw [h] at hlhs
        exact (WeierstrassCurve.Affine.Point.some.inj hlhs).1.symm
      · rw [h] at hlhs
        dsimp [P0] at hlhs
        exact (WeierstrassCurve.Affine.Point.some.inj hlhs).1.symm
    -- Vieta's formulas for ψ = ∏ (X - r k)
    have hψ_prod : ψ = ∏ k : Fin 4, (Polynomial.X - Polynomial.C (r k)) :=
      hψ_prod_of r hr_inj (fun k ↦ hr0_root (π0 k))
    have hvieta :
        r 0 + r 1 + r 2 + r 3 = 0 ∧
        r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3 = 2 * A_K ∧
        r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3 = -4 * B_K ∧
        r 0 * r 1 * r 2 * r 3 = -A_K ^ 2 / 3 := by
      have hexp : ∏ k : Fin 4, (Polynomial.X - Polynomial.C (r k)) =
          Polynomial.X ^ 4 -
          Polynomial.C (r 0 + r 1 + r 2 + r 3) * Polynomial.X ^ 3 +
          Polynomial.C (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3) * Polynomial.X ^ 2 -
          Polynomial.C (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3) * Polynomial.X +
          Polynomial.C (r 0 * r 1 * r 2 * r 3) := by
        rw [Fin.prod_univ_four]; simp only [map_add, map_mul]; ring
      rw [hexp] at hψ_prod
      have hc3 := congrArg (fun p : Polynomial (AlgebraicClosure ℚ) ↦ p.coeff 3) hψ_prod
      have hc2 := congrArg (fun p : Polynomial (AlgebraicClosure ℚ) ↦ p.coeff 2) hψ_prod
      have hc1 := congrArg (fun p : Polynomial (AlgebraicClosure ℚ) ↦ p.coeff 1) hψ_prod
      have hc0 := congrArg (fun p : Polynomial (AlgebraicClosure ℚ) ↦ p.coeff 0) hψ_prod
      simp only [ψ, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc3 hc2 hc1 hc0
      norm_num at hc3 hc2 hc1 hc0
      refine ⟨by linear_combination hc3, by linear_combination -hc2,
        by linear_combination hc1, by linear_combination -hc0⟩
    -- Construct √(-3) from δ = ∏_{i < j} (r i - r j)
    let δ : AlgebraicClosure ℚ :=
      (r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 1 - r 2) * (r 1 - r 3) * (r 2 - r 3)
    have hδ_sq : δ ^ 2 = -256 / 27 * (4 * A_K ^ 3 + 27 * B_K ^ 2) ^ 2 :=
      Level3Moduli.quartic_disc_identity A_K B_K (r 0) (r 1) (r 2) (r 3)
        hvieta.1 hvieta.2.1 hvieta.2.2.1 hvieta.2.2.2
    let ω₀ : AlgebraicClosure ℚ := 9 * δ / (16 * (4 * A_K ^ 3 + 27 * B_K ^ 2))
    have hω₀_sq : ω₀ ^ 2 = -3 := by
      dsimp [ω₀]
      rw [div_pow, mul_pow, hδ_sq]
      field_simp [hD_K]
      ring
    have hσ_ω₀ : ∀ σ, σ.toAlgHom ω₀ =
        (Level3Moduli.permSign4 (Level3Moduli.actLine (matOf σ)) : AlgebraicClosure ℚ) * ω₀ := by
      intro σ
      have hact_inj : Function.Injective (Level3Moduli.actLine (matOf σ)) := by
        intro i j hij
        have h1 : σ.toAlgHom (r i) = σ.toAlgHom (r j) := by rw [hσ_r, hσ_r, hij]
        exact hr_inj (σ.toAlgHom.injective h1)
      have hσ_δ : σ.toAlgHom δ =
          (Level3Moduli.permSign4 (Level3Moduli.actLine (matOf σ)) : AlgebraicClosure ℚ) * δ := by
        dsimp [δ]
        simp only [map_mul, map_sub, hσ_r]
        exact Level3Moduli.perm_delta_eq r (Level3Moduli.actLine (matOf σ)) hact_inj
      dsimp [ω₀]
      have hD_fix : σ.toAlgHom (4 * A_K ^ 3 + 27 * B_K ^ 2) = 4 * A_K ^ 3 + 27 * B_K ^ 2 := by
        have hAf : σ.toAlgHom A_K = A_K := σ.commutes (A : ℚ)
        have hBf : σ.toAlgHom B_K = B_K := σ.commutes (B : ℚ)
        simp only [map_add, map_mul, map_pow, map_ofNat, hAf, hBf]
      rw [map_div₀, map_mul, map_ofNat, hσ_δ, map_mul, map_ofNat, hD_fix]
      ring
    -- Verify the 4 hypotheses of `gl2_f3_stable_pair` for G = Set.range matOf
    have hG_nofix : ∀ i : Fin 4, ∃ g ∈ Set.range matOf, Level3Moduli.actLine g i ≠ i := by
      intro i
      by_contra hfix
      push Not at hfix
      apply hno3
      let P : W.galoisRepresentation.V := eWK.symm (bEquiv (Level3Moduli.lineVec i)).val
      let H3 : AddSubgroup W.galoisRepresentation.V := AddSubgroup.zmultiples P
      have h3P : (3 : ℕ) • P = 0 := by
        dsimp [P]; rw [← map_nsmul, (bEquiv (Level3Moduli.lineVec i)).property, map_zero]
      have hP_ne0 : P ≠ 0 := by
        intro h0; apply hline_ne0 i; exact eWK.symm.injective (h0.trans (map_zero eWK.symm).symm)
      have hordP : addOrderOf P = 3 := by
        have hdvd : addOrderOf P ∣ 3 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3P
        have hne1 : addOrderOf P ≠ 1 := fun h1 ↦
          hP_ne0 (by simpa [h1] using addOrderOf_nsmul_eq_zero P)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
        · exact absurd h1 hne1
        · exact h3
      refine ⟨H3, ?_, ?_⟩
      · change Nat.card (AddSubgroup.zmultiples P) = 3
        rw [Nat.card_zmultiples, hordP]
      · intro σ Q hQH
        obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQH
        rw [map_zsmul]
        apply H3.zsmul_mem
        -- Show ρ σ P ∈ {P, -P} ⊆ H3
        have hact : Level3Moduli.actLine (matOf σ) i = i := hfix (matOf σ) ⟨σ, rfl⟩
        have hvec := Level3Moduli.vecToLine_spec ((matOf σ).mulVec (Level3Moduli.lineVec i)) (by
          intro h0
          have h1 : (matOf σ⁻¹ * matOf σ).mulVec (Level3Moduli.lineVec i) = 0 := by
            rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
          rw [← hmat_mul, inv_mul_cancel, hmat_one, Matrix.one_mulVec] at h1
          fin_cases i <;> simp [Level3Moduli.lineVec] at h1)
        change _ = Level3Moduli.lineVec (Level3Moduli.actLine (matOf σ) i) ∨
          _ = -(Level3Moduli.lineVec (Level3Moduli.actLine (matOf σ) i)) at hvec
        rw [hact, hmat_mulVec] at hvec
        have hpt : ρWK σ (bEquiv (Level3Moduli.lineVec i)).val = (bEquiv (Level3Moduli.lineVec i)).val ∨
            ρWK σ (bEquiv (Level3Moduli.lineVec i)).val = -((bEquiv (Level3Moduli.lineVec i)).val) := by
          have h1 : (bEquiv (act3 σ (Level3Moduli.lineVec i))).val = ρWK σ (bEquiv (Level3Moduli.lineVec i)).val := by
            change (bEquiv (bEquiv.symm ⟨ρWK σ (bEquiv (Level3Moduli.lineVec i)).val, _⟩)).val = _
            rw [bEquiv.apply_symm_apply]
          rw [← h1]
          rcases hvec with h | h
          · left; rw [h]
          · right; rw [h, map_neg]; rfl
        have hpt' : W.galoisRepresentation.ρ σ P = P ∨ W.galoisRepresentation.ρ σ P = -P := by
          rcases hpt with h | h
          · left; exact eWK.injective (by simpa [P, ρWK] using h)
          · right; exact eWK.injective (by simpa [P, ρWK, map_neg] using h)
        rcases hpt' with h | h
        · rw [h]; exact AddSubgroup.mem_zmultiples P
        · rw [h]; exact H3.neg_mem (AddSubgroup.mem_zmultiples P)
    have hG_comm : ∀ a ∈ Set.range matOf, ∀ b ∈ Set.range matOf,
        a.det = 1 → b.det = 1 → a * b = b * a := by
      rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ hσ1 hτ1
      have hfix_w : ∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w := by
        intro w hw
        have hpm : w = ω₀ ∨ w = -ω₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hω₀_sq.symm)
        have hσω : σ.toAlgHom ω₀ = ω₀ := by
          rw [hσ_ω₀, (Level3Moduli.permSign4_eq_det (matOf σ) (hmat_det σ)).1 hσ1]; simp
        have hτω : τ.toAlgHom ω₀ = ω₀ := by
          rw [hσ_ω₀, (Level3Moduli.permSign4_eq_det (matOf τ) (hmat_det τ)).1 hτ1]; simp
        rcases hpm with rfl | rfl
        · exact ⟨hσω, hτω⟩
        · exact ⟨by rw [map_neg, hσω], by rw [map_neg, hτω]⟩
      rw [← hmat_mul, ← hmat_mul]
      apply Matrix.ext_col
      intro j
      have h1 : (matOf (σ * τ)).mulVec (Pi.single j 1) = (matOf (τ * σ)).mulVec (Pi.single j 1) := by
        rw [hmat_mulVec, hmat_mulVec]
        dsimp [act3]
        congr 1; apply Subtype.ext
        dsimp only
        rw [hρWK_mul, hρWK_mul]
        have hQ3 : (3 : ℕ) • (eWK.symm (bEquiv (Pi.single j 1)).val : W.galoisRepresentation.V) = 0 := by
          rw [← map_nsmul, (bEquiv (Pi.single j 1)).property, map_zero]
        have hc := hcomm3 σ τ hfix_w _ hQ3
        change eWK (W.galoisRepresentation.ρ σ (eWK.symm (eWK (W.galoisRepresentation.ρ τ (eWK.symm _))))) =
          eWK (W.galoisRepresentation.ρ τ (eWK.symm (eWK (W.galoisRepresentation.ρ σ (eWK.symm _)))))
        rw [eWK.symm_apply_apply, eWK.symm_apply_apply, hc]
      simpa [Matrix.mulVec_single] using h1
    have hG_conj : ∃ c ∈ Set.range matOf, c.det = 2 ∧ c * c = 1 := by
      obtain ⟨c, hc_inv, hc_w⟩ := Level3Moduli.exists_complex_conj_algEquiv
      refine ⟨matOf c, ⟨c, rfl⟩, ?_, ?_⟩
      · rcases Level3Moduli.det_eq_one_or_two (matOf c) (hmat_det c) with h1 | h2
        · exfalso
          have h1' : c.toAlgHom ω₀ = ω₀ := by
            rw [hσ_ω₀, (Level3Moduli.permSign4_eq_det (matOf c) (hmat_det c)).1 h1]; simp
          have h2' : c.toAlgHom ω₀ = -ω₀ := hc_w ω₀ hω₀_sq
          have hω0 : ω₀ = 0 := by
            have : (2 : AlgebraicClosure ℚ) * ω₀ = 0 := by linear_combination h1'.symm.trans h2'
            exact (mul_eq_zero.mp this).resolve_left two_ne_zero
          rw [hω0] at hω₀_sq; norm_num at hω₀_sq
        · exact h2
      · rw [← hmat_mul]
        have hcc : c * c = 1 := AlgEquiv.ext fun x ↦ hc_inv x
        rw [hcc, hmat_one]
    obtain ⟨S, hScard, hSstab⟩ := Level3Moduli.gl2_f3_stable_pair (Set.range matOf)
      (by rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩; exact ⟨σ * τ, hmat_mul σ τ⟩)
      (by rintro _ ⟨σ, rfl⟩; exact hmat_det σ)
      hG_nofix hG_comm hG_conj
    -- Extract the two Galois-stable quadratic factors from S and Sᶜ
    obtain ⟨i₁, i₂, hi₁₂, hSeq⟩ := Finset.card_eq_two.mp hScard
    have hSc_card : Sᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    obtain ⟨j₁, j₂, hj₁₂, hSceq⟩ := Finset.card_eq_two.mp hSc_card
    have hS_orb : ∀ σ, (Level3Moduli.actLine (matOf σ) i₁ = i₁ ∧ Level3Moduli.actLine (matOf σ) i₂ = i₂) ∨
        (Level3Moduli.actLine (matOf σ) i₁ = i₂ ∧ Level3Moduli.actLine (matOf σ) i₂ = i₁) := by
      intro σ
      have h1 : Level3Moduli.actLine (matOf σ) i₁ ∈ S := hSstab (matOf σ) ⟨σ, rfl⟩ i₁ (by simp [hSeq])
      have h2 : Level3Moduli.actLine (matOf σ) i₂ ∈ S := hSstab (matOf σ) ⟨σ, rfl⟩ i₂ (by simp [hSeq])
      have hne : Level3Moduli.actLine (matOf σ) i₁ ≠ Level3Moduli.actLine (matOf σ) i₂ := by
        intro he; apply hi₁₂
        exact hr_inj (σ.injective (by
          change σ.toAlgHom (r i₁) = σ.toAlgHom (r i₂); rw [hσ_r, hσ_r, he]))
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact (hne (h1.trans h2.symm)).elim
    have hSc_orb : ∀ σ, (Level3Moduli.actLine (matOf σ) j₁ = j₁ ∧ Level3Moduli.actLine (matOf σ) j₂ = j₂) ∨
        (Level3Moduli.actLine (matOf σ) j₁ = j₂ ∧ Level3Moduli.actLine (matOf σ) j₂ = j₁) := by
      intro σ
      have hmem_c : ∀ k ∈ Sᶜ, Level3Moduli.actLine (matOf σ) k ∈ Sᶜ := by
        intro k hk
        rw [Finset.mem_compl] at hk ⊢
        intro hin
        apply hk
        have hback := hSstab (matOf σ⁻¹) ⟨σ⁻¹, rfl⟩ _ hin
        rwa [← Level3Moduli.actLine_mul _ _ (hmat_det σ), ← hmat_mul, inv_mul_cancel, hmat_one,
          Level3Moduli.actLine_one] at hback
      have h1 := hmem_c j₁ (by simp [hSceq])
      have h2 := hmem_c j₂ (by simp [hSceq])
      have hne : Level3Moduli.actLine (matOf σ) j₁ ≠ Level3Moduli.actLine (matOf σ) j₂ := by
        intro he; apply hj₁₂
        exact hr_inj (σ.injective (by
          change σ.toAlgHom (r j₁) = σ.toAlgHom (r j₂); rw [hσ_r, hσ_r, he]))
      rw [hSceq, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact (hne (h1.trans h2.symm)).elim
    obtain ⟨p, hp⟩ : ∃ p : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) p = -(r i₁ + r i₂) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (-(r i₁ + r i₂))).mpr fun σ ↦ by
        let σ' : Field.absoluteGaloisGroup ℚ := σ
        rw [map_neg, map_add]
        have hr1 : σ (r i₁) = r (Level3Moduli.actLine (matOf σ') i₁) := hσ_r σ' i₁
        have hr2 : σ (r i₂) = r (Level3Moduli.actLine (matOf σ') i₂) := hσ_r σ' i₂
        rw [hr1, hr2]
        rcases hS_orb σ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        rw [add_comm]
    obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = r i₁ * r i₂ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (r i₁ * r i₂)).mpr fun σ ↦ by
        let σ' : Field.absoluteGaloisGroup ℚ := σ
        rw [map_mul]
        have hr1 : σ (r i₁) = r (Level3Moduli.actLine (matOf σ') i₁) := hσ_r σ' i₁
        have hr2 : σ (r i₂) = r (Level3Moduli.actLine (matOf σ') i₂) := hσ_r σ' i₂
        rw [hr1, hr2]
        rcases hS_orb σ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        rw [mul_comm]
    obtain ⟨r_val, hr_val⟩ : ∃ r_val : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) r_val = r j₁ * r j₂ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (r j₁ * r j₂)).mpr fun σ ↦ by
        let σ' : Field.absoluteGaloisGroup ℚ := σ
        rw [map_mul]
        have hr1 : σ (r j₁) = r (Level3Moduli.actLine (matOf σ') j₁) := hσ_r σ' j₁
        have hr2 : σ (r j₂) = r (Level3Moduli.actLine (matOf σ') j₂) := hσ_r σ' j₂
        rw [hr1, hr2]
        rcases hSc_orb σ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        rw [mul_comm]
    have hsplit_prod : ψ =
        (Polynomial.X ^ 2 + Polynomial.C (-(r i₁ + r i₂)) * Polynomial.X + Polynomial.C (r i₁ * r i₂)) *
        (Polynomial.X ^ 2 + Polynomial.C (-(r j₁ + r j₂)) * Polynomial.X + Polynomial.C (r j₁ * r j₂)) := by
      have huc : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
      rw [hψ_prod, ← huc, Finset.prod_union disjoint_compl_right,
        hSceq, hSeq, Finset.prod_pair hi₁₂, Finset.prod_pair hj₁₂]
      simp only [map_neg, map_add, map_mul]; ring
    obtain ⟨hrel1, hrel2, hrel3⟩ := Level3Moduli.quartic_factor_coeffs A_K B_K
      (-(r i₁ + r i₂)) (r i₁ * r i₂) (-(r j₁ + r j₂)) (r j₁ * r j₂) hsplit_prod
    refine ⟨p, q, r_val, ?_, ?_, ?_⟩
    · apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, hp, hq, hr_val, A_K] using hrel1
    · apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      simpa only [map_sub, map_mul, map_ofNat, hp, hq, hr_val, B_K] using hrel2
    · apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      simpa only [map_neg, map_mul, map_pow, map_ofNat, hq, hr_val, A_K] using hrel3
