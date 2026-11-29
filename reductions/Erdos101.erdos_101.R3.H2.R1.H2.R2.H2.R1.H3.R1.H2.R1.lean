import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1

/-!
# Crossing-Quadruple Amplification and Correspondence Rigidity for Three Curves

This reduction decomposes `Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H3.R1.H2` (the proper
collinear-triple bound `T.card ^ 6 ≤ K * n ^ 11` of Raz, Sharir, and de Zeeuw, arXiv:1504.05012,
Theorem 6.1) along the algebraic correspondence method of Raz-Sharir-de Zeeuw and Pach-de Zeeuw
(arXiv:1308.0177).

Previously we needed a uniform `O_d(n ^ (11 / 6))` bound on collinear triples across three
disjoint point sets `S0, S1, S2` on complex-irreducible plane curves `G0, G1, G2` of degree
`2 ≤ deg ≤ d` that are not all three associated cubics.

This file proves unconditionally in Lean:
1. Descent of irreducibility from `ℂ[X₀, X₁]` to `ℝ[X₀, X₁]` (`irreducible_of_map_complex`).
2. Equivalence between vanishing determinant and affine collinearity (`mem_line_iff_det_eq`).
3. Uniform Bézout line caps (`curve_line_card_le`, `curve_line_finite_card_le`): every affine line
   meets the real zero locus of an irreducible polynomial of degree `2 ≤ deg ≤ d` in at most `d`
   points.
4. Cauchy-Schwarz crossing-quadruple amplification (`triples_sq_le_quadruples`): grouping triples
   by `r ∈ S2`, bounding same-line pairs by `d ^ 2 * T.card`, and injecting distinct-line pairs
   into the off-diagonal semi-algebraic crossing graph `Q ⊆ (S0 × S0) × (S1 × S1)` eliminates the
   third point set `S2` and proves `T.card ^ 2 ≤ d ^ 2 * n * T.card + n * Q.card`.
5. Linear exceptional-locus degree bound (`vertex_quadruple_deg_le`): every pair `v ∈ S1 × S1`
   has crossing-quadruple degree at most `d ^ 2 * n`, so any linear-sized exceptional locus `Bad`
   (`Bad.card ≤ M * n`) contributes at most `d ^ 2 * M * n ^ 2` crossing quadruples.

It now suffices to prove two decoupled statements on `(S0, S1)` alone:
- `H1` (Algebraic 3-curve correspondence rigidity): outside a linear-sized exceptional locus
  `Bad ⊆ S1 × S1` (`Bad.card ≤ M * n`), every good pair in `(S1 × S1) \ Bad` shares more than `M`
  common crossing neighbors in `S0 × S0` with at most `M` other good pairs.
- `H2` (Bounded-overlap semi-algebraic curve-product incidence bound): for real-irreducible curves
  `G0, G1, G2` of degree `2 ≤ deg ≤ d`, any bounded-overlap subset `Good ⊆ S1 × S1` has at most
  `C ^ (1 / 3) * n ^ (8 / 3)` crossing-quadruple incidences with `S0 × S0`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

/-- Algebraic correspondence rigidity for three complex-irreducible curves of degree `2 ≤ deg ≤ d`
not all associated to the same cubic: outside an exceptional set `Bad ⊆ S1 × S1` of size at most
`M * n`, every good pair shares more than `M` common `Z(G2)`-crossing neighbors in `S0 × S0` with
at most `M` other good pairs. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, ∀ n : ℕ, ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible (G0.map (algebraMap ℝ ℂ)) →
    Irreducible (G1.map (algebraMap ℝ ℂ)) →
    Irreducible (G2.map (algebraMap ℝ ℂ)) →
    2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
    2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
    ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
    ∀ S0 S1 : Finset ℝ²,
      S0.card ≤ n → S1.card ≤ n → Disjoint S0 S1 →
      (∀ p ∈ S0, eval (fun i => p i) G0 = 0) →
      (∀ p ∈ S1, eval (fun i => p i) G1 = 0) →
      let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
        u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
          ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
            r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
            r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
      ∃ Bad : Finset (ℝ² × ℝ²), Bad ⊆ S1 ×ˢ S1 ∧ Bad.card ≤ M * n ∧
        ∀ v ∈ (S1 ×ˢ S1) \ Bad,
          (((S1 ×ˢ S1) \ Bad).filter (fun v' =>
            M < ((S0 ×ˢ S0).filter (fun u => R u v ∧ R u v')).card)).card ≤ M

/-- Semi-algebraic `K_{s,s}`-free incidence bound on products of real-irreducible plane curves:
for any subset `Good ⊆ S1 × S1` with bounded `(> M)`-overlap on `S0 × S0`, the number of
`Z(G2)`-crossing quadruple incidences is `O_{d,M}(n ^ (8 / 3))`. -/
def H2 : Prop :=
  ∀ d M : ℕ, ∃ C : ℕ, ∀ n : ℕ, ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible G0 → Irreducible G1 → Irreducible G2 →
    2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
    2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
    ∀ S0 S1 : Finset ℝ²,
      S0.card ≤ n → S1.card ≤ n → Disjoint S0 S1 →
      (∀ p ∈ S0, eval (fun i => p i) G0 = 0) →
      (∀ p ∈ S1, eval (fun i => p i) G1 = 0) →
      let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
        u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
          ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
            r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
            r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
      ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S1 ×ˢ S1 →
        (∀ v ∈ Good,
          (Good.filter (fun v' =>
            M < ((S0 ×ˢ S0).filter (fun u => R u v ∧ R u v')).card)).card ≤ M) →
        (∑ v ∈ Good, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ^ 3 ≤ C * n ^ 8

/- ### Section 1. Descent of irreducibility from `ℂ` to `ℝ` and Bézout line caps -/

lemma totalDegree_map_complex (A : MvPolynomial (Fin 2) ℝ) :
    (A.map (algebraMap ℝ ℂ)).totalDegree = A.totalDegree := by
  have hsup : (A.map (algebraMap ℝ ℂ)).support = A.support := by
    ext m
    simp only [mem_support_iff, coeff_map, ne_eq, map_eq_zero]
  simp only [MvPolynomial.totalDegree, hsup]

lemma isUnit_of_isUnit_map_complex {A : MvPolynomial (Fin 2) ℝ}
    (h : IsUnit (A.map (algebraMap ℝ ℂ))) : IsUnit A := by
  obtain ⟨u, hu⟩ := h
  have hdeg1 : ((u : MvPolynomial (Fin 2) ℂ) * ↑(u⁻¹)).totalDegree = 0 := by simp
  rw [MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero] at hdeg1
  have hu_deg : (u : MvPolynomial (Fin 2) ℂ).totalDegree = 0 := by omega
  have hA_deg : A.totalDegree = 0 := by
    rw [← totalDegree_map_complex A, ← hu]
    exact hu_deg
  have hAC : A = C (coeff 0 A) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA_deg
  have hc0 : coeff 0 A ≠ 0 := by
    intro hc
    apply u.ne_zero
    rw [hu, hAC, hc, map_zero]
    exact map_zero (MvPolynomial.map (algebraMap ℝ ℂ))
  rw [hAC]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

lemma irreducible_of_map_complex {G : MvPolynomial (Fin 2) ℝ}
    (hG : Irreducible (G.map (algebraMap ℝ ℂ))) : Irreducible G := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    exact hG.not_isUnit (hu.map (MvPolynomial.map (algebraMap ℝ ℂ)))
  · intro A B hAB
    have hmap : G.map (algebraMap ℝ ℂ) =
        A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
      rw [hAB]
      exact map_mul (MvPolynomial.map (algebraMap ℝ ℂ)) A B
    rcases hG.isUnit_or_isUnit hmap with hAu | hBu
    · exact Or.inl (isUnit_of_isUnit_map_complex hAu)
    · exact Or.inr (isUnit_of_isUnit_map_complex hBu)

lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mem_line_iff_det_eq {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
  constructor
  · exact OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1.det_eq_of_mem_line
  · intro hdet
    have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hpq (r2_ext (by linarith [h.1]) (by linarith [h.2]))
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rcases hne with hdx | hdy
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply r2_ext
      · change (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = r 0
        field_simp [hdx]
        ring
      · change (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = r 1
        field_simp [hdx]
        linarith
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply r2_ext
      · change (r 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = r 0
        field_simp [hdy]
        linarith
      · change (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = r 1
        field_simp [hdy]
        ring

lemma curve_line_card_le {G : MvPolynomial (Fin 2) ℝ} (hG : Irreducible G)
    (hlo : 2 ≤ G.totalDegree) {d : ℕ} (hhi : G.totalDegree ≤ d)
    {S : Finset ℝ²} (hS : ∀ p ∈ S, eval (fun i => p i) G = 0)
    {a b : ℝ²} (hab : a ≠ b) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ d := by
  by_contra! hgt
  have hlt : G.totalDegree < (S.filter (fun p => p ∈ line[ℝ, a, b])).card :=
    lt_of_le_of_lt hhi hgt
  exact OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.bezout_line_irreducible hG hlo hab hlt
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hS p (Finset.mem_filter.mp hp).1)

lemma curve_line_finite_card_le {G : MvPolynomial (Fin 2) ℝ} (hG : Irreducible G)
    (hlo : 2 ≤ G.totalDegree) {d : ℕ} (hhi : G.totalDegree ≤ d)
    {a b : ℝ²} (hab : a ≠ b) :
    ∃ Z : Finset ℝ², Z.card ≤ d ∧
      ∀ r : ℝ², eval (fun i => r i) G = 0 ∧ r ∈ line[ℝ, a, b] → r ∈ Z := by
  let s : Set ℝ² := {r : ℝ² | eval (fun i => r i) G = 0 ∧ r ∈ line[ℝ, a, b]}
  have hs_fin : s.Finite := by
    by_contra hinf
    have hi : s.Infinite := hinf
    obtain ⟨T, hTs, hTcard⟩ := hi.exists_subset_card_eq (G.totalDegree + 1)
    exact OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.bezout_line_irreducible hG hlo hab
      (by omega : G.totalDegree < T.card)
      (fun p hp => (hTs hp).2)
      (fun p hp => (hTs hp).1)
  refine ⟨hs_fin.toFinset, ?_, fun r hr => hs_fin.mem_toFinset.mpr hr⟩
  by_contra! hgt
  exact OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.bezout_line_irreducible hG hlo hab
    (lt_of_le_of_lt hhi hgt)
    (fun p hp => (hs_fin.mem_toFinset.mp hp).2)
    (fun p hp => (hs_fin.mem_toFinset.mp hp).1)

/- ### Section 2. Line uniqueness, Cauchy-Schwarz, and crossing-quadruple bounds -/

lemma unique_line_inter {a b c d r₁ r₂ : ℝ²}
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d])
    (h1a : r₁ ∈ line[ℝ, a, b]) (h1c : r₁ ∈ line[ℝ, c, d])
    (h2a : r₂ ∈ line[ℝ, a, b]) (h2c : r₂ ∈ line[ℝ, c, d]) : r₁ = r₂ := by
  by_contra hr
  have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne h1a h2a hr
  have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne h1c h2c hr
  exact hne (e1.symm.trans e2)

lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := by
  have hR : (∑ x ∈ S, (f x : ℝ)) ^ 2 ≤
      (∑ _x ∈ S, (1 : ℝ) ^ 2) * ∑ x ∈ S, (f x : ℝ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => (f x : ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hR
  exact_mod_cast hR

lemma add_cube_le_four_mul (a b : ℕ) : (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
  have hZ : ((a : ℤ) + (b : ℤ)) ^ 3 ≤ 4 * (a : ℤ) ^ 3 + 4 * (b : ℤ) ^ 3 := by
    have hnn : 0 ≤ 3 * ((a : ℤ) + (b : ℤ)) * ((a : ℤ) - (b : ℤ)) ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg _)
    linarith [show 4 * (a : ℤ) ^ 3 + 4 * (b : ℤ) ^ 3 - ((a : ℤ) + (b : ℤ)) ^ 3 =
      3 * ((a : ℤ) + (b : ℤ)) * ((a : ℤ) - (b : ℤ)) ^ 2 by ring]
  exact_mod_cast hZ

lemma disjoint_ne {S T : Finset ℝ²} (hd : Disjoint S T) {x y : ℝ²}
    (hx : x ∈ S) (hy : y ∈ T) : x ≠ y := by
  rintro rfl
  exact Finset.disjoint_left.mp hd hx hy

lemma vertex_quadruple_deg_le {d n : ℕ} {G0 G2 : MvPolynomial (Fin 2) ℝ}
    (hi0 : Irreducible G0) (hi2 : Irreducible G2)
    (hlo0 : 2 ≤ G0.totalDegree) (hhi0 : G0.totalDegree ≤ d)
    (hlo2 : 2 ≤ G2.totalDegree) (hhi2 : G2.totalDegree ≤ d)
    {S0 S1 : Finset ℝ²} (hs0 : S0.card ≤ n) (hd01 : Disjoint S0 S1)
    (hz0 : ∀ p ∈ S0, eval (fun i => p i) G0 = 0)
    {v : ℝ² × ℝ²} (hv : v ∈ S1 ×ˢ S1) :
    ((S0 ×ˢ S0).filter (fun u : ℝ² × ℝ² =>
      u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
          r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
          r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2])).card ≤ d ^ 2 * n := by
  let R : ℝ² × ℝ² → Prop := fun u =>
    u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
        r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
        r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
  obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
  have hrow : ∀ p₁ ∈ S0, (S0.filter (fun p₂ => R (p₁, p₂))).card ≤ d ^ 2 := by
    intro p₁ hp₁
    have hpv1 : p₁ ≠ v.1 := disjoint_ne hd01 hp₁ hv1
    obtain ⟨Z, hZcard, hZmem⟩ := curve_line_finite_card_le hi2 hlo2 hhi2 hpv1
    let Z' := Z.filter (fun r => r ≠ v.2)
    have hZ'card : Z'.card ≤ d := (Finset.card_le_card (Finset.filter_subset _ _)).trans hZcard
    have hsub : S0.filter (fun p₂ => R (p₁, p₂)) ⊆
        Z'.biUnion (fun r => S0.filter (fun p₂ => p₂ ∈ line[ℝ, r, v.2])) := by
      intro p₂ hp₂
      obtain ⟨hp₂S, _, _, _, _, _, r, hrG, _, _, _, hrv2, hr1, hr2⟩ := Finset.mem_filter.mp hp₂
      have hrZ' : r ∈ Z' := Finset.mem_filter.mpr ⟨hZmem r ⟨hrG, hr1⟩, hrv2⟩
      have hline_eq : line[ℝ, r, v.2] = line[ℝ, p₂, v.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hr2 (right_mem_affineSpan_pair ℝ p₂ v.2) hrv2
      refine Finset.mem_biUnion.mpr ⟨r, hrZ', Finset.mem_filter.mpr ⟨hp₂S, ?_⟩⟩
      rw [hline_eq]
      exact left_mem_affineSpan_pair ℝ p₂ v.2
    calc
      (S0.filter (fun p₂ => R (p₁, p₂))).card
          ≤ (Z'.biUnion (fun r => S0.filter (fun p₂ => p₂ ∈ line[ℝ, r, v.2]))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Z', (S0.filter (fun p₂ => p₂ ∈ line[ℝ, r, v.2])).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Z', d := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact curve_line_card_le hi0 hlo0 hhi0 hz0 (Finset.mem_filter.mp hr).2
      _ = Z'.card * d := by simp
      _ ≤ d * d := Nat.mul_le_mul_right d hZ'card
      _ = d ^ 2 := by ring
  have hprod : ((S0 ×ˢ S0).filter R).card = ∑ p₁ ∈ S0, (S0.filter (fun p₂ => R (p₁, p₂))).card := by
    calc
      ((S0 ×ˢ S0).filter R).card = ∑ u ∈ S0 ×ˢ S0, if R u then 1 else 0 := by
        rw [← Finset.sum_filter]; simp
      _ = ∑ p₁ ∈ S0, ∑ p₂ ∈ S0, if R (p₁, p₂) then 1 else 0 := Finset.sum_product ..
      _ = ∑ p₁ ∈ S0, (S0.filter (fun p₂ => R (p₁, p₂))).card := by
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [← Finset.sum_filter]; simp
  calc
    ((S0 ×ˢ S0).filter R).card
        = ∑ p₁ ∈ S0, (S0.filter (fun p₂ => R (p₁, p₂))).card := hprod
    _ ≤ ∑ _p₁ ∈ S0, d ^ 2 := Finset.sum_le_sum hrow
    _ = S0.card * d ^ 2 := by simp
    _ ≤ n * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hs0
    _ = d ^ 2 * n := by ring

lemma triples_sq_le_quadruples {d n : ℕ} {G0 G1 : MvPolynomial (Fin 2) ℝ}
    (hi0 : Irreducible G0) (hi1 : Irreducible G1)
    (hlo0 : 2 ≤ G0.totalDegree) (hhi0 : G0.totalDegree ≤ d)
    (hlo1 : 2 ≤ G1.totalDegree) (hhi1 : G1.totalDegree ≤ d)
    {G2 : MvPolynomial (Fin 2) ℝ}
    {S0 S1 S2 : Finset ℝ²} (hs2 : S2.card ≤ n)
    (hd01 : Disjoint S0 S1) (hd02 : Disjoint S0 S2) (hd12 : Disjoint S1 S2)
    (hz0 : ∀ p ∈ S0, eval (fun i => p i) G0 = 0)
    (hz1 : ∀ p ∈ S1, eval (fun i => p i) G1 = 0)
    (hz2 : ∀ p ∈ S2, eval (fun i => p i) G2 = 0) :
    let T := (S0 ×ˢ (S1 ×ˢ S2)).filter (fun ⟨p, q, r⟩ =>
      (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0))
    let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
      u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
          r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
          r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
    T.card ^ 2 ≤ d ^ 2 * n * T.card +
      n * (∑ v ∈ S1 ×ˢ S1, ((S0 ×ˢ S0).filter (fun u => R u v)).card) := by
  intro T R
  let detEq : ℝ² → ℝ² → ℝ² → Prop := fun p q r =>
    (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  let Tr : ℝ² → Finset (ℝ² × ℝ²) := fun r =>
    (S0 ×ˢ S1).filter (fun pq => detEq pq.1 pq.2 r)
  have hT_sum : T.card = ∑ r ∈ S2, (Tr r).card := by
    have hmap : Set.MapsTo (fun x : ℝ² × ℝ² × ℝ² => x.2.2) (T : Set (ℝ² × ℝ² × ℝ²)) (S2 : Set ℝ²) := by
      intro x hx
      exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun r hr => ?_
    refine Finset.card_nbij' (fun x => (x.1, x.2.1)) (fun y => (y.1, y.2, r)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxT, hxr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxprod, hxdet⟩ := Finset.mem_filter.mp hxT
      obtain ⟨hp, hqr⟩ := Finset.mem_product.mp hxprod
      obtain ⟨hq, _⟩ := Finset.mem_product.mp hqr
      subst hxr
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hxdet⟩
    · intro y hy
      obtain ⟨hyprod, hydet⟩ := Finset.mem_filter.mp hy
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hyprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩, hydet⟩, rfl⟩
    · intro x hx
      obtain ⟨_, hxr⟩ := Finset.mem_filter.mp hx
      rcases x with ⟨p, q, r'⟩
      dsimp only at hxr ⊢
      rw [hxr]
    · intro y _; rfl
  let Same : ℝ² → Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := fun r =>
    (Tr r ×ˢ Tr r).filter (fun ab => line[ℝ, ab.1.1, ab.1.2] = line[ℝ, ab.2.1, ab.2.2])
  let Diff : ℝ² → Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := fun r =>
    (Tr r ×ˢ Tr r).filter (fun ab => ¬ line[ℝ, ab.1.1, ab.1.2] = line[ℝ, ab.2.1, ab.2.2])
  have hsplit : ∀ r ∈ S2, (Tr r).card ^ 2 = (Same r).card + (Diff r).card := by
    intro r _
    have h := Finset.card_filter_add_card_filter_not
      (p := fun ab : (ℝ² × ℝ²) × (ℝ² × ℝ²) => line[ℝ, ab.1.1, ab.1.2] = line[ℝ, ab.2.1, ab.2.2])
      (s := Tr r ×ˢ Tr r)
    rw [Finset.card_product, ← sq] at h
    exact h.symm
  have hSame_le : ∀ r ∈ S2, (Same r).card ≤ d ^ 2 * (Tr r).card := by
    intro r _
    have hrow : ∀ a ∈ Tr r,
        ((Tr r).filter (fun b => line[ℝ, a.1, a.2] = line[ℝ, b.1, b.2])).card ≤ d ^ 2 := by
      intro a ha
      obtain ⟨ha0, ha1⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
      have ha_ne : a.1 ≠ a.2 := disjoint_ne hd01 ha0 ha1
      let L := line[ℝ, a.1, a.2]
      have hsub : (Tr r).filter (fun b => L = line[ℝ, b.1, b.2]) ⊆
          (S0.filter (fun p => p ∈ L)) ×ˢ (S1.filter (fun q => q ∈ L)) := by
        intro b hb
        obtain ⟨hbTr, hLb⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb0, hb1⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hbTr).1
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb0, ?_⟩, Finset.mem_filter.mpr ⟨hb1, ?_⟩⟩
        · rw [hLb]; exact left_mem_affineSpan_pair ℝ b.1 b.2
        · rw [hLb]; exact right_mem_affineSpan_pair ℝ b.1 b.2
      calc
        ((Tr r).filter (fun b => L = line[ℝ, b.1, b.2])).card
            ≤ ((S0.filter (fun p => p ∈ L)) ×ˢ (S1.filter (fun q => q ∈ L))).card :=
              Finset.card_le_card hsub
        _ = (S0.filter (fun p => p ∈ L)).card * (S1.filter (fun q => q ∈ L)).card :=
              Finset.card_product ..
        _ ≤ d * d := Nat.mul_le_mul
              (curve_line_card_le hi0 hlo0 hhi0 hz0 ha_ne)
              (curve_line_card_le hi1 hlo1 hhi1 hz1 ha_ne)
        _ = d ^ 2 := by ring
    have hprod : (Same r).card =
        ∑ a ∈ Tr r, ((Tr r).filter (fun b => line[ℝ, a.1, a.2] = line[ℝ, b.1, b.2])).card := by
      calc
        (Same r).card = ∑ ab ∈ Tr r ×ˢ Tr r,
            if line[ℝ, ab.1.1, ab.1.2] = line[ℝ, ab.2.1, ab.2.2] then 1 else 0 := by
          dsimp [Same]; rw [← Finset.sum_filter]; simp
        _ = ∑ a ∈ Tr r, ∑ b ∈ Tr r,
            if line[ℝ, a.1, a.2] = line[ℝ, b.1, b.2] then 1 else 0 := Finset.sum_product ..
        _ = ∑ a ∈ Tr r, ((Tr r).filter (fun b => line[ℝ, a.1, a.2] = line[ℝ, b.1, b.2])).card := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter]; simp
    calc
      (Same r).card = ∑ a ∈ Tr r,
          ((Tr r).filter (fun b => line[ℝ, a.1, a.2] = line[ℝ, b.1, b.2])).card := hprod
      _ ≤ ∑ _a ∈ Tr r, d ^ 2 := Finset.sum_le_sum hrow
      _ = (Tr r).card * d ^ 2 := by simp
      _ = d ^ 2 * (Tr r).card := by ring
  let Qset := ((S0 ×ˢ S0) ×ˢ (S1 ×ˢ S1)).filter (fun uv => R uv.1 uv.2)
  let Φ : (r : ℝ²) × ((ℝ² × ℝ²) × (ℝ² × ℝ²)) → (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
    fun x => ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))
  have hDiff_le : (∑ r ∈ S2, (Diff r).card) ≤ Qset.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · rintro ⟨r, ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩⟩ hx
      obtain ⟨hrS2, hdiff⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hprod, hneL⟩ := Finset.mem_filter.mp hdiff
      obtain ⟨h1Tr, h2Tr⟩ := Finset.mem_product.mp hprod
      obtain ⟨h1P, h1det⟩ := Finset.mem_filter.mp h1Tr
      obtain ⟨h2P, h2det⟩ := Finset.mem_filter.mp h2Tr
      obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1P
      obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2P
      dsimp only [Φ] at hneL ⊢
      have hpq1 : p₁ ≠ q₁ := disjoint_ne hd01 hp1 hq1
      have hpq2 : p₂ ≠ q₂ := disjoint_ne hd01 hp2 hq2
      have hrp1 : r ≠ p₁ := (disjoint_ne hd02 hp1 hrS2).symm
      have hrp2 : r ≠ p₂ := (disjoint_ne hd02 hp2 hrS2).symm
      have hrq1 : r ≠ q₁ := (disjoint_ne hd12 hq1 hrS2).symm
      have hrq2 : r ≠ q₂ := (disjoint_ne hd12 hq2 hrS2).symm
      have hrL1 : r ∈ line[ℝ, p₁, q₁] := (mem_line_iff_det_eq hpq1).mpr h1det
      have hrL2 : r ∈ line[ℝ, p₂, q₂] := (mem_line_iff_det_eq hpq2).mpr h2det
      have hp12 : p₁ ≠ p₂ := by
        intro heq
        subst heq
        have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p₁ q₁) hrL1 hrp1.symm
        have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p₁ q₂) hrL2 hrp1.symm
        exact hneL (e1.symm.trans e2)
      have hq12 : q₁ ≠ q₂ := by
        intro heq
        subst heq
        have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ p₁ q₁) hrL1 hrq1.symm
        have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ p₂ q₁) hrL2 hrq1.symm
        exact hneL (e1.symm.trans e2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, Finset.mem_product.mpr ⟨hq1, hq2⟩⟩, ?_⟩
      exact ⟨hp12, hq12, hpq1, hpq2, hneL, r, hz2 r hrS2, hrp1, hrq1, hrp2, hrq2, hrL1, hrL2⟩
    · rintro ⟨r₁, ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩⟩ hx₁ ⟨r₂, ⟨⟨p₁', q₁'⟩, ⟨p₂', q₂'⟩⟩⟩ hx₂ heq
      dsimp only [Φ] at heq
      obtain ⟨hpEq, hqEq⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqEq
      obtain ⟨hr₁S, hdiff₁⟩ := Finset.mem_sigma.mp hx₁
      obtain ⟨_, hdiff₂⟩ := Finset.mem_sigma.mp hx₂
      obtain ⟨hprod₁, hneL⟩ := Finset.mem_filter.mp hdiff₁
      obtain ⟨hprod₂, _⟩ := Finset.mem_filter.mp hdiff₂
      obtain ⟨h1Tr₁, h2Tr₁⟩ := Finset.mem_product.mp hprod₁
      obtain ⟨h1Tr₂, h2Tr₂⟩ := Finset.mem_product.mp hprod₂
      obtain ⟨h1P, h1det₁⟩ := Finset.mem_filter.mp h1Tr₁
      obtain ⟨h2P, h2det₁⟩ := Finset.mem_filter.mp h2Tr₁
      obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1P
      obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2P
      have hpq1 : p₁ ≠ q₁ := disjoint_ne hd01 hp1 hq1
      have hpq2 : p₂ ≠ q₂ := disjoint_ne hd01 hp2 hq2
      have hr₁L1 : r₁ ∈ line[ℝ, p₁, q₁] := (mem_line_iff_det_eq hpq1).mpr h1det₁
      have hr₁L2 : r₁ ∈ line[ℝ, p₂, q₂] := (mem_line_iff_det_eq hpq2).mpr h2det₁
      have hr₂L1 : r₂ ∈ line[ℝ, p₁, q₁] := (mem_line_iff_det_eq hpq1).mpr (Finset.mem_filter.mp h1Tr₂).2
      have hr₂L2 : r₂ ∈ line[ℝ, p₂, q₂] := (mem_line_iff_det_eq hpq2).mpr (Finset.mem_filter.mp h2Tr₂).2
      have hrEq : r₁ = r₂ := unique_line_inter hneL hr₁L1 hr₁L2 hr₂L1 hr₂L2
      subst hrEq
      rfl
  have hQset_eq : Qset.card = ∑ v ∈ S1 ×ˢ S1, ((S0 ×ˢ S0).filter (fun u => R u v)).card := by
    calc
      Qset.card = ∑ uv ∈ (S0 ×ˢ S0) ×ˢ (S1 ×ˢ S1), if R uv.1 uv.2 then 1 else 0 := by
        dsimp [Qset]; rw [← Finset.sum_filter]; simp
      _ = ∑ u ∈ S0 ×ˢ S0, ∑ v ∈ S1 ×ˢ S1, if R u v then 1 else 0 := Finset.sum_product ..
      _ = ∑ v ∈ S1 ×ˢ S1, ∑ u ∈ S0 ×ˢ S0, if R u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ S1 ×ˢ S1, ((S0 ×ˢ S0).filter (fun u => R u v)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]; simp
  have hsum_sq : (∑ r ∈ S2, (Tr r).card ^ 2) ≤ d ^ 2 * T.card + Qset.card := by
    calc
      ∑ r ∈ S2, (Tr r).card ^ 2
          = ∑ r ∈ S2, ((Same r).card + (Diff r).card) := Finset.sum_congr rfl hsplit
      _ = (∑ r ∈ S2, (Same r).card) + (∑ r ∈ S2, (Diff r).card) := Finset.sum_add_distrib
      _ ≤ (∑ r ∈ S2, d ^ 2 * (Tr r).card) + Qset.card :=
            Nat.add_le_add (Finset.sum_le_sum hSame_le) hDiff_le
      _ = d ^ 2 * T.card + Qset.card := by rw [← Finset.mul_sum, ← hT_sum]
  calc
    T.card ^ 2 = (∑ r ∈ S2, (Tr r).card) ^ 2 := by rw [hT_sum]
    _ ≤ S2.card * ∑ r ∈ S2, (Tr r).card ^ 2 := sq_sum_le_card_mul_sum_sq S2 (fun r => (Tr r).card)
    _ ≤ n * (d ^ 2 * T.card + Qset.card) := Nat.mul_le_mul hs2 hsum_sq
    _ = d ^ 2 * n * T.card + n * (∑ v ∈ S1 ×ˢ S1, ((S0 ×ˢ S0).filter (fun u => R u v)).card) := by
          rw [hQset_eq]; ring

/- ### Section 3. Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 d
  obtain ⟨M, hM⟩ := h1 d
  obtain ⟨C, hC⟩ := h2 d M
  refine ⟨64 * d ^ 12 + 32 * d ^ 6 * M ^ 3 + 32 * C, ?_⟩
  intro n G0 G1 G2 hc0 hc1 hc2 hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 hncub
    S0 S1 S2 hs0 hs1 hs2 hd01 hd02 hd12 hz0 hz1 hz2
  let T := (S0 ×ˢ (S1 ×ˢ S2)).filter (fun ⟨p, q, r⟩ =>
    (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0))
  change T.card ^ 6 ≤ (64 * d ^ 12 + 32 * d ^ 6 * M ^ 3 + 32 * C) * n ^ 11
  by_cases hn0 : n = 0
  · subst hn0
    have hS0e : S0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs0)
    have hTe : T = ∅ := by simp [T, hS0e]
    simp [hTe]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hi0 : Irreducible G0 := irreducible_of_map_complex hc0
    have hi1 : Irreducible G1 := irreducible_of_map_complex hc1
    have hi2 : Irreducible G2 := irreducible_of_map_complex hc2
    let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
      u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
          r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
          r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
    obtain ⟨Bad, hBadSub, hBadCard, hOv⟩ :=
      hM n G0 G1 G2 hc0 hc1 hc2 hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 hncub S0 S1 hs0 hs1 hd01 hz0 hz1
    let Good := (S1 ×ˢ S1) \ Bad
    have hGoodSub : Good ⊆ S1 ×ˢ S1 := Finset.sdiff_subset
    have hQgood : (∑ v ∈ Good, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ^ 3 ≤ C * n ^ 8 :=
      hC n G0 G1 G2 hi0 hi1 hi2 hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 S0 S1 hs0 hs1 hd01 hz0 hz1 Good hGoodSub hOv
    have hQbad : (∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ≤ d ^ 2 * M * n ^ 2 := by
      calc
        ∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card
            ≤ ∑ _v ∈ Bad, (d ^ 2 * n) := by
              refine Finset.sum_le_sum fun v hv => ?_
              exact vertex_quadruple_deg_le hi0 hi2 hlo0 hhi0 hlo2 hhi2 hs0 hd01 hz0 (hBadSub hv)
        _ = Bad.card * (d ^ 2 * n) := by simp
        _ ≤ (M * n) * (d ^ 2 * n) := Nat.mul_le_mul_right _ hBadCard
        _ = d ^ 2 * M * n ^ 2 := by ring
    let Q := ∑ v ∈ S1 ×ˢ S1, ((S0 ×ˢ S0).filter (fun u => R u v)).card
    have hQsplit : Q = (∑ v ∈ Good, ((S0 ×ˢ S0).filter (fun u => R u v)).card) +
        (∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card) :=
      (Finset.sum_sdiff hBadSub).symm
    have hQcube : Q ^ 3 ≤ (4 * d ^ 6 * M ^ 3 + 4 * C) * n ^ 8 := by
      have hn68 : n ^ 6 ≤ n ^ 8 := Nat.pow_le_pow_right hn1 (by decide : 6 ≤ 8)
      have hbad3 : (∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ^ 3 ≤
          d ^ 6 * M ^ 3 * n ^ 8 := by
        calc
          (∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ^ 3
              ≤ (d ^ 2 * M * n ^ 2) ^ 3 := Nat.pow_le_pow_left hQbad 3
          _ = d ^ 6 * M ^ 3 * n ^ 6 := by ring
          _ ≤ d ^ 6 * M ^ 3 * n ^ 8 := Nat.mul_le_mul_left _ hn68
      calc
        Q ^ 3 = ((∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card) +
            (∑ v ∈ Good, ((S0 ×ˢ S0).filter (fun u => R u v)).card)) ^ 3 := by
              rw [hQsplit, add_comm]
        _ ≤ 4 * (∑ v ∈ Bad, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ^ 3 +
            4 * (∑ v ∈ Good, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ^ 3 := add_cube_le_four_mul _ _
        _ ≤ 4 * (d ^ 6 * M ^ 3 * n ^ 8) + 4 * (C * n ^ 8) :=
            Nat.add_le_add (Nat.mul_le_mul_left 4 hbad3) (Nat.mul_le_mul_left 4 hQgood)
        _ = (4 * d ^ 6 * M ^ 3 + 4 * C) * n ^ 8 := by ring
    have hTsq : T.card ^ 2 ≤ d ^ 2 * n * T.card + n * Q :=
      triples_sq_le_quadruples hi0 hi1 hlo0 hhi0 hlo1 hhi1 hs2 hd01 hd02 hd12 hz0 hz1 hz2
    by_cases hlow : T.card ≤ 2 * d ^ 2 * n
    · have hn611 : n ^ 6 ≤ n ^ 11 := Nat.pow_le_pow_right hn1 (by decide : 6 ≤ 11)
      calc
        T.card ^ 6 ≤ (2 * d ^ 2 * n) ^ 6 := Nat.pow_le_pow_left hlow 6
        _ = 64 * d ^ 12 * n ^ 6 := by ring
        _ ≤ 64 * d ^ 12 * n ^ 11 := Nat.mul_le_mul_left _ hn611
        _ ≤ (64 * d ^ 12 + 32 * d ^ 6 * M ^ 3 + 32 * C) * n ^ 11 := by
          refine Nat.mul_le_mul_right _ ?_
          omega
    · push Not at hlow
      have hdom : d ^ 2 * n * T.card ≤ n * Q := by
        by_contra! hlt
        have hlt2 : T.card * T.card < T.card * (2 * d ^ 2 * n) := by
          calc
            T.card * T.card = T.card ^ 2 := (sq T.card).symm
            _ ≤ d ^ 2 * n * T.card + n * Q := hTsq
            _ < d ^ 2 * n * T.card + d ^ 2 * n * T.card := Nat.add_lt_add_left hlt _
            _ = T.card * (2 * d ^ 2 * n) := by ring
        have hTpos : 0 < T.card := by omega
        have := Nat.lt_of_mul_lt_mul_left hlt2
        omega
      have hTsq2 : T.card ^ 2 ≤ 2 * n * Q := by
        calc
          T.card ^ 2 ≤ d ^ 2 * n * T.card + n * Q := hTsq
          _ ≤ n * Q + n * Q := Nat.add_le_add_right hdom _
          _ = 2 * n * Q := by ring
      calc
        T.card ^ 6 = (T.card ^ 2) ^ 3 := by ring
        _ ≤ (2 * n * Q) ^ 3 := Nat.pow_le_pow_left hTsq2 3
        _ = 8 * n ^ 3 * Q ^ 3 := by ring
        _ ≤ 8 * n ^ 3 * ((4 * d ^ 6 * M ^ 3 + 4 * C) * n ^ 8) := Nat.mul_le_mul_left _ hQcube
        _ = (32 * d ^ 6 * M ^ 3 + 32 * C) * n ^ 11 := by ring
        _ ≤ (64 * d ^ 12 + 32 * d ^ 6 * M ^ 3 + 32 * C) * n ^ 11 := by
          refine Nat.mul_le_mul_right _ ?_
          omega

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
