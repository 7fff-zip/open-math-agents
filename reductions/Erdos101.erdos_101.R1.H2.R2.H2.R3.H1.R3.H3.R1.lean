import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3

/-! Split four-point lines according to the irreducible components carrying their points. -/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3_H3_R1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Pointwise

/-- Proper triples on one irreducible curve of degree at least four. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

/-- Proper triples on three nonlinear irreducible curves, the first two nonassociated. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 →
        2 ≤ G0.totalDegree → 2 ≤ G1.totalDegree → 2 ≤ G2.totalDegree →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d →
        ¬ Associated G0 G1 →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

/-- Peel off one irreducible factor at a time. Keep its representative only
when its associate class does not already occur in the remaining list. -/
lemma factor_cover (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) :
    ∃ fs : List (MvPolynomial (Fin 2) ℝ), fs.length ≤ F.totalDegree ∧
      fs.Pairwise (fun G H => ¬ Associated G H) ∧
      (∀ G ∈ fs, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧ G ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ fs, eval (fun i => p i) G = 0 := by
  by_cases hu : IsUnit F
  · refine ⟨[], by simp, by simp, by simp, fun p hp => ?_⟩
    exact False.elim ((hu.map (eval (fun i => p i))).ne_zero hp)
  obtain ⟨Q, hi, R, he⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
  have hR : R ≠ 0 := by rintro rfl; simp [he] at hF
  have hQ : 1 ≤ Q.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
    have hn : Q.coeff 0 ≠ 0 := by intro hz; rw [hz, map_zero] at hc; exact hi.ne_zero hc
    exact hi.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  have hdeg : F.totalDegree = Q.totalDegree + R.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain hi.ne_zero hR]
  obtain ⟨fs, hnum, hpair, hfs, hzero⟩ := factor_cover R hR
  have hprop : ∀ G ∈ fs, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧ G ∣ F := by
    intro G hG
    obtain ⟨hg, hpos, hd, hdvd⟩ := hfs G hG
    exact ⟨hg, hpos, by omega, hdvd.trans ⟨Q, by rw [he, mul_comm]⟩⟩
  by_cases hdup : ∃ G ∈ fs, Associated Q G
  · obtain ⟨G, hG, ha⟩ := hdup
    refine ⟨fs, by omega, hpair, hprop, ?_⟩
    intro p hp
    rw [he, map_mul, mul_eq_zero] at hp
    exact hp.elim (fun hz => ⟨G, hG, (Associated.map (eval (fun i => p i)) ha).eq_zero_iff.mp hz⟩) (hzero p)
  · refine ⟨Q :: fs, by simp; omega, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_, ?_⟩
    · exact fun G hG ha => hdup ⟨G, hG, ha⟩
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hg
      · exact ⟨hi, hQ, by omega, R, he⟩
      · exact hprop G hg
    · intro p hp
      rw [he, map_mul, mul_eq_zero] at hp
      rcases hp with hz | hz
      · exact ⟨Q, by simp, hz⟩
      · obtain ⟨G, hG, hg⟩ := hzero p hz
        exact ⟨G, List.mem_cons_of_mem _ hG, hg⟩
termination_by F.totalDegree
decreasing_by omega

lemma different_factors {fs : List (MvPolynomial (Fin 2) ℝ)} (hp : fs.Pairwise (fun G H => ¬ Associated G H))
    {G H : MvPolynomial (Fin 2) ℝ} (hg : G ∈ fs) (hh : H ∈ fs) (hne : G ≠ H) : ¬ Associated G H := by
  induction fs with
  | nil => simp at hg
  | cons Q fs ih =>
    obtain ⟨hQ, hrest⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hg with rfl | htailG
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact False.elim (hne rfl)
      · exact hQ H hh
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact fun ha => hQ G htailG ha.symm
      · exact ih hrest htailG hh

lemma affine_polynomial_form {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = C c + C a * X 0 + C b * X 1 := by
  classical
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u,v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1,hu.symm,huv.symm]
  by_cases h2 : w = v
  · simp [h2,hv.symm,huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u,h]
  · apply h2
    ext i
    fin_cases i <;> simp [v,h]

/-- The points on a single linear factor form a collinear set, including
the case of a horizontal or vertical component. -/
lemma linear_zeros_collinear {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => p i) F = 0} := by
  obtain ⟨a,b,c,rfl⟩ := affine_polynomial_form hd
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by rintro rfl; simp at hF
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0,-c/b], !₂[1,0], ?_⟩
    intro p hp
    have h : c + b*p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a,0], !₂[-b/a,1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := by simpa using hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp

lemma linear_component_card {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 1) {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) :
    (S.filter (fun p => eval (fun i => p i) F = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hsize)
  exact Collinear.subset (fun p hp => (Finset.mem_filter.mp (hT hp)).2) (linear_zeros_collinear hF hd)

/-- A union of k linear factors contains at most 4k points of the configuration. -/
lemma linear_union_card (C : Finset (MvPolynomial (Fin 2) ℝ)) (S : Finset ℝ²)
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) (hC : ∀ G ∈ C, G ≠ 0 ∧ G.totalDegree ≤ 1) :
    (C.biUnion (fun G => S.filter (fun p => eval (fun i => p i) G = 0))).card ≤ C.card * 4 := by
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ C, 4 := Finset.sum_le_sum (fun G hG =>
      linear_component_card (hC G hG).1 (hC G hG).2 hcap)
    _ = _ := by simp

/-- A nonzero value anywhere on the line lets the parent's restriction bound
count the four distinct parameters where the component vanishes. -/
lemma degree_of_four (cut : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3.H2)
    {F G : MvPolynomial (Fin 2) ℝ} (hdvd : G ∣ F) {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hlive : ∃ q ∈ L, eval (fun i => q i) F ≠ 0)
    (p : Fin 4 → ℝ²) (hinj : Function.Injective p) (hm : ∀ i, p i ∈ L)
    (hz : ∀ i, eval (fun j => p i j) G = 0) : 4 ≤ G.totalDegree := by
  have he := line_through hL (hm 0) (hm 1) (hinj.ne (by decide : (0 : Fin 4) ≠ 1))
  let v := p 1 - p 0
  have param (q : ℝ²) (hq : q ∈ L) : ∃ t : ℝ, ∀ j, p 0 j + t * v j = q j := by
    rw [← he] at hq
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    refine ⟨t, fun j => ?_⟩
    simpa [v, AffineMap.lineMap_apply, add_comm] using congrArg (fun x : ℝ² => x j) ht
  choose t ht using fun i => param (p i) (hm i)
  have htinj : Function.Injective t := by
    intro i k hik
    apply hinj
    ext j
    rw [← ht i j, hik, ht k j]
  obtain ⟨q, hq, hF⟩ := hlive
  obtain ⟨s, hs⟩ := param q hq
  have hn : eval (fun j => p 0 j + s * v j) G ≠ 0 := by
    rw [funext hs]
    obtain ⟨K, rfl⟩ := hdvd
    intro h
    exact hF (by simp [h])
  let R := Finset.univ.image t
  have hall : R.filter (fun s => eval (fun j => p 0 j + s * v j) G = 0) = R := by
    apply Finset.filter_true_of_mem
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    rw [funext (ht i)]
    exact hz i
  have hb := cut _ G le_rfl (p 0) v s hn R
  rw [hall, show R.card = 4 by simp [R, Finset.card_image_of_injective _ htinj]] at hb
  exact hb

/-- Label the four points by components. A different label supplies a mixed
triple. Four equal labels force degree at least four for their component. -/
lemma classify_line (cut : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3.H2)
    {D : Finset (MvPolynomial (Fin 2) ℝ)} {F : MvPolynomial (Fin 2) ℝ}
    {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {U : MvPolynomial (Fin 2) ℝ → Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hlive : ∃ q ∈ L, eval (fun i => q i) F ≠ 0)
    (hdvd : ∀ G ∈ D, G ∣ F)
    (hdiff : ∀ G ∈ D, ∀ H ∈ D, G ≠ H → ¬ Associated G H)
    (hzero : ∀ G, ∀ p ∈ U G, eval (fun i => p i) G = 0)
    (hcover : ∀ p ∈ S, p ∈ L → ∃ G ∈ D, p ∈ U G) :
    ∃ c ∈ D ×ˢ (D ×ˢ D), (¬ Associated c.1 c.2.1 ∨ (c.2.1 = c.1 ∧ c.2.2 = c.1 ∧ 4 ≤ c.1.totalDegree)) ∧
    (∃ x ∈ U c.1, ∃ y ∈ U c.2.1, ∃ z ∈ U c.2.2,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ L = line[ℝ, x, y] ∧ z ∈ L) := by
  let e := (Finset.equivFinOfCardEq (four_points hL)).symm
  let p (i : Fin 4) : ℝ² := (e i).val
  have hinj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hm (i : Fin 4) := Finset.mem_filter.mp (e i).property
  choose g hg hu using fun i => hcover (p i) (hm i).1 (hm i).2
  have triple (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hel : ¬ Associated (g i) (g j) ∨ (g j = g i ∧ g k = g i ∧ 4 ≤ (g i).totalDegree)) :
      ∃ c ∈ D ×ˢ (D ×ˢ D), (¬ Associated c.1 c.2.1 ∨ (c.2.1 = c.1 ∧ c.2.2 = c.1 ∧ 4 ≤ c.1.totalDegree)) ∧
      (∃ x ∈ U c.1, ∃ y ∈ U c.2.1, ∃ z ∈ U c.2.2,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ L = line[ℝ, x, y] ∧ z ∈ L) := by
    refine ⟨(g i, g j, g k), Finset.mem_product.mpr ⟨hg i, Finset.mem_product.mpr ⟨hg j, hg k⟩⟩,
      hel, p i, hu i, p j, hu j, p k, hu k, hinj.ne hij, hinj.ne hik, hinj.ne hjk, ?_, (hm k).2⟩
    exact (line_through hL (hm i).2 (hm j).2 (hinj.ne hij)).symm
  by_cases h1 : g 0 = g 1
  · by_cases h2 : g 0 = g 2
    · by_cases h3 : g 0 = g 3
      · have heq (i : Fin 4) : g i = g 0 := by
          fin_cases i
          · rfl
          · exact h1.symm
          · exact h2.symm
          · exact h3.symm
        have hdeg := degree_of_four cut (hdvd _ (hg 0)) hL hlive p hinj (fun i => (hm i).2)
          (fun i => heq i ▸ hzero _ _ (hu i))
        exact triple 0 1 2 (by decide) (by decide) (by decide) (Or.inr ⟨h1.symm, h2.symm, hdeg⟩)
      · exact triple 0 3 1 (by decide) (by decide) (by decide) (Or.inl (hdiff _ (hg 0) _ (hg 3) h3))
    · exact triple 0 2 1 (by decide) (by decide) (by decide) (Or.inl (hdiff _ (hg 0) _ (hg 2) h2))
  · exact triple 0 1 2 (by decide) (by decide) (by decide) (Or.inl (hdiff _ (hg 0) _ (hg 1) h1))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3.H3 := by
  classical
  intro single mixed incidence cut
  dsimp only
  intro d ε hε
  let η := (ε / 2) / ((d : ℝ) ^ 3 + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N1, hN1⟩ := single d η hη
  obtain ⟨N2, hN2⟩ := mixed d η hη
  obtain ⟨J, hJ⟩ := exists_nat_gt ((4 * (d : ℝ)) / (ε / 2))
  refine ⟨max (max N1 N2) J, ?_⟩
  intro n hn S hSn hcap F hF _ hd hS A hA
  have hlines (L) (hL : L ∈ A) := (hA L hL).1
  obtain ⟨fs, hlength, hpair, hfs, hzero⟩ := factor_cover F hF
  let C := fs.toFinset
  let E := C.filter (fun G => G.totalDegree = 1)
  let D := C.filter (fun G => 2 ≤ G.totalDegree)
  let U (G : MvPolynomial (Fin 2) ℝ) := S.filter (fun p => eval (fun i => p i) G = 0)
  let T := E.biUnion U
  have hnum : C.card ≤ d := (List.toFinset_card_le _).trans (hlength.trans hd)
  have hT : T.card ≤ 4 * d := calc
    _ ≤ E.card * 4 := linear_union_card E S hcap (by
      intro G hg
      obtain ⟨hc, he⟩ := Finset.mem_filter.mp hg
      exact ⟨(hfs G (List.mem_toFinset.mp hc)).1.ne_zero, he.le⟩)
    _ ≤ d * 4 := Nat.mul_le_mul_right 4 ((Finset.card_filter_le ..).trans hnum)
    _ = _ := Nat.mul_comm ..
  have hTsub : T ⊆ S := by
    intro p hp
    obtain ⟨G, _, hg⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hg).1
  let pencil (p : ℝ²) := A.filter (fun L => p ∈ L)
  let linearLines := T.biUnion pencil
  have hinc := (incidence S A hlines).2
  -- Sum the pencil bound over the exceptional points on linear factors.
  have hlin : linearLines.card ≤ 4 * d * n := calc
    _ ≤ ∑ p ∈ T, (pencil p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, n := Finset.sum_le_sum (fun p hp => by
      have := hinc p (hTsub hp)
      change (A.filter (fun L => p ∈ L)).card ≤ n
      omega)
    _ = T.card * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right n hT
  have hD (G : MvPolynomial (Fin 2) ℝ) (hg : G ∈ D) :
      Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d ∧ G ∣ F := by
    obtain ⟨hc, hl⟩ := Finset.mem_filter.mp hg
    obtain ⟨hi, _, hb, hv⟩ := hfs G (List.mem_toFinset.mp hc)
    exact ⟨hi, hl, hb.trans hd, hv⟩
  have hU (G : MvPolynomial (Fin 2) ℝ) : (U G).card ≤ n := (Finset.card_filter_le ..).trans hSn
  have hz (G : MvPolynomial (Fin 2) ℝ) (p) (hp : p ∈ U G) := (Finset.mem_filter.mp hp).2
  -- A diagonal triple indexes a single-curve family. All families together
  -- therefore use at most d cubed indices.
  let Curve := MvPolynomial (Fin 2) ℝ
  let eligible (c : Curve × Curve × Curve) : Prop :=
    (¬ Associated c.1 c.2.1 ∨ (c.2.1 = c.1 ∧ c.2.2 = c.1 ∧ 4 ≤ c.1.totalDegree))
  let carries (c : Curve × Curve × Curve) (L : AffineSubspace ℝ ℝ²) : Prop :=
    (∃ x ∈ U c.1, ∃ y ∈ U c.2.1, ∃ z ∈ U c.2.2,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ L = line[ℝ, x, y] ∧ z ∈ L)
  let K := (D ×ˢ (D ×ˢ D)).filter eligible
  let B (c : Curve × Curve × Curve) := A.filter (carries c)
  have hsub : A ⊆ linearLines ∪ K.biUnion B := by
    intro L hL
    by_cases hex : L ∈ linearLines
    · exact Finset.mem_union_left _ hex
    have hcover (p : ℝ²) (hp : p ∈ S) (hm : p ∈ L) : ∃ G ∈ D, p ∈ U G := by
      obtain ⟨G, hg, he⟩ := hzero p (hS p hp).1
      have hu : p ∈ U G := Finset.mem_filter.mpr ⟨hp, he⟩
      have hc : G ∈ C := List.mem_toFinset.mpr hg
      have hlo := (hfs G hg).2.1
      by_cases htwo : 2 ≤ G.totalDegree
      · exact ⟨G, Finset.mem_filter.mpr ⟨hc, htwo⟩, hu⟩
      · have hE : G ∈ E := Finset.mem_filter.mpr ⟨hc, by omega⟩
        exact False.elim (hex (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_biUnion.mpr ⟨G, hE, hu⟩, Finset.mem_filter.mpr ⟨hL, hm⟩⟩))
    obtain ⟨c, hc, hel, htr⟩ := classify_line cut (hlines L hL) (hA L hL).2.1
      (fun G hg => (hD G hg).2.2.2) (fun _ hg _ hh => different_factors hpair
        (List.mem_toFinset.mp (Finset.mem_filter.mp hg).1)
        (List.mem_toFinset.mp (Finset.mem_filter.mp hh).1)) hz hcover
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨hc, hel⟩, Finset.mem_filter.mpr ⟨hL, htr⟩⟩)
  have hB (c : Curve × Curve × Curve) (hc : c ∈ K) : ((B c).card : ℝ) ≤ η * (n : ℝ)^2 := by
    rcases c with ⟨G, H, I⟩
    obtain ⟨hm, hel⟩ := Finset.mem_filter.mp hc
    obtain ⟨hg, hhi⟩ := Finset.mem_product.mp hm
    obtain ⟨hh, hi⟩ := Finset.mem_product.mp hhi
    obtain ⟨ig, lg, ug, _⟩ := hD G hg
    obtain ⟨ih, lh, uh, _⟩ := hD H hh
    obtain ⟨ii, li, ui, _⟩ := hD I hi
    rcases hel with hne | ⟨heh, hei, hfour⟩
    · exact (hN2 n (by omega) _ _ _ (hU G) (hU H) (hU I) G H I ig ih ii lg lh li ug uh ui hne
        (hz G) (hz H) (hz I) (B (G,H,I)) (fun L hL => (Finset.mem_filter.mp hL).2)).le
    · change H = G at heh
      change I = G at hei
      subst H
      subst I
      exact (hN1 n (by omega) _ _ _ (hU G) (hU G) (hU G) G ig hfour ug
        (hz G) (hz G) (hz G) (B (G,G,G)) (fun L hL => (Finset.mem_filter.mp hL).2)).le
  have hcount : A.card ≤ 4 * d * n + ∑ c ∈ K, (B c).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add hlin Finset.card_biUnion_le))
  have hK : K.card ≤ d ^ 3 := calc
    _ ≤ (D ×ˢ (D ×ˢ D)).card := Finset.card_filter_le ..
    _ = D.card ^ 3 := by simp [pow_succ, mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_left ((Finset.card_filter_le ..).trans hnum) _
  have hsum : (∑ c ∈ K, ((B c).card : ℝ)) ≤ (d : ℝ)^3 * (η * (n : ℝ)^2) := calc
    _ ≤ ∑ _ ∈ K, η * (n : ℝ)^2 := Finset.sum_le_sum hB
    _ = (K.card : ℝ) * (η * (n : ℝ)^2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
  have hhalf : (d : ℝ)^3 * η ≤ ε / 2 := calc
    _ ≤ ((d : ℝ)^3 + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = ε / 2 := by dsimp [η]; field_simp
  have hjn : (J : ℝ) ≤ n := by exact_mod_cast (le_max_right (max N1 N2) J).trans hn
  have hslope : 4 * (d : ℝ) ≤ ε / 2 * n := by
    have := (div_lt_iff₀ (half_pos hε)).mp hJ
    nlinarith only [this, mul_le_mul_of_nonneg_left hjn (half_pos hε).le]
  have hreal : (A.card : ℝ) ≤ 4 * (d : ℝ) * n + ∑ c ∈ K, ((B c).card : ℝ) := by
    exact_mod_cast hcount
  nlinarith only [hreal, hsum, mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right hhalf (sq_nonneg (n : ℝ))]

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3_H3_R1
