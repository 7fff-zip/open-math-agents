import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4

/-!
For four marked points, the triples in positions 0,1,2 and 0,1,3 share their
first component. Triple-line rigidity therefore puts all four marks on one
cubic. Its four-point secants have already been counted in the parent imports.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through mem_after_restriction
  four_lines_on_cubic four_lines_finite)

/-- Pigeonhole the four ordered points of each secant by irreducible factors.
The equivalences record every point on each retained line, including points
lying on several components of the curve. -/
def H1 : Prop :=
  ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℝ), G ≠ 0 → G.totalDegree ≤ d →
    ∀ T : Finset ℝ², (∀ p ∈ T, eval (fun i => p i) G = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      ∃ (D : Fin 4 → MvPolynomial (Fin 2) ℝ) (S : Finset (AffineSubspace ℝ ℝ²)),
        (∀ i, Irreducible (D i) ∧ D i ∣ G) ∧ S ⊆ A ∧
        A.card ≤ (d + 1)^4 * S.card ∧
        ∀ L ∈ S, ∃ e : Fin 4 ≃ ↥(T.filter (fun p => p ∈ L)),
          ∀ i, eval (fun j => (e i).val j) (D i) = 0

/-- Nonlinear specialization of the Elekes–Szabó triple-line theorem
(Theorem 4.1 of On Triple Lines and Cubic Curves). At positive quadratic
density the three nonlinear irreducible components must be the same
up to units, and this component has degree at most three. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    ∀ P Q R : MvPolynomial (Fin 2) ℝ,
      (∀ F ∈ ({P, Q, R} : Finset _), Irreducible F ∧ 2 ≤ F.totalDegree ∧ F.totalDegree ≤ d) →
      ∀ S : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ S.card →
        (∀ L ∈ S, ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
          line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun j => x j) P = 0 ∧ eval (fun j => y j) Q = 0 ∧
          eval (fun j => z j) R = 0) →
        P.totalDegree ≤ 3 ∧ Associated Q P ∧ Associated R P

private lemma factor_count (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ P ∈ s, Prime P) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    have hp := hs P (Multiset.mem_cons_self P s)
    have ht : ∀ Q ∈ s, Prime Q := fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
    have hn : s.prod ≠ 0 := fun hz => (ht 0 (Multiset.prod_eq_zero_iff.mp hz)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hp.ne_zero hn]
    have := OMA.R_Erdos101_erdos_101_R1_H2_R4.irreducible_degree_pos hp.irreducible
    have := ih ht
    omega

theorem extract_components : H1 := by
  intro d G hG hd T hzero A hA hlines
  obtain ⟨s, hs, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hc : s.toFinset.card ≤ d := (Multiset.toFinset_card_le s).trans
    ((factor_count s hs).trans ((totalDegree_le_of_dvd_of_isDomain hprod.dvd hG).trans hd))
  have cover (p : ℝ²) (hp : p ∈ T) :
      ∃ P ∈ s.toFinset, eval (fun j => p j) P = 0 := by
    let ev := eval (fun j => p j)
    have hz : ev s.prod = 0 := (hprod.map ev).eq_zero_iff.mpr (hzero p hp)
    rw [← Multiset.prod_hom s ev] at hz
    obtain ⟨P, hP, hroot⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨P, Multiset.mem_toFinset.mpr hP, hroot⟩
  let U (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p ∈ L)
  let e (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) : Fin 4 ≃ ↥(U L) :=
    (Finset.equivFinOfCardEq (s := U L) (four_points (hlines L hL))).symm
  have labels (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i : Fin 4) :=
    cover (e L hL i).val (Finset.mem_filter.mp (e L hL i).property).1
  let key (L : AffineSubspace ℝ ℝ²) (i : Fin 4) :=
    if hL : L ∈ A then (labels L hL i).choose else 0
  let keys := Fintype.piFinset (fun _ : Fin 4 => s.toFinset)
  have hkey (L) (hL : L ∈ A) : key L ∈ keys := by
    apply Fintype.mem_piFinset.mpr
    intro i
    simpa only [key, dif_pos hL] using (labels L hL i).choose_spec.1
  let fiber (D : Fin 4 → MvPolynomial (Fin 2) ℝ) := A.filter (fun L => key L = D)
  obtain ⟨L₀, hL₀⟩ := hA
  obtain ⟨D, hD, hmax⟩ := keys.exists_max_image (fun D => (fiber D).card)
    ⟨key L₀, hkey L₀ hL₀⟩
  refine ⟨D, fiber D, ?_, Finset.filter_subset .., ?_, ?_⟩
  · intro i
    have hi := Multiset.mem_toFinset.mp (Fintype.mem_piFinset.mp hD i)
    exact ⟨(hs _ hi).irreducible, (Multiset.dvd_prod hi).trans hprod.dvd⟩
  · calc
      A.card = ∑ k ∈ keys, (fiber k).card := Finset.card_eq_sum_card_fiberwise hkey
      _ ≤ ∑ _k ∈ keys, (fiber D).card := Finset.sum_le_sum hmax
      _ = keys.card * (fiber D).card := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rw [Fintype.card_piFinset_const]
        exact Nat.pow_le_pow_left (by omega) _
  · intro L hL
    obtain ⟨ha, heq⟩ := Finset.mem_filter.mp hL
    refine ⟨e L ha, fun i => ?_⟩
    rw [← heq]
    simpa only [key, dif_pos ha] using (labels L ha i).choose_spec.2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4.H2 := by
  intro extract triples d C η hη
  let K : ℕ := (d + 1)^4
  have hK : (0 : ℝ) < K := by dsimp [K]; positivity
  let δ := η / K
  have hδ : 0 < δ := div_pos hη hK
  obtain ⟨N, hN⟩ := triples d δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / δ)
  refine ⟨max N (max 1 M), ?_⟩
  intro T B hsize _ _ _ G hG _ _ hdeg hnonlin hzero A hA
  have hlines : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => (hA L hL).1
  clear hA
  have hn : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
  have hm : (M : ℝ) ≤ T.card := by exact_mod_cast (show M ≤ T.card by omega)
  have hn2 : (T.card : ℝ) ≤ (T.card : ℝ)^2 := by
    nlinarith only [sq_nonneg ((T.card : ℝ) - 1), hn]
  have hlarge : 3 < δ * (T.card : ℝ)^2 := calc
    3 < M * δ := (div_lt_iff₀ hδ).mp hM
    _ ≤ (T.card : ℝ)^2 * δ :=
      mul_le_mul_of_nonneg_right (hm.trans hn2) hδ.le
    _ = _ := mul_comm ..
  by_contra! hdense
  have hAnon : A.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < A.card from
      lt_of_lt_of_le (mul_pos hη (sq_pos_of_pos (by linarith only [hn]))) hdense))
  obtain ⟨D, S, hD, hSA, hcount, hpoints⟩ :=
    extract d G hG hdeg T hzero A hAnon hlines
  have hcount' : (A.card : ℝ) ≤ (K : ℝ) * S.card := by exact_mod_cast hcount
  have hmany : δ * (T.card : ℝ)^2 ≤ S.card := by
    rw [show δ * (T.card : ℝ)^2 = (η * (T.card : ℝ)^2) / K by dsimp [δ]; ring]
    exact (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hdense.trans hcount')
  have hfactor (i : Fin 4) :
      Irreducible (D i) ∧ 2 ≤ (D i).totalDegree ∧ (D i).totalDegree ≤ d :=
    ⟨(hD i).1, hnonlin _ (hD i).1 (hD i).2,
      (totalDegree_le_of_dvd_of_isDomain (hD i).2 hG).trans hdeg⟩
  have htriple (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      (D 0).totalDegree ≤ 3 ∧ Associated (D 1) (D 0) ∧ Associated (D k) (D 0) := by
    refine hN T (by omega) (D 0) (D 1) (D k) ?_ S hmany ?_
    · intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl <;> apply hfactor
    · intro L hL
      obtain ⟨e, he⟩ := hpoints L hL
      let p (i : Fin 4) : ℝ² := (e i).val
      have hmem (i : Fin 4) : p i ∈ T ∧ p i ∈ L := Finset.mem_filter.mp (e i).property
      have hinj : Function.Injective p := Subtype.val_injective.comp e.injective
      have h01 : p 0 ≠ p 1 := hinj.ne (by decide)
      exact ⟨p 0, (hmem 0).1, p 1, (hmem 1).1, p k, (hmem k).1, h01,
        hinj.ne hk0, hinj.ne hk1, line_through (hlines L (hSA hL)) (hmem 0).2 (hmem 1).2 h01,
        (hmem k).2, he 0, he 1, he k⟩
  obtain ⟨hcubic, h1, h2⟩ := htriple 2 (by decide) (by decide)
  have h3 := (htriple 3 (by decide) (by decide)).2.2
  have hassoc (i : Fin 4) : Associated (D i) (D 0) := by
    fin_cases i
    · exact Associated.refl _
    · exact h1
    · exact h2
    · exact h3
  let U := T.filter (fun p => eval (fun j => p j) (D 0) = 0)
  have hfin := four_lines_finite U
  have hsub : S ⊆ hfin.toFinset := by
    intro L hL
    apply hfin.mem_toFinset.mpr
    apply mem_after_restriction (Finset.filter_subset ..) (hlines L (hSA hL))
    intro p hp hpL
    obtain ⟨e, he⟩ := hpoints L hL
    obtain ⟨i, hi⟩ := e.surjective ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
    have hz := ((hassoc i).map (eval (fun j => (e i).val j))).eq_zero_iff.mp (he i)
    exact Finset.mem_filter.mpr ⟨hp, by simpa only [hi] using hz⟩
  have hcard := Finset.card_le_card hsub
  rw [← Set.ncard_eq_toFinset_card _ hfin] at hcard
  have hbound := four_lines_on_cubic U (D 0) (hD 0).1.ne_zero hcubic
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsmall : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard.trans (hbound.trans hcubic)
  linarith only [hlarge, hmany, hsmall]

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2
