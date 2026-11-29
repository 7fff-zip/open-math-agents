import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1

namespace OMA.Proof_Erdos101_R5_R2_H2_R1_H1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private lemma irreducible_degree_pos {P : MvPolynomial (Fin 2) ℝ} (h : Irreducible P) :
    0 < P.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : P.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

private lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ P ∈ s, Irreducible P) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    have hP := hs P (by simp)
    have hr : ∀ Q ∈ s, Irreducible Q := fun Q hQ => hs Q (by simp [hQ])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hP.ne_zero hn]
    have := irreducible_degree_pos hP
    have := ih hr
    omega

private lemma component_cover {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ P ∈ C, Irreducible P ∧ P.totalDegree ≤ F.totalDegree ∧ P ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ P ∈ C, eval (fun i => p i) P = 0 := by
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ P ∈ s, Irreducible P := fun P hP => (hprime P hP).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro P hP
    have hm := Multiset.mem_toFinset.mp hP
    have hdvd : P ∣ F := (Multiset.dvd_prod hm).trans hassoc.dvd
    exact ⟨hirr P hm, totalDegree_le_of_dvd_of_isDomain hdvd hF, hdvd⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨P, hP, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨P, Multiset.mem_toFinset.mpr hP, he⟩

private lemma linear_zero_set_collinear {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree = 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => p i) P = 0} := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have h0e0 : (0 : Fin 2 →₀ ℕ) ≠ e0 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [e0] at this
  have h0e1 : (0 : Fin 2 →₀ ℕ) ≠ e1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [e1] at this
  have he01 : e0 ≠ e1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [e0, e1] at this
  have hsupp : P.support ⊆ {0, e0, e1} := by
    intro m hm
    have hsum : m.sum (fun _ e => e) ≤ 1 := by
      rw [← hdeg]
      exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d.sum (fun _ e => e)) hm
    have hsum2 : m 0 + m 1 ≤ 1 := by
      have heq : m.sum (fun _ e => e) = ∑ i : Fin 2, m i := by
        rw [Finsupp.sum_fintype]
        intro _; rfl
      rw [heq, Fin.sum_univ_two] at hsum
      exact hsum
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [e1, h0]; omega
    · right; left; ext i; fin_cases i <;> simp [e0] <;> omega
  let c0 : ℝ := P.coeff 0
  let a : ℝ := P.coeff e0
  let b : ℝ := P.coeff e1
  have heval : ∀ p : ℝ², eval (fun i => p i) P = c0 + a * p 0 + b * p 1 := by
    intro p
    rw [eval_eq']
    have hsub : ∑ d ∈ P.support, P.coeff d * ∏ i : Fin 2, p i ^ d i =
        ∑ d ∈ ({0, e0, e1} : Finset (Fin 2 →₀ ℕ)), P.coeff d * ∏ i : Fin 2, p i ^ d i := by
      refine Finset.sum_subset hsupp fun d _ hd => ?_
      have hc : P.coeff d = 0 := notMem_support_iff.mp hd
      simp [hc]
    rw [hsub]
    rw [Finset.sum_insert (by simp [h0e0, h0e1]), Finset.sum_insert (by simp [he01]),
      Finset.sum_singleton]
    simp [c0, a, b, e0, e1, Fin.prod_univ_two]
    ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : P.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have hm' := hsupp hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl | rfl
      · simp
      · exact absurd h.1 (mem_support_iff.mp hm)
      · exact absurd h.2 (mem_support_iff.mp hm)
    omega
  by_cases hne : ({p : ℝ² | eval (fun i => p i) P = 0} : Set ℝ²).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    change eval (fun i => p0 i) P = 0 at hp0
    rw [heval] at hp0
    let v : ℝ² := EuclideanSpace.single (0 : Fin 2) (-b) + EuclideanSpace.single (1 : Fin 2) a
    have hv0 : v 0 = -b := by simp [v]
    have hv1 : v 1 = a := by simp [v]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p0, v, fun p hp => ?_⟩
    change eval (fun i => p i) P = 0 at hp
    rw [heval] at hp
    rcases hab with ha | hb
    · refine ⟨(p 1 - p0 1) / a, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0]
        field_simp [ha]
        linarith
      · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1]
        field_simp [ha]
        linarith
    · refine ⟨-(p 0 - p0 0) / b, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0]
        field_simp [hb]
        linarith
      · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1]
        field_simp [hb]
        linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact collinear_empty ℝ ℝ²

private lemma card_le_four_of_collinear {S T : Finset ℝ²}
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) (hTS : T ⊆ S)
    (hcol : Collinear ℝ (T : Set ℝ²)) : T.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨U, hUT, hU5⟩ := Finset.exists_subset_card_eq hgt
  exact hnc (U : Set ℝ²) (Finset.coe_subset.mpr (hUT.trans hTS)) (U.finite_toSet)
    (by rw [Set.ncard_coe_finset, hU5]) (hcol.subset (Finset.coe_subset.mpr hUT))

private lemma card_lines_through_point_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) :
    (A.filter (fun L => p ∈ L)).card ≤ S.card := by
  let Ap := A.filter (fun L => p ∈ L)
  have hex : ∀ L ∈ Ap, ∃ q ∈ S, q ∈ L ∧ q ≠ p := by
    intro L hL
    have hLf := Finset.mem_filter.mp hL
    have h4 : (S.filter (fun q => q ∈ L)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R5.four_points (hA L hLf.1)
    have hpos : 0 < ((S.filter (fun q => q ∈ L)).erase p).card := by
      have := Finset.card_erase_le (s := S.filter (fun q => q ∈ L)) (a := p)
      have hge : (S.filter (fun q => q ∈ L)).card - 1 ≤ ((S.filter (fun q => q ∈ L)).erase p).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hqf
    exact ⟨q, hqS, hqL, hqp⟩
  let wit : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ Ap then Classical.choose (hex L h) else 0
  have hwit_mem : ∀ L ∈ Ap, wit L ∈ S := by
    intro L hL
    simp only [wit, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).1
  have hwit_inj : Set.InjOn wit (Ap : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL M hM heq
    have hLp : L ∈ Ap := Finset.mem_coe.mp hL
    have hMp : M ∈ Ap := Finset.mem_coe.mp hM
    have hLA : L ∈ A := (Finset.mem_filter.mp hLp).1
    have hMA : M ∈ A := (Finset.mem_filter.mp hMp).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hLp).2
    have hpM : p ∈ M := (Finset.mem_filter.mp hMp).2
    have hspecL := Classical.choose_spec (hex L hLp)
    have hspecM := Classical.choose_spec (hex M hMp)
    have heq' : Classical.choose (hex L hLp) = Classical.choose (hex M hMp) := by
      simpa [wit, dif_pos hLp, dif_pos hMp] using heq
    set q := Classical.choose (hex L hLp)
    have hqM : q ∈ M := heq' ▸ hspecM.2.1
    have h1 := OMA.R_Erdos101_erdos_101_R5.line_through (hA L hLA) hpL hspecL.2.1 hspecL.2.2.symm
    have h2 := OMA.R_Erdos101_erdos_101_R5.line_through (hA M hMA) hpM hqM hspecL.2.2.symm
    exact h1.symm.trans h2
  exact Finset.card_le_card_of_injOn wit hwit_mem hwit_inj

private lemma nonlinear_factor_pigeonhole :
    OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1.H1 := by
  intro d c hc
  let D : ℕ := max d 1
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hd_le_D : d ≤ D := le_max_left d 1
  let δ : ℝ := c / (2 * (D : ℝ) ^ 4)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let N : ℕ := max (Nat.ceil (8 * (d : ℝ) / c) + 1) (Nat.ceil (4 / δ) + 1)
  refine ⟨δ, hδ_pos, N, ?_⟩
  intro S hN hnc F hF hd hzero A hA hdense
  set n : ℕ := S.card with hn_def
  have hn_ge1 : 1 ≤ n := by
    have : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h4dn_le : (4 * (d : ℝ)) * (n : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2 := by
    have hceil : 8 * (d : ℝ) / c ≤ (n : ℝ) := by
      have h1 : 8 * (d : ℝ) / c ≤ (Nat.ceil (8 * (d : ℝ) / c) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (8 * (d : ℝ) / c) ≤ n := by
        have : Nat.ceil (8 * (d : ℝ) / c) + 1 ≤ N := le_max_left _ _
        omega
      exact h1.trans (by exact_mod_cast h2)
    have hmul := (div_le_iff₀ hc).mp hceil
    nlinarith
  have h4_le_δn2 : (4 : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have hceil : 4 / δ ≤ (n : ℝ) := by
      have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (4 / δ) ≤ n := by
        have : Nat.ceil (4 / δ) + 1 ≤ N := le_max_right _ _
        omega
      exact h1.trans (by exact_mod_cast h2)
    have hmul : (4 : ℝ) ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hceil
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    nlinarith
  obtain ⟨C, hC_card, hC_prop, hC_cover⟩ := component_cover hF
  let C_lin : Finset (MvPolynomial (Fin 2) ℝ) := C.filter (fun P => P.totalDegree = 1)
  let C_nonlin : Finset (MvPolynomial (Fin 2) ℝ) := C.filter (fun P => 2 ≤ P.totalDegree)
  let S_lin : Finset ℝ² := C_lin.biUnion (fun P => S.filter (fun p => eval (fun i => p i) P = 0))
  have hS_lin_card : S_lin.card ≤ 4 * d := by
    calc
      S_lin.card ≤ ∑ P ∈ C_lin, (S.filter (fun p => eval (fun i => p i) P = 0)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ C_lin, 4 := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hP1 : P.totalDegree = 1 := (Finset.mem_filter.mp hP).2
        refine card_le_four_of_collinear hnc (Finset.filter_subset _ S) ?_
        refine (linear_zero_set_collinear hP1).subset ?_
        intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      _ = C_lin.card * 4 := by simp
      _ ≤ d * 4 := Nat.mul_le_mul_right 4
        ((Finset.card_filter_le _ _).trans (hC_card.trans hd))
      _ = 4 * d := Nat.mul_comm d 4
  let A_bad : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ∃ p ∈ S_lin, p ∈ L)
  let A_good : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ¬ ∃ p ∈ S_lin, p ∈ L)
  have hA_bad_le : A_bad.card ≤ 4 * d * n := by
    have hsub : A_bad ⊆ S_lin.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLA, p, hpS, hpL⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
    calc
      A_bad.card ≤ (S_lin.biUnion (fun p => A.filter (fun L => p ∈ L))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ S_lin, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S_lin, n := Finset.sum_le_sum fun p _ => card_lines_through_point_le hA p
      _ = S_lin.card * n := by simp
      _ ≤ (4 * d) * n := Nat.mul_le_mul_right n hS_lin_card
  have hA_good_ge : (c / 2) * (n : ℝ) ^ 2 ≤ (A_good.card : ℝ) := by
    have hsplit : A_bad.card + A_good.card = A.card := Finset.card_filter_add_card_filter_not _
    have hsplitR : (A_bad.card : ℝ) + (A_good.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    have hbadR : (A_bad.card : ℝ) ≤ (4 * (d : ℝ)) * (n : ℝ) := by exact_mod_cast hA_bad_le
    linarith
  have hA_good_pos : 0 < A_good.card := by
    have : (0 : ℝ) < (A_good.card : ℝ) := lt_of_lt_of_le (by positivity) hA_good_ge
    exact_mod_cast this
  have hnonlin_pt : ∀ L ∈ A_good, ∀ p ∈ S.filter (fun p => p ∈ L),
      ∃ P ∈ C_nonlin, eval (fun i => p i) P = 0 := by
    intro L hL p hp
    have hpf := Finset.mem_filter.mp hp
    obtain ⟨P, hPC, hPz⟩ := hC_cover p (hzero p hpf.1)
    have hdeg_pos : 0 < P.totalDegree := irreducible_degree_pos (hC_prop P hPC).1
    have hne1 : P.totalDegree ≠ 1 := by
      intro h1
      have hp_lin : p ∈ S_lin :=
        Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPC, h1⟩, Finset.mem_filter.mpr ⟨hpf.1, hPz⟩⟩
      exact (Finset.mem_filter.mp hL).2 ⟨p, hp_lin, hpf.2⟩
    exact ⟨P, Finset.mem_filter.mpr ⟨hPC, by omega⟩, hPz⟩
  have hC_nonlin_ne : C_nonlin.Nonempty := by
    obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hA_good_pos
    have h4 : (S.filter (fun p => p ∈ L0)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R5.four_points (hA L0 (Finset.mem_filter.mp hL0).1)
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (show 0 < (S.filter (fun p => p ∈ L0)).card by omega)
    obtain ⟨P0, hP0, _⟩ := hnonlin_pt L0 hL0 p0 hp0
    exact ⟨P0, hP0⟩
  obtain ⟨P_def, hP_def⟩ := hC_nonlin_ne
  let eOf : ∀ (L : AffineSubspace ℝ ℝ²), L ∈ A_good → Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)) :=
    fun L hL =>
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe]
        exact OMA.R_Erdos101_erdos_101_R5.four_points (hA L (Finset.mem_filter.mp hL).1))).symm
  let tup : AffineSubspace ℝ ℝ² → (Fin 4 → ↥C_nonlin) := fun L =>
    if hL : L ∈ A_good then
      fun i =>
        let h := hnonlin_pt L hL (eOf L hL i).val (eOf L hL i).property
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    else fun _ => ⟨P_def, hP_def⟩
  have htup_van : ∀ (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A_good) (i : Fin 4),
      eval (fun k => (eOf L hL i).val k) (tup L i).val = 0 := by
    intro L hL i
    simp only [tup, dif_pos hL]
    exact (Classical.choose_spec (hnonlin_pt L hL (eOf L hL i).val (eOf L hL i).property)).2
  have hcard_tup : (Fintype.card (Fin 4 → ↥C_nonlin) : ℝ) ≤ (D : ℝ) ^ 4 := by
    have h1 : Fintype.card (Fin 4 → ↥C_nonlin) = C_nonlin.card ^ 4 := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have h2 : C_nonlin.card ≤ D :=
      (Finset.card_filter_le _ _).trans (hC_card.trans (hd.trans hd_le_D))
    have h3 : Fintype.card (Fin 4 → ↥C_nonlin) ≤ D ^ 4 := h1 ▸ Nat.pow_le_pow_left h2 4
    exact_mod_cast h3
  have hex_g : ∃ g : Fin 4 → ↥C_nonlin,
      δ * (n : ℝ) ^ 2 ≤ ((A_good.filter (fun L => tup L = g)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ g : Fin 4 → ↥C_nonlin, (A_good.filter (fun L => tup L = g)).card = A_good.card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp)
    have hsumR : ∑ g : Fin 4 → ↥C_nonlin, ((A_good.filter (fun L => tup L = g)).card : ℝ) =
        (A_good.card : ℝ) := by exact_mod_cast hsum_eq
    have hneU : (Finset.univ : Finset (Fin 4 → ↥C_nonlin)).Nonempty :=
      ⟨fun _ => ⟨P_def, hP_def⟩, Finset.mem_univ _⟩
    have hlt : ∑ g : Fin 4 → ↥C_nonlin, ((A_good.filter (fun L => tup L = g)).card : ℝ) <
        ∑ _g : Fin 4 → ↥C_nonlin, δ * (n : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hneU (fun g _ => hall g)
    have hrhs : ∑ _g : Fin 4 → ↥C_nonlin, δ * (n : ℝ) ^ 2 ≤ (c / 2) * (n : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hcard_tup (show 0 ≤ δ * (n : ℝ) ^ 2 by positivity)
      have hsimp : (D : ℝ) ^ 4 * (δ * (n : ℝ) ^ 2) = (c / 2) * (n : ℝ) ^ 2 := by
        dsimp only [δ]
        have hD4 : (D : ℝ) ^ 4 ≠ 0 := by positivity
        field_simp [hD4]
      linarith
    linarith
  obtain ⟨g, hg_ge⟩ := hex_g
  let B : Finset (AffineSubspace ℝ ℝ²) := A_good.filter (fun L => tup L = g)
  refine ⟨fun i => (g i).val, ?_, B, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    hg_ge, ?_, ?_⟩
  · intro i
    have hgi := Finset.mem_filter.mp (g i).property
    have hprop := hC_prop (g i).val hgi.1
    exact ⟨hprop.1, hgi.2, hprop.2.1.trans hd, hprop.2.2⟩
  · have h4_le_B : (4 : ℝ) ≤ (B.card : ℝ) := h4_le_δn2.trans hg_ge
    have h4_le_Bnat : 4 ≤ B.card := by exact_mod_cast h4_le_B
    omega
  · intro L hL
    have hLf := Finset.mem_filter.mp hL
    refine ⟨eOf L hLf.1, fun i => ?_⟩
    have hv := htup_van L hLf.1 i
    have hgi : tup L i = g i := congrFun hLf.2 i
    simpa only [hgi] using hv

end OMA.Proof_Erdos101_R5_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1.H1 :=
  OMA.Proof_Erdos101_R5_R2_H2_R1_H1.nonlinear_factor_pigeonhole
