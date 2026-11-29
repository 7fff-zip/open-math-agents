import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R1

namespace OMA.Proof_Erdos101_R5_R3_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma separating_linear (V : Finset ℝ²) :
    ∃ f : ℝ² →ₗ[ℝ] ℝ, Set.InjOn f (V : Set ℝ²) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((V ×ˢ V).image
    (fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)))
  let f : ℝ² →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0 + t * p 1
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  refine ⟨f, fun p hp q hq he => ?_⟩
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases hy : p 1 = q 1
  · rw [hy] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact hy
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)

private lemma ordered_marked_extract :
    OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1.H1 := by
  intro ρ hρ
  let m : ℕ := Nat.ceil (8 / ρ) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : (8 : ℝ) / ρ ≤ (m : ℝ) := by
    have h1 : 8 / ρ ≤ (Nat.ceil (8 / ρ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / ρ) : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact h1.trans h2
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h8_le : (8 : ℝ) ≤ ρ * (m : ℝ) := by
    have h := (div_le_iff₀ hρ).mp hm_ge
    linarith
  let η : ℝ := ρ / (2 * ((2 : ℝ) ^ m * (m : ℝ)))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη_pos, 4 * m, ?_⟩
  intro V W hN hWV A hdense hA
  set n : ℕ := V.card with hn_def
  have hn_pos : 0 < n := by omega
  obtain ⟨f, hf_inj⟩ := separating_linear V
  have h4 : ∀ L ∈ A, (V.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R5.four_points (hA L hL).1
  have hlin : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, ∀ M ∈ A,
      p ∈ L → q ∈ L → p ∈ M → q ∈ M → L = M := by
    intro p _ q _ hpq L hLA M hMA hpL hqL hpM hqM
    have h1 := OMA.R_Erdos101_erdos_101_R5.line_through (hA L hLA).1 hpL hqL hpq
    have h2 := OMA.R_Erdos101_erdos_101_R5.line_through (hA M hMA).1 hpM hqM hpq
    exact h1.symm.trans h2
  let rk : ℝ² → ℕ := fun p => (V.filter (fun q => f q < f p)).card
  have hrk_lt : ∀ p ∈ V, rk p < n := by
    intro p hp
    dsimp only [rk]
    rw [hn_def]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ V, ?_⟩
    intro heq
    have : p ∈ V.filter (fun q => f q < f p) := by rw [heq]; exact hp
    exact lt_irrefl (f p) (Finset.mem_filter.mp this).2
  have hrk_mono : ∀ p ∈ V, ∀ q ∈ V, f p < f q → rk p < rk q := by
    intro p hp q hq hpq
    dsimp only [rk]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxf.1, hxf.2.trans hpq⟩
    · intro heq
      have hpmem : p ∈ V.filter (fun x => f x < f q) := Finset.mem_filter.mpr ⟨hp, hpq⟩
      rw [← heq] at hpmem
      exact lt_irrefl (f p) (Finset.mem_filter.mp hpmem).2
  have hrk_lt_iff : ∀ p ∈ V, ∀ q ∈ V, rk p < rk q ↔ f p < f q := by
    intro p hp q hq
    refine ⟨fun hlt => ?_, hrk_mono p hp q hq⟩
    rcases lt_trichotomy (f p) (f q) with h | h | h
    · exact h
    · exfalso
      have hpq : p = q := hf_inj hp hq h
      subst hpq
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hrk_mono q hq p hp h)
  have hrk_inj : Set.InjOn rk (V : Set ℝ²) := by
    intro p hp q hq heq
    rcases lt_trichotomy (f p) (f q) with h | h | h
    · exact absurd heq (ne_of_lt (hrk_mono p hp q hq h))
    · exact hf_inj hp hq h
    · exact absurd heq (ne_of_gt (hrk_mono q hq p hp h))
  let blk : ℝ² → Fin m := fun p =>
    if hp : p ∈ V then
      ⟨(rk p * m) / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr
        (by rw [Nat.mul_comm m n]; exact Nat.mul_lt_mul_of_pos_right (hrk_lt p hp) hm_pos)⟩
    else ⟨0, hm_pos⟩
  have hblk_val : ∀ p ∈ V, (blk p).val = (rk p * m) / n := by
    intro p hp
    simp [blk, hp]
  have hblk_lt_f : ∀ p ∈ V, ∀ q ∈ V, blk p < blk q → f p < f q := by
    intro p hp q hq hlt
    rw [← hrk_lt_iff p hp q hq]
    have hv : (rk p * m) / n < (rk q * m) / n := by
      simpa [Fin.lt_def, hblk_val p hp, hblk_val q hq] using hlt
    by_contra hge
    push Not at hge
    have hdiv : (rk q * m) / n ≤ (rk p * m) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m hge)
    omega
  let blkSet : Fin m → Finset ℝ² := fun r => V.filter (fun p => blk p = r)
  have hblk_card : ∀ r : Fin m, (blkSet r).card ≤ n / m + 1 := by
    intro r
    by_cases hne : (blkSet r).Nonempty
    · have himg_ne : ((blkSet r).image rk).Nonempty := hne.image rk
      let k0 : ℕ := ((blkSet r).image rk).min' himg_ne
      have hk0_mem : k0 ∈ (blkSet r).image rk := Finset.min'_mem _ himg_ne
      obtain ⟨p0, hp0, hrk0⟩ := Finset.mem_image.mp hk0_mem
      have hp0V : p0 ∈ V := (Finset.mem_filter.mp hp0).1
      have hp0b : (rk p0 * m) / n = r.val := by
        rw [← hblk_val p0 hp0V, (Finset.mem_filter.mp hp0).2]
      have hsub : (blkSet r).image rk ⊆ Finset.Icc k0 (k0 + n / m) := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have hpV : p ∈ V := (Finset.mem_filter.mp hp).1
        have hpb : (rk p * m) / n = r.val := by
          rw [← hblk_val p hpV, (Finset.mem_filter.mp hp).2]
        have hle : k0 ≤ rk p := Finset.min'_le _ _ hk
        have hlo : r.val * n ≤ k0 * m := by
          rw [← hrk0]
          have := Nat.div_mul_le_self (rk p0 * m) n
          rw [hp0b] at this
          exact this
        have hhi : rk p * m < (r.val + 1) * n := by
          have := Nat.lt_mul_div_succ (rk p * m) hn_pos
          rw [hpb] at this
          linarith
        have hdiff : (rk p - k0) * m < n := by
          have h1 : rk p * m - k0 * m < n := by
            have : (r.val + 1) * n = r.val * n + n := by ring
            omega
          rwa [Nat.sub_mul]
        have hquot : rk p - k0 ≤ n / m := by
          have hlt' : rk p - k0 < n / m + 1 := by
            by_contra hge
            push Not at hge
            have hmul : (n / m + 1) * m ≤ (rk p - k0) * m := Nat.mul_le_mul_right m hge
            have hlt2 : n < (n / m + 1) * m := by
              have := Nat.lt_mul_div_succ n hm_pos
              linarith
            omega
          omega
        exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
      have hinj_r : Set.InjOn rk (blkSet r : Set ℝ²) :=
        hrk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ V))
      calc
        (blkSet r).card = ((blkSet r).image rk).card := (Finset.card_image_of_injOn hinj_r).symm
        _ ≤ (Finset.Icc k0 (k0 + n / m)).card := Finset.card_le_card hsub
        _ = n / m + 1 := by rw [Nat.card_Icc, Nat.add_assoc]; exact Nat.add_sub_cancel_left k0 (n / m + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  let pairs : Finset (ℝ² × ℝ²) := (V ×ˢ V).filter (fun z => z.1 ≠ z.2 ∧ blk z.1 = blk z.2)
  have hpairs_le : pairs.card ≤ m * (n / m + 1) ^ 2 := by
    have hsub : pairs ⊆ Finset.univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r) := by
      intro z hz
      have hzf := Finset.mem_filter.mp hz
      have hzp := Finset.mem_product.mp hzf.1
      refine Finset.mem_biUnion.mpr ⟨blk z.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨hzp.1, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hzp.2, hzf.2.2.symm⟩
    calc
      pairs.card ≤ (Finset.univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ r : Fin m, (blkSet r ×ˢ blkSet r).card := Finset.card_biUnion_le
      _ = ∑ r : Fin m, (blkSet r).card * (blkSet r).card := by
        refine Finset.sum_congr rfl fun r _ => Finset.card_product _ _
      _ ≤ ∑ _r : Fin m, (n / m + 1) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [sq]
        exact Nat.mul_le_mul (hblk_card r) (hblk_card r)
      _ = m * (n / m + 1) ^ 2 := by simp
  let φ : AffineSubspace ℝ ℝ² → Finset (Fin m) := fun L => (V.filter (fun p => p ∈ L)).image blk
  let good : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => (φ L).card = 4)
  let bad : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => (φ L).card ≠ 4)
  have hbad_exists : ∀ L ∈ bad, ∃ z ∈ pairs, z.1 ∈ L ∧ z.2 ∈ L := by
    intro L hL
    have hLf := Finset.mem_filter.mp hL
    have hLA : L ∈ A := hLf.1
    have hne4 : ((V.filter (fun p => p ∈ L)).image blk).card ≠ 4 := hLf.2
    have hnotinj : ¬ Set.InjOn blk (V.filter (fun p => p ∈ L) : Set ℝ²) := by
      intro hinj
      apply hne4
      rw [Finset.card_image_of_injOn hinj, h4 L hLA]
    unfold Set.InjOn at hnotinj
    push Not at hnotinj
    obtain ⟨p, hp, q, hq, hblk_eq, hpq⟩ := hnotinj
    have hpf := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hqf := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpf.1, hqf.1⟩, hpq, hblk_eq⟩,
      hpf.2, hqf.2⟩
  have hbad_le_pairs : bad.card ≤ pairs.card := by
    let wit : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
      if h : L ∈ bad then Classical.choose (hbad_exists L h) else (0, 0)
    have hwit_maps : ∀ L ∈ bad, wit L ∈ pairs := by
      intro L hL
      simp only [wit, dif_pos hL]
      exact (Classical.choose_spec (hbad_exists L hL)).1
    have hwit_inj : Set.InjOn wit (bad : Set (AffineSubspace ℝ ℝ²)) := by
      intro L hL M hM heq
      have hLb : L ∈ bad := Finset.mem_coe.mp hL
      have hMb : M ∈ bad := Finset.mem_coe.mp hM
      have hLA : L ∈ A := (Finset.mem_filter.mp hLb).1
      have hMA : M ∈ A := (Finset.mem_filter.mp hMb).1
      have hspecL := Classical.choose_spec (hbad_exists L hLb)
      have hspecM := Classical.choose_spec (hbad_exists M hMb)
      have heq' : Classical.choose (hbad_exists L hLb) = Classical.choose (hbad_exists M hMb) := by
        simpa [wit, dif_pos hLb, dif_pos hMb] using heq
      set z := Classical.choose (hbad_exists L hLb)
      have hz_mem : z ∈ pairs := hspecL.1
      have hzf := Finset.mem_filter.mp hz_mem
      have hzp := Finset.mem_product.mp hzf.1
      have hIM : z.1 ∈ M ∧ z.2 ∈ M := heq' ▸ hspecM.2
      exact hlin z.1 hzp.1 z.2 hzp.2 hzf.2.1 L hLA M hMA hspecL.2.1 hspecL.2.2 hIM.1 hIM.2
    exact Finset.card_le_card_of_injOn wit hwit_maps hwit_inj
  have hbad_real : (bad.card : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := by
    have h1 : (bad.card : ℝ) ≤ (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 := by
      have hnat : bad.card ≤ m * (n / m + 1) ^ 2 := hbad_le_pairs.trans hpairs_le
      exact_mod_cast hnat
    have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_real_pos]
      exact_mod_cast Nat.div_mul_le_self n m
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (4 * (m : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hN
    have hsum_le : ((n / m : ℕ) + 1 : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by
      have : (n : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by ring
      linarith
    have hsq_le : ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((n / m : ℕ) + 1 : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ hnn hsum_le 2
      have hring : ((5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ))) ^ 2 =
          (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by ring
      linarith
    have h2 : (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le hm_real_pos.le
      have hsimp : (m : ℝ) * ((25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2) =
          (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by
        field_simp [hm_real_pos.ne']
      have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (m : ℝ) := by positivity
      have : (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
        have : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) = (2 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by ring
        nlinarith
      linarith
    have h3 : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm_real_pos]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact h1.trans (h2.trans h3)
  have hgood_real : (ρ / 2) * (n : ℝ) ^ 2 ≤ (good.card : ℝ) := by
    have hsplit : good.card + bad.card = A.card := Finset.card_filter_add_card_filter_not _
    have hsplitR : (good.card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  let w : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ A then Classical.choose (hA L h).2 else 0
  have hw_spec : ∀ L ∈ A, w L ∈ W ∧ w L ∈ L := by
    intro L hL
    simp only [w, dif_pos hL]
    exact Classical.choose_spec (hA L hL).2
  let ψ : AffineSubspace ℝ ℝ² → Finset (Fin m) × Fin m := fun L => (φ L, blk (w L))
  let dom : Finset (Finset (Fin m) × Fin m) :=
    (Finset.univ : Finset (Fin m)).powerset ×ˢ (Finset.univ : Finset (Fin m))
  have hex_pair : ∃ sr ∈ dom,
      η * (n : ℝ) ^ 2 ≤ ((good.filter (fun L => ψ L = sr)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ sr ∈ dom, (good.filter (fun L => ψ L = sr)).card = good.card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
        rw [Finset.filter_true_of_mem]
        intro L _
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_univ _⟩)
    have hsumR : ∑ sr ∈ dom, ((good.filter (fun L => ψ L = sr)).card : ℝ) = (good.card : ℝ) := by
      exact_mod_cast hsum_eq
    have hneD : dom.Nonempty :=
      ⟨(∅, ⟨0, hm_pos⟩), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.mem_univ _⟩⟩
    have hlt : ∑ sr ∈ dom, ((good.filter (fun L => ψ L = sr)).card : ℝ) <
        ∑ _sr ∈ dom, η * (n : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hneD hall
    have hcardD : (dom.card : ℝ) = (2 : ℝ) ^ m * (m : ℝ) := by
      dsimp only [dom]
      rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    have hrhs : ∑ _sr ∈ dom, η * (n : ℝ) ^ 2 = (ρ / 2) * (n : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardD]
      dsimp only [η]
      have hden : (2 : ℝ) ^ m * (m : ℝ) ≠ 0 := by positivity
      field_simp [hden]
    linarith
  obtain ⟨⟨S, rw_idx⟩, _, hfib_ge⟩ := hex_pair
  let B : Finset (AffineSubspace ℝ ℝ²) := good.filter (fun L => ψ L = (S, rw_idx))
  have hfib_pos : 0 < B.card := by
    have hposR : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hfib_ge
    exact_mod_cast hposR
  obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hfib_pos
  have hL0f := Finset.mem_filter.mp hL0
  have hL0g := Finset.mem_filter.mp hL0f.1
  have hL0ψ : φ L0 = S ∧ blk (w L0) = rw_idx := Prod.mk.inj hL0f.2
  have hS_card4 : S.card = 4 := by rw [← hL0ψ.1]; exact hL0g.2
  have hrw_mem : rw_idx ∈ S := by
    rw [← hL0ψ.1, ← hL0ψ.2]
    have hw0 := hw_spec L0 hL0g.1
    exact Finset.mem_image_of_mem blk (Finset.mem_filter.mpr ⟨hWV hw0.1, hw0.2⟩)
  let r : Fin 4 ↪o Fin m := S.orderEmbOfFin hS_card4
  have hr_mem : ∀ i : Fin 4, r i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS_card4 i
  have hr_range : Set.range r = (S : Set (Fin m)) := Finset.range_orderEmbOfFin S hS_card4
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, r j = rw_idx := by
    have : rw_idx ∈ Set.range r := by rw [hr_range]; exact Finset.mem_coe.mpr hrw_mem
    exact this
  let S' : Fin 4 → Finset ℝ² := fun i => if i = j then blkSet (r i) ∩ W else blkSet (r i)
  refine ⟨f, S', j, ?_, ?_, ?_, B, ?_, hfib_ge, ?_⟩
  · intro i
    dsimp only [S']
    split_ifs
    · exact Finset.inter_subset_left.trans (Finset.filter_subset _ V)
    · exact Finset.filter_subset _ V
  · simp only [S', ite_true]
    exact Finset.inter_subset_right
  · intro i k hik x hx y hy
    have hxB : x ∈ blkSet (r i) := by
      dsimp only [S'] at hx
      split_ifs at hx
      · exact (Finset.mem_inter.mp hx).1
      · exact hx
    have hyB : y ∈ blkSet (r k) := by
      dsimp only [S'] at hy
      split_ifs at hy
      · exact (Finset.mem_inter.mp hy).1
      · exact hy
    have hxf := Finset.mem_filter.mp hxB
    have hyf := Finset.mem_filter.mp hyB
    exact hblk_lt_f x hxf.1 y hyf.1 (by rw [hxf.2, hyf.2]; exact r.strictMono hik)
  · exact (Finset.filter_subset _ good).trans (Finset.filter_subset _ A)
  · intro L hL i
    have hLf := Finset.mem_filter.mp hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hLf.1).1
    have hLψ : φ L = S ∧ blk (w L) = rw_idx := Prod.mk.inj hLf.2
    by_cases hij : i = j
    · subst hij
      have hwL := hw_spec L hLA
      refine ⟨w L, ?_, hwL.2⟩
      simp only [S', ite_true, Finset.mem_inter]
      exact ⟨Finset.mem_filter.mpr ⟨hWV hwL.1, hLψ.2.trans hj.symm⟩, hwL.1⟩
    · have hi : r i ∈ φ L := hLψ.1.symm ▸ hr_mem i
      obtain ⟨x, hx, hbx⟩ := Finset.mem_image.mp hi
      have hxf := Finset.mem_filter.mp hx
      refine ⟨x, ?_, hxf.2⟩
      simp only [S', hij, ite_false]
      exact Finset.mem_filter.mpr ⟨hxf.1, hbx⟩

end OMA.Proof_Erdos101_R5_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1.H1 :=
  OMA.Proof_Erdos101_R5_R3_H1.ordered_marked_extract
