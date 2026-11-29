import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1

namespace OMA.Proof_Erdos101_R5_R4_H1

open Finset
open scoped Classical

private lemma ordered_hypergraph_extract :
    OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1.H1 := by
  intro δ hδ
  let m : ℕ := Nat.ceil (8 / δ) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : (8 : ℝ) / δ ≤ (m : ℝ) := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / δ) : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact h1.trans h2
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h8_le : (8 : ℝ) ≤ δ * (m : ℝ) := by
    have h := (div_le_iff₀ hδ).mp hm_ge
    linarith
  let ε : ℝ := δ / (2 * (2 : ℝ) ^ m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε, hε_pos, 4 * m, ?_⟩
  intro P B V A I u hN hu h4 hlin hdense
  set n : ℕ := V.card with hn_def
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let rk : P → ℕ := fun p => (V.filter (fun q => u q < u p)).card
  have hrk_lt : ∀ p ∈ V, rk p < n := by
    intro p hp
    dsimp only [rk]
    rw [hn_def]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ V, ?_⟩
    intro heq
    have : p ∈ V.filter (fun q => u q < u p) := by rw [heq]; exact hp
    exact lt_irrefl (u p) (Finset.mem_filter.mp this).2
  have hrk_mono : ∀ p ∈ V, ∀ q ∈ V, u p < u q → rk p < rk q := by
    intro p hp q hq hpq
    dsimp only [rk]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxf.1, hxf.2.trans hpq⟩
    · intro heq
      have hpmem : p ∈ V.filter (fun x => u x < u q) := Finset.mem_filter.mpr ⟨hp, hpq⟩
      rw [← heq] at hpmem
      exact lt_irrefl (u p) (Finset.mem_filter.mp hpmem).2
  have hrk_lt_iff : ∀ p ∈ V, ∀ q ∈ V, rk p < rk q ↔ u p < u q := by
    intro p hp q hq
    refine ⟨fun hlt => ?_, hrk_mono p hp q hq⟩
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact h
    · exfalso
      have hpq : p = q := hu hp hq h
      subst hpq
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hrk_mono q hq p hp h)
  have hrk_inj : Set.InjOn rk (V : Set P) := by
    intro p hp q hq heq
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact absurd heq (ne_of_lt (hrk_mono p hp q hq h))
    · exact hu hp hq h
    · exact absurd heq (ne_of_gt (hrk_mono q hq p hp h))
  let blk : P → Fin m := fun p =>
    if hp : p ∈ V then
      ⟨(rk p * m) / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr
        (by rw [Nat.mul_comm m n]; exact Nat.mul_lt_mul_of_pos_right (hrk_lt p hp) hm_pos)⟩
    else ⟨0, hm_pos⟩
  have hblk_val : ∀ p ∈ V, (blk p).val = (rk p * m) / n := by
    intro p hp
    simp [blk, hp]
  have hblk_lt_u : ∀ p ∈ V, ∀ q ∈ V, blk p < blk q → u p < u q := by
    intro p hp q hq hlt
    rw [← hrk_lt_iff p hp q hq]
    have hv : (rk p * m) / n < (rk q * m) / n := by
      simpa [Fin.lt_def, hblk_val p hp, hblk_val q hq] using hlt
    by_contra hge
    push Not at hge
    have hdiv : (rk q * m) / n ≤ (rk p * m) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m hge)
    omega
  let blkSet : Fin m → Finset P := fun r => V.filter (fun p => blk p = r)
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
      have hinj_r : Set.InjOn rk (blkSet r : Set P) :=
        hrk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ V))
      calc
        (blkSet r).card = ((blkSet r).image rk).card := (Finset.card_image_of_injOn hinj_r).symm
        _ ≤ (Finset.Icc k0 (k0 + n / m)).card := Finset.card_le_card hsub
        _ = n / m + 1 := by rw [Nat.card_Icc, Nat.add_assoc]; exact Nat.add_sub_cancel_left k0 (n / m + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  let pairs : Finset (P × P) := (V ×ˢ V).filter (fun z => z.1 ≠ z.2 ∧ blk z.1 = blk z.2)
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
  let φ : B → Finset (Fin m) := fun L => (V.filter (I L)).image blk
  let good : Finset B := A.filter (fun L => (φ L).card = 4)
  let bad : Finset B := A.filter (fun L => (φ L).card ≠ 4)
  have hbad_exists : ∀ L ∈ bad, ∃ z ∈ pairs, I L z.1 ∧ I L z.2 := by
    intro L hL
    have hLf := Finset.mem_filter.mp hL
    have hLA : L ∈ A := hLf.1
    have hne4 : ((V.filter (I L)).image blk).card ≠ 4 := hLf.2
    have hnotinj : ¬ Set.InjOn blk (V.filter (I L) : Set P) := by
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
    obtain ⟨p_def, _⟩ := Finset.card_pos.mp hn_pos
    let wit : B → P × P := fun L =>
      if h : L ∈ bad then Classical.choose (hbad_exists L h) else (p_def, p_def)
    have hwit_maps : ∀ L ∈ bad, wit L ∈ pairs := by
      intro L hL
      simp only [wit, dif_pos hL]
      exact (Classical.choose_spec (hbad_exists L hL)).1
    have hwit_inj : Set.InjOn wit (bad : Set B) := by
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
      have hIM : I M z.1 ∧ I M z.2 := heq' ▸ hspecM.2
      exact hlin z.1 hzp.1 z.2 hzp.2 hzf.2.1 L hLA M hMA hspecL.2.1 hspecL.2.2 hIM.1 hIM.2
    exact Finset.card_le_card_of_injOn wit hwit_maps hwit_inj
  have hbad_real : (bad.card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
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
    have h3 : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm_real_pos]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact h1.trans (h2.trans h3)
  have hgood_real : (δ / 2) * (n : ℝ) ^ 2 ≤ (good.card : ℝ) := by
    have hsplit : good.card + bad.card = A.card := Finset.card_filter_add_card_filter_not _
    have hsplitR : (good.card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hex_S : ∃ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      ε * (n : ℝ) ^ 2 ≤ ((good.filter (fun L => φ L = S)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (good.filter (fun L => φ L = S)).card = good.card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
        rw [Finset.filter_true_of_mem]
        intro L _
        exact Finset.mem_powerset.mpr (Finset.subset_univ _))
    have hsumR : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) = (good.card : ℝ) := by
      exact_mod_cast hsum_eq
    have hneP : ((Finset.univ : Finset (Fin m)).powerset).Nonempty :=
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hlt : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) <
        ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hneP hall
    have hcardP : ((Finset.univ : Finset (Fin m)).powerset.card : ℝ) = (2 : ℝ) ^ m := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    have hrhs : ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 =
        (δ / 2) * (n : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardP]
      dsimp only [ε]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    linarith
  obtain ⟨S, _, hS_card_ge⟩ := hex_S
  have hfib_pos : 0 < (good.filter (fun L => φ L = S)).card := by
    have hposR : (0 : ℝ) < ((good.filter (fun L => φ L = S)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hS_card_ge
    exact_mod_cast hposR
  obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hfib_pos
  have hL0f := Finset.mem_filter.mp hL0
  have hS_card4 : S.card = 4 := by
    rw [← hL0f.2]
    exact (Finset.mem_filter.mp hL0f.1).2
  let r : Fin 4 ↪o Fin m := S.orderEmbOfFin hS_card4
  have hr_mem : ∀ i : Fin 4, r i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS_card4 i
  have hblk_ne : ∀ i : Fin 4, (blkSet (r i)).Nonempty := by
    intro i
    have hi : r i ∈ φ L0 := hL0f.2.symm ▸ hr_mem i
    obtain ⟨p, hp, hbp⟩ := Finset.mem_image.mp hi
    exact ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hbp⟩⟩
  let M : Fin 4 → ℝ := fun i => ((blkSet (r i)).image u).max' ((hblk_ne i).image u)
  let μ : Fin 4 → ℝ := fun i => ((blkSet (r i)).image u).min' ((hblk_ne i).image u)
  have hμ_le_M : ∀ i : Fin 4, μ i ≤ M i := by
    intro i
    obtain ⟨p, hp⟩ := hblk_ne i
    have hmem : u p ∈ (blkSet (r i)).image u := Finset.mem_image_of_mem u hp
    exact (Finset.min'_le _ _ hmem).trans (Finset.le_max' _ _ hmem)
  have hM_lt_μ : ∀ i j : Fin 4, i < j → M i < μ j := by
    intro i j hij
    obtain ⟨p, hp, hup⟩ := Finset.mem_image.mp (Finset.max'_mem _ ((hblk_ne i).image u))
    obtain ⟨q, hq, huq⟩ := Finset.mem_image.mp (Finset.min'_mem _ ((hblk_ne j).image u))
    have hpf := Finset.mem_filter.mp hp
    have hqf := Finset.mem_filter.mp hq
    have hrij : r i < r j := r.strictMono hij
    dsimp only [M, μ]
    rw [← hup, ← huq]
    exact hblk_lt_u p hpf.1 q hqf.1 (by rw [hpf.2, hqf.2]; exact hrij)
  have h01 : M 0 < μ 1 := hM_lt_μ 0 1 (by decide)
  have h12 : M 1 < μ 2 := hM_lt_μ 1 2 (by decide)
  have h23 : M 2 < μ 3 := hM_lt_μ 2 3 (by decide)
  have hm1 : μ 1 ≤ M 1 := hμ_le_M 1
  have hm2 : μ 2 ≤ M 2 := hμ_le_M 2
  let a : ℝ := (M 0 + μ 1) / 2
  let b : ℝ := (M 1 + μ 2) / 2
  let d : ℝ := (M 2 + μ 3) / 2
  refine ⟨a, b, d, by dsimp only [a, b]; linarith, by dsimp only [b, d]; linarith, ?_⟩
  refine hS_card_ge.trans ?_
  exact_mod_cast Finset.card_le_card (show good.filter (fun L => φ L = S) ⊆
      A.filter (fun L => ∀ J ∈ [Set.Iio a, Set.Ioo a b, Set.Ioo b d, Set.Ioi d],
        ∃ p ∈ V, I L p ∧ u p ∈ J) from by
    intro L hL
    have hLf := Finset.mem_filter.mp hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hLf.1).1
    have hφL : φ L = S := hLf.2
    refine Finset.mem_filter.mpr ⟨hLA, fun J hJ => ?_⟩
    have hpick : ∀ i : Fin 4, ∃ p ∈ V, I L p ∧ μ i ≤ u p ∧ u p ≤ M i := by
      intro i
      have hi : r i ∈ φ L := hφL.symm ▸ hr_mem i
      obtain ⟨p, hp, hbp⟩ := Finset.mem_image.mp hi
      have hpf := Finset.mem_filter.mp hp
      have hpB : p ∈ blkSet (r i) := Finset.mem_filter.mpr ⟨hpf.1, hbp⟩
      have hmem : u p ∈ (blkSet (r i)).image u := Finset.mem_image_of_mem u hpB
      exact ⟨p, hpf.1, hpf.2, Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl | rfl | rfl
    · obtain ⟨p, hpV, hpI, _, hpM⟩ := hpick 0
      exact ⟨p, hpV, hpI, Set.mem_Iio.mpr (by dsimp only [a]; linarith)⟩
    · obtain ⟨p, hpV, hpI, hpμ, hpM⟩ := hpick 1
      exact ⟨p, hpV, hpI, Set.mem_Ioo.mpr ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩⟩
    · obtain ⟨p, hpV, hpI, hpμ, hpM⟩ := hpick 2
      exact ⟨p, hpV, hpI, Set.mem_Ioo.mpr ⟨by dsimp only [b]; linarith, by dsimp only [d]; linarith⟩⟩
    · obtain ⟨p, hpV, hpI, hpμ, _⟩ := hpick 3
      exact ⟨p, hpV, hpI, Set.mem_Ioi.mpr (by dsimp only [d]; linarith)⟩)

end OMA.Proof_Erdos101_R5_R4_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1.H1 :=
  OMA.Proof_Erdos101_R5_R4_H1.ordered_hypergraph_extract
