import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1
import Mathlib
namespace OMAProof73549H1
open EuclideanGeometry
open scoped Classical
lemma hr_le {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t t' : ℝ} (h : t' ≤ t) : hr t' ≤ hr t := by
  rw [hhr, hhr]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma hr_lt {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t t' : ℝ} (h : t < t') (ht : t ∈ H) : hr t < hr t' := by
  rw [hhr, hhr]
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨ht, h⟩)
    simp at this

lemma hr_bound {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {t : ℝ} (ht : t ∈ H) : hr t < H.card := by
  rw [hhr]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := hsub ht
  simp at this

lemma band_sep {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    (m : ℕ) {t t' : ℝ} (h : hr t / m < hr t' / m) : t < t' := by
  by_contra h'
  push Not at h'
  have := Nat.div_le_div_right (c := m) (hr_le hhr h')
  omega

lemma band_card {H : Finset ℝ} {hr : ℝ → ℕ} (hhr : ∀ t, hr t = (H.filter (· < t)).card)
    {m : ℕ} (hm : 0 < m) (k : ℕ) : (H.filter (fun t => hr t / m = k)).card ≤ m := by
  have h1 : (H.filter (fun t => hr t / m = k)).card ≤ (Finset.Ico (k * m) (k * m + m)).card := by
    apply Finset.card_le_card_of_injOn hr
    · intro t ht
      have hk := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      have a1 : k * m ≤ hr t := (Nat.le_div_iff_mul_le hm).mp hk.ge
      have a2 : hr t < (k + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
      rw [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · exact a1
      · rw [add_mul, one_mul] at a2; exact a2
    · intro t ht t' ht' he
      have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      have ht1' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).1
      rcases lt_trichotomy t t' with h | h | h
      · exact absurd he (hr_lt hhr h ht1).ne
      · exact h
      · exact absurd he (hr_lt hhr h ht1').ne'
  rw [Nat.card_Ico] at h1
  omega

lemma two_pts {U : Finset (ℝ² × ℝ² × ℝ²)}
    (hcol : ∀ e ∈ U, e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    {e e' : ℝ² × ℝ² × ℝ²} (he : e ∈ U) (he' : e' ∈ U) {u v : ℝ²} (huv : u ≠ v)
    (hu : u = e.1 ∨ u = e.2.1 ∨ u = e.2.2) (hv : v = e.1 ∨ v = e.2.1 ∨ v = e.2.2)
    (hu' : u = e'.1 ∨ u = e'.2.1 ∨ u = e'.2.2) (hv' : v = e'.1 ∨ v = e'.2.1 ∨ v = e'.2.2) :
    e = e' := by
  have hmem : ∀ f ∈ U, ∀ w, (w = f.1 ∨ w = f.2.1 ∨ w = f.2.2) → w ∈ line[ℝ, f.1, f.2.1] := by
    intro f hf w hw
    rcases hw with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact hcol f hf
  apply hinj he he'
  show line[ℝ, e.1, e.2.1] = line[ℝ, e'.1, e'.2.1]
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem e he u hu) (hmem e he v hv) huv,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem e' he' u hu') (hmem e' he' v hv') huv]

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro τ hτ
  have hτ2 : 0 < τ ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈4 / τ ^ 2⌉₊ := ⟨_, rfl⟩
  have hK1 : (0 : ℝ) < ((K + 1) ^ 3 : ℕ) := by positivity
  refine ⟨τ ^ 2 / (2 * ((K + 1) ^ 3 : ℕ)), div_pos hτ2 (by linarith), ⌈8 / τ ^ 2⌉₊ + 1, ?_⟩
  intro W₁ W₂ W₃ h12 h13 h23 hM U hUne hU hinj hdeg
  set W := W₁ ∪ W₂ ∪ W₃ with hWdef
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = W.card := ⟨_, rfl⟩
  rw [← hn] at hM hdeg ⊢
  have hcol : ∀ e ∈ U, e.2.2 ∈ line[ℝ, e.1, e.2.1] := fun e he => (hU e he).2.2.2
  have hW1 : ∀ x, x ∈ W₁ → x ∈ W := fun x hx => by rw [hWdef]; simp [hx]
  have hW2 : ∀ x, x ∈ W₂ → x ∈ W := fun x hx => by rw [hWdef]; simp [hx]
  have hW3 : ∀ x, x ∈ W₃ → x ∈ W := fun x hx => by rw [hWdef]; simp [hx]
  have hne12 : ∀ e ∈ U, e.1 ≠ e.2.1 := fun e he h =>
    Finset.disjoint_left.mp h12 (hU e he).1 (h ▸ (hU e he).2.1)
  have hne13 : ∀ e ∈ U, e.1 ≠ e.2.2 := fun e he h =>
    Finset.disjoint_left.mp h13 (hU e he).1 (h ▸ (hU e he).2.2.1)
  have hne23 : ∀ e ∈ U, e.2.1 ≠ e.2.2 := fun e he h =>
    Finset.disjoint_left.mp h23 (hU e he).2.1 (h ▸ (hU e he).2.2.1)
  have hnR : (8 / τ ^ 2) + 1 ≤ (n : ℝ) := by
    have h1 : ((⌈8 / τ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h1
    linarith [Nat.le_ceil (8 / τ ^ 2)]
  have hτn : 8 < τ ^ 2 * n := by
    have h1 : τ ^ 2 * (8 / τ ^ 2 + 1) ≤ τ ^ 2 * n := mul_le_mul_of_nonneg_left hnR hτ2.le
    have e : τ ^ 2 * (8 / τ ^ 2 + 1) = 8 + τ ^ 2 := by field_simp
    linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : τ ^ 2 * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ2.le h
    linarith
  -- |U| ≥ τ² n²
  obtain ⟨e0, he0⟩ := hUne
  have hx0 := hdeg e0 he0 e0.1 (by simp)
  set U0 := U.filter (fun t => e0.1 = t.1 ∨ e0.1 = t.2.1 ∨ e0.1 = t.2.2) with hU0
  have hU0x : ∀ t ∈ U0, e0.1 = t.1 := by
    intro t ht
    obtain ⟨htU, h | h | h⟩ := Finset.mem_filter.mp ht
    · exact h
    · exact (Finset.disjoint_left.mp h12 (h ▸ (hU e0 he0).1) (hU t htU).2.1).elim
    · exact (Finset.disjoint_left.mp h13 (h ▸ (hU e0 he0).1) (hU t htU).2.2.1).elim
  set Y := U0.image (fun t => t.2.1) with hY
  have hYcard : U0.card = Y.card := by
    rw [hY, Finset.card_image_of_injOn]
    intro t ht t' ht' h
    have htU := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
    have htU' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).1
    have hx := hU0x t (Finset.mem_coe.mp ht)
    have hx' := hU0x t' (Finset.mem_coe.mp ht')
    have hneq : e0.1 ≠ t.2.1 := hx ▸ hne12 t htU
    simp only at h
    exact two_pts hcol hinj htU htU' hneq (Or.inl hx) (Or.inr (Or.inl rfl)) (Or.inl hx')
      (Or.inr (Or.inl h))
  have hUbig : τ ^ 2 * (n : ℝ) ^ 2 ≤ U.card := by
    have hdisj : (Y : Set ℝ²).PairwiseDisjoint
        (fun y => U.filter (fun t => y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)) := by
      intro y hy y' hy' hne
      refine Finset.disjoint_left.mpr (fun t h1 h2 => hne ?_)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy')
      have hsU := (Finset.mem_filter.mp hs).1
      have hsU' := (Finset.mem_filter.mp hs').1
      obtain ⟨htU, a⟩ := Finset.mem_filter.mp h1
      obtain ⟨-, b⟩ := Finset.mem_filter.mp h2
      have w2 : ∀ z ∈ W₂, (z = t.1 ∨ z = t.2.1 ∨ z = t.2.2) → z = t.2.1 := by
        intro z hz h
        rcases h with h | h | h
        · exact (Finset.disjoint_left.mp h12 (hU t htU).1 (h ▸ hz)).elim
        · exact h
        · exact (Finset.disjoint_left.mp h23 (h ▸ hz) (hU t htU).2.2.1).elim
      rw [w2 _ (hU s hsU).2.1 a, w2 _ (hU s' hsU').2.1 b]
    have hsub : Y.biUnion (fun y => U.filter (fun t => y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)) ⊆ U :=
      Finset.biUnion_subset.mpr (fun y _ => Finset.filter_subset _ _)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at h1
    have h2 : ∑ y ∈ Y, τ * (n : ℝ) ≤ ∑ y ∈ Y,
        ((U.filter (fun t => y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      exact hdeg s (Finset.mem_filter.mp hs).1 s.2.1 (by simp)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (Y.card : ℝ) * (τ * n) ≤ U.card := by
      refine h2.trans ?_
      exact_mod_cast h1
    have h4 : τ * (n : ℝ) ≤ Y.card := by rw [← hYcard]; exact hx0
    have h5 : (τ * n) * (τ * n) ≤ (Y.card : ℝ) * (τ * n) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have e : (τ * (n : ℝ)) * (τ * n) = τ ^ 2 * (n : ℝ) ^ 2 := by ring
    linarith
  -- injective linear functional
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam ∉ ((W ×ˢ W).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)) := Infinite.exists_notMem_finset _
  set f : ℝ² →ₗ[ℝ] ℝ := ((EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ) +
    lam • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)).toLinearMap with hf
  have hfapp : ∀ p : ℝ², f p = p 0 + lam * p 1 := by
    intro p; rw [hf]; simp
  have hfinj : ∀ p ∈ W, ∀ q ∈ W, f p = f q → p = q := by
    intro p hp q hq h
    rw [hfapp, hfapp] at h
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      ext i; fin_cases i
      · exact h0
      · exact h1
    · exfalso
      apply hlam
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp
      linarith
  -- buckets
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊τ ^ 2 * n / 2⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ τ ^ 2 * n / 2 := by rw [hm]; exact Nat.floor_le (by positivity)
  have hm2 : τ ^ 2 * n / 2 - 1 < (m : ℝ) := by rw [hm]; exact Nat.sub_one_lt_floor _
  have hm2' : τ ^ 2 * n / 4 < (m : ℝ) := by linarith
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hKm : n ≤ K * m := by
    have h1 : 4 / τ ^ 2 ≤ (K : ℝ) := by rw [hK]; exact Nat.le_ceil _
    have h2 : (4 / τ ^ 2) * (τ ^ 2 * n / 4) ≤ (K : ℝ) * m :=
      mul_le_mul h1 hm2'.le (by positivity) (by positivity)
    have e : (4 / τ ^ 2) * (τ ^ 2 * n / 4) = n := by field_simp
    have : (n : ℝ) ≤ K * m := by linarith
    exact_mod_cast this
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Finset ℝ, Ht = W.image f := ⟨_, rfl⟩
  obtain ⟨hr, hhr⟩ : ∃ hr : ℝ → ℕ, ∀ t, hr t = (Ht.filter (· < t)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨bk, hbk⟩ : ∃ bk : ℝ² → ℕ, ∀ p, bk p = hr (f p) / m := ⟨_, fun _ => rfl⟩
  have hHcard : Ht.card ≤ n := by rw [hHt, hn]; exact Finset.card_image_le
  have hbkK : ∀ p ∈ W, bk p ≤ K := by
    intro p hp
    have h1 : f p ∈ Ht := by rw [hHt]; exact Finset.mem_image_of_mem _ hp
    have h2 := hr_bound hhr h1
    rw [hbk]
    calc hr (f p) / m ≤ n / m := Nat.div_le_div_right (by omega)
      _ ≤ K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hKm)
  have hsep : ∀ p q, bk p < bk q → f p < f q := by
    intro p q h
    rw [hbk, hbk] at h
    exact band_sep hhr m h
  have hbkcard : ∀ k, (W.filter (fun p => bk p = k)).card ≤ m := by
    intro k
    refine le_trans ?_ (band_card hhr hmpos k)
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hpW, hpk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe, Finset.mem_filter, hHt]
      exact ⟨Finset.mem_image_of_mem _ hpW, by rw [← hbk]; exact hpk⟩
    · intro p hp q hq h
      exact hfinj p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1 q
        (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1 h
  -- same-bucket pairs
  set P2 := (W ×ˢ W).filter (fun pq => pq.1 ≠ pq.2 ∧ bk pq.1 = bk pq.2) with hP2
  have hP2card : P2.card ≤ n * m := by
    have hmaps : ∀ pq ∈ P2, pq.1 ∈ W := fun pq h =>
      (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ p ∈ W, (P2.filter (fun pq => pq.1 = p)).card ≤ ∑ _p ∈ W, m := by
          apply Finset.sum_le_sum
          intro p hp
          refine le_trans ?_ (hbkcard (bk p))
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro pq h
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
            obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp h1
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨(Finset.mem_product.mp h3).2, by rw [← h4, h2]⟩
          · intro x hx y hy hxy
            have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact Prod.ext (hx2.trans hy2.symm) hxy
      _ = n * m := by rw [Finset.sum_const, smul_eq_mul, hn]
  set good := fun e : ℝ² × ℝ² × ℝ² => bk e.1 ≠ bk e.2.1 ∧ bk e.1 ≠ bk e.2.2 ∧ bk e.2.1 ≠ bk e.2.2
    with hgood
  set G := U.filter good with hG
  have hbad : (U.filter (fun e => ¬ good e)).card ≤ P2.card := by
    have hex : ∀ e ∈ U.filter (fun e => ¬ good e), ∃ pq ∈ P2,
        (pq.1 = e.1 ∨ pq.1 = e.2.1 ∨ pq.1 = e.2.2) ∧ (pq.2 = e.1 ∨ pq.2 = e.2.1 ∨ pq.2 = e.2.2) := by
      intro e he
      obtain ⟨heU, hng⟩ := Finset.mem_filter.mp he
      obtain ⟨h1, h2, h3, -⟩ := hU e heU
      have m1 := hW1 _ h1
      have m2 := hW2 _ h2
      have m3 := hW3 _ h3
      simp only [hgood, not_and_or, not_not] at hng
      rcases hng with h | h | h
      · exact ⟨(e.1, e.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨m1, m2⟩, hne12 e heU, h⟩,
          Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨(e.1, e.2.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨m1, m3⟩, hne13 e heU, h⟩,
          Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨(e.2.1, e.2.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨m2, m3⟩, hne23 e heU, h⟩,
          Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    choose! φ hφ using hex
    apply Finset.card_le_card_of_injOn φ
    · intro e he; exact (hφ e (Finset.mem_coe.mp he)).1
    · intro e he e' he' h
      have a := hφ e (Finset.mem_coe.mp he)
      have b := hφ e' (Finset.mem_coe.mp he')
      rw [h] at a
      exact two_pts hcol hinj (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp he')).1 (Finset.mem_filter.mp b.1).2.1 a.2.1 a.2.2 b.2.1 b.2.2
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) good
  rw [← hG] at hsplit
  have hGR : τ ^ 2 * (n : ℝ) ^ 2 / 2 ≤ G.card := by
    have h1 : (U.card : ℝ) ≤ G.card + n * m := by
      have : U.card ≤ G.card + n * m := by omega
      exact_mod_cast this
    have h2 : (n : ℝ) * m ≤ n * (τ ^ 2 * n / 2) := mul_le_mul_of_nonneg_left hm1 hn0.le
    have e : (n : ℝ) * (τ ^ 2 * n / 2) = τ ^ 2 * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  -- pigeonhole on bucket triples
  set Tcl := Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1) with hTcl
  have hTcard : Tcl.card = (K + 1) ^ 3 := by rw [hTcl]; simp [Finset.card_product]; ring
  have hmaps : ∀ e ∈ G, (bk e.1, bk e.2.1, bk e.2.2) ∈ Tcl := by
    intro e he
    obtain ⟨h1, h2, h3, -⟩ := hU e (Finset.mem_filter.mp he).1
    rw [hTcl]
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hbkK _ (hW1 _ h1)), Nat.lt_succ_of_le (hbkK _ (hW2 _ h2)),
      Nat.lt_succ_of_le (hbkK _ (hW3 _ h3))⟩
  have hTne : Tcl.Nonempty := ⟨(0, 0, 0), by rw [hTcl]; simp⟩
  have hTpos : (0 : ℝ) < Tcl.card := by exact_mod_cast hTne.card_pos
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := (G.card : ℝ) / Tcl.card) (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne'])
  obtain ⟨b1, b2, b3⟩ := y
  set V := G.filter (fun e => (bk e.1, bk e.2.1, bk e.2.2) = (b1, b2, b3)) with hV
  have hVmem : ∀ e ∈ V, e ∈ U ∧ good e ∧ bk e.1 = b1 ∧ bk e.2.1 = b2 ∧ bk e.2.2 = b3 := by
    intro e he
    obtain ⟨heG, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨heU, hg⟩ := Finset.mem_filter.mp heG
    simp only [Prod.mk.injEq] at hb
    exact ⟨heU, hg, hb.1, hb.2.1, hb.2.2⟩
  set η := τ ^ 2 / (2 * ((K + 1) ^ 3 : ℕ)) with hη
  have hVcard : η * (n : ℝ) ^ 2 ≤ V.card := by
    have e : η * (n : ℝ) ^ 2 = (τ ^ 2 * (n : ℝ) ^ 2 / 2) / Tcl.card := by
      rw [hη, hTcard]; ring
    rw [e]
    exact (div_le_div_of_nonneg_right hGR hTpos.le).trans hy
  have hη0 : 0 < η := div_pos hτ2 (by linarith)
  have hVne : V.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < V.card := lt_of_lt_of_le (mul_pos hη0 (pow_pos hn0 2)) hVcard
    exact_mod_cast this
  set A := V.image (fun e => e.1) with hA
  set B := V.image (fun e => e.2.1) with hB
  set C := V.image (fun e => e.2.2) with hC
  have hABC : A ∪ B ∪ C ⊆ W := by
    intro x hx
    simp only [Finset.mem_union, hA, hB, hC, Finset.mem_image] at hx
    rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact hW1 _ (hU e (hVmem e he).1).1
    · exact hW2 _ (hU e (hVmem e he).1).2.1
    · exact hW3 _ (hU e (hVmem e he).1).2.2.1
  have hABCn : ((A ∪ B ∪ C).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_card hABC
  have hVAB : V.card ≤ A.card * B.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun e => (e.1, e.2.1))
    · intro e he
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp he),
        Finset.mem_image_of_mem _ (Finset.mem_coe.mp he)⟩
    · intro e he e' he' h
      simp only [Prod.mk.injEq] at h
      have heU := (hVmem e (Finset.mem_coe.mp he)).1
      have heU' := (hVmem e' (Finset.mem_coe.mp he')).1
      exact two_pts hcol hinj heU heU' (hne12 e heU) (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inl h.1) (Or.inr (Or.inl h.2))
  have hBn : (B.card : ℝ) ≤ n := by
    have hsub : B ⊆ A ∪ B ∪ C := Finset.subset_union_right.trans Finset.subset_union_left
    have hc := Finset.card_le_card hsub
    have hcR : (B.card : ℝ) ≤ (A ∪ B ∪ C).card := by exact_mod_cast hc
    exact hcR.trans hABCn
  have hAbig : η * (n : ℝ) ≤ A.card := by
    have h1 : η * (n : ℝ) ^ 2 ≤ (A.card : ℝ) * B.card :=
      hVcard.trans (by exact_mod_cast hVAB)
    have h2 : (A.card : ℝ) * B.card ≤ A.card * n := mul_le_mul_of_nonneg_left hBn (Nat.cast_nonneg _)
    have h3 : (η * n) * n ≤ A.card * n := by nlinarith
    exact le_of_mul_le_mul_right h3 hn0
  obtain ⟨e1, he1⟩ := hVne
  have hAne : A.Nonempty := ⟨e1.1, Finset.mem_image_of_mem _ he1⟩
  have hBne : B.Nonempty := ⟨e1.2.1, Finset.mem_image_of_mem _ he1⟩
  have hCne : C.Nonempty := ⟨e1.2.2, Finset.mem_image_of_mem _ he1⟩
  have hbA : ∀ p ∈ A, bk p = b1 := by
    intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp; exact (hVmem e he).2.2.1
  have hbB : ∀ p ∈ B, bk p = b2 := by
    intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp; exact (hVmem e he).2.2.2.1
  have hbC : ∀ p ∈ C, bk p = b3 := by
    intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp; exact (hVmem e he).2.2.2.2
  obtain ⟨-, hg1, -, -, -⟩ := hVmem e1 he1
  obtain ⟨g12, g13, g23⟩ := hg1
  obtain ⟨-, -, eb1, eb2, eb3⟩ := hVmem e1 he1
  rw [eb1, eb2] at g12
  rw [eb1, eb3] at g13
  rw [eb2, eb3] at g23
  set D : Fin 3 → Finset ℝ² := ![A, B, C] with hD
  set β : Fin 3 → ℕ := ![b1, b2, b3] with hβ
  have hDne : ∀ i, (D i).Nonempty := by
    intro i; fin_cases i
    · exact hAne
    · exact hBne
    · exact hCne
  have hDb : ∀ i, ∀ p ∈ D i, bk p = β i := by
    intro i; fin_cases i
    · exact hbA
    · exact hbB
    · exact hbC
  have hβne : ∀ i j, i ≠ j → β i ≠ β j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first | exact g12 | exact g13 | exact g23 | exact g12.symm | exact g13.symm | exact g23.symm
  refine ⟨A, B, C, ?_, ?_, ?_, ?_, V, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_,
    f, fun i => ((D i).image f).min' ((hDne i).image f), fun i => ((D i).image f).max' ((hDne i).image f),
    ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact (hU e (hVmem e he).1).1
  · intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact (hU e (hVmem e he).1).2.1
  · intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact (hU e (hVmem e he).1).2.2.1
  · have hsub : A ⊆ A ∪ B ∪ C := Finset.subset_union_left.trans Finset.subset_union_left
    have hc := Finset.card_le_card hsub
    have hcR : (A.card : ℝ) ≤ (A ∪ B ∪ C).card := by exact_mod_cast hc
    exact hAbig.trans hcR
  · have h1 : ((A ∪ B ∪ C).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hABCn 2
    exact (mul_le_mul_of_nonneg_left h1 hη0.le).trans hVcard
  · intro e he
    exact ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩
  · intro i j hij
    have key : ∀ i j, β i < β j → ((D i).image f).max' ((hDne i).image f) <
        ((D j).image f).min' ((hDne j).image f) := by
      intro i j h
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (((D i).image f).max'_mem ((hDne i).image f))
      obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp (((D j).image f).min'_mem ((hDne j).image f))
      rw [← hpe, ← hqe]
      exact hsep p q (by rw [hDb i p hp, hDb j q hq]; exact h)
    rcases lt_or_gt_of_ne (hβne i j hij) with h | h
    · left; exact key i j h
    · right; exact key j i h
  · intro p hp
    exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f (show p ∈ D 0 from hp)),
      Finset.le_max' _ _ (Finset.mem_image_of_mem f (show p ∈ D 0 from hp))⟩
  · intro p hp
    exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f (show p ∈ D 1 from hp)),
      Finset.le_max' _ _ (Finset.mem_image_of_mem f (show p ∈ D 1 from hp))⟩
  · intro p hp
    exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f (show p ∈ D 2 from hp)),
      Finset.le_max' _ _ (Finset.mem_image_of_mem f (show p ∈ D 2 from hp))⟩

end OMAProof73549H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1.H1 := OMAProof73549H1.main
