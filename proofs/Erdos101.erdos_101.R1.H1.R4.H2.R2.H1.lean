import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2
import Mathlib
namespace OMAProof74946H1
open EuclideanGeometry
open scoped Classical
lemma pt_eq (p : ℝ²) : p = WithLp.toLp 2 ![p 0, p 1] := by
  ext i; fin_cases i <;> simp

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

lemma rank_lt4 {S : Finset ℝ²} (hrow : ∀ t : ℝ, (S.filter (fun p => p 1 = t)).card ≤ 4)
    {p : ℝ²} (hp : p ∈ S) : (S.filter (fun q => q 1 = p 1 ∧ q 0 < p 0)).card < 4 := by
  have hsub : S.filter (fun q => q 1 = p 1 ∧ q 0 < p 0) ⊆ (S.filter (fun q => q 1 = p 1)).erase p := by
    intro q hq
    obtain ⟨hqS, hq1, hq0⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqS, hq1⟩⟩
    rintro rfl
    exact lt_irrefl _ hq0
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, rfl⟩ : p ∈ S.filter (fun q => q 1 = p 1))
  have h3 := hrow (p 1)
  have h4 : 0 < (S.filter (fun q => q 1 = p 1)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  omega

lemma rank_lt {S : Finset ℝ²} {p q : ℝ²} (hp : p ∈ S) (h1 : p 1 = q 1) (h0 : p 0 < q 0) :
    (S.filter (fun r => r 1 = p 1 ∧ r 0 < p 0)).card < (S.filter (fun r => r 1 = q 1 ∧ r 0 < q 0)).card := by
  apply Finset.card_lt_card
  refine ⟨?_, fun hsub => ?_⟩
  · intro r hr
    obtain ⟨hrS, hr1, hr0⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, hr1.trans h1, hr0.trans h0⟩
  · have := hsub (Finset.mem_filter.mpr ⟨hp, h1, h0⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2.2

lemma rank_inj {S : Finset ℝ²} {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (h1 : p 1 = q 1)
    (h : (S.filter (fun r => r 1 = p 1 ∧ r 0 < p 0)).card = (S.filter (fun r => r 1 = q 1 ∧ r 0 < q 0)).card) :
    p = q := by
  rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
  · exact absurd h (rank_lt hp h1 h0).ne
  · rw [pt_eq p, pt_eq q, h0, h1]
  · exact absurd h (rank_lt hq h1.symm h0).ne'

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2.H1 := by
  intro δ hδ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈16 / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Finset (ℕ × ℕ) × ℕ),
      T = ((Finset.range (K + 1)) ×ˢ (Finset.range 4)).powerset ×ˢ Finset.range (K + 1) := ⟨_, rfl⟩
  have hTne : T.Nonempty := ⟨(∅, 0), by rw [hT]; simp⟩
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  refine ⟨δ / (2 * T.card), div_pos hδ (by linarith), ⌈32 / δ⌉₊ + 1, ?_⟩
  intro S W hN hWS hrow ι A e hA hedge hlin
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hN hA ⊢
  have hnR : (32 / δ) + 1 ≤ (n : ℝ) := by
    have h1 : ((⌈32 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h1
    linarith [Nat.le_ceil (32 / δ)]
  have hδn : 32 < δ * n := by
    have h1 : δ * (32 / δ + 1) ≤ δ * n := mul_le_mul_of_nonneg_left hnR hδ.le
    have e : δ * (32 / δ + 1) = 32 + δ := by field_simp
    linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : δ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊δ * n / 8⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ δ * n / 8 := by rw [hm]; exact Nat.floor_le (by positivity)
  have hm2 : δ * n / 8 - 1 < (m : ℝ) := by rw [hm]; exact Nat.sub_one_lt_floor _
  have hm2' : δ * n / 16 < (m : ℝ) := by linarith
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hKm : n ≤ K * m := by
    have h1 : 16 / δ ≤ (K : ℝ) := by rw [hK]; exact Nat.le_ceil _
    have h2 : (16 / δ) * (δ * n / 16) ≤ (K : ℝ) * m :=
      mul_le_mul h1 hm2'.le (by positivity) (by positivity)
    have e : (16 / δ) * (δ * n / 16) = n := by field_simp
    have : (n : ℝ) ≤ K * m := by linarith
    exact_mod_cast this
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Finset ℝ, Ht = S.image (fun p => p 1) := ⟨_, rfl⟩
  obtain ⟨hr, hhr⟩ : ∃ hr : ℝ → ℕ, ∀ t, hr t = (Ht.filter (· < t)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨band, hband⟩ : ∃ band : ℝ → ℕ, ∀ t, band t = hr t / m := ⟨_, fun _ => rfl⟩
  obtain ⟨rank, hrank⟩ : ∃ rank : ℝ² → ℕ, ∀ p, rank p = (S.filter (fun q => q 1 = p 1 ∧ q 0 < p 0)).card :=
    ⟨_, fun _ => rfl⟩
  have hHcard : Ht.card ≤ n := by rw [hHt, hn]; exact Finset.card_image_le
  have hbandK : ∀ p ∈ S, band (p 1) ≤ K := by
    intro p hp
    have h1 : p 1 ∈ Ht := by rw [hHt]; exact Finset.mem_image_of_mem _ hp
    have h2 := hr_bound hhr h1
    rw [hband]
    calc hr (p 1) / m ≤ n / m := Nat.div_le_div_right (by omega)
      _ ≤ K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hKm)
  have hsep : ∀ t t', band t < band t' → t < t' := by
    intro t t' h
    rw [hband, hband] at h
    exact band_sep hhr m h
  have hrank4 : ∀ p ∈ S, rank p < 4 := fun p hp => by rw [hrank]; exact rank_lt4 hrow hp
  have hrankinj : ∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → rank p = rank q → p = q := by
    intro p hp q hq h1 h
    rw [hrank, hrank] at h
    exact rank_inj hp hq h1 h
  -- same-band pairs
  obtain ⟨P2, hP2⟩ : ∃ P2 : Finset (ℝ² × ℝ²),
      P2 = (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2 ∧ band (pq.1 1) = band (pq.2 1)) := ⟨_, rfl⟩
  have hrowband : ∀ k : ℕ, (S.filter (fun q => band (q 1) = k)).card ≤ 4 * m := by
    intro k
    have hsub : S.filter (fun q => band (q 1) = k) ⊆
        (Ht.filter (fun t => hr t / m = k)).biUnion (fun t => S.filter (fun p => p 1 = t)) := by
      intro q hq
      obtain ⟨hqS, hqk⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_biUnion]
      refine ⟨q 1, Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hqS, rfl⟩⟩
      · rw [hHt]; exact Finset.mem_image_of_mem _ hqS
      · rw [← hband]; exact hqk
    calc (S.filter (fun q => band (q 1) = k)).card
        ≤ ((Ht.filter (fun t => hr t / m = k)).biUnion (fun t => S.filter (fun p => p 1 = t))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Ht.filter (fun t => hr t / m = k), (S.filter (fun p => p 1 = t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Ht.filter (fun t => hr t / m = k), 4 := Finset.sum_le_sum (fun t _ => hrow t)
      _ = (Ht.filter (fun t => hr t / m = k)).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * 4 := Nat.mul_le_mul_right _ (band_card hhr hmpos k)
      _ = 4 * m := by ring
  have hP2card : P2.card ≤ n * (4 * m) := by
    have hmaps : ∀ pq ∈ P2, pq.1 ∈ S := by
      intro pq h
      rw [hP2] at h
      exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ p ∈ S, (P2.filter (fun pq => pq.1 = p)).card
        ≤ ∑ _p ∈ S, 4 * m := by
          apply Finset.sum_le_sum
          intro p hp
          refine le_trans ?_ (hrowband (band (p 1)))
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro pq h
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
            rw [hP2] at h1
            obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp h1
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨(Finset.mem_product.mp h3).2, ?_⟩
            rw [← h4, h2]
          · intro x hx y hy hxy
            have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact Prod.ext (hx2.trans hy2.symm) hxy
      _ = n * (4 * m) := by rw [Finset.sum_const, smul_eq_mul, hn]
  -- bad edges
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ι,
      A' = A.filter (fun a => ∀ p ∈ e a, ∀ q ∈ e a, band (p 1) = band (q 1) → p = q) := ⟨_, rfl⟩
  have hbad : (A.filter (fun a => ¬ ∀ p ∈ e a, ∀ q ∈ e a, band (p 1) = band (q 1) → p = q)).card
      ≤ P2.card := by
    have hex : ∀ a ∈ A.filter (fun a => ¬ ∀ p ∈ e a, ∀ q ∈ e a, band (p 1) = band (q 1) → p = q),
        ∃ pq : ℝ² × ℝ², pq ∈ P2 ∧ pq.1 ∈ e a ∧ pq.2 ∈ e a := by
      intro a ha
      obtain ⟨haA, hna⟩ := Finset.mem_filter.mp ha
      push Not at hna
      obtain ⟨p, hp, q, hq, hb, hne⟩ := hna
      have hsub := (hedge a haA).1
      refine ⟨(p, q), ?_, hp, hq⟩
      rw [hP2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub hp, hsub hq⟩, hne, hb⟩
    choose! φ hφ using hex
    apply Finset.card_le_card_of_injOn φ
    · intro a ha; exact (hφ a (Finset.mem_coe.mp ha)).1
    · intro a ha b hb hab
      have ha' := hφ a (Finset.mem_coe.mp ha)
      have hb' := hφ b (Finset.mem_coe.mp hb)
      have hne : (φ a).1 ≠ (φ a).2 := by
        have := ha'.1
        rw [hP2] at this
        exact (Finset.mem_filter.mp this).2.1
      rw [hab] at ha'
      exact hlin a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1 b
        (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1 (φ b).1 ha'.2.1 (φ b).2 ha'.2.2
        (by rw [← hab]; exact hne) hb'.2.1 hb'.2.2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := A) (p := fun a => ∀ p ∈ e a, ∀ q ∈ e a, band (p 1) = band (q 1) → p = q)
  rw [← hA'] at hsplit
  have hA'R : δ * (n : ℝ) ^ 2 / 2 ≤ A'.card := by
    have h1 : (A.card : ℝ) ≤ A'.card + n * (4 * m) := by
      have : A.card ≤ A'.card + n * (4 * m) := by omega
      exact_mod_cast this
    have h2 : (n : ℝ) * (4 * m) ≤ n * (4 * (δ * n / 8)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0.le
    have e : (n : ℝ) * (4 * (δ * n / 8)) = δ * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  -- classes
  choose! w hw using fun a ha => (hedge a ha).2.2
  obtain ⟨cls, hcls⟩ : ∃ cls : ι → Finset (ℕ × ℕ) × ℕ,
      ∀ a, cls a = ((e a).image (fun v => (band (v 1), rank v)), band (w a 1)) := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ a ∈ A', cls a ∈ T := by
    intro a ha
    have haA := (Finset.mem_filter.mp (hA' ▸ ha)).1
    obtain ⟨hsub, -, -⟩ := hedge a haA
    rw [hcls, hT, Finset.mem_product, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbandK v (hsub hv))),
        Finset.mem_range.mpr (hrank4 v (hsub hv))⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbandK _ (hsub (hw a haA).2)))
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := (A'.card : ℝ) / T.card) (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne'])
  obtain ⟨Q, mk⟩ := y
  obtain ⟨B, hB⟩ : ∃ B : Finset ι, B = A'.filter (fun a => cls a = (Q, mk)) := ⟨_, rfl⟩
  rw [← hB] at hy
  have hBcard : δ / (2 * T.card) * (n : ℝ) ^ 2 ≤ B.card := by
    have e : δ / (2 * T.card) * (n : ℝ) ^ 2 = (δ * (n : ℝ) ^ 2 / 2) / T.card := by
      ring
    rw [e]
    have h1 : (δ * (n : ℝ) ^ 2 / 2) / T.card ≤ (A'.card : ℝ) / T.card :=
      div_le_div_of_nonneg_right hA'R hTpos.le
    exact h1.trans hy
  have hBmem : ∀ a ∈ B, a ∈ A ∧ (∀ p ∈ e a, ∀ q ∈ e a, band (p 1) = band (q 1) → p = q) ∧
      (e a).image (fun v => (band (v 1), rank v)) = Q ∧ band (w a 1) = mk := by
    intro a ha
    rw [hB] at ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    rw [hA'] at ha1
    obtain ⟨ha3, ha4⟩ := Finset.mem_filter.mp ha1
    rw [hcls, Prod.mk.injEq] at ha2
    exact ⟨ha3, ha4, ha2.1, ha2.2⟩
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < B.card := lt_of_lt_of_le
      (mul_pos (div_pos hδ (by linarith)) (pow_pos hn0 2)) hBcard
    exact_mod_cast this
  obtain ⟨a0, ha0⟩ := hBne
  obtain ⟨ha0A, ha0g, ha0Q, ha0m⟩ := hBmem a0 ha0
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℕ, Z = Q.image Prod.fst := ⟨_, rfl⟩
  have hZe : Z = (e a0).image (fun v => band (v 1)) := by
    rw [hZ, ← ha0Q, Finset.image_image]; rfl
  have hZcard : Z.card = 4 := by
    rw [hZe, Finset.card_image_of_injOn, (hedge a0 ha0A).2.1]
    intro p hp q hq h
    exact ha0g p hp q hq h
  have hmkZ : mk ∈ Z := by
    rw [hZe, ← ha0m]
    exact Finset.mem_image_of_mem _ (hw a0 ha0A).2
  have h3 : (Z.erase mk).card = 3 := by rw [Finset.card_erase_of_mem hmkZ, hZcard]
  obtain ⟨β, hβ⟩ : ∃ β : Fin 4 → ℕ, β = ![mk, (Z.erase mk).orderEmbOfFin h3 0,
      (Z.erase mk).orderEmbOfFin h3 1, (Z.erase mk).orderEmbOfFin h3 2] := ⟨_, rfl⟩
  have hoZ : ∀ j : Fin 3, (Z.erase mk).orderEmbOfFin h3 j ∈ Z.erase mk :=
    fun j => Finset.orderEmbOfFin_mem _ h3 j
  have hβZ : ∀ i, β i ∈ Z := by
    intro i
    rw [hβ]
    fin_cases i
    · exact hmkZ
    · exact Finset.mem_of_mem_erase (hoZ 0)
    · exact Finset.mem_of_mem_erase (hoZ 1)
    · exact Finset.mem_of_mem_erase (hoZ 2)
  have hβinj : ∀ i j, i ≠ j → β i ≠ β j := by
    have hne : ∀ j : Fin 3, (Z.erase mk).orderEmbOfFin h3 j ≠ mk :=
      fun j => Finset.ne_of_mem_erase (hoZ j)
    have hoinj : ∀ j j' : Fin 3, j ≠ j' →
        (Z.erase mk).orderEmbOfFin h3 j ≠ (Z.erase mk).orderEmbOfFin h3 j' :=
      fun j j' h he => h (((Z.erase mk).orderEmbOfFin h3).injective he)
    intro i j hij
    rw [hβ]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact hne _
      | exact (hne _).symm
      | exact hoinj _ _ (by decide)
  have hrkex : ∀ k ∈ Z, ∃ r, (k, r) ∈ Q := by
    intro k hk
    rw [hZ] at hk
    obtain ⟨⟨k', r⟩, hkr, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨r, hkr⟩
  choose! rk hrk using hrkex
  have hptex : ∀ t : ℝ, ∃ p : ℝ², (∃ q ∈ S, q 1 = t ∧ rank q = rk (band t)) →
      (p ∈ S ∧ p 1 = t ∧ rank p = rk (band t)) := by
    intro t
    by_cases h : ∃ q ∈ S, q 1 = t ∧ rank q = rk (band t)
    · obtain ⟨q, hq, h1, h2⟩ := h
      exact ⟨q, fun _ => ⟨hq, h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose pt hpt using hptex
  refine ⟨fun i => Ht.filter (fun t => band t = β i ∧ (∃ q ∈ S, q 1 = t ∧ rank q = rk (band t)) ∧
      (i = 0 → pt t ∈ W)), fun t => pt t 0, ?_⟩
  intro g
  have hg : ∀ t, (∃ q ∈ S, q 1 = t ∧ rank q = rk (band t)) → g t = pt t := by
    intro t ht
    obtain ⟨-, h1, -⟩ := hpt t ht
    show WithLp.toLp 2 ![pt t 0, t] = pt t
    conv_rhs => rw [pt_eq (pt t), h1]
  refine ⟨?_, ?_, ?_, B, ?_, hBcard, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (hβinj i j hij) with h | h
    · left
      intro x hx y hy
      have hx2 := (Finset.mem_filter.mp hx).2.1
      have hy2 := (Finset.mem_filter.mp hy).2.1
      exact hsep x y (by rw [hx2, hy2]; exact h)
    · right
      intro x hx y hy
      have hx2 := (Finset.mem_filter.mp hx).2.1
      have hy2 := (Finset.mem_filter.mp hy).2.1
      exact hsep y x (by rw [hx2, hy2]; exact h)
  · intro i x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have hex := (Finset.mem_filter.mp ht).2.2.1
    rw [hg t hex]
    exact (hpt t hex).1
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have hex := (Finset.mem_filter.mp ht).2.2.1
    rw [hg t hex]
    exact (Finset.mem_filter.mp ht).2.2.2 rfl
  · intro a ha
    exact (hBmem a ha).1
  · intro a ha i
    obtain ⟨haA, hag, haQ, ham⟩ := hBmem a ha
    have hmemQ := hrk (β i) (hβZ i)
    rw [← haQ] at hmemQ
    obtain ⟨v, hv, hvv⟩ := Finset.mem_image.mp hmemQ
    rw [Prod.mk.injEq] at hvv
    obtain ⟨hvb, hvr⟩ := hvv
    have hvS := (hedge a haA).1 hv
    have hex : ∃ q ∈ S, q 1 = v 1 ∧ rank q = rk (band (v 1)) := ⟨v, hvS, rfl, by rw [hvb, hvr]⟩
    have hptv : pt (v 1) = v := by
      obtain ⟨h1, h2, h3⟩ := hpt (v 1) hex
      exact hrankinj _ h1 _ hvS h2 (by rw [h3, hvb, hvr])
    refine ⟨v 1, Finset.mem_filter.mpr ⟨?_, ⟨hvb, hex, ?_⟩⟩, ?_⟩
    · rw [hHt]; exact Finset.mem_image_of_mem _ hvS
    · intro hi
      rw [hptv]
      have hvw : v = w a := by
        apply hag v hv (w a) (hw a haA).2
        rw [hvb, ham, hi, hβ]
        rfl
      rw [hvw]
      exact (hw a haA).1
    · rw [hg _ hex, hptv]
      exact hv

end OMAProof74946H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2.H1 := OMAProof74946H1.main
