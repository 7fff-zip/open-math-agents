import OMAStatements.S_oeis_a342678
import Mathlib

namespace LM

open Finset

lemma sum_powerset_split (U V : Finset ℕ) (hUV : U ⊆ V) (F : Finset ℕ → ℝ) :
    ∑ S ∈ V.powerset, F S = ∑ R ∈ U.powerset, ∑ S' ∈ (V \ U).powerset, F (R ∪ S') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun x _ => x.1 ∪ x.2) (fun S _ => (S ∩ U, S \ U)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_powerset] at hx ⊢
    exact union_subset (hx.1.trans hUV) (hx.2.trans sdiff_subset)
  · intro S hS
    simp only [mem_product, mem_powerset] at hS ⊢
    exact ⟨inter_subset_right, sdiff_subset_sdiff hS subset_rfl⟩
  · intro x hx
    simp only [mem_product, mem_powerset] at hx
    obtain ⟨h1, h2⟩ := hx
    have hd : Disjoint x.1 x.2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have := h2 hy2
      simp only [mem_sdiff] at this
      exact this.2 (h1 hy1)
    ext1
    · ext y; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact h
        · exact absurd hy (by have := h2 h; simp only [mem_sdiff] at this; exact this.2)
      · intro h; exact ⟨Or.inl h, h1 h⟩
    · ext y; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact absurd (h1 h) hy
        · exact h
      · intro h; exact ⟨Or.inr h, by have := h2 h; simp only [mem_sdiff] at this; exact this.2⟩
  · intro S hS
    simp only [mem_powerset] at hS
    ext y
    by_cases hy : y ∈ U <;> simp [hy]
  · intro x _; rfl


lemma FL (U : ℕ → Finset ℕ) (g : ℕ → Finset ℕ → ℝ) (P : Finset ℕ) :
    ∀ V : Finset ℕ, (∀ b ∈ P, U b ⊆ V) → (P : Set ℕ).PairwiseDisjoint U →
    ∑ S ∈ V.powerset, ∏ b ∈ P, g b (S ∩ U b) =
      2 ^ V.card * ∏ b ∈ P, ((∑ R ∈ (U b).powerset, g b R) / 2 ^ (U b).card) := by
  induction P using Finset.induction_on with
  | empty => intro V _ _; simp [Finset.sum_const, Finset.card_powerset]
  | insert j P hj ih =>
    intro V hV hdis
    have hUj : U j ⊆ V := hV j (mem_insert_self _ _)
    have hdis' : (P : Set ℕ).PairwiseDisjoint U := hdis.subset (by simp)
    have hP : ∀ i ∈ P, U i ⊆ V \ U j := by
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hd : Disjoint (U i) (U j) :=
        hdis (by simp [hi]) (by simp) hne
      intro y hy
      simp only [mem_sdiff]
      exact ⟨hV i (mem_insert_of_mem hi) hy, fun h => Finset.disjoint_left.mp hd hy h⟩
    rw [sum_powerset_split (U j) V hUj]
    have step : ∀ R ∈ (U j).powerset, ∑ S' ∈ (V \ U j).powerset,
        ∏ b ∈ insert j P, g b ((R ∪ S') ∩ U b) =
        g j R * ∑ S' ∈ (V \ U j).powerset, ∏ b ∈ P, g b (S' ∩ U b) := by
      intro R hR
      rw [mem_powerset] at hR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro S' hS'
      rw [mem_powerset] at hS'
      rw [prod_insert hj]
      have e1 : (R ∪ S') ∩ U j = R := by
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hy⟩
          · exact h
          · have := hS' h; simp only [mem_sdiff] at this; exact absurd hy this.2
        · intro h; exact ⟨Or.inl h, hR h⟩
      rw [e1]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hd : Disjoint (U i) (U j) := hdis (by simp [hi]) (by simp) hne
      have e2 : (R ∪ S') ∩ U i = S' ∩ U i := by
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hy⟩
          · exact absurd (hR h) (fun h' => Finset.disjoint_left.mp hd hy h')
          · exact ⟨h, hy⟩
        · rintro ⟨h, hy⟩; exact ⟨Or.inr h, hy⟩
      rw [e2]
    rw [Finset.sum_congr rfl step, ← Finset.sum_mul, ih (V \ U j) hP hdis', prod_insert hj]
    have hc : (V \ U j).card + (U j).card = V.card := by
      rw [Finset.card_sdiff_of_subset hUj]; have := Finset.card_le_card hUj; omega
    have : (2:ℝ) ^ V.card = 2 ^ (V \ U j).card * 2 ^ (U j).card := by
      rw [← pow_add, hc]
    rw [this]
    have h2 : (0:ℝ) < 2 ^ (U j).card := by positivity
    field_simp


def blk (T : Finset ℕ) (b : ℕ) : Finset ℕ := T.image (fun t => b + t)

def cntP (T P S : Finset ℕ) : ℕ := (P.filter (fun b => blk T b ⊆ S)).card

lemma card_blk (T : Finset ℕ) (b : ℕ) : (blk T b).card = T.card :=
  Finset.card_image_of_injective _ (fun x y h => by simpa using h)

lemma sum_ite_sub (U : Finset ℕ) (θ : ℝ) :
    ∑ R ∈ U.powerset, (if U ⊆ R then θ else (1:ℝ)) = 2 ^ U.card + (θ - 1) := by
  have : ∀ R ∈ U.powerset, (if U ⊆ R then θ else (1:ℝ)) = 1 + (θ - 1) * (if R = U then 1 else 0) := by
    intro R hR
    rw [mem_powerset] at hR
    by_cases h : R = U
    · subst h; simp
    · have : ¬ U ⊆ R := fun h' => h (subset_antisymm hR h')
      simp [h, this]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.card_powerset]

lemma mgf_class (T P : Finset ℕ) (M : ℕ) (θ : ℝ)
    (hsep : ∀ b ∈ P, ∀ b' ∈ P, b ≠ b' → ∀ t ∈ T, ∀ t' ∈ T, b + t ≠ b' + t')
    (hP : ∀ b ∈ P, ∀ t ∈ T, b + t < M) :
    ∑ S ∈ (range M).powerset, θ ^ cntP T P S =
      2 ^ M * (1 + (θ - 1) / 2 ^ T.card) ^ P.card := by
  have h1 : ∀ S ∈ (range M).powerset, θ ^ cntP T P S =
      ∏ b ∈ P, (fun b R => if blk T b ⊆ R then θ else (1:ℝ)) b (S ∩ blk T b) := by
    intro S _
    simp only [cntP]
    have e : ∀ b ∈ P, (if blk T b ⊆ S ∩ blk T b then θ else (1:ℝ)) = if blk T b ⊆ S then θ else 1 := by
      intro b _; simp [subset_inter_iff]
    rw [Finset.prod_congr rfl e, Finset.prod_ite]
    simp
  rw [Finset.sum_congr rfl h1]
  have hdis : (P : Set ℕ).PairwiseDisjoint (blk T) := by
    intro b hb b' hb' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [blk, mem_image] at hy hy'
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨t', ht', h'⟩ := hy'
    exact hsep b hb b' hb' hne t ht t' ht' h'.symm
  have hsub : ∀ b ∈ P, blk T b ⊆ range M := by
    intro b hb y hy
    simp only [blk, mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact mem_range.2 (hP b hb t ht)
  rw [FL (blk T) (fun b R => if blk T b ⊆ R then θ else (1:ℝ)) P (range M) hsub hdis]
  simp only [card_range, card_blk, sum_ite_sub, Finset.prod_const]
  congr 2
  field_simp


lemma color_exists (T : Finset ℕ) (N : ℕ) : ∃ col : ℕ → ℕ, (∀ b, col b < T.card * T.card + 1) ∧
    ∀ b < N, ∀ b' < N, b ≠ b' → col b = col b' → ∀ t ∈ T, ∀ t' ∈ T, b + t ≠ b' + t' := by
  induction N with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.succ_pos _, fun b hb => by omega⟩
  | succ N ih =>
    obtain ⟨col, hcol, hprop⟩ := ih
    set F : Finset ℕ := (T ×ˢ T).image (fun p => col (N + p.1 - p.2)) with hF
    have hFc : F.card < (range (T.card * T.card + 1)).card := by
      rw [card_range]
      calc F.card ≤ (T ×ˢ T).card := Finset.card_image_le
        _ = T.card * T.card := by rw [Finset.card_product]
        _ < _ := by omega
    obtain ⟨c, hc, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card hFc
    rw [mem_range] at hc
    refine ⟨Function.update col N c, ?_, ?_⟩
    · intro b
      by_cases h : b = N
      · subst h; simpa using hc
      · rw [Function.update_of_ne h]; exact hcol b
    · intro b hb b' hb' hne hcc t ht t' ht'
      by_cases h1 : b = N
      · subst h1
        have h2 : b' < b := by omega
        rw [Function.update_self, Function.update_of_ne (by omega)] at hcc
        intro heq
        apply hcF
        rw [hF, mem_image]
        refine ⟨(t, t'), mem_product.2 ⟨ht, ht'⟩, ?_⟩
        simp only
        have : b + t - t' = b' := by omega
        rw [this, hcc]
      · by_cases h2 : b' = N
        · subst h2
          have h3 : b < b' := by omega
          rw [Function.update_self, Function.update_of_ne h1] at hcc
          intro heq
          apply hcF
          rw [hF, mem_image]
          refine ⟨(t', t), mem_product.2 ⟨ht', ht⟩, ?_⟩
          simp only
          have : b' + t' - t = b := by omega
          rw [this, hcc]
        · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hcc
          exact hprop b (by omega) b' (by omega) hne hcc t ht t' ht'


def Nc (T : Finset ℕ) (M : ℕ) (S : Finset ℕ) : ℕ := ((range M).filter (fun b => blk T b ⊆ S)).card

lemma chernoff (T : Finset ℕ) (M a v g : ℕ) (z : ℝ) (hz1 : 1 ≤ z) (hv : 1 ≤ v) (hg : 1 ≤ g)
    (hz : 1 + (z ^ (a * v + g) - 1) / 2 ^ T.card ≤ z ^ a) :
    ((((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ) ≤
      ((T.card * T.card + 1 : ℕ) : ℝ) * (2 ^ M / z ^ (g * M / (v * (T.card * T.card + 1)))) := by
  set D := T.card * T.card + 1 with hD
  obtain ⟨col, hcolD, hcol⟩ := color_exists T M
  set P : ℕ → Finset ℕ := fun c => (range M).filter (fun b => col b = c ∧ ∀ t ∈ T, b + t < M) with hPdef
  set e := g * M / (v * D) with he
  have hDpos : 0 < D := Nat.succ_pos _
  -- decomposition of Nc
  have hN : ∀ S ∈ (range M).powerset, Nc T M S = ∑ c ∈ range D, cntP T (P c) S := by
    intro S hS
    rw [mem_powerset] at hS
    unfold Nc
    rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := range D)]
    · refine Finset.sum_congr rfl ?_
      intro c _
      unfold cntP
      congr 1
      ext b
      simp only [mem_filter, hPdef, mem_range]
      constructor
      · rintro ⟨⟨hb, hs⟩, hc⟩
        refine ⟨⟨hb, hc, ?_⟩, hs⟩
        intro t ht
        have : b + t ∈ blk T b := mem_image.2 ⟨t, ht, rfl⟩
        exact mem_range.1 (hS (hs this))
      · rintro ⟨⟨hb, hc, _⟩, hs⟩
        exact ⟨⟨hb, hs⟩, hc⟩
    · intro b _
      exact mem_range.2 (hcolD b)
  have hsum : ∑ c ∈ range D, (P c).card ≤ M := by
    have h1 : (range M).card = ∑ c ∈ range D, ((range M).filter (fun b => col b = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := col) (t := range D)
        (fun b _ => mem_range.2 (hcolD b))
    rw [card_range] at h1
    rw [h1]
    refine Finset.sum_le_sum (fun c _ => Finset.card_le_card ?_)
    intro b hb
    simp only [hPdef, mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  have hsub : ((range M).powerset.filter (fun S => M ≤ v * Nc T M S)) ⊆
      (range D).biUnion (fun c => (range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)) := by
    intro S hS
    rw [mem_filter] at hS
    by_contra hcon
    simp only [mem_biUnion, mem_filter, not_exists, not_and, not_le, mem_range] at hcon
    have hc : ∀ c ∈ range D, (a * v + g) * cntP T (P c) S + 1 ≤ a * (P c).card + e := by
      intro c hc
      exact hcon c (mem_range.1 hc) hS.1
    have h2 := Finset.sum_le_sum hc
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hN S hS.1] at h2
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
    have h3 : (a * v + g) * M ≤ v * ((a * v + g) * Nc T M S) := by
      calc (a * v + g) * M ≤ (a * v + g) * (v * Nc T M S) := Nat.mul_le_mul_left _ hS.2
        _ = v * ((a * v + g) * Nc T M S) := by ring
    have h4 : e * (v * D) ≤ g * M := Nat.div_mul_le_self _ _
    have h5 : v * (a * M + D * e) ≤ v * ((a * v + g) * Nc T M S) := by
      calc v * (a * M + D * e) = a * v * M + e * (v * D) := by ring
        _ ≤ a * v * M + g * M := by omega
        _ = (a * v + g) * M := by ring
        _ ≤ _ := h3
    have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
    have h7 : a * ∑ c ∈ range D, (P c).card ≤ a * M := Nat.mul_le_mul_left _ hsum
    omega
  -- per-class bound
  have hclass : ∀ c ∈ range D, ((((range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)).card : ℕ) : ℝ) ≤
        2 ^ M / z ^ e := by
    intro c _
    have hz0 : 0 < z := by linarith
    have hm := mgf_class T (P c) M (z ^ (a * v + g))
      (by
        intro b hb b' hb' hne t ht t' ht'
        simp only [hPdef, mem_filter] at hb hb'
        exact hcol b (mem_range.1 hb.1) b' (mem_range.1 hb'.1) hne (hb.2.1.trans hb'.2.1.symm) t ht t' ht')
      (by
        intro b hb t ht
        simp only [hPdef, mem_filter] at hb
        exact hb.2.2 t ht)
    set n := (P c).card
    set Bad := (range M).powerset.filter (fun S => a * n + e ≤ (a * v + g) * cntP T (P c) S)
    have h1 : (Bad.card : ℝ) * z ^ (a * n + e) ≤ ∑ S ∈ (range M).powerset, (z ^ (a * v + g)) ^ cntP T (P c) S := by
      calc (Bad.card : ℝ) * z ^ (a * n + e) = ∑ S ∈ Bad, z ^ (a * n + e) := by simp
        _ ≤ ∑ S ∈ Bad, (z ^ (a * v + g)) ^ cntP T (P c) S := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [mem_filter] at hS
          rw [← pow_mul]
          exact pow_le_pow_right₀ hz1 hS.2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun S _ _ => by positivity)
    rw [hm] at h1
    have hq0 : 0 ≤ 1 + (z ^ (a * v + g) - 1) / 2 ^ T.card := by
      have : 1 ≤ z ^ (a * v + g) := one_le_pow₀ hz1
      have : 0 ≤ (z ^ (a * v + g) - 1) / 2 ^ T.card := by
        apply div_nonneg <;> [linarith; positivity]
      linarith
    have h2 : (1 + (z ^ (a * v + g) - 1) / 2 ^ T.card) ^ n ≤ (z ^ a) ^ n := pow_le_pow_left₀ hq0 hz n
    have h3 : (Bad.card : ℝ) * z ^ (a * n + e) ≤ 2 ^ M * (z ^ a) ^ n :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hzn : (0:ℝ) < z ^ e := by positivity
    rw [le_div_iff₀ hzn]
    have : z ^ (a * n + e) = (z ^ a) ^ n * z ^ e := by rw [pow_add, pow_mul]
    rw [this] at h3
    have hpos : (0:ℝ) < (z ^ a) ^ n := by positivity
    nlinarith
  calc ((((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ)
      ≤ ((((range D).biUnion (fun c => (range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ c ∈ range D, ((range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ c ∈ range D, ((((range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ c ∈ range D, (2 ^ M / z ^ e : ℝ) := Finset.sum_le_sum hclass
    _ = _ := by simp


noncomputable def rho (x : ℝ) (v : ℕ) : ℝ := (1 + x) / x ^ ((v : ℝ)⁻¹)

lemma rho_pow (x : ℝ) (v : ℕ) (hx : 0 < x) (hv : 1 ≤ v) : (rho x v) ^ v = (1 + x) ^ v / x := by
  unfold rho
  rw [div_pow, Real.rpow_inv_natCast_pow hx.le (by omega)]

lemma rho_lt (x : ℝ) (v : ℕ) (hx : 0 < x) (hv : 1 ≤ v) (c : ℝ) (hc : 0 < c)
    (h : (1 + x) ^ v < c ^ v * x) : rho x v < c := by
  have h1 : (rho x v) ^ v < c ^ v := by
    rw [rho_pow x v hx hv, div_lt_iff₀ hx]; exact h
  have h0 : 0 ≤ rho x v := by unfold rho; positivity
  exact lt_of_pow_lt_pow_left₀ v hc.le h1

lemma small_count (M v : ℕ) (hv : 1 ≤ v) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) ≤ (rho x v) ^ M := by
  have hsum : ∑ A ∈ (range M).powerset, x ^ A.card = (1 + x) ^ M := by
    have := Finset.sum_pow_mul_eq_add_pow x 1 (range M)
    simpa [add_comm] using this
  have h1 : (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) * x ^ ((M : ℝ) / v) ≤
      (1 + x) ^ M := by
    calc (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) * x ^ ((M : ℝ) / v)
        = ∑ A ∈ (range M).powerset.filter (fun A => v * A.card ≤ M), x ^ ((M : ℝ) / v) := by simp
      _ ≤ ∑ A ∈ (range M).powerset.filter (fun A => v * A.card ≤ M), x ^ A.card := by
        refine Finset.sum_le_sum (fun A hA => ?_)
        rw [mem_filter] at hA
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
        have hv' : (0:ℝ) < v := by exact_mod_cast hv
        rw [le_div_iff₀ hv']
        have : ((v * A.card : ℕ) : ℝ) ≤ M := by exact_mod_cast hA.2
        push_cast at this; linarith [mul_comm (A.card : ℝ) (v : ℝ)]
      _ ≤ ∑ A ∈ (range M).powerset, x ^ A.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := hsum
  have hpos : 0 < x ^ ((M : ℝ) / v) := Real.rpow_pos_of_pos hx0 _
  have : (rho x v) ^ M = (1 + x) ^ M / x ^ ((M : ℝ) / v) := by
    unfold rho
    rw [div_pow, ← Real.rpow_natCast (x ^ ((v : ℝ)⁻¹)), ← Real.rpow_mul hx0.le]
    congr 2
    rw [div_eq_inv_mul]
  rw [this, le_div_iff₀ hpos]
  exact h1


def BadS (M k v : ℕ) : Finset (Finset ℕ) :=
  (range M).powerset.filter (fun S => ∃ T ∈ powersetCard k (range M), M ≤ v * Nc T M S)

lemma bad_card (M k v a g : ℕ) (z : ℝ) (hz1 : 1 ≤ z) (hv : 1 ≤ v) (hg : 1 ≤ g)
    (hz : 1 + (z ^ (a * v + g) - 1) / 2 ^ k ≤ z ^ a) :
    ((BadS M k v).card : ℝ) ≤
      (M.choose k : ℝ) * (((k * k + 1 : ℕ) : ℝ) * (2 ^ M / z ^ (g * M / (v * (k * k + 1))))) := by
  have hsub : BadS M k v ⊆ (powersetCard k (range M)).biUnion
      (fun T => (range M).powerset.filter (fun S => M ≤ v * Nc T M S)) := by
    intro S hS
    simp only [BadS, mem_filter] at hS
    obtain ⟨h1, T, hT, hM⟩ := hS
    simp only [mem_biUnion, mem_filter]
    exact ⟨T, hT, h1, hM⟩
  calc ((BadS M k v).card : ℝ)
      ≤ (((powersetCard k (range M)).biUnion
      (fun T => (range M).powerset.filter (fun S => M ≤ v * Nc T M S))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ T ∈ powersetCard k (range M),
      ((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ T ∈ powersetCard k (range M),
      ((((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ T ∈ powersetCard k (range M),
      (((k * k + 1 : ℕ) : ℝ) * (2 ^ M / z ^ (g * M / (v * (k * k + 1))))) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        have hTk : T.card = k := (mem_powersetCard.1 hT).2
        have := chernoff T M a v g z hz1 hv hg (by rw [hTk]; exact hz)
        rw [hTk] at this
        exact this
    _ = _ := by
        rw [Finset.sum_const, card_powersetCard, card_range]; simp

def IsSum (S : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, 0 ∈ A ∧ 0 ∈ B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧ S = Finset.image₂ (· + ·) A B

lemma sub_of_sum {S A B : Finset ℕ} (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hS : S = Finset.image₂ (· + ·) A B) : A ⊆ S ∧ B ⊆ S := by
  subst hS
  constructor
  · intro a ha
    have := Finset.mem_image₂_of_mem (f := (· + ·)) ha h0B
    simpa using this
  · intro b hb
    have := Finset.mem_image₂_of_mem (f := (· + ·)) h0A hb
    simpa using this

lemma sizes {S A B : Finset ℕ} {M k v : ℕ} (hS : S ∈ (range M).powerset) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hSum : S = Finset.image₂ (· + ·) A B) (hA : k ≤ A.card) (hnb : S ∉ BadS M k v) :
    v * B.card < M := by
  obtain ⟨hAS, hBS⟩ := sub_of_sum h0A h0B hSum
  have hSr : S ⊆ range M := mem_powerset.1 hS
  obtain ⟨T, hTA, hTk⟩ := Finset.exists_subset_card_eq hA
  have hT : T ∈ powersetCard k (range M) :=
    mem_powersetCard.2 ⟨(hTA.trans hAS).trans hSr, hTk⟩
  have hlt : ¬ M ≤ v * Nc T M S := by
    intro h; exact hnb (by simp only [BadS, mem_filter]; exact ⟨hS, T, hT, h⟩)
  have hB : B.card ≤ Nc T M S := by
    unfold Nc
    apply Finset.card_le_card
    intro b hb
    rw [mem_filter]
    refine ⟨mem_range.2 ?_, ?_⟩
    · exact mem_range.1 (hSr (hBS hb))
    · intro y hy
      simp only [blk, mem_image] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rw [hSum]
      have := Finset.mem_image₂_of_mem (f := (· + ·)) (hTA ht) hb
      rw [add_comm]; exact this
  have : v * B.card ≤ v * Nc T M S := Nat.mul_le_mul_left _ hB
  omega


lemma small3_card (M : ℕ) (hM : 1 ≤ M) :
    ((range M).powerset.filter (fun A => A.card ≤ 3)).card ≤ 4 * M ^ 3 := by
  have hsub : (range M).powerset.filter (fun A => A.card ≤ 3) ⊆
      (range 4).biUnion (fun i => powersetCard i (range M)) := by
    intro A hA
    rw [mem_filter, mem_powerset] at hA
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨A.card, by omega, hA.1, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp only [card_powersetCard, card_range, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : M.choose 0 = 1 := by simp
  have h1 : M.choose 1 ≤ M ^ 3 := (Nat.choose_le_pow M 1).trans (by
    calc M ^ 1 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega))
  have h2 : M.choose 2 ≤ M ^ 3 := (Nat.choose_le_pow M 2).trans (Nat.pow_le_pow_right hM (by omega))
  have h3 : M.choose 3 ≤ M ^ 3 := Nat.choose_le_pow M 3
  have h4 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  omega

open Classical in
noncomputable def SumSets (M : ℕ) : Finset (Finset ℕ) := (range M).powerset.filter IsSum

lemma sumsets_card (M : ℕ) (hM : 1 ≤ M) :
    ((SumSets M).card : ℝ) ≤ ((BadS M 2 3).card : ℝ) + ((BadS M 4 12).card : ℝ) +
      8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M + ((rho (1 / 11) 12) ^ M) ^ 2 := by
  set X1 := (range M).powerset.filter (fun A => A.card ≤ 3) with hX1
  set Y1 := (range M).powerset.filter (fun A => 3 * A.card ≤ M) with hY1
  set Y2 := (range M).powerset.filter (fun A => 12 * A.card ≤ M) with hY2
  set Pp : Finset (Finset ℕ × Finset ℕ) := X1 ×ˢ Y1 ∪ Y1 ×ˢ X1 ∪ Y2 ×ˢ Y2 with hPp
  have hsub : SumSets M ⊆ (BadS M 2 3 ∪ BadS M 4 12) ∪
      Pp.image (fun p => Finset.image₂ (· + ·) p.1 p.2) := by
    intro S hS
    classical
    simp only [SumSets, mem_filter] at hS
    obtain ⟨hS1, A, B, h0A, h0B, hA, hB, hSum⟩ := hS
    by_cases hb1 : S ∈ BadS M 2 3
    · simp [hb1]
    by_cases hb2 : S ∈ BadS M 4 12
    · simp [hb2]
    rw [mem_union, mem_union]
    right
    obtain ⟨hAS, hBS⟩ := sub_of_sum h0A h0B hSum
    have hSr : S ⊆ range M := mem_powerset.1 hS1
    have hSum' : S = Finset.image₂ (· + ·) B A := by
      rw [hSum]; exact Finset.image₂_comm (fun a b => add_comm a b)
    have hAm : A ∈ (range M).powerset := mem_powerset.2 (hAS.trans hSr)
    have hBm : B ∈ (range M).powerset := mem_powerset.2 (hBS.trans hSr)
    rw [mem_image]
    refine ⟨(A, B), ?_, hSum.symm⟩
    rw [hPp]
    by_cases hA3 : A.card ≤ 3
    · have := sizes hS1 h0A h0B hSum hA hb1
      simp only [mem_union, mem_product, hX1, hY1, mem_filter]
      exact Or.inl (Or.inl ⟨⟨hAm, hA3⟩, hBm, by omega⟩)
    · by_cases hB3 : B.card ≤ 3
      · have := sizes hS1 h0B h0A hSum' hB hb1
        simp only [mem_union, mem_product, hX1, hY1, mem_filter]
        exact Or.inl (Or.inr ⟨⟨hAm, by omega⟩, hBm, hB3⟩)
      · have h1 := sizes hS1 h0A h0B hSum (by omega) hb2
        have h2 := sizes hS1 h0B h0A hSum' (by omega) hb2
        simp only [mem_union, mem_product, hY2, mem_filter]
        exact Or.inr ⟨⟨hAm, by omega⟩, hBm, by omega⟩
  have hc : (SumSets M).card ≤ (BadS M 2 3).card + (BadS M 4 12).card +
      (X1.card * Y1.card + Y1.card * X1.card + Y2.card * Y2.card) := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add (Finset.card_union_le _ _) ?_
    refine Finset.card_image_le.trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) ?_
    · rw [Finset.card_product, Finset.card_product]
    · rw [Finset.card_product]
  have hX : (X1.card : ℝ) ≤ 4 * (M : ℝ) ^ 3 := by exact_mod_cast small3_card M hM
  have hY1' : (Y1.card : ℝ) ≤ (rho (1 / 2) 3) ^ M :=
    small_count M 3 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  have hY2' : (Y2.card : ℝ) ≤ (rho (1 / 11) 12) ^ M :=
    small_count M 12 (by norm_num) (1 / 11) (by norm_num) (by norm_num)
  have hc' : ((SumSets M).card : ℝ) ≤ ((BadS M 2 3).card : ℝ) + ((BadS M 4 12).card : ℝ) +
      ((X1.card : ℝ) * Y1.card + Y1.card * X1.card + Y2.card * Y2.card) := by
    exact_mod_cast hc
  have e1 : (X1.card : ℝ) * Y1.card ≤ 4 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M :=
    mul_le_mul hX hY1' (by positivity) (by positivity)
  have e2 : (Y1.card : ℝ) * X1.card ≤ 4 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M := by
    rw [mul_comm]; exact e1
  have e3 : (Y2.card : ℝ) * Y2.card ≤ ((rho (1 / 11) 12) ^ M) ^ 2 := by
    rw [sq]; exact mul_le_mul hY2' hY2' (by positivity) (by unfold rho; positivity)
  linarith


open Filter Topology in
lemma tail_tendsto (k L : ℕ) (hL : 1 ≤ L) (z : ℝ) (hz : 1 < z) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ k * C / z ^ (M / L)) atTop (𝓝 0) := by
  set r : ℝ := z ^ ((L : ℝ)⁻¹) with hr
  have hr1 : 1 < r := Real.one_lt_rpow hz (by positivity)
  have hrL : r ^ L = z := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hz0 : 0 < z := by linarith
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr1).mul_const (C * z)
  rw [zero_mul] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with M
    positivity
  · filter_upwards with M
    have h1 : r ^ M ≤ r ^ (L * (M / L + 1)) :=
      pow_le_pow_right₀ hr1.le (by have := Nat.lt_mul_div_succ M hL; omega)
    have h2 : r ^ (L * (M / L + 1)) = z ^ (M / L) * z := by
      rw [pow_mul, hrL, pow_succ]
    rw [h2] at h1
    have hzp : (0:ℝ) < z ^ (M / L) := by positivity
    have hrp : (0:ℝ) < r ^ M := by positivity
    rw [div_le_iff₀ hzp]
    calc (M : ℝ) ^ k * C = (M:ℝ) ^ k / r ^ M * C * r ^ M := by field_simp
      _ ≤ (M:ℝ) ^ k / r ^ M * C * (z ^ (M / L) * z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring


lemma rho1_lt : rho (1 / 2) 3 < 19 / 10 :=
  rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)

lemma rho2_lt : rho (1 / 11) 12 < 7 / 5 :=
  rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)

open Filter Topology in
lemma sumsets_small :
    Tendsto (fun M : ℕ => ((SumSets M).card : ℝ) / 2 ^ M) atTop (𝓝 0) := by
  set z : ℝ := 101 / 100 with hz
  have hz1 : 1 < z := by rw [hz]; norm_num
  have hc1 : 1 + (z ^ (2 * 3 + 1) - 1) / 2 ^ 2 ≤ z ^ 2 := by rw [hz]; norm_num
  have hc2 : 1 + (z ^ (1 * 12 + 1) - 1) / 2 ^ 4 ≤ z ^ 1 := by rw [hz]; norm_num
  have hT1 := tail_tendsto 2 15 (by norm_num) z hz1 5 (by norm_num)
  have hT2 := tail_tendsto 4 204 (by norm_num) z hz1 17 (by norm_num)
  have hT3 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := (19 / 20 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul 8
  have hT4 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (49 / 50 : ℝ)) (by norm_num) (by norm_num)
  have hsum := ((hT1.add hT2).add hT3).add hT4
  have hsum' : Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * 5 / z ^ (M / 15) + (M : ℝ) ^ 4 * 17 / z ^ (M / 204)
      + 8 * ((M : ℝ) ^ 3 * (19 / 20) ^ M) + (49 / 50) ^ M) atTop (𝓝 0) := by
    simpa using hsum
  refine squeeze_zero' ?_ ?_ hsum'
  · filter_upwards with M; positivity
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have h2 : (0:ℝ) < 2 ^ M := by positivity
    have hs := sumsets_card M hM
    have b1 := bad_card M 2 3 2 1 z hz1.le (by norm_num) (by norm_num) hc1
    have b2 := bad_card M 4 12 1 1 z hz1.le (by norm_num) (by norm_num) hc2
    have e1 : 1 * M / (3 * (2 * 2 + 1)) = M / 15 := by omega
    have e2 : 1 * M / (12 * (4 * 4 + 1)) = M / 204 := by omega
    rw [e1] at b1
    rw [e2] at b2
    have hch1 : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow M 2
    have hch2 : (M.choose 4 : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow M 4
    have hzp1 : (0:ℝ) < z ^ (M / 15) := by positivity
    have hzp2 : (0:ℝ) < z ^ (M / 204) := by positivity
    have f1 : ((BadS M 2 3).card : ℝ) ≤ ((M : ℝ) ^ 2 * 5 / z ^ (M / 15)) * 2 ^ M := by
      refine b1.trans ?_
      push_cast
      have : (M.choose 2 : ℝ) * (5 * (2 ^ M / z ^ (M / 15))) =
          (M.choose 2 : ℝ) * 5 / z ^ (M / 15) * 2 ^ M := by
        field_simp
      rw [this]
      gcongr
    have f2 : ((BadS M 4 12).card : ℝ) ≤ ((M : ℝ) ^ 4 * 17 / z ^ (M / 204)) * 2 ^ M := by
      refine b2.trans ?_
      push_cast
      have : (M.choose 4 : ℝ) * (17 * (2 ^ M / z ^ (M / 204))) =
          (M.choose 4 : ℝ) * 17 / z ^ (M / 204) * 2 ^ M := by
        field_simp
      rw [this]
      gcongr
    have f3 : 8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M ≤ 8 * ((M : ℝ) ^ 3 * (19 / 20) ^ M) * 2 ^ M := by
      have h0 : 0 ≤ rho (1 / 2) 3 := by unfold rho; positivity
      have : (rho (1 / 2) 3) ^ M ≤ (19 / 10) ^ M := pow_le_pow_left₀ h0 rho1_lt.le M
      have h19 : ((19:ℝ) / 10) ^ M = (19 / 20) ^ M * 2 ^ M := by rw [← mul_pow]; norm_num
      rw [h19] at this
      calc 8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M ≤ 8 * (M : ℝ) ^ 3 * ((19 / 20) ^ M * 2 ^ M) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have f4 : ((rho (1 / 11) 12) ^ M) ^ 2 ≤ (49 / 50) ^ M * 2 ^ M := by
      have h0 : 0 ≤ rho (1 / 11) 12 := by unfold rho; positivity
      have h1 : (rho (1 / 11) 12) ^ 2 ≤ (7 / 5) ^ 2 := pow_le_pow_left₀ h0 rho2_lt.le 2
      have h2' : ((rho (1 / 11) 12) ^ 2) ^ M ≤ ((7 / 5 : ℝ) ^ 2) ^ M := pow_le_pow_left₀ (by positivity) h1 M
      have : ((rho (1 / 11) 12) ^ M) ^ 2 = ((rho (1 / 11) 12) ^ 2) ^ M := by ring
      rw [this]
      refine h2'.trans (le_of_eq ?_)
      rw [← mul_pow]; norm_num
    rw [div_le_iff₀ h2]
    nlinarith [hs, f1, f2, f3, f4]


open OMA.S_oeis_a342678

def supp (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

lemma mem_supp {n k : ℕ} : k ∈ supp n ↔ n.testBit k = true := by
  simp [supp]

lemma supp_inj {m n : ℕ} (h : supp m = supp n) : m = n := by
  have h1 : ∑ i ∈ supp m, 2 ^ i = m := Finset.sum_toFinset_bitIndices_two_pow m
  have h2 : ∑ i ∈ supp n, 2 ^ i = n := Finset.sum_toFinset_bitIndices_two_pow n
  rw [← h1, ← h2, h]

lemma supp_sub_range {n M : ℕ} (h : n < 2 ^ M) : supp n ⊆ range M := by
  intro k hk
  have h1 : 2 ^ k ≤ n := Nat.ge_two_pow_of_testBit (mem_supp.1 hk)
  have : 2 ^ k < 2 ^ M := lt_of_le_of_lt h1 h
  exact mem_range.2 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this)

open Classical in
noncomputable def Fs (r s : ℕ) : Finset ℕ :=
  (range (Nat.log2 r + Nat.log2 s + 2)).filter
    (fun k : ℕ => ∃ i ∈ range (k + 1), ∃ j ∈ range (k + 1), i + j = k ∧ r.testBit i = true ∧ s.testBit j = true)

lemma lunarMul_eq (r s : ℕ) : lunarMul r s = ∑ k ∈ Fs r s, 2 ^ k := by
  classical
  unfold lunarMul Fs
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : ∃ i ∈ range (k + 1), ∃ j ∈ range (k + 1), i + j = k ∧ r.testBit i = true ∧ s.testBit j = true
  · simp only [h, if_true]
  · simp only [h, if_false]

lemma mem_Fs {r s k : ℕ} : k ∈ Fs r s ↔ k < Nat.log2 r + Nat.log2 s + 2 ∧
    ∃ i ∈ range (k + 1), ∃ j ∈ range (k + 1), i + j = k ∧ r.testBit i = true ∧ s.testBit j = true := by
  classical
  unfold Fs
  simp only [mem_filter, mem_range]

lemma supp_lunarMul (r s k : ℕ) :
    k ∈ supp (lunarMul r s) ↔ ∃ i j, i + j = k ∧ i ∈ supp r ∧ j ∈ supp s := by
  have hs : supp (lunarMul r s) = Fs r s := by
    rw [lunarMul_eq]
    exact toFinset_bitIndices_sum_two_pow _
  rw [hs, mem_Fs]
  simp only [mem_range, mem_supp]
  constructor
  · rintro ⟨_, i, _, j, _, hij, hi, hj⟩
    exact ⟨i, j, hij, hi, hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    have hr : r ≠ 0 := by
      rintro rfl; simp at hi
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at hj
    have h1 : i ≤ Nat.log2 r := (Nat.le_log2 hr).2 (Nat.ge_two_pow_of_testBit hi)
    have h2 : j ≤ Nat.log2 s := (Nat.le_log2 hs0).2 (Nat.ge_two_pow_of_testBit hj)
    exact ⟨by omega, i, by omega, j, by omega, hij, hi, hj⟩

lemma lunarMul_two (x : ℕ) : lunarMul 2 x = 2 * x := by
  apply supp_inj
  ext k
  rw [supp_lunarMul]
  have h2 : supp 2 = {1} := by
    unfold supp
    have h : Nat.bitIndices 2 = [1] := by simpa using Nat.bitIndices_two_pow 1
    rw [h]; rfl
  have h3 : k ∈ supp (2 * x) ↔ ∃ j ∈ supp x, j + 1 = k := by
    simp [supp, Nat.bitIndices_two_mul, List.mem_map]
  rw [h3, h2]
  simp only [mem_singleton]
  constructor
  · rintro ⟨i, j, hij, rfl, hj⟩
    exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨1, j, by omega, rfl, hj⟩

lemma not_prime_even (n : ℕ) (h2 : n % 2 = 0) (h4 : 4 ≤ n) : ¬ IsLunarPrime n := by
  rintro ⟨_, h⟩
  have := h 2 (mem_range.2 (by omega)) (n / 2) (mem_range.2 (by omega))
    (by rw [lunarMul_two]; omega)
  omega

lemma isSum_of_composite {n r s : ℕ} (hn : n % 2 = 1) (h : lunarMul r s = n) (hr : r ≠ 1) (hs : s ≠ 1) :
    IsSum (supp n) := by
  have h0 : 0 ∈ supp n := by rw [mem_supp]; simp [hn]
  rw [← h, supp_lunarMul] at h0
  obtain ⟨i, j, hij, hi, hj⟩ := h0
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst hi0; subst hj0
  have key : ∀ t : ℕ, t ≠ 1 → 0 ∈ supp t → 2 ≤ (supp t).card := by
    intro t ht h0t
    by_contra hlt
    have hc : (supp t).card = 1 := by
      have := Finset.card_pos.2 ⟨0, h0t⟩; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    have : a = 0 := by
      have := h0t; rw [ha] at this; exact (Finset.mem_singleton.1 this).symm
    subst this
    apply ht
    have h1 : ∑ i ∈ supp t, 2 ^ i = t := Finset.sum_toFinset_bitIndices_two_pow t
    rw [ha] at h1; simpa using h1.symm
  refine ⟨supp r, supp s, hi, hj, key r hr hi, key s hs hj, ?_⟩
  rw [← h]
  ext k
  rw [supp_lunarMul, Finset.mem_image₂]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩; exact ⟨i, hi, j, hj, hij⟩
  · rintro ⟨i, hi, j, hj, hij⟩; exact ⟨i, j, hij, hi, hj⟩


lemma count_odd (n : ℕ) : ((range n).filter (fun m => m % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : n % 2 = 1
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [if_neg h, ih]; omega

lemma a_upper (N : ℕ) : (a N : ℝ) ≤ (N : ℝ) / 2 + 3 := by
  have hsub : (range (N + 1)).filter IsLunarPrime ⊆
      insert 0 (insert 2 ((range (N + 1)).filter (fun m => m % 2 = 1))) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    simp only [mem_insert, mem_filter, mem_range]
    by_contra hcon
    push_neg at hcon
    have h2 : n % 2 = 0 := by omega
    exact not_prime_even n h2 (by omega) hn.2
  have h1 : a N ≤ 2 + (N + 1) / 2 := by
    unfold a
    calc _ ≤ (insert 0 (insert 2 ((range (N + 1)).filter (fun m => m % 2 = 1)))).card :=
          Finset.card_le_card hsub
      _ ≤ 2 + (N + 1) / 2 := by
          have c1 := Finset.card_insert_le 0 (insert 2 ((range (N + 1)).filter (fun m => m % 2 = 1)))
          have c2 := Finset.card_insert_le 2 ((range (N + 1)).filter (fun m => m % 2 = 1))
          have c3 := count_odd (N + 1)
          omega
  have h2 : (a N : ℝ) ≤ 2 + ((N + 1) / 2 : ℕ) := by exact_mod_cast h1
  have h3 : (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / 2 := by
    have : 2 * ((N + 1) / 2) ≤ N + 1 := Nat.mul_div_le _ _
    have : (2 : ℝ) * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast this
    linarith
  linarith

lemma a_lower (N M : ℕ) (hN : N < 2 ^ M) :
    (N : ℝ) / 2 - 3 / 2 - ((SumSets M).card : ℝ) ≤ (a N : ℝ) := by
  set O := (range (N + 1)).filter (fun m => m % 2 = 1) with hO
  set Comp := O.filter (fun n => n ≠ 1 ∧ ¬ IsLunarPrime n) with hComp
  have hsub : O \ (insert 1 Comp) ⊆ (range (N + 1)).filter IsLunarPrime := by
    intro n hn
    rw [mem_sdiff] at hn
    obtain ⟨hnO, hnX⟩ := hn
    rw [mem_filter]
    refine ⟨(mem_filter.1 hnO).1, ?_⟩
    by_contra hnp
    apply hnX
    rw [mem_insert]
    by_cases h1 : n = 1
    · exact Or.inl h1
    · right
      rw [hComp, mem_filter]
      exact ⟨hnO, h1, hnp⟩
  have hinj : Comp.card ≤ (SumSets M).card := by
    apply Finset.card_le_card_of_injOn supp
    · intro n hn
      rw [hComp, hO] at hn
      simp only [mem_coe, mem_filter, mem_range] at hn
      obtain ⟨⟨hnN, hodd⟩, hn1, hnp⟩ := hn
      have hcomp : ∃ r s, lunarMul r s = n ∧ r ≠ 1 ∧ s ≠ 1 := by
        by_contra hcon
        apply hnp
        refine ⟨hn1, fun r _ s _ hrs => ?_⟩
        by_contra hh
        push_neg at hh
        exact hcon ⟨r, s, hrs, hh.1, hh.2⟩
      obtain ⟨r, s, hrs, hr, hs⟩ := hcomp
      simp only [SumSets, mem_coe, mem_filter, mem_powerset]
      exact ⟨supp_sub_range (by omega), isSum_of_composite hodd hrs hr hs⟩
    · intro m _ n _ h
      exact supp_inj h
  have h1 : O.card ≤ (O \ (insert 1 Comp)).card + (insert 1 Comp).card := by
    have := Finset.card_le_card_sdiff_add_card (s := O) (t := insert 1 Comp)
    exact this
  have h2 : (insert 1 Comp).card ≤ Comp.card + 1 := Finset.card_insert_le _ _
  have h3 : (O \ (insert 1 Comp)).card ≤ a N := Finset.card_le_card hsub
  have h4 : O.card = (N + 1) / 2 := by rw [hO, count_odd]
  have h5 : (N + 1) / 2 ≤ a N + Comp.card + 1 := by omega
  have h6 : ((N + 1) / 2 : ℕ) ≤ a N + (SumSets M).card + 1 := by omega
  have h7 : (((N + 1) / 2 : ℕ) : ℝ) ≤ (a N : ℝ) + ((SumSets M).card : ℝ) + 1 := by exact_mod_cast h6
  have h8 : (N : ℝ) / 2 - 1 / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
    have : N + 1 ≤ 2 * ((N + 1) / 2) + 1 := by omega
    have : (N : ℝ) + 1 ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  linarith

end LM

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a342678.main := by
  show Tendsto (fun n : ℕ => (OMA.S_oeis_a342678.a n : ℝ) / n) atTop (𝓝 (1 / 2))
  have hg : Tendsto (fun N : ℕ => Nat.log 2 N + 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 (fun b => ⟨2 ^ b, fun N hN => ?_⟩)
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN
    omega
  have hε := LM.sumsets_small.comp hg
  have h1 : Tendsto (fun N : ℕ => (3 / 2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun N : ℕ => (3 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlow : Tendsto (fun N : ℕ => 1 / 2 - (3 / 2 : ℝ) / N -
      2 * (((LM.SumSets (Nat.log 2 N + 1)).card : ℝ) / 2 ^ (Nat.log 2 N + 1))) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1 |>.sub (hε.const_mul 2)
    simpa using this
  have hup : Tendsto (fun N : ℕ => 1 / 2 + (3 : ℝ) / N) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set M := Nat.log 2 N + 1 with hM
    have hlt : N < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) N
    have hle : 2 ^ M ≤ 2 * N := by
      have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      rw [hM, pow_succ]; omega
    have hlo := LM.a_lower N M hlt
    have hleR : (2 : ℝ) ^ M ≤ 2 * N := by exact_mod_cast hle
    have hSS : ((LM.SumSets M).card : ℝ) ≤ 2 * (((LM.SumSets M).card : ℝ) / 2 ^ M) * N := by
      have h2M : (0 : ℝ) < 2 ^ M := by positivity
      have hc : (0 : ℝ) ≤ ((LM.SumSets M).card : ℝ) := by positivity
      calc ((LM.SumSets M).card : ℝ) = (((LM.SumSets M).card : ℝ) / 2 ^ M) * 2 ^ M := by
            field_simp
        _ ≤ (((LM.SumSets M).card : ℝ) / 2 ^ M) * (2 * N) :=
            mul_le_mul_of_nonneg_left hleR (by positivity)
        _ = _ := by ring
    rw [le_div_iff₀ hNr]
    have : (1 / 2 - (3 / 2 : ℝ) / N - 2 * (((LM.SumSets M).card : ℝ) / 2 ^ M)) * N =
        N / 2 - 3 / 2 - 2 * (((LM.SumSets M).card : ℝ) / 2 ^ M) * N := by
      field_simp
    rw [this]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNr]
    have := LM.a_upper N
    have e : (1 / 2 + (3 : ℝ) / N) * N = N / 2 + 3 := by field_simp
    rw [e]; exact this
