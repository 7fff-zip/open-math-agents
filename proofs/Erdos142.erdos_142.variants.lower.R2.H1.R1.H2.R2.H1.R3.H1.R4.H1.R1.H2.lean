import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R4.H1.R1.H2: hypothesis H2 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R4.H1.R1
-- Credit: @cristian-frunze
--
-- Statement: there is a0 such that for a0 <= a <= n/4 some cardinality b <= a works for every z <= 3a: a set V of
-- b integers in the window [2L+1, 3L] (L = n/4) without four-term progressions whose number of three-term
-- progressions is exactly z.
--
-- Proof. Write tri V for the ordered pairs of V whose midpoint is in V, so card (tri V) = card V + 2 * (number of
-- three-term progressions of V) (count_link).
-- 1. Digit set D1 = {0,2,4,8,14,15,16,18,19,21,22,23,28,30,32,36}: 16 points, no four-term progression, 82 midpoint
--    pairs, largest element 36. For A in [0, N) the set A + 2N * D1 lies in [0, 73N), has 16 card A points and
--    82 card (tri A) midpoint pairs, because digits do not carry (product_step). Starting from {0,1,2} this gives
--    gadgets P_k in [0, 3 * 73^k) with 3 * 16^k points and 5 * 82^k midpoint pairs (gadget).
-- 2. Two sets inside [0, S), the second moved to [2S, 3S), have no common progression, so cards and midpoint pairs
--    add (combine); nesting gives q <= 2^j separated copies of a set inside [0, 3^j S) (copies).
-- 3. Greedy division: with c_k the number of progressions of P_k (5 * 82^k = 3 * 16^k + 2 c_k), every r < c_k is the
--    exact count of a set inside [0, 3^10 * 73^k) with at most 36 * 16^k points (asm_remainder: at most 180 copies
--    of P_(k-1) and the remainder, by induction).
-- 4. For 82^k <= a < 82^(k+1) and z <= 3a: z = q c_k + r with q <= 245; the q copies of P_k and the set for r give
--    a set with exactly z progressions and at most 771 * 16^k points inside [0, 3^11 * 73^k). A block of separated
--    single points (copies of {0}, no progression) pads the cardinality to b = 2^(4k+10) inside [0, 3^10 * 81^k).
--    Everything lies in [0, 3^12 * 81^k), which is at most 82^k <= a as soon as k >= 81 * 3^12 (Bernoulli,
--    asm_bern). Shifting by 2L+1 puts the set into the window (asm_final).

namespace E142Tuner
open Finset

/-- Ordered pairs of `V` whose midpoint lies in `V` (the diagonal included). -/
abbrev tri (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter (fun p => ∃ r ∈ V, p.1 + p.2 = 2 * r)

/-- No four-term arithmetic progression with positive step. -/
abbrev NoAP4 (V : Finset ℕ) : Prop := ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ V

/-- A 16-element digit set without four-term progressions and with 33 three-term progressions. -/
abbrev D1 : Finset ℕ := {0, 2, 4, 8, 14, 15, 16, 18, 19, 21, 22, 23, 28, 30, 32, 36}

-- Counting: progressions against midpoint pairs


/-- The diagonal of `tri V` has `V.card` elements and the two off-diagonal halves have equal size. -/
theorem count_split (V : Finset ℕ) :
    (tri V).card = V.card + 2 * ((tri V).filter (fun p => p.1 < p.2)).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := tri V) (fun p => p.1 < p.2)
  have h2 := card_filter_add_card_filter_not
    (s := (tri V).filter (fun p => ¬ p.1 < p.2)) (fun p => p.1 = p.2)
  have hd : (((tri V).filter (fun p => ¬ p.1 < p.2)).filter (fun p => p.1 = p.2)).card
      = V.card := by
    symm
    apply card_nbij' (fun v => (v, v)) (fun p => p.1)
    · intro v hv
      simp only [mem_coe, tri, mem_filter, mem_product] at hv ⊢
      exact ⟨⟨⟨⟨hv, hv⟩, v, hv, by omega⟩, by omega⟩, trivial⟩
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product] at hp ⊢
      exact hp.1.1.1.1
    · intro v _
      rfl
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product] at hp
      exact Prod.ext rfl hp.2
  have hg : (((tri V).filter (fun p => ¬ p.1 < p.2)).filter (fun p => ¬ p.1 = p.2)).card
      = ((tri V).filter (fun p => p.1 < p.2)).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨⟨ha, hb⟩, r, hr, hs⟩, hlt⟩, hne⟩ := hp
      exact ⟨⟨⟨hb, ha⟩, r, hr, by omega⟩, by omega⟩
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨ha, hb⟩, r, hr, hs⟩, hlt⟩ := hp
      exact ⟨⟨⟨⟨hb, ha⟩, r, hr, by omega⟩, by omega⟩, by omega⟩
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      exact Prod.swap_swap p
  omega

/-- The map `(x, d) ↦ {x, x + d, x + 2 * d}` is injective on pairs with `1 ≤ d`. -/
theorem count_inj (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, 1 ≤ p.2) :
    Set.InjOn (fun p : ℕ × ℕ => ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ)) s := by
  rintro ⟨x, d⟩ hp ⟨y, e⟩ hq h
  have hd := hs _ hp
  have he := hs _ hq
  simp only at h hd he
  have h1 : y ∈ ({x, x + d, x + 2 * d} : Finset ℕ) := by rw [h]; simp
  have h2 : x ∈ ({y, y + e, y + 2 * e} : Finset ℕ) := by rw [← h]; simp
  have h3 : x + 2 * d ∈ ({y, y + e, y + 2 * e} : Finset ℕ) := by rw [← h]; simp
  have h4 : y + 2 * e ∈ ({x, x + d, x + 2 * d} : Finset ℕ) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
  have hxy : x = y := by omega
  have hde : d = e := by omega
  rw [hxy, hde]

theorem count_link (n : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 n) :
    2 * ((((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + 2 * p.2 ≤ n)).image
      (fun p => ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ))).filter (· ⊆ V)).card + V.card
      = (tri V).card := by
  classical
  rw [count_split V, filter_image, card_image_of_injOn]
  · have key : (((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + 2 * p.2 ≤ n)).filter
        (fun p => ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ) ⊆ V)).card
        = ((tri V).filter (fun p => p.1 < p.2)).card := by
      apply card_nbij' (fun p => (p.1, p.1 + 2 * p.2)) (fun p => (p.1, (p.2 - p.1) / 2))
      · intro p hp
        simp only [mem_coe, tri, mem_filter, mem_product, mem_Icc,
          insert_subset_iff, singleton_subset_iff] at hp ⊢
        obtain ⟨⟨⟨_, ⟨hd1, _⟩⟩, _⟩, h0, h1, h2⟩ := hp
        exact ⟨⟨⟨h0, h2⟩, p.1 + p.2, h1, by omega⟩, by omega⟩
      · intro p hp
        simp only [mem_coe, tri, mem_filter, mem_product, mem_Icc,
          insert_subset_iff, singleton_subset_iff] at hp ⊢
        obtain ⟨⟨⟨ha, hb⟩, r, hr, hs⟩, hlt⟩ := hp
        have ha' := mem_Icc.mp (hV ha)
        have hb' := mem_Icc.mp (hV hb)
        have hr' := mem_Icc.mp (hV hr)
        have e1 : p.1 + (p.2 - p.1) / 2 = r := by omega
        have e2 : p.1 + 2 * ((p.2 - p.1) / 2) = p.2 := by omega
        refine ⟨⟨⟨ha', by omega, by omega⟩, by omega⟩, ha, ?_, ?_⟩
        · rw [e1]; exact hr
        · rw [e2]; exact hb
      · intro p _
        simp only
        exact Prod.ext rfl (by simp only; omega)
      · intro p hp
        simp only [mem_coe, tri, mem_filter, mem_product] at hp
        obtain ⟨⟨_, r, _, hs⟩, hlt⟩ := hp
        exact Prod.ext rfl (by simp only; omega)
    omega
  · apply count_inj
    intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    omega

-- Shifts, separated blocks, copies


theorem shift_card (V : Finset ℕ) (c : ℕ) : (V.image (· + c)).card = V.card :=
  card_image_of_injective V (add_left_injective c)

lemma blocks_tri_image (V : Finset ℕ) (c : ℕ) :
    tri (V.image (· + c)) = (tri V).image (fun p : ℕ × ℕ => (p.1 + c, p.2 + c)) := by
  ext ⟨x, y⟩
  simp only [tri, mem_filter, mem_product, mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, r, ⟨s, hs, rfl⟩, h⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, s, hs, by omega⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, s, hs, h⟩, rfl, rfl⟩
    exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, s + c, ⟨s, hs, rfl⟩, by omega⟩

theorem shift_tri (V : Finset ℕ) (c : ℕ) : (tri (V.image (· + c))).card = (tri V).card := by
  rw [blocks_tri_image, card_image_of_injective]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem shift_noAP (V : Finset ℕ) (c : ℕ) (h : NoAP4 V) : NoAP4 (V.image (· + c)) := by
  rintro ⟨a, d, hd, hall⟩
  obtain ⟨v, -, hva⟩ := mem_image.mp (hall 0 (by norm_num))
  refine h ⟨a - c, d, hd, fun i hi => ?_⟩
  obtain ⟨w, hw, hwe⟩ := mem_image.mp (hall i hi)
  have e : a - c + i * d = w := by omega
  rw [e]
  exact hw

lemma blocks_key (S : ℕ) (U W : Finset ℕ) (hU : ∀ x ∈ U, x < S) (hW : ∀ x ∈ W, 2 * S ≤ x)
    (hW' : ∀ x ∈ W, x < 3 * S) (z : ℕ) (hz : z ∈ U ∨ z ∈ W) :
    (z ∈ U ∧ z < S) ∨ (z ∈ W ∧ 2 * S ≤ z ∧ z < 3 * S) := by
  rcases hz with hz | hz
  · exact Or.inl ⟨hz, hU z hz⟩
  · exact Or.inr ⟨hz, hW z hz, hW' z hz⟩

lemma blocks_disj (S : ℕ) (U W : Finset ℕ) (hU : ∀ x ∈ U, x < S) (hW : ∀ x ∈ W, 2 * S ≤ x) :
    Disjoint U W := by
  rw [disjoint_left]
  intro a ha hb
  have := hU a ha
  have := hW a hb
  omega

lemma blocks_tri_disj (S : ℕ) (U W : Finset ℕ) (hU : ∀ x ∈ U, x < S) (hW : ∀ x ∈ W, 2 * S ≤ x) :
    Disjoint (tri U) (tri W) := by
  rw [disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  simp only [tri, mem_filter, mem_product] at h1 h2
  have := hU x h1.1.1
  have := hW x h2.1.1
  omega

lemma blocks_tri_union (S : ℕ) (U W : Finset ℕ) (hU : ∀ x ∈ U, x < S) (hW : ∀ x ∈ W, 2 * S ≤ x)
    (hW' : ∀ x ∈ W, x < 3 * S) : tri (U ∪ W) = tri U ∪ tri W := by
  ext ⟨x, y⟩
  simp only [tri, mem_filter, mem_product, mem_union]
  constructor
  · rintro ⟨⟨hx, hy⟩, r, hr, hxy⟩
    rcases blocks_key S U W hU hW hW' x hx with ⟨hx, bx⟩ | ⟨hx, bx, bx'⟩ <;>
    rcases blocks_key S U W hU hW hW' y hy with ⟨hy, b_y⟩ | ⟨hy, b_y, b_y'⟩ <;>
    rcases blocks_key S U W hU hW hW' r hr with ⟨hr, br⟩ | ⟨hr, br, br'⟩ <;>
    first
    | exact Or.inl ⟨⟨hx, hy⟩, r, hr, hxy⟩
    | exact Or.inr ⟨⟨hx, hy⟩, r, hr, hxy⟩
    | (exfalso; omega)
  · rintro (⟨⟨hx, hy⟩, r, hr, hxy⟩ | ⟨⟨hx, hy⟩, r, hr, hxy⟩)
    · exact ⟨⟨Or.inl hx, Or.inl hy⟩, r, Or.inl hr, hxy⟩
    · exact ⟨⟨Or.inr hx, Or.inr hy⟩, r, Or.inr hr, hxy⟩

lemma blocks_noAP_union (S : ℕ) (U W : Finset ℕ) (hU : ∀ x ∈ U, x < S) (hW : ∀ x ∈ W, 2 * S ≤ x)
    (hW' : ∀ x ∈ W, x < 3 * S) (fU : NoAP4 U) (fW : NoAP4 W) : NoAP4 (U ∪ W) := by
  rintro ⟨a, d, hd, h⟩
  have key := fun i (hi : i < 4) => blocks_key S U W hU hW hW' _ (mem_union.mp (h i hi))
  by_cases hA : a + 3 * d < S
  · refine fU ⟨a, d, hd, fun i hi => ?_⟩
    rcases key i hi with ⟨hm, -⟩ | ⟨-, hb, -⟩
    · exact hm
    · exfalso
      interval_cases i <;> omega
  · by_cases hB : 2 * S ≤ a
    · refine fW ⟨a, d, hd, fun i hi => ?_⟩
      rcases key i hi with ⟨-, hb⟩ | ⟨hm, -, -⟩
      · exfalso
        omega
      · exact hm
    · exfalso
      have h0 := key 0 (by norm_num)
      have h1 := key 1 (by norm_num)
      have h2 := key 2 (by norm_num)
      have h3 := key 3 (by norm_num)
      rcases h0 with ⟨-, b0⟩ | ⟨-, b0, b0'⟩ <;>
      rcases h1 with ⟨-, b1⟩ | ⟨-, b1, b1'⟩ <;>
      rcases h2 with ⟨-, b2⟩ | ⟨-, b2, b2'⟩ <;>
      rcases h3 with ⟨-, b3⟩ | ⟨-, b3, b3'⟩ <;>
      omega

/-- Two sets inside `[0, S)`; the second is moved to `[2S, 3S)`. No progression mixes the two parts. -/
theorem combine (S : ℕ) (U W : Finset ℕ) (hU : U ⊆ range S) (hW : W ⊆ range S)
    (fU : NoAP4 U) (fW : NoAP4 W) :
    ∃ V : Finset ℕ, V ⊆ range (3 * S) ∧ NoAP4 V ∧ V.card = U.card + W.card ∧
      (tri V).card = (tri U).card + (tri W).card := by
  have bU : ∀ x ∈ U, x < S := fun x hx => mem_range.mp (hU hx)
  have bW : ∀ x ∈ W.image (· + 2 * S), 2 * S ≤ x := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := mem_image.mp hx
    omega
  have bW' : ∀ x ∈ W.image (· + 2 * S), x < 3 * S := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hW hw)
    omega
  refine ⟨U ∪ W.image (· + 2 * S), ?_,
    blocks_noAP_union S U _ bU bW bW' fU (shift_noAP W (2 * S) fW), ?_, ?_⟩
  · intro x hx
    rw [mem_range]
    rcases mem_union.mp hx with h | h
    · have := bU x h
      omega
    · exact bW' x h
  · rw [card_union_of_disjoint (blocks_disj S U _ bU bW), shift_card]
  · rw [blocks_tri_union S U _ bU bW bW', card_union_of_disjoint (blocks_tri_disj S U _ bU bW),
      shift_tri]

/-- `q ≤ 2 ^ j` separated copies of `A` (nested use of `combine`). -/
theorem copies (S : ℕ) (A : Finset ℕ) (hA : A ⊆ range S) (fA : NoAP4 A) (j q : ℕ) (hq : q ≤ 2 ^ j) :
    ∃ V : Finset ℕ, V ⊆ range (3 ^ j * S) ∧ NoAP4 V ∧ V.card = q * A.card ∧
      (tri V).card = q * (tri A).card := by
  induction j generalizing q with
  | zero =>
    rw [pow_zero] at hq
    interval_cases q
    · refine ⟨∅, empty_subset _, ?_, by simp, by simp [tri]⟩
      rintro ⟨a, d, -, h⟩
      simpa using h 0 (by norm_num)
    · refine ⟨A, by simpa using hA, fA, by simp, by simp⟩
  | succ j ih =>
    have m1 := min_le_left q (2 ^ j)
    have m2 := min_le_right q (2 ^ j)
    have hq' : q - min q (2 ^ j) ≤ 2 ^ j := by
      rw [pow_succ] at hq
      rcases le_total q (2 ^ j) with h | h
      · rw [min_eq_left h]
        omega
      · rw [min_eq_right h]
        omega
    obtain ⟨V1, h1, f1, c1, t1⟩ := ih (min q (2 ^ j)) m2
    obtain ⟨V2, h2, f2, c2, t2⟩ := ih (q - min q (2 ^ j)) hq'
    obtain ⟨V, hV, fV, cV, tV⟩ := combine (3 ^ j * S) V1 V2 h1 h2 f1 f2
    have e : min q (2 ^ j) + (q - min q (2 ^ j)) = q := by omega
    refine ⟨V, ?_, fV, ?_, ?_⟩
    · have e3 : 3 ^ (j + 1) * S = 3 * (3 ^ j * S) := by ring
      rw [e3]
      exact hV
    · rw [cV, c1, c2, ← add_mul, e]
    · rw [tV, t1, t2, ← add_mul, e]

-- The base-73 product step and the gadgets


/-! Facts about the digit set, checked by evaluation. -/

theorem product_D1_card : D1.card = 16 := by decide

theorem product_D1_tri : (tri D1).card = 82 := by decide

theorem product_D1_le : ∀ t ∈ D1, t ≤ 36 := by decide

theorem product_D1_noap :
    ∀ s ∈ D1, ∀ t ∈ D1, s < t → ¬ (2 * t - s ∈ D1 ∧ 3 * t - 2 * s ∈ D1) := by decide

theorem product_base_tri : (tri ({0, 1, 2} : Finset ℕ)).card = 5 := by decide

/-! Base-`M` digits. -/

theorem product_digit {M x t : ℕ} (hx : x < M) : (x + M * t) % M = x ∧ (x + M * t) / M = t := by
  have hM : 0 < M := by omega
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hx, zero_add]

theorem product_inj {M x x' t t' : ℕ} (hx : x < M) (hx' : x' < M)
    (h : x + M * t = x' + M * t') : x = x' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := product_digit (t := t) hx
  obtain ⟨h3, h4⟩ := product_digit (t := t') hx'
  rw [h] at h1 h2
  exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩

theorem product_nocarry {M x1 x2 x3 t1 t2 t3 : ℕ} (h1 : x1 + x3 < M) (h2 : 2 * x2 < M)
    (h : x1 + M * t1 + (x3 + M * t3) = 2 * (x2 + M * t2)) :
    x1 + x3 = 2 * x2 ∧ t1 + t3 = 2 * t2 := by
  have e : (x1 + x3) + M * (t1 + t3) = 2 * x2 + M * (2 * t2) := by
    rw [Nat.mul_add, Nat.mul_left_comm M 2 t2]
    omega
  exact product_inj h1 h2 e

/-! The product set. -/

theorem product_mem {N : ℕ} {A D : Finset ℕ} {y : ℕ} :
    y ∈ (A ×ˢ D).image (fun p => p.1 + 2 * N * p.2) ↔ ∃ x ∈ A, ∃ t ∈ D, x + 2 * N * t = y := by
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, t, ⟨hx, ht⟩, rfl⟩
    exact ⟨x, hx, t, ht, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    exact ⟨x, t, ⟨hx, ht⟩, rfl⟩

theorem product_card {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ range N) :
    ((A ×ˢ D).image (fun p => p.1 + 2 * N * p.2)).card = A.card * D.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq hpq
  have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
  have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
  have lp := Finset.mem_range.1 (hA hp'.1)
  have lq := Finset.mem_range.1 (hA hq'.1)
  obtain ⟨e1, e2⟩ := product_inj (M := 2 * N) (by omega) (by omega) hpq
  exact Prod.ext e1 e2

theorem product_range {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N) :
    (A ×ˢ D1).image (fun p => p.1 + 2 * N * p.2) ⊆ range (73 * N) := by
  intro y hy
  obtain ⟨x, hx, t, ht, rfl⟩ := product_mem.1 hy
  have lx := Finset.mem_range.1 (hA hx)
  have lt : 2 * N * t ≤ 2 * N * 36 := Nat.mul_le_mul_left _ (product_D1_le t ht)
  rw [Finset.mem_range]
  omega

theorem product_ap4 {A : Finset ℕ} {y0 y1 y2 y3 : ℕ} (h0 : y0 ∈ A) (h1 : y1 ∈ A) (h2 : y2 ∈ A)
    (h3 : y3 ∈ A) (hlt : y0 < y1) (e1 : y0 + y2 = 2 * y1) (e2 : y1 + y3 = 2 * y2) :
    ¬ NoAP4 A := by
  intro f
  apply f
  refine ⟨y0, y1 - y0, by omega, fun i hi => ?_⟩
  interval_cases i
  · simpa using h0
  · rwa [show y0 + 1 * (y1 - y0) = y1 by omega]
  · rwa [show y0 + 2 * (y1 - y0) = y2 by omega]
  · rwa [show y0 + 3 * (y1 - y0) = y3 by omega]

theorem product_noap {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ range N) (fA : NoAP4 A)
    (hD : ∀ s ∈ D, ∀ t ∈ D, s < t → ¬ (2 * t - s ∈ D ∧ 3 * t - 2 * s ∈ D)) :
    NoAP4 ((A ×ˢ D).image (fun p => p.1 + 2 * N * p.2)) := by
  rintro ⟨a, d, hd, h⟩
  obtain ⟨x0, hx0, t0, ht0, e0⟩ := product_mem.1 (h 0 (by norm_num))
  obtain ⟨x1, hx1, t1, ht1, e1⟩ := product_mem.1 (h 1 (by norm_num))
  obtain ⟨x2, hx2, t2, ht2, e2⟩ := product_mem.1 (h 2 (by norm_num))
  obtain ⟨x3, hx3, t3, ht3, e3⟩ := product_mem.1 (h 3 (by norm_num))
  have l0 := Finset.mem_range.1 (hA hx0)
  have l1 := Finset.mem_range.1 (hA hx1)
  have l2 := Finset.mem_range.1 (hA hx2)
  have l3 := Finset.mem_range.1 (hA hx3)
  obtain ⟨c1, d1⟩ := product_nocarry (M := 2 * N) (x1 := x0) (x2 := x1) (x3 := x2)
    (t1 := t0) (t2 := t1) (t3 := t2) (by omega) (by omega) (by omega)
  obtain ⟨c2, d2⟩ := product_nocarry (M := 2 * N) (x1 := x1) (x2 := x2) (x3 := x3)
    (t1 := t1) (t2 := t2) (t3 := t3) (by omega) (by omega) (by omega)
  rcases lt_trichotomy x0 x1 with hlt | heq | hgt
  · exact product_ap4 hx0 hx1 hx2 hx3 hlt c1 c2 fA
  · have q : 2 * N * t0 < 2 * N * t1 := by omega
    have tlt : t0 < t1 := Nat.lt_of_mul_lt_mul_left q
    apply hD t0 ht0 t1 ht1 tlt
    constructor
    · rwa [show 2 * t1 - t0 = t2 by omega]
    · rwa [show 3 * t1 - 2 * t0 = t3 by omega]
  · exact product_ap4 hx3 hx2 hx1 hx0 (by omega) (by omega) (by omega) fA

theorem product_tri_eq {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ range N) :
    tri ((A ×ˢ D).image (fun p => p.1 + 2 * N * p.2)) =
      (tri A ×ˢ tri D).image
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + 2 * N * q.2.1, q.1.2 + 2 * N * q.2.2)) := by
  ext ⟨u, v⟩
  constructor
  · intro hp
    obtain ⟨huv, r, hr, hsum⟩ := Finset.mem_filter.1 hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
    obtain ⟨x1, hx1, t1, ht1, rfl⟩ := product_mem.1 hu
    obtain ⟨x3, hx3, t3, ht3, rfl⟩ := product_mem.1 hv
    obtain ⟨x2, hx2, t2, ht2, rfl⟩ := product_mem.1 hr
    have l1 := Finset.mem_range.1 (hA hx1)
    have l2 := Finset.mem_range.1 (hA hx2)
    have l3 := Finset.mem_range.1 (hA hx3)
    obtain ⟨c, d⟩ := product_nocarry (M := 2 * N) (by omega) (by omega) hsum
    refine Finset.mem_image.2 ⟨((x1, x3), (t1, t3)), ?_, rfl⟩
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx1, hx3⟩, x2, hx2, c⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ht1, ht3⟩, t2, ht2, d⟩
  · intro hp
    obtain ⟨⟨⟨x1, x3⟩, ⟨t1, t3⟩⟩, hq, he⟩ := Finset.mem_image.1 hp
    obtain ⟨hxa, hta⟩ := Finset.mem_product.1 hq
    obtain ⟨hx13, x2, hx2, ex⟩ := Finset.mem_filter.1 hxa
    obtain ⟨ht13, t2, ht2, et⟩ := Finset.mem_filter.1 hta
    obtain ⟨hx1, hx3⟩ := Finset.mem_product.1 hx13
    obtain ⟨ht1, ht3⟩ := Finset.mem_product.1 ht13
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨product_mem.2 ⟨x1, hx1, t1, ht1, rfl⟩,
      product_mem.2 ⟨x3, hx3, t3, ht3, rfl⟩⟩, x2 + 2 * N * t2,
      product_mem.2 ⟨x2, hx2, t2, ht2, rfl⟩, ?_⟩
    have h' : 2 * N * t1 + 2 * N * t3 = 2 * (2 * N * t2) := by
      rw [← Nat.mul_add, et]
      ring
    simp only at ex
    omega

theorem product_tri_card {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ range N) :
    (tri ((A ×ˢ D).image (fun p => p.1 + 2 * N * p.2))).card = (tri A).card * (tri D).card := by
  rw [product_tri_eq hA, Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq hpq
  have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
  have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
  have hp1 := Finset.mem_product.1 (Finset.mem_filter.1 hp'.1).1
  have hq1 := Finset.mem_product.1 (Finset.mem_filter.1 hq'.1).1
  have a1 := Finset.mem_range.1 (hA hp1.1)
  have a2 := Finset.mem_range.1 (hA hp1.2)
  have b1 := Finset.mem_range.1 (hA hq1.1)
  have b2 := Finset.mem_range.1 (hA hq1.2)
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨f1, f2⟩ := product_inj (M := 2 * N) (by omega) (by omega) hpq.1
  obtain ⟨g1, g2⟩ := product_inj (M := 2 * N) (by omega) (by omega) hpq.2
  exact Prod.ext (Prod.ext f1 g1) (Prod.ext f2 g2)

/-- `V = {x + 2 * N * t : x ∈ A, t ∈ D1}`: digits do not carry, so midpoints are taken digit by digit. -/
theorem product_step (N : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) (fA : NoAP4 A) :
    ∃ V : Finset ℕ, V ⊆ range (73 * N) ∧ NoAP4 V ∧ V.card = 16 * A.card ∧
      (tri V).card = 82 * (tri A).card := by
  refine ⟨(A ×ˢ D1).image (fun p => p.1 + 2 * N * p.2), product_range hA,
    product_noap hA fA product_D1_noap, ?_, ?_⟩
  · rw [product_card hA, product_D1_card, Nat.mul_comm]
  · rw [product_tri_card hA, product_D1_tri, Nat.mul_comm]

theorem product_base_noap : NoAP4 ({0, 1, 2} : Finset ℕ) := by
  rintro ⟨a, d, hd, h⟩
  have h3 := h 3 (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  omega

theorem gadget (k : ℕ) : ∃ P : Finset ℕ, P ⊆ range (3 * 73 ^ k) ∧ NoAP4 P ∧
    P.card = 3 * 16 ^ k ∧ (tri P).card = 5 * 82 ^ k := by
  induction k with
  | zero =>
    refine ⟨{0, 1, 2}, ?_, product_base_noap, by decide, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_range]
      omega
    · rw [product_base_tri]
      norm_num
  | succ k ih =>
    obtain ⟨P, hP, fP, cP, tP⟩ := ih
    obtain ⟨V, hV, fV, cV, tV⟩ := product_step (3 * 73 ^ k) P hP fP
    refine ⟨V, ?_, fV, ?_, ?_⟩
    · rw [show 3 * 73 ^ (k + 1) = 73 * (3 * 73 ^ k) by ring]
      exact hV
    · rw [cV, cP]
      ring
    · rw [tV, tP]
      ring

-- Assembly (prefix `asm_`)

theorem asm_bern (k : ℕ) : 81 ^ k * (81 + k) ≤ 81 * 82 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 81 ^ k ≤ 82 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ, pow_succ]
    nlinarith [ih, h1]

theorem asm_room (k : ℕ) (hk : 81 * 3 ^ 12 ≤ k) : 3 ^ 12 * 81 ^ k ≤ 82 ^ k := by
  have h := asm_bern k
  have h2 : 81 ^ k * (81 * 3 ^ 12) ≤ 81 ^ k * (81 + k) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 81 * (3 ^ 12 * 81 ^ k) ≤ 81 * 82 ^ k := by
    calc 81 * (3 ^ 12 * 81 ^ k) = 81 ^ k * (81 * 3 ^ 12) := by ring
      _ ≤ 81 * 82 ^ k := h2.trans h
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

theorem asm_half (k : ℕ) : ∃ c : ℕ, 5 * 82 ^ k = 3 * 16 ^ k + 2 * c ∧ 82 ^ k ≤ c := by
  induction k with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc, hle⟩ := ih
    have hv : 16 ^ k ≤ 82 ^ k := Nat.pow_le_pow_left (by norm_num) k
    refine ⟨99 * 16 ^ k + 82 * c, ?_, ?_⟩
    · rw [pow_succ, pow_succ]; omega
    · rw [pow_succ]; omega

theorem asm_noAP_empty : NoAP4 (∅ : Finset ℕ) := by
  rintro ⟨a, d, -, h⟩
  exact absurd (h 0 (by norm_num)) (by simp)

theorem asm_noAP_zero : NoAP4 ({0} : Finset ℕ) := by
  rintro ⟨a, d, hd, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [mem_singleton] at h0 h1
  omega

theorem asm_tri_zero : (tri ({0} : Finset ℕ)).card = 1 := by
  decide

theorem asm_remainder (P : ℕ → Finset ℕ)
    (hP : ∀ k, P k ⊆ range (3 * 73 ^ k) ∧ NoAP4 (P k) ∧ (P k).card = 3 * 16 ^ k ∧
      (tri (P k)).card = 5 * 82 ^ k) (k : ℕ) :
    ∀ r : ℕ, 2 * r + 3 * 16 ^ k < 5 * 82 ^ k →
      ∃ W : Finset ℕ, W ⊆ range (3 ^ 10 * 73 ^ k) ∧ NoAP4 W ∧ W.card ≤ 36 * 16 ^ k ∧
        (tri W).card = W.card + 2 * r := by
  induction k with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by
      simp only [pow_zero] at hr
      omega
    subst hr0
    exact ⟨∅, by simp, asm_noAP_empty, by simp, by simp⟩
  | succ k ih =>
    intro r hr
    obtain ⟨c, hc, hcu⟩ := asm_half k
    obtain ⟨hPs, hPf, hPc, hPt⟩ := hP k
    have hv : 16 ^ k ≤ 82 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have hupos : 0 < 82 ^ k := by positivity
    have hcpos : 0 < c := by omega
    have hr' : r < c * 181 := by
      rw [pow_succ, pow_succ] at hr
      omega
    have hq : r / c < 181 := Nat.div_lt_of_lt_mul hr'
    have hdm := Nat.div_add_mod r c
    have hmod := Nat.mod_lt r hcpos
    obtain ⟨W1, hW1s, hW1f, hW1c, hW1t⟩ :=
      copies (3 * 73 ^ k) (P k) hPs hPf 8 (r / c) (by norm_num; omega)
    obtain ⟨W2, hW2s, hW2f, hW2c, hW2t⟩ := ih (r % c) (by omega)
    have hsub1 : W1 ⊆ range (3 ^ 10 * 73 ^ k) :=
      hW1s.trans (range_subset_range.mpr (by nlinarith [Nat.zero_le (73 ^ k)]))
    obtain ⟨V, hVs, hVf, hVc, hVt⟩ := combine (3 ^ 10 * 73 ^ k) W1 W2 hsub1 hW2s hW1f hW2f
    have e1 : r / c * (5 * 82 ^ k) = r / c * (3 * 16 ^ k) + 2 * (c * (r / c)) := by
      rw [hc]; ring
    have e2 : r / c * (3 * 16 ^ k) ≤ 180 * (3 * 16 ^ k) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨V, hVs.trans (range_subset_range.mpr ?_), hVf, ?_, ?_⟩
    · rw [pow_succ 73 k]
      omega
    · rw [hVc, hW1c, hPc, pow_succ 16 k]
      omega
    · rw [hVt, hVc, hW1t, hW1c, hPt, hPc, hW2t]
      omega

theorem asm_core (k : ℕ) (hk : 81 * 3 ^ 12 ≤ k) (a : ℕ) (ha1 : 82 ^ k ≤ a)
    (ha2 : a < 82 ^ (k + 1)) :
    ∃ b ≤ a, ∀ z ≤ 3 * a, ∃ V : Finset ℕ, V ⊆ range a ∧ NoAP4 V ∧ V.card = b ∧
      (tri V).card = b + 2 * z := by
  choose P hP using gadget
  obtain ⟨c, hc, hcu⟩ := asm_half k
  obtain ⟨hPs, hPf, hPc, hPt⟩ := hP k
  have hroom := asm_room k hk
  have h16 : 16 ^ k ≤ 81 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h73 : 73 ^ k ≤ 81 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hupos : 0 < 82 ^ k := by positivity
  have hcpos : 0 < c := by omega
  have hb : 1024 * 16 ^ k ≤ a := by
    have : 1024 * 16 ^ k ≤ 3 ^ 12 * 81 ^ k := by nlinarith [h16]
    omega
  refine ⟨1024 * 16 ^ k, hb, ?_⟩
  intro z hz
  have hz' : z < c * 246 := by
    rw [pow_succ] at ha2
    omega
  have hq : z / c < 246 := Nat.div_lt_of_lt_mul hz'
  have hdm := Nat.div_add_mod z c
  have hmod := Nat.mod_lt z hcpos
  obtain ⟨W1, hW1s, hW1f, hW1c, hW1t⟩ :=
    copies (3 * 73 ^ k) (P k) hPs hPf 8 (z / c) (by norm_num; omega)
  obtain ⟨W2, hW2s, hW2f, hW2c, hW2t⟩ := asm_remainder P hP k (z % c) (by omega)
  have hsub1 : W1 ⊆ range (3 ^ 10 * 73 ^ k) :=
    hW1s.trans (range_subset_range.mpr (by nlinarith [Nat.zero_le (73 ^ k)]))
  obtain ⟨B, hBs, hBf, hBc, hBt⟩ := combine (3 ^ 10 * 73 ^ k) W1 W2 hsub1 hW2s hW1f hW2f
  have e1 : z / c * (5 * 82 ^ k) = z / c * (3 * 16 ^ k) + 2 * (c * (z / c)) := by
    rw [hc]; ring
  have e2 : z / c * (3 * 16 ^ k) ≤ 245 * (3 * 16 ^ k) := Nat.mul_le_mul_right _ (by omega)
  have hBcard : B.card ≤ 1024 * 16 ^ k := by
    rw [hBc, hW1c, hPc]
    omega
  have hBtri : (tri B).card = B.card + 2 * z := by
    rw [hBt, hBc, hW1t, hW1c, hPt, hPc, hW2t]
    omega
  have h2pow : 2 ^ (4 * k + 10) = 1024 * 16 ^ k := by
    rw [pow_add, pow_mul]; norm_num; ring
  have h3pow : 3 ^ (4 * k + 10) * 1 = 3 ^ 10 * 81 ^ k := by
    rw [pow_add, pow_mul]; norm_num; ring
  obtain ⟨Pd, hPds, hPdf, hPdc, hPdt⟩ :=
    copies 1 {0} (by simp) asm_noAP_zero (4 * k + 10) (1024 * 16 ^ k - B.card)
      (by rw [h2pow]; omega)
  rw [h3pow] at hPds
  rw [asm_tri_zero] at hPdt
  rw [card_singleton] at hPdc
  have hsubB : B ⊆ range (3 ^ 11 * 81 ^ k) :=
    hBs.trans (range_subset_range.mpr (by nlinarith [h73]))
  have hsubP : Pd ⊆ range (3 ^ 11 * 81 ^ k) :=
    hPds.trans (range_subset_range.mpr (by nlinarith [Nat.zero_le (81 ^ k)]))
  obtain ⟨V, hVs, hVf, hVc, hVt⟩ := combine (3 ^ 11 * 81 ^ k) B Pd hsubB hsubP hBf hPdf
  refine ⟨V, hVs.trans (range_subset_range.mpr ?_), hVf, ?_, ?_⟩
  · have : 3 * (3 ^ 11 * 81 ^ k) = 3 ^ 12 * 81 ^ k := by ring
    omega
  · rw [hVc, hPdc]
    omega
  · rw [hVt, hBtri, hPdt]
    omega

theorem asm_final (k0 : ℕ) (hk0 : 81 * 3 ^ 12 ≤ k0) (n a : ℕ) (ha : 82 ^ k0 ≤ a) (hL : a ≤ n / 4) :
    ∃ b ≤ a, ∀ z ≤ 3 * a, ∃ V : Finset ℕ, V ⊆ Icc (2 * (n / 4) + 1) (3 * (n / 4)) ∧
      NoAP4 V ∧ V.card = b ∧
      ((((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + 2 * p.2 ≤ n)).image
        (fun p => ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ))).filter (· ⊆ V)).card = z := by
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hk : 81 * 3 ^ 12 ≤ Nat.log 82 a := hk0.trans (Nat.le_log_of_pow_le (by norm_num) ha)
  obtain ⟨b, hb, hz⟩ := asm_core (Nat.log 82 a) hk a (Nat.pow_log_le_self 82 hapos.ne')
    (Nat.lt_pow_succ_log_self (by norm_num) a)
  refine ⟨b, hb, fun z hzle => ?_⟩
  obtain ⟨V, hVs, hVf, hVc, hVt⟩ := hz z hzle
  have hmem : ∀ x ∈ V.image (· + (2 * (n / 4) + 1)),
      2 * (n / 4) + 1 ≤ x ∧ x ≤ 3 * (n / 4) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hVs hv)
    constructor <;> omega
  refine ⟨V.image (· + (2 * (n / 4) + 1)), fun x hx => mem_Icc.mpr (hmem x hx),
    shift_noAP V _ hVf, (shift_card V _).trans hVc, ?_⟩
  have hsub : V.image (· + (2 * (n / 4) + 1)) ⊆ Icc 1 n := by
    intro x hx
    have := hmem x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h := count_link n _ hsub
  rw [shift_tri, shift_card, hVc, hVt] at h
  omega

end E142Tuner

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1.H2 := by
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, 81 * 3 ^ 12 ≤ k0 := ⟨_, le_rfl⟩
  refine ⟨82 ^ k0, ?_⟩
  intro n a ha hL
  obtain ⟨b, hb, hz⟩ := E142Tuner.asm_final k0 hk0 n a ha hL
  refine ⟨b, hb, fun z hzle => ?_⟩
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ := hz z hzle
  exact ⟨V, hV1,
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num) hV2, hV3, hV4⟩
