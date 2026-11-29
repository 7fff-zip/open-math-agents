import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4
import Mathlib

/-!
# Tuning the number of three-term progressions in a four-term-free set

Split the balanced-count construction of reduction 60558 into a fixed-size
crossing in one interval and an independent construction in a second interval.
The latter tunes the count by at most three times the size of the first set.
The target level depends on the *combined* size, even before the tuning set
is inserted. A vacant interval prevents any progression crossing the two sets.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1

open Erdos142 Finset

/-- On the bulk interval, bracket the required count by two fixed-size subsets
of one four-free support. Only the signs of their discrepancies matter. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < n → 2 ^ m * r 3 n = n →
    let L := n / 4
    let I := Icc 1 n
    let E := ((I ×ˢ I).filter (fun p => p.1 + 2 * p.2 ≤ n)).image
      (fun p => {p.1, p.1 + p.2, p.1 + 2 * p.2})
    ∃ (X low high : Finset ℕ) (a : ℕ), X ⊆ Icc 1 L ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧
      low ⊆ X ∧ high ⊆ X ∧ low.card = a ∧ high.card = a ∧
      (r 4 n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ η ≤ K * (a + 1) ∧
      (E.filter (· ⊆ low)).card * n.choose 3 ≤ E.card * a.choose 3 ∧
      E.card * (2*a).choose 3 ≤ (E.filter (· ⊆ high)).card * n.choose 3 ∧
      (a = 0 ∨ a₀ ≤ a)

/-- An additive basis for counts: at one fixed cardinality in the reserved
interval, realize each integer from zero through the maximum exchange error.
This finite problem has no extremal-number, crossing, or random-mean input. -/
def H2 : Prop :=
  ∃ a₀ : ℕ, ∀ (n a : ℕ), a₀ ≤ a → a ≤ n / 4 →
    let L := n / 4
    let I := Icc 1 n
    let E := ((I ×ˢ I).filter (fun p => p.1 + 2 * p.2 ≤ n)).image
      (fun p => {p.1, p.1 + p.2, p.1 + 2 * p.2})
    ∃ b ≤ a, ∀ z ≤ 3 * a, ∃ V : Finset ℕ, V ⊆ Icc (2 * L + 1) (3 * L) ∧
      (V : Set ℕ).IsAPOfLengthFree 4 ∧ V.card = b ∧ (E.filter (· ⊆ V)).card = z

/-- A nearest integer to a bracketed nonnegative rational still belongs to
the closed integer bracket. Round upwards precisely above the midpoint. -/
theorem round_in_bracket {B P l h : ℕ} (hB : 0 < B) (lo : l*B ≤ P) (hi : P ≤ h*B) :
    ∃ t : ℕ, l ≤ t ∧ t ≤ h ∧ 2 * |(t:ℤ)*B-P| ≤ B := by
  have hq : l ≤ P/B := (Nat.le_div_iff_mul_le hB).mpr lo
  have hu : P/B ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ hB
    exact (Nat.div_mul_le_self P B).trans hi
  have hd : P%B + P/B*B = P := Nat.mod_add_div' P B
  have hmod : P%B < B := Nat.mod_lt _ hB
  have hz : ((P%B : ℕ) : ℤ) + ((P/B : ℕ) : ℤ) * B = P := by exact_mod_cast hd
  by_cases half : 2*(P%B) ≤ B
  · refine ⟨P/B, hq, hu, ?_⟩
    rw [abs_of_nonpos (by omega : ((P/B : ℕ) : ℤ)*B-P ≤ 0)]
    omega
  · have hlt : P/B < h := by
      by_contra! hn
      have eq := le_antisymm hu hn
      rw [eq] at hd
      omega
    refine ⟨P/B+1, by omega, by omega, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, abs_of_nonneg (by omega : 0 ≤ ((P/B : ℕ) : ℤ)*B+B-P)]
    omega

theorem no_mixed_triple {L x d : ℕ}
    (inside : ∀ y ∈ ({x, x + d, x + 2 * d} : Finset ℕ),
      y ∈ Icc 1 L ∨ y ∈ Icc (2 * L + 1) (3 * L)) :
    x + 2 * d ≤ L ∨ 2 * L < x := by
  have h₀ := inside x (by simp)
  have h₁ := inside (x + d) (by simp)
  have h₂ := inside (x + 2 * d) (by simp)
  simp only [mem_Icc] at h₀ h₁ h₂
  omega

theorem separated_four_free {L : ℕ} {U V : Finset ℕ}
    (hU : U ⊆ Icc 1 L) (hV : V ⊆ Icc (2 * L + 1) (3 * L))
    (freeU : (U : Set ℕ).IsAPOfLengthFree 4) (freeV : (V : Set ℕ).IsAPOfLengthFree 4) :
    ((U ∪ V : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1 < 4)
  rintro ⟨x, d, hd, all⟩
  have mem (i : ℕ) (hi : i < 4) : x + i * d ∈ U ∨ x + i * d ∈ V := mem_union.mp (all i hi)
  have support (i : ℕ) (hi : i < 4) : x + i * d ∈ Icc 1 L ∨ x + i * d ∈ Icc (2*L+1) (3*L) :=
    (mem i hi).imp (fun h => hU h) (fun h => hV h)
  have h₀ := support 0 (by decide)
  have h₁ := support 1 (by decide)
  have h₂ := support 2 (by decide)
  have h₃ := support 3 (by decide)
  simp only [mem_Icc, zero_mul, add_zero, one_mul] at h₀ h₁ h₂ h₃
  have side : x + 3*d ≤ L ∨ 2*L < x := by omega
  rcases side with left | right
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1 < 4) freeU
    refine ⟨x, d, hd, fun i hi => (mem i hi).resolve_right fun hv => ?_⟩
    have h := (mem_Icc.mp (hV hv)).1
    have hle := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
    omega
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1 < 4) freeV
    refine ⟨x, d, hd, fun i hi => (mem i hi).resolve_left fun hu => ?_⟩
    have h := (mem_Icc.mp (hU hu)).2
    omega

theorem separated_count {L : ℕ} {E : Finset (Finset ℕ)} {U V : Finset ℕ}
    (edges : ∀ e ∈ E, ∃ x d : ℕ, 0 < d ∧ e = {x, x+d, x+2*d})
    (hU : U ⊆ Icc 1 L) (hV : V ⊆ Icc (2*L+1) (3*L)) :
    (E.filter (· ⊆ U ∪ V)).card = (E.filter (· ⊆ U)).card + (E.filter (· ⊆ V)).card := by
  classical
  have partition : E.filter (· ⊆ U ∪ V) = E.filter (· ⊆ U) ∪ E.filter (· ⊆ V) := by
    ext e
    simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨he, sub⟩
      obtain ⟨x, d, hd, rfl⟩ := edges e he
      have sides := no_mixed_triple (L := L) (x := x) (d := d)
        (fun y hy => (mem_union.mp (sub hy)).imp (fun h => hU h) (fun h => hV h))
      rcases sides with left | right
      · refine Or.inl ⟨he, fun y hy => (mem_union.mp (sub hy)).resolve_right fun hv => ?_⟩
        have hh := (mem_Icc.mp (hV hv)).1
        simp only [mem_insert, mem_singleton] at hy
        omega
      · refine Or.inr ⟨he, fun y hy => (mem_union.mp (sub hy)).resolve_left fun hu => ?_⟩
        have hh := (mem_Icc.mp (hU hu)).2
        simp only [mem_insert, mem_singleton] at hy
        omega
    · rintro (⟨he, h⟩ | ⟨he, h⟩)
      · exact ⟨he, h.trans subset_union_left⟩
      · exact ⟨he, h.trans subset_union_right⟩
  rw [partition, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro e h1 h2
  obtain ⟨he, hs⟩ := mem_filter.mp h1
  obtain ⟨x, d, hd, rfl⟩ := edges e he
  have hx : x ∈ ({x, x+d, x+2*d} : Finset ℕ) := by simp
  have hl := (mem_Icc.mp (hU (hs hx))).2
  have hr := (mem_Icc.mp (hV ((mem_filter.mp h2).2 hx))).1
  omega

theorem exchange_bound {E : Finset (Finset ℕ)}
    (edges : ∀ e ∈ E, ∃ x d : ℕ, 0 < d ∧ e = {x, x+d, x+2*d})
    (S : Finset ℕ) (x y : ℕ) :
    (E.filter (· ⊆ insert y (S.erase x))).card ≤ (E.filter (· ⊆ S)).card + 3 * S.card := by
  classical
  let middles := S.image (fun w => ({w, y, y+(y-w)} : Finset ℕ))
  let starts := S.image (fun w => ({y, w, w+(w-y)} : Finset ℕ))
  let tails := S.image (fun w => ({w-(y-w), w, y} : Finset ℕ))
  have cover : E.filter (· ⊆ insert y (S.erase x)) ⊆ ((E.filter (· ⊆ S) ∪ middles) ∪ starts) ∪ tails := by
    intro e he
    obtain ⟨he, sub⟩ := mem_filter.mp he
    by_cases present : e ⊆ S
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he, present⟩)))
    have hyE : y ∈ e := by
      by_contra absent
      apply present
      intro z hz
      exact mem_of_mem_erase ((mem_insert.mp (sub hz)).resolve_left (fun h => absent (h ▸ hz)))
    obtain ⟨u, d, hd, rfl⟩ := edges e he
    have other {z : ℕ} (hz : z ∈ ({u, u+d, u+2*d} : Finset ℕ)) (hne : z ≠ y) : z ∈ S :=
      mem_of_mem_erase ((mem_insert.mp (sub hz)).resolve_left hne)
    simp only [mem_insert, mem_singleton] at hyE
    rcases hyE with rfl | rfl | rfl
    · apply mem_union_left _ (mem_union_right _ _)
      exact mem_image.mpr ⟨y+d, other (by simp) (by omega), by simp [two_mul, add_assoc]⟩
    · apply mem_union_left _ (mem_union_left _ (mem_union_right _ _))
      exact mem_image.mpr ⟨u, other (by simp) (by omega), by simp [show u+d-u=d by omega, two_mul, add_assoc]⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨u+d, other (by simp) (by omega), by simp [show u+2*d-(u+d)=d by omega]⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ (E.filter (· ⊆ S)).card + middles.card + starts.card + tails.card := by
      grw [card_union_le, card_union_le, card_union_le]
    _ ≤ _ := by
      have h₁ : middles.card ≤ S.card := card_image_le
      have h₂ : starts.card ≤ S.card := card_image_le
      have h₃ : tails.card ≤ S.card := card_image_le
      omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.H1 := by
  classical
  intro bulk tuner η hη
  obtain ⟨a₀, tuner⟩ := tuner
  obtain ⟨K, hK, bulk⟩ := bulk η hη (max 1 a₀)
  refine ⟨2*K, by positivity, ?_⟩
  intro m n hn crossing
  let L := n / 4
  let I := Icc 1 n
  let E : Finset (Finset ℕ) := ((I ×ˢ I).filter (fun p => p.1 + 2*p.2 ≤ n)).image
    (fun p => {p.1, p.1+p.2, p.1+2*p.2})
  have edges (e : Finset ℕ) (he : e ∈ E) : ∃ x d : ℕ, 0 < d ∧ e = {x, x+d, x+2*d} := by
    obtain ⟨⟨x, d⟩, h, rfl⟩ := mem_image.mp he
    exact ⟨x, d, (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2).1, rfl⟩
  obtain ⟨X, low, high, a, hX, fX, hlo, hhi, clo, chi, size, lowBound, highBound, small⟩ :=
    bulk m n hn crossing
  have hnL : 3*L ≤ n := by dsimp [L]; omega
  rcases small with rfl | large
  · refine ⟨{1}, singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, hn⟩), ?_, ?_, ?_⟩
    · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1 < 4)
      rintro ⟨x, d, hd, all⟩
      have h₀ := all 0 (by decide)
      have h₁ := all 1 (by decide)
      simp only [zero_mul, add_zero, one_mul, mem_singleton] at h₀ h₁
      omega
    · change 2 * |((E.filter (· ⊆ {1})).card : ℤ) * n.choose 3 - (E.card : ℤ) * (({1} : Finset ℕ).card.choose 3)| ≤ n.choose 3
      have h0 : E.filter (· ⊆ {1}) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he, hs⟩ := mem_filter.mp he
        obtain ⟨x, d, hd, rfl⟩ := edges e he
        have h₀ := hs (by simp : x ∈ ({x, x+d, x+2*d} : Finset ℕ))
        have h₁ := hs (by simp : x+d ∈ ({x, x+d, x+2*d} : Finset ℕ))
        simp only [mem_singleton] at h₀ h₁
        omega
      rw [h0]
      simp [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
    · simp only [card_singleton, Nat.cast_one, mul_one]
      simp only [Nat.cast_zero, zero_add, mul_one] at size
      linarith
  · have room : a ≤ L := by
      simpa [L, clo, Nat.card_Icc] using card_le_card (hlo.trans hX)
    obtain ⟨b, hb, fill⟩ := tuner n a (le_trans (le_max_right _ _) large) room
    have hden := Nat.choose_pos (show 3 ≤ n by dsimp [L] at room; omega : 3 ≤ n)
    obtain ⟨t, below, above, mean⟩ := round_in_bracket (P := E.card * (a+b).choose 3) hden
      (lowBound.trans (Nat.mul_le_mul_left E.card (Nat.choose_le_choose 3 (by omega))))
      ((Nat.mul_le_mul_left E.card (Nat.choose_le_choose 3 (show a+b ≤ 2*a by omega))).trans highBound)
    obtain ⟨U, hU, cU, z, hz, ht⟩ :=
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.exchange_integer_fill
        X low high a (fun S => (E.filter (· ⊆ S)).card) t (3*a)
        hlo hhi clo chi below above (by
          intro S _ cs x _ y _ _
          simpa only [cs] using exchange_bound edges S x y)
    obtain ⟨V, hV, fV, cV, cntV⟩ := fill z hz
    have hUL := hU.trans hX
    have hUV : Disjoint U V := Finset.disjoint_left.mpr (by
      intro x hu hv
      have hx := (mem_Icc.mp (hUL hu)).2
      have hy := (mem_Icc.mp (hV hv)).1
      omega)
    have cardUV : (U ∪ V).card = a+b := by rw [card_union_of_disjoint hUV, cU, cV]
    have countUV : (E.filter (· ⊆ U ∪ V)).card = t := by
      rw [separated_count edges hUL hV, cntV]
      exact ht
    refine ⟨U ∪ V, ?_, separated_four_free hUL hV (fun T hT h => fX T (hT.trans hU) h) fV, ?_, ?_⟩
    · apply union_subset
      · exact hUL.trans (Icc_subset_Icc_right (by omega : L ≤ n))
      · exact hV.trans (Icc_subset_Icc (by omega) hnL)
    · change 2 * |((E.filter (· ⊆ U ∪ V)).card : ℤ) * n.choose 3 - (E.card : ℤ) * (U ∪ V).card.choose 3| ≤ n.choose 3
      rw [cardUV, countUV]
      exact_mod_cast mean
    · rw [cardUV, Nat.cast_add]
      have ha : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have hb' : (0 : ℝ) ≤ b := by positivity
      nlinarith [mul_nonneg hK.le (show 0 ≤ (a:ℝ) + 2*b - 1 by linarith)]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4_H1_R1
