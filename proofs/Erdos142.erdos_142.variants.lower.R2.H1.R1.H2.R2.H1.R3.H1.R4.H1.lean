import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4


/-! Reduction and exchange argument by ThatServerGuy, PR 70940.

# Tuning the number of three-term progressions in a four-term-free set

Split the balanced-count construction of reduction 60558 into a fixed-size
crossing in one interval and an independent construction in a second interval.
The latter tunes the count by at most three times the size of the first set.
The target level depends on the *combined* size, even before the tuning set
is inserted. A vacant interval prevents any progression crossing the two sets.
-/

namespace Transport70940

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

end Transport70940

/-! Rich carrier for the bulk step of ThatServerGuy (#70940). Packing and edge conversion lemmas adapted from the private Tuning70940 proof by 142-R2. -/
namespace Bulk70940
open Finset Erdos142
abbrev Tr := ℕ × ℕ × ℕ

def ordered (A : Finset ℕ) : Finset Tr :=
  (A ×ˢ (A ×ˢ A)).filter (fun t => t.1 + t.2.2 = 2*t.2.1)

@[simp] theorem mem_ord {A : Finset ℕ} {x y z : ℕ} :
    (x,y,z) ∈ ordered A ↔ x∈A ∧ y∈A ∧ z∈A ∧ x+z=2*y := by
  simp [ordered,and_assoc]

def fourFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, x+z=2*y → y+w=2*z → x=y

def glue (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ) :=
  C.biUnion fun i => (f i).image (fun x => M*i+x)

theorem unpack {M x : ℕ} {C : Finset ℕ} {f : ℕ → Finset ℕ}
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, e<M) :
    x∈glue M C f ↔ x/M∈C ∧ x%M∈f (x/M) := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hel := small i hi e he
    simpa [Nat.mul_add_div hm,Nat.div_eq_of_lt hel,Nat.mod_eq_of_lt hel,Nat.mul_add_mod] using And.intro hi he
  · rintro ⟨hi,he⟩
    exact mem_biUnion.mpr ⟨_,hi,mem_image.mpr ⟨_,he,Nat.div_add_mod x M⟩⟩

theorem split_eq {M x y z : ℕ}
    (hx : 2*(x%M)<M) (hy : 2*(y%M)<M) (hz : 2*(z%M)<M) (eq : x+z=2*y) :
    x/M+z/M=2*(y/M) ∧ x%M+z%M=2*(y%M) := by
  have hr : x%M+z%M<M := by omega
  have parts : M*(x/M+z/M)+(x%M+z%M)=M*(2*(y/M))+2*(y%M) := by
    calc
      _ = (M*(x/M)+x%M)+(M*(z/M)+z%M) := by ring
      _ = 2*(M*(y/M)+y%M) := by simpa only [Nat.div_add_mod] using eq
      _ = _ := by ring
  have low := congrArg (· % M) parts
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hy] at low
  have high := congrArg (· / M) parts
  have hm : 0<M := by omega
  simp only [Nat.mul_add_div hm,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hy,Nat.add_zero] at high
  exact ⟨high,low⟩

theorem four_glue {M : ℕ} {C : Finset ℕ} {f : ℕ → Finset ℕ}
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, 2*e<M)
    (hC : fourFree C) (hf : ∀ i∈C, fourFree (f i)) : fourFree (glue M C f) := by
  have un (x) := (unpack (x:=x) hm (fun i hi e he => lt_of_le_of_lt (by omega : e ≤ 2*e) (small i hi e he))).mp
  intro x hx y hy z hz w hw p q
  obtain ⟨cx,ex⟩ := un _ hx
  obtain ⟨cy,ey⟩ := un _ hy
  obtain ⟨cz,ez⟩ := un _ hz
  obtain ⟨cw,ew⟩ := un _ hw
  obtain ⟨p₁,p₂⟩ := split_eq (small _ cx _ ex) (small _ cy _ ey) (small _ cz _ ez) p
  obtain ⟨q₁,q₂⟩ := split_eq (small _ cy _ ey) (small _ cz _ ez) (small _ cw _ ew) q
  have eq₁ := hC _ cx _ cy _ cz _ cw p₁ q₁
  have eq₂ : z/M=x/M := by omega
  have eq₃ : w/M=x/M := by omega
  rw [←eq₁] at ey
  rw [eq₂] at ez
  rw [eq₃] at ew
  have el := hf _ cx _ ex _ ey _ ez _ ew p₂ q₂
  have X := Nat.div_add_mod x M
  have Y := Nat.div_add_mod y M
  rw [eq₁,el] at X
  omega

theorem glue_card (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ)
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, e<M) :
    (glue M C f).card = ∑ i∈C, (f i).card := by
  unfold glue
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i hi
    exact card_image_of_injective _ (fun x y h => Nat.add_left_cancel h)
  · intro i hi j hj ij
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨g,hg,eq⟩ := mem_image.mp hv'
    have H := congrArg (· / M) eq
    simp only [Nat.mul_add_div hm,Nat.div_eq_of_lt (small _ hi _ he),Nat.div_eq_of_lt (small _ hj _ hg),Nat.add_zero] at H
    exact ij H.symm

def forward (A : Finset ℕ) := (ordered A).filter fun t => t.1<t.2.1

def edges (n : ℕ) : Finset (Finset ℕ) :=
  (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun ad => ad.1+2*ad.2≤n).image
    (fun ad => {ad.1,ad.1+ad.2,ad.1+2*ad.2})

theorem edge_count {n : ℕ} {A : Finset ℕ} (hs : A⊆Icc 1 n) :
    ((edges n).filter (·⊆A)).card=(forward A).card := by
  symm
  apply card_bij (fun t _ => ({t.1,t.2.1,t.2.2} : Finset ℕ))
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨hx,hy,hz,m⟩ := mem_ord.mp ht
    change x<y at lt
    have ⟨xl,xn⟩ := mem_Icc.mp (hs hx)
    have ⟨_,zn⟩ := mem_Icc.mp (hs hz)
    have y' : x+(y-x)=y := by omega
    have z' : x+2*(y-x)=z := by omega
    apply mem_filter.mpr
    constructor
    · apply mem_image.mpr
      refine ⟨(x,y-x),mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩,?_⟩
      · change x+2*(y-x)≤n; omega
      · simp [y',z']
    · exact (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩)
  · rintro ⟨x,y,z⟩ ht ⟨u,v,w⟩ hu eq
    obtain ⟨ht,l⟩ := mem_filter.mp ht
    obtain ⟨hu,r⟩ := mem_filter.mp hu
    obtain ⟨_,_,_,p⟩ := mem_ord.mp ht
    obtain ⟨_,_,_,q⟩ := mem_ord.mp hu
    change x<y at l
    change u<v at r
    change ({x,y,z}:Finset ℕ)={u,v,w} at eq
    have xm : x∈({u,v,w}:Finset ℕ) := eq ▸ (by simp : x∈({x,y,z}:Finset ℕ))
    have zm : z∈({u,v,w}:Finset ℕ) := eq ▸ (by simp : z∈({x,y,z}:Finset ℕ))
    have um : u∈({x,y,z}:Finset ℕ) := eq.symm ▸ (by simp : u∈({u,v,w}:Finset ℕ))
    have wm : w∈({x,y,z}:Finset ℕ) := eq.symm ▸ (by simp : w∈({u,v,w}:Finset ℕ))
    simp only [mem_insert,mem_singleton] at xm zm um wm
    have xu : x=u := by omega
    have yv : y=v := by omega
    have zw : z=w := by omega
    subst u; subst v; subst w; rfl
  · intro e he
    obtain ⟨he,hsub⟩ := mem_filter.mp he
    obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp he
    have hd := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2).1
    simp only [insert_subset_iff,singleton_subset_iff] at hsub
    refine ⟨(x,x+d,x+2*d),mem_filter.mpr ⟨mem_ord.mpr ⟨hsub.1,hsub.2.1,hsub.2.2,by omega⟩,?_⟩,rfl⟩
    change x<x+d; omega
def shift (p : ℕ) (A : Finset ℕ) := A.image (p+·)

@[simp] theorem shift_card (p : ℕ) (A : Finset ℕ) : (shift p A).card=A.card :=
  card_image_of_injective _ (fun _ _ h=>Nat.add_left_cancel h)

theorem shift_four {A : Finset ℕ} (p : ℕ) (h : fourFree A) : fourFree (shift p A) := by
  rintro _ hx _ hy _ hz _ hw m n
  obtain ⟨x,memx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,memy,rfl⟩ := mem_image.mp hy
  obtain ⟨z,memz,rfl⟩ := mem_image.mp hz
  obtain ⟨w,memw,rfl⟩ := mem_image.mp hw
  exact congrArg (p+·) (h _ memx _ memy _ memz _ memw (by omega) (by omega))


private theorem free_four {D : Finset ℕ} (h : (D : Set ℕ).IsAPOfLengthFree 4) : fourFree D := by
  have hno := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1<4) h
  intro x hx y hy z hz w hw eq eq'
  by_contra neq
  have asc (a b c d : ℕ) (ha : a∈D) (hb : b∈D) (hc : c∈D) (hd : d∈D)
      (lt : a<b) (p : a+c=2*b) (q : b+d=2*c) : False := by
    apply hno
    refine ⟨a,b-a,by omega,?_⟩
    intro i hi
    change a+i*(b-a) ∈ D
    interval_cases i
    · simpa using ha
    · rwa [show a+1*(b-a)=b by omega]
    · rwa [show a+2*(b-a)=c by omega]
    · rwa [show a+3*(b-a)=d by omega]
  rcases lt_or_gt_of_ne neq with l | l
  · exact asc x y z w hx hy hz hw l eq eq'
  · exact asc w z y x hw hz hy hx (by omega) (by omega) (by omega)

private theorem heavy {α : Type*} [DecidableEq α] (S : Finset α) {b : ℕ} (hb : 0<b)
    (f : α → ℕ) (hf : ∀ x∈S, f x < b) :
    ∃ t<b, S.card ≤ b*(S.filter (fun x => f x=t)).card := by
  classical
  obtain ⟨t,ht,hmax⟩ := (range b).exists_max_image (fun i => (S.filter (fun x => f x=i)).card)
    ⟨0,mem_range.mpr hb⟩
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    S.card = ∑ i ∈ range b, (S.filter (fun x => f x=i)).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      exact (filter_true_of_mem (fun x hx => mem_range.mpr (hf x hx))).symm
    _ ≤ ∑ _i ∈ range b, (S.filter (fun x => f x=t)).card := sum_le_sum hmax
    _ = _ := by simp

private theorem richBlock {M n : ℕ} (hm : 0<M) (hn : 37*M≤n)
    (D : Finset ℕ) (hs : D ⊆ Icc 1 M) (hd : fourFree D) :
    ∃ H ⊆ Icc 1 (37*M), fourFree H ∧ H.card = 3*D.card ∧
      D.card^3 ≤ (4*M+1)*((edges n).filter (·⊆H)).card := by
  classical
  let S := D ×ˢ (D ×ˢ D)
  let f (p : Tr) := 2*M + 2*p.2.1 - (p.1 + p.2.2)
  have coord {p : Tr} (hp : p∈S) := mem_product.mp hp
  have bounds {p : Tr} (hp : p∈S) :
      (1≤p.1 ∧ p.1≤M) ∧ (1≤p.2.1 ∧ p.2.1≤M) ∧ (1≤p.2.2 ∧ p.2.2≤M) := by
    obtain ⟨h,hh⟩ := coord hp
    exact ⟨mem_Icc.mp (hs h),mem_Icc.mp (hs (mem_product.mp hh).1),mem_Icc.mp (hs (mem_product.mp hh).2)⟩
  obtain ⟨t,ht,hcount⟩ := heavy S (by omega : 0<4*M+1) f (by
    intro p hp; have := bounds hp; dsimp [f]; omega)
  let C : Finset ℕ := {0,1,2}
  let off (i : ℕ) := if i=0 then 0 else if i=1 then M else t
  let g (i : ℕ) := shift (off i) D
  let H := glue (16*M) C g
  have oo (i) : off i ≤ 4*M := by dsimp [off]; split <;> (try split) <;> omega
  have small (i) (_ : i∈C) e (he : e∈g i) : 2*e<16*M := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    have := mem_Icc.mp (hs hv); have := oo i; omega
  have hsub : H⊆Icc 1 (37*M) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    have vbound := mem_Icc.mp (hs hv)
    have ob := oo i
    simp only [C,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp <;> omega
  have hcard : H.card=3*D.card := by
    rw [show H=glue (16*M) C g from rfl,glue_card _ _ _ (by omega) (by
      intro i hi e he; have := small i hi e he; omega)]
    simp [C,g]
  refine ⟨H,hsub,four_glue (by omega) small (by
    intro x hx y hy z hz w hw p q
    simp only [C,mem_insert,mem_singleton] at hx hy hz hw
    omega) (fun i _ => shift_four _ hd),hcard,?_⟩
  have belong (i) (hi : i∈C) (v) (hv : v∈D) : 16*M*i + (off i+v) ∈ H :=
    mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨_,mem_image_of_mem _ hv,rfl⟩⟩
  have inj : (S.filter (fun p => f p=t)).card ≤ (forward H).card := by
    apply card_le_card_of_injOn (fun p : Tr => (p.1,17*M+p.2.1,32*M+t+p.2.2))
    · intro p hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      obtain ⟨ha,hbc⟩ := coord hp
      obtain ⟨hb,hc⟩ := mem_product.mp hbc
      have h₀ := belong 0 (by simp [C]) _ ha
      have h₁ := belong 1 (by simp [C]) _ hb
      have h₂ := belong 2 (by simp [C]) _ hc
      simp [off] at h₀ h₁ h₂
      have bb := bounds hp
      dsimp [f] at eq
      apply mem_filter.mpr
      constructor
      · apply mem_ord.mpr
        refine ⟨h₀, ?_, ?_, ?_⟩
        · convert h₁ using 1; omega
        · convert h₂ using 1; omega
        · omega
      · change p.1<17*M+p.2.1; omega
    · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ eq
      simpa using eq
  rw [edge_count (hsub.trans (Icc_subset_Icc_right hn))]
  have hc : S.card=D.card^3 := by simp [S,pow_succ,Nat.mul_assoc]
  rw [←hc]
  exact hcount.trans (Nat.mul_le_mul_left _ inj)

-- The larger fixed cutoff allows the coarse edge bound n².
theorem rich (n : ℕ) (hn : 32768 ≤ n) :
    let I := Icc 1 n
    let E := ((I ×ˢ I).filter (fun p => p.1+2*p.2≤n)).image
      (fun p => {p.1,p.1+p.2,p.1+2*p.2})
    ∃ X : Finset ℕ, X ⊆ Icc 1 (n/4) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧
      r 4 n ≤ 32768*X.card ∧
      9*E.card*X.card.choose 3 ≤ (E.filter (·⊆X)).card*n.choose 3 := by
  classical
  change ∃ X : Finset ℕ, X ⊆ Icc 1 (n/4) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧
    r 4 n ≤ 32768*X.card ∧ 9*(edges n).card*X.card.choose 3 ≤
      ((edges n).filter (·⊆X)).card*n.choose 3
  let M := n/16384
  have hm : 0<M := by dsimp [M]; omega
  have space : 37*M≤n/4 := by dsimp [M]; omega
  obtain ⟨D,hs,hfree,hsize⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (by decide : 1<4) M
  obtain ⟨X,sub,fr,size,cross⟩ := richBlock hm (space.trans (Nat.div_le_self _ _)) D hs (free_four hfree)
  refine ⟨X,sub.trans (Icc_subset_Icc_right space),?_,?_,?_⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1<4)
    rintro ⟨x,d,hd,h⟩
    have h₀ : x∈X := by simpa using h 0 (by decide)
    have h₁ : x+d∈X := by simpa using h 1 (by decide)
    have hh := fr _ h₀ _ h₁ _ (h 2 (by decide)) _ (h 3 (by decide)) (by omega) (by omega)
    omega
  · have mult (j : ℕ) : r 4 (j*M) ≤ j*r 4 M := by
      induction j with
      | zero =>
        obtain ⟨B,hB,_,hb⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (by decide : 1<4) 0
        have hc : B.card ≤ 0 := (card_le_card hB).trans_eq (Nat.card_Icc 1 0)
        simpa [←hb] using hc
      | succ j ih =>
        rw [Nat.succ_mul,Nat.succ_mul]
        exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le _ _ _).trans (Nat.add_le_add_right ih _)
    have hnm : n≤32768*M := by dsimp [M]; omega
    have le := (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hnm).trans (mult 32768)
    change r 4 n ≤ 32768*r 4 M at le
    rw [←hsize] at le
    exact le.trans (Nat.mul_le_mul_left _ (by omega))
  · have ec : (edges n).card ≤ n*n := by
      apply card_image_le.trans
      exact (card_filter_le _ _).trans (by simp)
    have nc : n^3 ≤ 12*n.choose 3 := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 6≤n by omega)
      rw [hv]
      have hf := Nat.descFactorial_eq_factorial_mul_choose (6+v) 3
      norm_num [Nat.descFactorial_succ] at hf
      simp only [show 6+v-2=4+v by omega] at hf
      nlinarith
    let e := ((edges n).filter (·⊆X)).card
    change D.card^3 ≤ (4*M+1)*e at cross
    change 9*(edges n).card*X.card.choose 3 ≤ e*n.choose 3
    have const : 9*27*12*(4*M+1) ≤ n := by dsimp [M]; omega
    have big : (9*27*12*(4*M+1))*(n*n)*e ≤ n^3*e := by
      calc
        _ ≤ n*(n*n)*e := by gcongr
        _ = _ := by ring
    have product := Nat.mul_le_mul_right e nc
    have xc := Nat.choose_le_pow X.card 3
    rw [size] at xc
    have ex := Nat.mul_le_mul ec xc
    have ce := Nat.mul_le_mul_left (9*27*12*(n*n)) cross
    rw [size]
    nlinarith only [ex,ce,big,product]
end Bulk70940




namespace Bulk70940
open Finset

theorem selectMultiplier {α : Type*} (F : Finset α) (step : α → ℕ) (M N : ℕ)
    (hm : 0 < M) (hd : ∀ x ∈ F, 0 < step x ∧ step x ≤ N) :
    ∃ P t : ℕ, 0 < P ∧
      M*(F.filter (fun x => ¬ (P ≤ M*((t*step x)%P) ∧ M*((t*step x)%P) ≤ M*P-P))).card ≤ 2*F.card := by
  classical
  obtain ⟨P,hP,pp⟩ := Nat.exists_infinite_primes (N+M+2)
  have hp := pp.pos
  let k := (P-1)/M
  let S := Finset.Icc 1 (P-1)
  let B := Finset.Icc 1 k ∪ Finset.Ico (P-k) P
  let bad := fun d : ℕ => S.filter (fun t => t*d%P ∈ B)
  have hk : k*M ≤ P-1 := Nat.div_mul_le_self _ _
  have kp : k ≤ P := (Nat.div_le_self _ _).trans (by omega)
  have bound (d : ℕ) (hd : 0 < d) (hlt : d ≤ N) : (bad d).card ≤ 2*k := by
    have cop := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
    calc
      _ ≤ B.card := by
        apply Finset.card_le_card_of_injOn (fun t => t*d%P)
        · intro t ht
          exact (Finset.mem_filter.mp ht).2
        · intro x hx y hy he
          have xx := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have yy := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
          exact (Nat.ModEq.cancel_right_of_coprime cop he).eq_of_lt_of_lt (by omega) (by omega)
      _ ≤ _ := by
        apply (Finset.card_union_le _ _).trans
        simp [Nat.card_Icc, Nat.card_Ico]
        omega
  let losses (t : ℕ) := (F.filter (fun x => t ∈ bad (step x))).card
  have sum_bound : ∑ t ∈ S, losses t ≤ F.card*(2*k) := calc
    _ = ∑ t ∈ S, ∑ x ∈ F, if t ∈ bad (step x) then 1 else 0 := by simp [losses]
    _ = ∑ x ∈ F, ∑ t ∈ S, if t ∈ bad (step x) then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ x ∈ F, 2*k := by
      apply Finset.sum_le_sum
      intro x hx
      have sub : S ∩ bad (step x) ⊆ bad (step x) := inter_subset_right
      simpa using (card_le_card sub).trans (bound _ (hd x hx).1 (hd x hx).2)
    _ = _ := by simp
  have sCard : S.card=P-1 := by simp [S,Nat.card_Icc]
  have sn : S.Nonempty := by exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨t,ht,minimal⟩ := S.exists_min_image losses sn
  have minbound : S.card*losses t ≤ F.card*(2*k) := by
    simpa using (sum_le_sum (fun u (hu : u ∈ S) => minimal u hu)).trans sum_bound
  have lossbound : M*losses t ≤ 2*F.card := by
    have h := Nat.mul_le_mul_left M minbound
    rw [sCard] at h
    have hh := Nat.mul_le_mul_left (2*F.card) hk
    have cmp : (P-1)*(M*losses t) ≤ (P-1)*(2*F.card) := by nlinarith only [h,hh]
    exact Nat.le_of_mul_le_mul_left cmp (by omega)
  refine ⟨P,t,hp,le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) lossbound⟩
  intro x hx
  obtain ⟨hxF,hnotsafe⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxF, mem_filter.mpr ⟨ht,?_⟩⟩
  by_contra ne
  apply hnotsafe
  let d := step x
  obtain ⟨hd,dd⟩ := hd x hxF
  change t*d%P ∉ B at ne
  change 0<d at hd
  change d≤N at dd
  change P ≤ M*((t*d)%P) ∧ M*((t*d)%P) ≤ M*P-P
  have tt := Finset.mem_Icc.mp ht
  have nz : t*d%P ≠ 0 := by
    intro hz
    rcases pp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt hd (by omega) h
  have rr := Nat.mod_lt (t*d) hp
  simp [B] at ne
  have kk := Nat.lt_mul_div_succ (P-1) hm
  have lo : k+1 ≤ t*d%P := by omega
  have hi : t*d%P+(k+1) ≤ P := by omega
  change P-1 < M*(k+1) at kk
  have kk2 : P ≤ M*(k+1) := by omega
  constructor
  · exact kk2.trans (Nat.mul_le_mul_left M lo)
  · have hh := Nat.mul_le_mul_left M hi
    have mp : P ≤ M*P := by simpa using Nat.mul_le_mul_right P hm
    rw [Nat.mul_add] at hh
    omega

end Bulk70940



namespace Bulk70940

def Safe (M P t d : ℕ) : Prop := P ≤ M*((t*d)%P) ∧ M*((t*d)%P) ≤ M*P-P

private theorem cells (M P t : ℕ) (hm : 0 < M) (hp : 0 < P) :
    ∃ u : ℕ → Fin M, ∀ a d, Safe M P t d → u a ≠ u (a+d) ∧
      ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ (↑M : ℤ) ∣ ((u a).val : ℤ) + (u (a+2*d)).val - 2*(u (a+d)).val - e := by
  let x : ℚ := M*t/(P : ℚ)
  let f (a : ℕ) : ℤ := ⌊x*a⌋
  let u (a : ℕ) : Fin M := ⟨(f a % M).toNat, by
    have h := Int.emod_lt_of_pos (f a) (show (0:ℤ) < M by exact_mod_cast hm)
    omega⟩
  have val (a) : ((u a).val : ℤ) = f a % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨u,fun a d hh => ?_⟩
  obtain ⟨lo,hi⟩ := hh
  let q : ℤ := ↑(t*d/P)
  let r : ℕ := t*d%P
  have mpos : P ≤ M*P := by simpa using Nat.mul_le_mul_right P hm
  have hhi : M*r+P ≤ M*P := by dsimp [r]; omega
  have eq : x*d = (M:ℚ)*q + M*r/P := by
    have hh' : (r:ℚ) + P*q = t*d := by
      have hnat := congrArg (fun n : ℕ => (n : ℚ)) (Nat.mod_add_div (t*d) P)
      simpa only [r,q, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hnat
    dsimp [x]
    field_simp
    nlinarith [congrArg (fun z : ℚ => (M:ℚ)*z) hh']
  have lp : (1:ℚ) ≤ M*r/P := (le_div_iff₀ (by exact_mod_cast hp)).mpr (by simpa using (show (P:ℚ) ≤ M*r by exact_mod_cast lo))
  have up : (M:ℚ)*r/P ≤ M-1 := (div_le_iff₀ (by exact_mod_cast hp)).mpr (by
    have : (M:ℚ)*r+P ≤ M*P := by exact_mod_cast hhi
    linarith)
  have fl (n : ℕ) : (f n : ℚ) ≤ x*n ∧ x*n < f n + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have A := fl a
  have B := fl (a+d)
  have C := fl (a+2*d)
  push_cast at B C
  constructor
  · intro he
    have he' : f a % M = f (a+d) % M := by simpa only [← val] using congrArg (fun z : Fin M => (z.val : ℤ)) he
    have L : (M:ℤ)*q < f (a+d)-f a := by exact_mod_cast (show (M:ℚ)*q < f (a+d)-(f a:ℚ) by linarith only [A.1,B.2, A.2,B.1,eq,lp])
    have U : f (a+d)-f a < (M:ℤ)*(q+1) := by exact_mod_cast (show (f (a+d):ℚ)-f a < (M:ℚ)*(q+1) by linarith only [A.2,B.1,eq,up])
    have E := Int.emod_add_mul_ediv (f a) (M:ℤ)
    have F := Int.emod_add_mul_ediv (f (a+d)) (M:ℤ)
    by_cases h : f (a+d)/M-f a/M ≤ q
    · nlinarith only [E,F,he',L,U,mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ M by positivity)]
    · nlinarith only [E,F,he',L,U,mul_le_mul_of_nonneg_left (show q+1 ≤ f (a+d)/M-f a/M by omega) (show (0:ℤ) ≤ M by positivity)]
  · let e := f a + f (a+2*d) - 2*f (a+d)
    have L : (-2:ℤ) < e := by dsimp [e]; exact_mod_cast (show (-2:ℚ) < f a + (f (a+2*d):ℚ) - 2*f (a+d) by linarith only [A.2,C.2,B.1])
    have U : e < (2:ℤ) := by dsimp [e]; exact_mod_cast (show (f a:ℚ) + f (a+2*d) - 2*f (a+d) < 2 by linarith only [A.1,C.1,B.2])
    refine ⟨e,by omega,by omega,?_⟩
    simp only [val, Int.emod_def]
    exact ⟨-(f a/M) - f (a+2*d)/M + 2*(f (a+d)/M), by dsimp [e]; ring⟩

namespace StepPalette

def mask (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => 2 * mask b h (x/b) + (if x%b < b/2 then 0 else 1)

def norm (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => (x%b)^2 + norm b h (x/b)

theorem mask_lt (b h x : ℕ) : mask b h x < 2^h := by
  induction h generalizing x with
  | zero => simp [mask]
  | succ h ih =>
    have := ih (x/b)
    simp only [mask, pow_succ]
    split <;> omega

theorem norm_le (b h x : ℕ) (hb : 0<b) : norm b h x ≤ h*b^2 := by
  induction h generalizing x with
  | zero => simp [norm]
  | succ h ih =>
    have hl := Nat.mod_lt x hb
    have hp : (x%b)^2 ≤ b^2 := Nat.pow_le_pow_left hl.le _
    simp only [norm, Nat.succ_mul]
    have := ih (x/b)
    omega

theorem digit_convex (k h x y z : ℕ) (hk : 0<k)
    (hx : x < (2*k)^h) (hy : y < (2*k)^h) (hz : z < (2*k)^h)
    (hm : mask (2*k) h x = mask (2*k) h y)
    (hn : mask (2*k) h y = mask (2*k) h z)
    (hd : ((2*k : ℕ) : ℤ)^h ∣ (x:ℤ)+z-2*y) :
    2*norm (2*k) h y ≤ norm (2*k) h x + norm (2*k) h z ∧
    (2*norm (2*k) h y = norm (2*k) h x + norm (2*k) h z → x=y) := by
  induction h generalizing x y z with
  | zero => simp_all [norm]
  | succ h ih =>
    let b := 2*k
    have hb : 0<b := by dsimp [b]; omega
    change mask b (h+1) x = mask b (h+1) y at hm
    change mask b (h+1) y = mask b (h+1) z at hn
    simp only [mask] at hm hn
    have half : b/2=k := by dsimp [b]; omega
    rw [half] at hm hn
    have mxy : mask b h (x/b) = mask b h (y/b) := by split at hm <;> split at hm <;> omega
    have myz : mask b h (y/b) = mask b h (z/b) := by split at hn <;> split at hn <;> omega
    have bounds : -(b:ℤ) < (x%b:ℕ)+(z%b:ℕ)-2*(y%b:ℕ) ∧
        ((x%b:ℕ):ℤ)+(z%b:ℕ)-2*(y%b:ℕ)<b := by
      have X := Nat.mod_lt x hb
      have Y := Nat.mod_lt y hb
      have Z := Nat.mod_lt z hb
      change 2*k>0 at hb
      have eqb : b=2*k := rfl
      split at hm <;> split at hm <;> split at hn <;> split at hn <;> omega
    obtain ⟨w,hw⟩ := hd
    change (x:ℤ)+z-2*y = (b:ℤ)^(h+1)*w at hw
    have decomp (t : ℕ) : (t:ℤ) = (b:ℤ)*(t/b:ℕ)+(t%b:ℕ) := by
      exact_mod_cast (Nat.div_add_mod t b).symm
    let v : ℤ := (b:ℤ)^h*w - ((x/b:ℕ)+(z/b:ℕ)-2*((y/b:ℕ):ℤ))
    have eqv : ((x%b:ℕ):ℤ)+(z%b:ℕ)-2*(y%b:ℕ) = (b:ℤ)*v := by
      unfold v
      rw [pow_succ] at hw
      linear_combination hw - decomp x - decomp z + 2 * decomp y
    have vz : v=0 := by
      by_contra! ne
      rcases lt_or_gt_of_ne ne with neg|pos
      · have := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (show (0:ℤ)≤b by positivity)
        omega
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (show (0:ℤ)≤b by positivity)
        omega
    have mid : x%b+z%b=2*(y%b) := by rw [vz,mul_zero] at eqv; omega
    have small (t : ℕ) (ht : t<b^(h+1)) : t/b<b^h := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [pow_succ] using ht)
    have ihresult : 2*norm b h (y/b) ≤ norm b h (x/b) + norm b h (z/b) ∧ (2*norm b h (y/b) = norm b h (x/b) + norm b h (z/b) → x/b=y/b) := ih (x/b) (y/b) (z/b) (small x hx) (small y hy) (small z hz) mxy myz
      ⟨w,by change (↑(x/b):ℤ)+↑(z/b)-2*↑(y/b)=(b:ℤ)^h*w; dsimp [v] at vz; omega⟩
    have shell (X Y Z : ℕ) (midpoint : X+Z=2*Y) :
        2*Y^2 ≤ X^2+Z^2 ∧ (2*Y^2=X^2+Z^2 → X=Y) := by
      have m : (X:ℤ)+Z=2*Y := by exact_mod_cast midpoint
      have id : (X:ℤ)^2+(Z:ℤ)^2-2*(Y:ℤ)^2=2*((X:ℤ)-Y)^2 := by
        linear_combination ((Z:ℤ)-X+2*Y)*m
      constructor
      · exact_mod_cast (show 2*(Y:ℤ)^2 ≤ (X:ℤ)^2+(Z:ℤ)^2 by nlinarith only [id,sq_nonneg ((X:ℤ)-Y)])
      · intro e
        have e' : 2*(Y:ℤ)^2=(X:ℤ)^2+(Z:ℤ)^2 := by exact_mod_cast e
        have zero : ((X:ℤ)-Y)^2=0 := by linarith only [id,e']
        have : (X:ℤ)-Y=0 := by simpa using zero
        omega
    obtain ⟨sq,strict⟩ := shell _ _ _ mid
    change 2*((y%b)^2+norm b h (y/b)) ≤ (x%b)^2+norm b h (x/b)+((z%b)^2+norm b h (z/b)) ∧
      (2*((y%b)^2+norm b h (y/b)) = (x%b)^2+norm b h (x/b)+((z%b)^2+norm b h (z/b)) → x=y)
    constructor
    · omega
    · intro eq
      have top := ihresult.2 (by omega)
      have low := strict (by omega)
      have X := Nat.div_add_mod x b
      have Y := Nat.div_add_mod y b
      rw [top,low] at X
      omega
end StepPalette

open StepPalette in
theorem palette (k h P t : ℕ) (hk : 0 < k) (hh : 0 < h) (hp : 0 < P) :
    let b := 2*k
    ∃ f : ℕ → Fin (2*(2^h*(h*b^2+1))), ∀ a d, Safe (b^h) P t d →
      f a = f (a+d) → f (a+d) = f (a+2*d) → False := by
  classical
  let b := 2*k
  have bk : b=2*k := rfl
  have hb : 0<b := by dsimp [b]; omega
  let M := b^h
  obtain ⟨u,hu⟩ := cells M P t (pow_pos hb _) hp
  let C := Fin 2 × Fin (2^h) × Fin (h*b^2+1)
  let f (x : ℕ) : C := (⟨(u x).val%2, Nat.mod_lt _ (by decide)⟩,
    ⟨mask b h (u x).val, mask_lt ..⟩, ⟨norm b h (u x).val, Nat.lt_succ_of_le (norm_le _ _ _ hb)⟩)
  have card : Fintype.card C = 2*(2^h*(h*b^2+1)) := by simp [C]
  let enc := (Fintype.equivFin C).trans (finCongr card)
  refine ⟨fun x => enc (f x), ?_⟩
  intro a d hD e1 e2
  have p := enc.injective e1
  have q := enc.injective e2
  let x := (u a).val
  let y := (u (a+d)).val
  let z := (u (a+2*d)).val
  have p1 : x%2=y%2 := congrArg (fun v : C => v.1.val) p
  have q1 : y%2=z%2 := congrArg (fun v : C => v.1.val) q
  have p2 : mask b h x=mask b h y := congrArg (fun v : C => v.2.1.val) p
  have q2 : mask b h y=mask b h z := congrArg (fun v : C => v.2.1.val) q
  have p3 : norm b h x=norm b h y := congrArg (fun v : C => v.2.2.val) p
  have q3 : norm b h y=norm b h z := congrArg (fun v : C => v.2.2.val) q
  obtain ⟨hne,e,he,he',w,hw⟩ := hu a d hD
  change (x:ℤ)+z-2*y-e=(M:ℤ)*w at hw
  have me : 2 ∣ M := by
    change 2 ∣ b^h
    apply dvd_pow
    · exact ⟨_,bk⟩
    · omega
  obtain ⟨v,hv⟩ := me
  have hv' : (M:ℤ)=2*(v:ℤ) := by exact_mod_cast hv
  have parity := hw
  rw [hv',mul_assoc] at parity
  have ez : e=0 := by omega
  have dv : (b:ℤ)^h ∣ (x:ℤ)+z-2*y := ⟨w,by simpa [ez,M] using hw⟩
  have hxa : x<b^h := (u a).isLt
  have hya : y<b^h := (u (a+d)).isLt
  have hza : z<b^h := (u (a+2*d)).isLt
  have res := digit_convex (k) h x y z hk
    (bk ▸ hxa) (bk ▸ hya) (bk ▸ hza)
    (bk ▸ p2) (bk ▸ q2) (bk ▸ dv)
  rw [←bk] at res
  exact hne (Fin.ext (res.2 (by omega)))

end Bulk70940


namespace Bulk70940
open Finset

theorem largestClass {H : ℕ} (hH : 0 < H) (X : Finset ℕ) (f : ℕ → Fin H) :
    ∃ i : Fin H, X.card ≤ H*(X.filter (fun x => f x=i)).card := by
  classical
  let F (i : Fin H) := (X.filter (fun x => f x=i)).card
  obtain ⟨i,_,hi⟩ := (univ : Finset (Fin H)).exists_max_image F ⟨⟨0,hH⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    _ = ∑ x ∈ X, ∑ j : Fin H, if f x=j then 1 else 0 := by simp
    _ = ∑ j : Fin H, ∑ x ∈ X, if f x=j then 1 else 0 := sum_comm
    _ ≤ ∑ _j : Fin H, F i := by
      apply sum_le_sum
      intro j hj
      simpa [F] using hi j hj
    _ = _ := by simp [F]

end Bulk70940

namespace Bulk70940
open Finset
theorem thin {n k h : ℕ} (hk : 0<k) (hh : 0<h) (X : Finset ℕ) (sub : X⊆Icc 1 n) :
    let b := 2*k
    ∃ Y ⊆ X, X.card ≤ (2*(2^h*(h*b^2+1)))*Y.card ∧
      b^h*((edges n).filter (·⊆Y)).card ≤ 2*X.card^2 := by
  classical
  let b := 2*k
  let M := b^h
  let H := 2*(2^h*(h*b^2+1))
  let d (t : Tr) := t.2.1-t.1
  have dh : ∀ t ∈ forward X, 0<d t ∧ d t ≤ n := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨_,hy,_,_⟩ := mem_ord.mp ht
    have := (mem_Icc.mp (sub hy)).2
    change x<y at lt
    change 0<y-x ∧ y-x≤n
    omega
  have hm : 0<M := by dsimp [M,b]; positivity
  obtain ⟨P,t,hp,bound⟩ := selectMultiplier (forward X) d M n hm dh
  obtain ⟨f,hf⟩ := palette k h P t hk hh hp
  obtain ⟨i,hi⟩ := largestClass (H:=H) (by dsimp [H]; positivity) X f
  let Y := X.filter (fun x => f x=i)
  have ysub : Y ⊆ X := filter_subset _ _
  refine ⟨Y,ysub,hi,?_⟩
  rw [edge_count (ysub.trans sub)]
  have contained : forward Y ⊆ (forward X).filter (fun e => ¬ (P ≤ M*((t*d e)%P) ∧ M*((t*d e)%P) ≤ M*P-P)) := by
    rintro ⟨x,y,z⟩ he
    obtain ⟨he,lt⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hz,eq⟩ := mem_ord.mp he
    change x<y at lt
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ord.mpr ⟨ysub hx,ysub hy,ysub hz,eq⟩,lt⟩,?_⟩
    intro safe
    have h1 : x+(y-x)=y := by omega
    have h2 : x+2*(y-x)=z := by omega
    apply hf x (y-x) safe
    · rw [h1]; exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · rw [h1,h2]; exact (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  have fc : (forward X).card ≤ X.card^2 := calc
    _ ≤ (X ×ˢ X).card := by
      apply card_le_card_of_injOn (fun e : Tr => (e.1,e.2.1))
      · rintro ⟨x,y,z⟩ he
        obtain ⟨hx,hy,_,_⟩ := mem_ord.mp (mem_filter.mp he).1
        exact mem_product.mpr ⟨hx,hy⟩
      · rintro ⟨x,y,z⟩ he ⟨u,v,w⟩ hg e
        obtain ⟨_,_,_,p⟩ := mem_ord.mp (mem_filter.mp he).1
        obtain ⟨_,_,_,q⟩ := mem_ord.mp (mem_filter.mp hg).1
        change (x,y)=(u,v) at e
        cases e
        have : z=w := by omega
        subst w
        rfl
    _ = _ := by simp [pow_two]
  exact (Nat.mul_le_mul_left M (card_le_card contained)).trans (bound.trans (Nat.mul_le_mul_left 2 fc))
end Bulk70940


namespace Bulk70940

theorem parameters (η : ℝ) (hη : 0<η) (C : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ m : ℕ, ∃ k h : ℕ, 0<k ∧ 0<h ∧
      let b := 2*k
      let H := 2*(2^h*(h*b^2+1))
      C*2^m*H^3 ≤ b^h ∧ (H:ℝ)*((1:ℝ)/2^m)^η ≤ K := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2/η)
  have prod : 2 < (l:ℝ)*η := (div_lt_iff₀ hη).mp hl
  have lp : 0<l := by
    by_contra! hh
    have e : l=0 := by omega
    norm_num [e] at prod
  let h := l+7
  let A := 2*(2^h*(h+1))
  let D := C*A^3*2^l+1
  refine ⟨(A*(2*D)^2 : ℕ),by dsimp [A,D]; positivity,?_⟩
  intro m
  let q := m/l
  let k := D*2^q
  let b := 2*k
  let H := 2*(2^h*(h*b^2+1))
  have kp : 0<k := by dsimp [k,D]; positivity
  have bp : 0<b := by dsimp [b]; omega
  have hb : H ≤ A*b^2 := by
    have one : 1 ≤ b^2 := pow_pos bp _
    dsimp [H,A]
    nlinarith only [Nat.mul_le_mul_left (2*2^h) one]
  refine ⟨k,h,kp,by dsimp [h]; omega,?_,?_⟩
  · have mlt : m ≤ q*l+l := by
      have := Nat.mod_add_div m l
      have := Nat.mod_lt m lp
      dsimp [q]; nlinarith
    have shift : 2^m ≤ (2^q)^l*2^l := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) mlt
    have kbig : 2^q ≤ b := by
      change 2^q≤2*(D*2^q)
      have hp : 1≤D := Nat.succ_pos _
      have hw := Nat.mul_le_mul_right (2^q) hp
      simp only [one_mul] at hw
      omega
    have coeff : C*A^3*2^l ≤ b := by
      have qb : 1≤2^q := Nat.one_le_two_pow
      have := Nat.mul_le_mul_left D qb
      change C*A^3*2^l≤2*(D*2^q)
      simp only [Nat.mul_one] at this
      have dd : C*A^3*2^l < D := Nat.lt_succ_self _
      omega
    have bm := Nat.mul_le_mul (Nat.pow_le_pow_left kbig l) coeff
    have cm := Nat.mul_le_mul_left (C*A^3) shift
    have fin := Nat.mul_le_mul_right (b^6) (show C*A^3*2^m ≤ b^l*b by nlinarith only [bm,cm])
    have last := Nat.mul_le_mul_left (C*2^m) (Nat.pow_le_pow_left hb 3)
    change C*2^m*H^3 ≤ b^(l+7)
    rw [pow_add]
    nlinarith only [last,fin]
  · have qle : q*l ≤ m := Nat.div_mul_le_self _ _
    have qreal : (q:ℝ)*l ≤ m := by exact_mod_cast qle
    have eta : (2:ℝ)*q ≤ m*η := by
      nlinarith only [mul_le_mul_of_nonneg_left prod.le (show (0:ℝ)≤q by positivity),
        mul_le_mul_of_nonneg_right qreal hη.le]
    have ex := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) eta
    have natural : ((2^q:ℕ):ℝ)^2 ≤ ((2:ℝ)^m)^η := by
      push_cast
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2) m η]
      calc
        ((2:ℝ)^q)^2 = (2:ℝ)^(q*2) := (pow_mul _ _ _).symm
        _ = (2:ℝ)^(2*(q:ℝ)) := by rw [←Real.rpow_natCast]; push_cast; rw [mul_comm]
        _ ≤ _ := ex
    have den : 0 < ((2:ℝ)^m)^η := Real.rpow_pos_of_pos (by positivity) _
    change (H:ℝ)*((1:ℝ)/2^m)^η ≤ _
    rw [one_div,Real.inv_rpow (by positivity),←div_eq_mul_inv,div_le_iff₀ den]
    have bound : (H:ℝ) ≤ (A:ℝ)*b^2 := by exact_mod_cast hb
    have ident : (b:ℝ) = (2*D)*(2^q:ℕ) := by dsimp [b,k]; push_cast; ring
    push_cast
    rw [ident] at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_left natural (show (0:ℝ)≤A*(2*D)^2 by positivity)]
end Bulk70940

namespace Bulk70940
open Finset

theorem choose3 (n : ℕ) : 6*n.choose 3=n*(n-1)*(n-2) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using eq.symm

theorem lowSign {n a z : ℕ} (hn : 16 ≤ n) (ha : 14 ≤ a) (hz : 1024*n*z ≤ a^3) :
    z*n.choose 3 ≤ (edges n).card*a.choose 3 := by
  let I := Icc 1 n
  let J := Icc 1 (n/4)
  have ec : (n/4)^2 ≤ (edges n).card := calc
    _ = (J ×ˢ J).card := by simp [J,Nat.card_Icc,pow_two]
    _ ≤ (forward I).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.1+p.2,p.1+2*p.2))
      · rintro ⟨x,d⟩ hp
        obtain ⟨hx,hd⟩ := mem_product.mp hp
        obtain ⟨xl,xu⟩ := mem_Icc.mp hx
        obtain ⟨dl,du⟩ := mem_Icc.mp hd
        apply mem_filter.mpr
        refine ⟨mem_ord.mpr ⟨mem_Icc.mpr ⟨xl,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,?_⟩
        change x<x+d; omega
      · rintro ⟨x,d⟩ _ ⟨y,e⟩ _ he
        change (x,x+d,x+2*d)=(y,y+e,y+2*e) at he
        simp only [Prod.mk.injEq] at he ⊢
        exact ⟨he.1,by omega⟩
    _ = _ := by
      rw [←edge_count (show I⊆Icc 1 n from Subset.rfl)]
      apply congrArg card
      apply filter_true_of_mem
      intro e he
      obtain ⟨⟨x,d⟩,hp,rfl⟩ := mem_image.mp he
      obtain ⟨pair,upper⟩ := mem_filter.mp hp
      obtain ⟨hx,hd⟩ := mem_product.mp pair
      obtain ⟨xl,xu⟩ := mem_Icc.mp hx
      change x+2*d≤n at upper
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hx,mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,upper⟩⟩
  have e64 : n^2 ≤ 64*(edges n).card := calc
    _ ≤ (8*(n/4))^2 := Nat.pow_le_pow_left (by omega) _
    _ = 64*(n/4)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ec
  have ca := choose3 a
  have cn := choose3 n
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  have al : (14+u)^3 ≤ 8*(6*(14+u).choose 3) := by
    rw [ca]; simp only [show 14+u-1=13+u by omega,show 14+u-2=12+u by omega]; nlinarith only [Nat.zero_le u,Nat.zero_le (u^2),Nat.zero_le (u^3)]
  have nu : 6*n.choose 3 ≤ n^3 := by
    rw [cn,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  have prod := Nat.mul_le_mul e64 al
  have lhs := Nat.mul_le_mul_left (n^2) hz
  have rhs := Nat.mul_le_mul_left z nu
  have bridge : 1024*n^3*z ≤ 64*(edges n).card*(8*(6*(14+u).choose 3)) := by
    nlinarith only [prod,lhs]
  nlinarith only [bridge,rhs,Nat.zero_le ((edges n).card * (14+u).choose 3)]
end Bulk70940

namespace Bulk70940
open Finset

theorem doubleChoose {a : ℕ} (ha : 14 ≤ a) : (2*a).choose 3 ≤ 9*a.choose 3 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  have ac := choose3 (14+u)
  have dc := choose3 (2*(14+u))
  rw [show 14+u-1=13+u by omega,show 14+u-2=12+u by omega] at ac
  rw [show 2*(14+u)-1=27+2*u by omega,show 2*(14+u)-2=26+2*u by omega] at dc
  nlinarith only [ac,dc,Nat.zero_le u,Nat.zero_le (u^2),Nat.zero_le (u^3)]

theorem selectHigh {n a : ℕ} (X : Finset ℕ) (ha : 14≤a) (ax : a≤X.card)
    (rich : 9*(edges n).card*X.card.choose 3 ≤ ((edges n).filter (·⊆X)).card*n.choose 3) :
    ∃ S⊆X, S.card=a ∧ (edges n).card*(2*a).choose 3 ≤ ((edges n).filter (·⊆S)).card*n.choose 3 := by
  classical
  let E := edges n
  let F := E.filter (·⊆X)
  let count (S : Finset ℕ) := (F.filter (·⊆S)).card
  have uniform : ∀ e∈F, e⊆X ∧ e.card=3 := by
    intro e he
    obtain ⟨he,sub⟩ := mem_filter.mp he
    refine ⟨sub,?_⟩
    obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp he
    change (x,d) ∈ (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun ad : ℕ × ℕ => ad.1+2*ad.2≤n) at h
    have pos : 1 ≤ d := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2).1
    change ({x,x+d,x+2*d} : Finset ℕ).card = 3
    have hx : x ∉ ({x+d,x+2*d} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]
      omega
    have hd : x+d ∉ ({x+2*d} : Finset ℕ) := by
      simp only [mem_singleton]
      omega
    rw [card_insert_of_notMem hx,card_insert_of_notMem hd,card_singleton]
  have mean := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.sum_induced_counts X F 3 a (by omega) uniform
  have nonempty : (X.powersetCard a).Nonempty := powersetCard_nonempty.mpr ax
  obtain ⟨S,hS,maximal⟩ := (X.powersetCard a).exists_max_image count nonempty
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
  have avg : F.card*(X.card-3).choose (a-3) ≤ (X.card.choose a)*count S := by
    rw [←mean]
    simpa [count] using (sum_le_sum (fun T (hT : T∈X.powersetCard a) => maximal T hT))
  have cnt : count S=(E.filter (·⊆S)).card := by
    unfold count
    apply congrArg card
    ext e
    simp only [F,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans sub⟩,h.2⟩⟩
  have ident := Nat.choose_mul (n:=X.card) (show 3≤a by omega)
  have p : 0<X.card.choose a := Nat.choose_pos ax
  have cmp : F.card*a.choose 3 ≤ X.card.choose 3*count S := by
    apply Nat.le_of_mul_le_mul_left (c:=X.card.choose a) _ p
    calc
      _ = F.card*(X.card.choose 3*(X.card-3).choose (a-3)) := by rw [←ident]; ring
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (X.card.choose 3) avg]
  have q : 0<X.card.choose 3 := Nat.choose_pos (by omega)
  refine ⟨S,sub,sz,?_⟩
  change E.card*(2*a).choose 3 ≤ (E.filter (·⊆S)).card*n.choose 3
  rw [←cnt]
  apply Nat.le_of_mul_le_mul_left (c:=X.card.choose 3) _ q
  change 9*E.card*X.card.choose 3 ≤ F.card*n.choose 3 at rich
  nlinarith only [Nat.mul_le_mul_right (a.choose 3) rich, Nat.mul_le_mul_right (n.choose 3) cmp,
    Nat.mul_le_mul_left (X.card.choose 3*E.card) (doubleChoose ha)]
end Bulk70940

namespace Bulk70940
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

theorem assemble
    (rich : ∀ n : ℕ, 32768≤n → ∃ X : Finset ℕ, X⊆Icc 1 (n/4) ∧
      (X:Set ℕ).IsAPOfLengthFree 4 ∧ r 4 n ≤ 32768*X.card ∧
      9*(edges n).card*X.card.choose 3 ≤ ((edges n).filter (·⊆X)).card*n.choose 3)
    (sample : ∀ {n a : ℕ} (X : Finset ℕ), 14≤a → a≤X.card →
      9*(edges n).card*X.card.choose 3 ≤ ((edges n).filter (·⊆X)).card*n.choose 3 →
      ∃ S⊆X, S.card=a ∧ (edges n).card*(2*a).choose 3 ≤ ((edges n).filter (·⊆S)).card*n.choose 3) :
    Transport70940.H1 := by
  classical
  intro η hη a₀
  obtain ⟨B,hB,params⟩ := parameters η hη (2*1024*32768)
  let N := max 14 a₀
  let K := 32768*(1+B)*(N+1:ℕ)
  have hK : 0<K := by dsimp [K]; positivity
  have Kbase : 32768*B ≤ K := by
    dsimp [K]; push_cast
    nlinarith only [hB.le, Nat.cast_nonneg (α:=ℝ) N, mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) N)]
  refine ⟨K,hK,?_⟩
  intro m n hn crossing
  let y := ((1:ℝ)/2^m)^η
  have yp : 0≤y := Real.rpow_nonneg (by positivity) _
  have yl : y≤1 := Real.rpow_le_one (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) hη.le
  have empty (small : (r 4 n : ℝ)*y≤K) :
      ∃ (X low high : Finset ℕ) (a : ℕ), X⊆Icc 1 (n/4) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧
      low⊆X ∧ high⊆X ∧ low.card=a ∧ high.card=a ∧ (r 4 n:ℝ)*y ≤ K*(a+1) ∧
      ((edges n).filter (·⊆low)).card*n.choose 3 ≤ (edges n).card*a.choose 3 ∧
      (edges n).card*(2*a).choose 3 ≤ ((edges n).filter (·⊆high)).card*n.choose 3 ∧ (a=0 ∨ a₀≤a) := by
    refine ⟨∅,∅,∅,0,empty_subset _,free_of_noAP (by decide : 1<4) ?_,Subset.rfl,Subset.rfl,rfl,rfl,by simpa using small,?_,by simp,Or.inl rfl⟩
    · rintro ⟨a,d,_,hs⟩; simpa using hs 0 (by decide)
    · have ez : (edges n).filter (· ⊆ (∅:Finset ℕ))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,sub⟩ := mem_filter.mp he
        obtain ⟨⟨x,d⟩,_,rfl⟩ := mem_image.mp he
        simpa using sub (show x∈({x,x+d,x+2*d}:Finset ℕ) by simp)
      rw [ez]; simp
  by_cases big : 32768 ≤ n
  · obtain ⟨X,xsub,xf,rx,xrich⟩ := rich n big
    have r34 : r 3 n ≤ r 4 n := by
      obtain ⟨S,ss,sf,sc⟩ := extremizer (by decide : 1<3) n
      rw [←sc]
      apply card_le_maxCard ss (free_of_noAP (by decide : 1<4) ?_)
      rintro ⟨x,d,hd,all⟩
      exact no_positive_step (by decide : 1<3) sf ⟨x,d,hd,fun i hi => all i (by omega)⟩
    obtain ⟨k,h,hk,hh,cap,size⟩ := params m
    let b := 2*k
    let H := 2*(2^h*(h*b^2+1))
    have subn : X⊆Icc 1 n := by intro x hx; obtain ⟨lo,hi⟩ := mem_Icc.mp (xsub hx); exact mem_Icc.mpr ⟨lo,by omega⟩
    obtain ⟨Y,ys,xy,thinbound⟩ := thin hk hh X subn
    change X.card≤H*Y.card at xy
    change (H:ℝ)*y ≤ B at size
    have control : (r 4 n:ℝ)*y ≤ 32768*B*Y.card := by
      have rc : (r 4 n:ℝ)≤32768*((H:ℝ)*Y.card) := by exact_mod_cast rx.trans (Nat.mul_le_mul_left _ xy)
      nlinarith only [mul_le_mul_of_nonneg_right rc yp,mul_le_mul_of_nonneg_right size (show (0:ℝ)≤32768*Y.card by positivity)]
    by_cases largeY : N≤Y.card
    · obtain ⟨Z,zs,zc,upper⟩ := sample X (le_trans (le_max_left ..) largeY) (card_le_card ys) xrich
      have nsize : n≤2^m*(32768*X.card) := crossing ▸ Nat.mul_le_mul_left _ (r34.trans rx)
      have pc : H^3*(1024*n*((edges n).filter (·⊆Y)).card) ≤ H^3*Y.card^3 := by
        change 2*1024*32768*2^m*H^3 ≤ b^h at cap
        change b^h*((edges n).filter (·⊆Y)).card ≤ 2*X.card^2 at thinbound
        let z := ((edges n).filter (·⊆Y)).card
        change _*(_*_*z) ≤ _
        have zbd : 2*1024*32768*2^m*H^3*z ≤ 2*X.card^2 := (Nat.mul_le_mul_right z cap).trans thinbound
        have cmp := Nat.mul_le_mul_right X.card zbd
        have nb := Nat.mul_le_mul_right (2*1024*H^3*z) nsize
        have cub := Nat.pow_le_pow_left xy 3
        nlinarith only [cmp,nb,cub]
      have hpos : 0<H^3 := by dsimp [H]; positivity
      have sign := lowSign (n:=n) (a:=Y.card) (by omega) ((le_max_left ..).trans largeY) (Nat.le_of_mul_le_mul_left pc hpos)
      refine ⟨X,Y,Z,Y.card,xsub,xf,ys,zs,rfl,zc,?_,sign,upper,Or.inr ((le_max_right ..).trans largeY)⟩
      exact control.trans (mul_le_mul Kbase (by simp : (Y.card:ℝ)≤Y.card+1) (by positivity) hK.le)
    · apply empty
      apply control.trans
      have yn : (Y.card:ℝ)≤N := by exact_mod_cast (by omega : Y.card≤N)
      dsimp [K]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left yn hB.le, Nat.cast_nonneg (α:=ℝ) N,hB.le]
  · apply empty
    obtain ⟨S,hs,_,sc⟩ := extremizer (by decide : 1<4) n
    have rn : r 4 n≤n := by simpa [sc] using card_le_card hs
    have rbound : (r 4 n:ℝ) ≤ 32768 := by exact_mod_cast (by omega : r 4 n≤32768)
    apply (show (r 4 n:ℝ)*y ≤ r 4 n by simpa using mul_le_mul_of_nonneg_left yl (Nat.cast_nonneg (r 4 n))).trans
    apply rbound.trans
    dsimp [K]; push_cast
    nlinarith only [hB.le,Nat.cast_nonneg (α:=ℝ) N,mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) N)]
end Bulk70940

private theorem transportChild1 : Transport70940.H1 := Bulk70940.assemble Bulk70940.rich Bulk70940.selectHigh


/-! Fixed-size tuning sets for ordinary positive-step three-term progressions.

The separation into bulk and correction cells is in yhay81's ExactTripleCounts.md
(desk note 274044). ThatServerGuy formulated this exact integer-tuning child in
reduction 70940. Here the rich cell is an explicit Cartesian power of eight
base-19 digits. Its 24 ordered midpoint triples per coordinate give an exact
denomination. Behrend's bound supplies labels and equal-cardinality empty options.
-/

namespace Tuning70940
open Finset

abbrev Tr := ℕ × ℕ × ℕ

def ordered (A : Finset ℕ) : Finset Tr :=
  (A ×ˢ (A ×ˢ A)).filter (fun t => t.1 + t.2.2 = 2*t.2.1)

@[simp] theorem mem_ord {A : Finset ℕ} {x y z : ℕ} :
    (x,y,z) ∈ ordered A ↔ x∈A ∧ y∈A ∧ z∈A ∧ x+z=2*y := by
  simp [ordered,and_assoc]

def fourFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, x+z=2*y → y+w=2*z → x=y

def glue (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ) :=
  C.biUnion fun i => (f i).image (fun x => M*i+x)

theorem unpack {M x : ℕ} {C : Finset ℕ} {f : ℕ → Finset ℕ}
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, e<M) :
    x∈glue M C f ↔ x/M∈C ∧ x%M∈f (x/M) := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hel := small i hi e he
    simpa [Nat.mul_add_div hm,Nat.div_eq_of_lt hel,Nat.mod_eq_of_lt hel,Nat.mul_add_mod] using And.intro hi he
  · rintro ⟨hi,he⟩
    exact mem_biUnion.mpr ⟨_,hi,mem_image.mpr ⟨_,he,Nat.div_add_mod x M⟩⟩

theorem split_eq {M x y z : ℕ}
    (hx : 2*(x%M)<M) (hy : 2*(y%M)<M) (hz : 2*(z%M)<M) (eq : x+z=2*y) :
    x/M+z/M=2*(y/M) ∧ x%M+z%M=2*(y%M) := by
  have hr : x%M+z%M<M := by omega
  have parts : M*(x/M+z/M)+(x%M+z%M)=M*(2*(y/M))+2*(y%M) := by
    calc
      _ = (M*(x/M)+x%M)+(M*(z/M)+z%M) := by ring
      _ = 2*(M*(y/M)+y%M) := by simpa only [Nat.div_add_mod] using eq
      _ = _ := by ring
  have low := congrArg (· % M) parts
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hy] at low
  have high := congrArg (· / M) parts
  have hm : 0<M := by omega
  simp only [Nat.mul_add_div hm,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hy,Nat.add_zero] at high
  exact ⟨high,low⟩

theorem four_glue {M : ℕ} {C : Finset ℕ} {f : ℕ → Finset ℕ}
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, 2*e<M)
    (hC : fourFree C) (hf : ∀ i∈C, fourFree (f i)) : fourFree (glue M C f) := by
  have un (x) := (unpack (x:=x) hm (fun i hi e he => lt_of_le_of_lt (by omega : e ≤ 2*e) (small i hi e he))).mp
  intro x hx y hy z hz w hw p q
  obtain ⟨cx,ex⟩ := un _ hx
  obtain ⟨cy,ey⟩ := un _ hy
  obtain ⟨cz,ez⟩ := un _ hz
  obtain ⟨cw,ew⟩ := un _ hw
  obtain ⟨p₁,p₂⟩ := split_eq (small _ cx _ ex) (small _ cy _ ey) (small _ cz _ ez) p
  obtain ⟨q₁,q₂⟩ := split_eq (small _ cy _ ey) (small _ cz _ ez) (small _ cw _ ew) q
  have eq₁ := hC _ cx _ cy _ cz _ cw p₁ q₁
  have eq₂ : z/M=x/M := by omega
  have eq₃ : w/M=x/M := by omega
  rw [←eq₁] at ey
  rw [eq₂] at ez
  rw [eq₃] at ew
  have el := hf _ cx _ ex _ ey _ ez _ ew p₂ q₂
  have X := Nat.div_add_mod x M
  have Y := Nat.div_add_mod y M
  rw [eq₁,el] at X
  omega

theorem glue_card (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ)
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, e<M) :
    (glue M C f).card = ∑ i∈C, (f i).card := by
  unfold glue
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i hi
    exact card_image_of_injective _ (fun x y h => Nat.add_left_cancel h)
  · intro i hi j hj ij
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨g,hg,eq⟩ := mem_image.mp hv'
    have H := congrArg (· / M) eq
    simp only [Nat.mul_add_div hm,Nat.div_eq_of_lt (small _ hi _ he),Nat.div_eq_of_lt (small _ hj _ hg),Nat.add_zero] at H
    exact ij H.symm

def map3 (f : ℕ → ℕ) (t : Tr) : Tr := (f t.1, f t.2.1, f t.2.2)

def encode3 (M : ℕ) (c e : Tr) : Tr :=
  (M*c.1+e.1, M*c.2.1+e.2.1, M*c.2.2+e.2.2)

def piece (f : ℕ → Finset ℕ) (c : Tr) : Finset Tr :=
  (f c.1 ×ˢ (f c.2.1 ×ˢ f c.2.2)).filter (fun t => t.1+t.2.2=2*t.2.1)

theorem ordered_glue (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ)
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, 2*e<M) :
    (ordered (glue M C f)).card = ∑ t ∈ ordered C, (piece f t).card := by
  let high := map3 (· / M)
  let low := map3 (· % M)
  have sm (i) (hi:i∈C) (e) (he:e∈f i) : e<M := by have := small i hi e he; omega
  have classify {t : Tr} (ht : t∈ordered (glue M C f)) :
      high t∈ordered C ∧ low t∈piece f (high t) := by
    rcases t with ⟨x,y,z⟩
    obtain ⟨hx,hy,hz,mid⟩ := mem_ord.mp ht
    obtain ⟨cx,ex⟩ := (unpack hm sm).mp hx
    obtain ⟨cy,ey⟩ := (unpack hm sm).mp hy
    obtain ⟨cz,ez⟩ := (unpack hm sm).mp hz
    obtain ⟨p,q⟩ := split_eq (small _ cx _ ex) (small _ cy _ ey) (small _ cz _ ez) mid
    exact ⟨mem_ord.mpr ⟨cx,cy,cz,p⟩,mem_filter.mpr ⟨mem_product.mpr ⟨ex,mem_product.mpr ⟨ey,ez⟩⟩,q⟩⟩
  rw [card_eq_sum_card_fiberwise (f:=high) (t:=ordered C) (fun t ht => (classify ht).1)]
  apply sum_congr rfl
  rintro ⟨a,b,c⟩ hc
  obtain ⟨ha,hb,hc,hm₁⟩ := mem_ord.mp hc
  apply card_nbij' low (encode3 M (a,b,c))
  · intro t ht
    obtain ⟨h,eq⟩ := mem_filter.mp ht
    exact eq ▸ (classify h).2
  · rintro ⟨i,j,k⟩ hi
    obtain ⟨h,hm₂⟩ := mem_filter.mp hi
    obtain ⟨hi,h⟩ := mem_product.mp h
    obtain ⟨hj,hk⟩ := mem_product.mp h
    have add (l) (hl:l∈C) (u) (hu:u∈f l) : M*l+u∈glue M C f :=
      mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨u,hu,rfl⟩⟩
    change i+k=2*j at hm₂
    apply mem_filter.mpr
    constructor
    · apply mem_ord.mpr
      refine ⟨add _ ha _ hi,add _ hb _ hj,add _ hc _ hk,?_⟩
      change M*a+i+(M*c+k)=2*(M*b+j)
      nlinarith only [congrArg (M*·) hm₁,hm₂]
    · simp [high,map3,encode3,Nat.mul_add_div hm,Nat.div_eq_of_lt (sm _ ha _ hi),
        Nat.div_eq_of_lt (sm _ hb _ hj), Nat.div_eq_of_lt (sm _ hc _ hk)]
  · rintro ⟨x,y,z⟩ ht
    have eq := (mem_filter.mp ht).2
    change (x/M,y/M,z/M) = (a,b,c) at eq
    obtain rfl : x/M=a := congrArg Prod.fst eq
    obtain rfl : y/M=b := congrArg (fun t : Tr => t.2.1) eq
    obtain rfl : z/M=c := congrArg (fun t : Tr => t.2.2) eq
    simp only [encode3,low,map3,Nat.div_add_mod]
  · rintro ⟨i,j,k⟩ hi
    obtain ⟨h,_⟩ := mem_filter.mp hi
    obtain ⟨hi,h⟩ := mem_product.mp h
    obtain ⟨hj,hk⟩ := mem_product.mp h
    simp only [low,map3,encode3,Nat.mul_add_mod,Nat.mod_eq_of_lt (sm _ ha _ hi),
      Nat.mod_eq_of_lt (sm _ hb _ hj),Nat.mod_eq_of_lt (sm _ hc _ hk)]

def digit : Finset ℕ := {0,1,2,4,5,7,8,9}
def cube : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => glue 19 (cube j) (fun _ => digit)

theorem digit_small (x) (hx:x∈digit) : 2*x<19 := by
  simp [digit] at hx; omega

theorem cube_card (j : ℕ) : (cube j).card=8^j := by
  induction j with
  | zero => simp [cube]
  | succ j ih =>
    rw [cube,glue_card _ _ _ (by decide) (by intro i hi e he; have := digit_small _ he; omega)]
    have h : digit.card=8 := by decide
    simp [h,ih,pow_succ]

theorem cube_ordered (j : ℕ) : (ordered (cube j)).card=24^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [cube,ordered_glue _ _ _ (by decide) (fun i hi => digit_small)]
    have h (t : Tr) : (piece (fun _ => digit) t).card=24 := by change (ordered digit).card=24; decide
    simp [h,ih,pow_succ]

theorem cube_four (j : ℕ) : fourFree (cube j) := by
  induction j with
  | zero => simp [cube,fourFree]
  | succ j ih =>
    apply four_glue (by decide) (fun i hi => digit_small) ih
    intro i hi
    simp only [fourFree]
    decide +revert

theorem cube_width {j x} (hx : x∈cube j) : x<19^j := by
  induction j generalizing x with
  | zero => simpa [cube] using hx
  | succ j ih =>
    have u := (unpack (M:=19) (C:=cube j) (f:=fun _ => digit) (x:=x) (by decide)
      (fun _ _ e he => by have := digit_small e he; omega)).mp hx
    have h := ih u.1
    rw [pow_succ]; omega

theorem three_four {A : Finset ℕ} (h : ThreeAPFree (A : Set ℕ)) : fourFree A := by
  intro x hx y hy z hz w hw p q
  exact h hx hy hz (by omega)

theorem ordered_free {A : Finset ℕ} (hf : ThreeAPFree (A : Set ℕ)) :
    (ordered A).card = A.card := by
  apply card_nbij' Prod.fst (fun x => (x,x,x))
  · rintro ⟨x,y,z⟩ ht; exact (mem_ord.mp ht).1
  · intro x hx; exact mem_ord.mpr ⟨hx,hx,hx,by omega⟩
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨hx,hy,hz,eq⟩ := mem_ord.mp ht
    have xy := hf hx hy hz (by omega)
    change x=y at xy
    have xz : x=z := by omega
    subst y; subst z; rfl
  · intro x _; rfl

theorem ordered_uniform_labels (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ)
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, 2*e<M) (free : ThreeAPFree (C : Set ℕ)) :
    (ordered (glue M C f)).card = ∑ i∈C, (ordered (f i)).card := by
  rw [ordered_glue _ _ _ hm small]
  symm
  apply sum_bij' (fun i _ => (i,i,i)) (fun t _ => t.1)
  · intro i hi; exact mem_ord.mpr ⟨hi,hi,hi,by omega⟩
  · rintro ⟨x,y,z⟩ h; exact (mem_ord.mp h).1
  · intro _ _; rfl
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,eq⟩ := mem_ord.mp h
    have xy := free hx hy hz (by omega)
    change x=y at xy
    have xz : x=z := by omega
    subst y; subst z; rfl
  · intro _ _; rfl

def forward (A : Finset ℕ) := (ordered A).filter fun t => t.1<t.2.1

theorem oriented_count (A : Finset ℕ) :
    (ordered A).card = A.card + 2*(forward A).card := by
  let D := (ordered A).filter fun t => t.1=t.2.1
  let R := (ordered A).filter fun t => t.2.1<t.1
  have dc : D.card=A.card := by
    apply card_nbij' Prod.fst (fun x => (x,x,x))
    · rintro ⟨x,y,z⟩ h; exact (mem_ord.mp (mem_filter.mp h).1).1
    · intro x hx; exact mem_filter.mpr ⟨mem_ord.mpr ⟨hx,hx,hx,by omega⟩,rfl⟩
    · rintro ⟨x,y,z⟩ h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨_,_,_,eq⟩ := mem_ord.mp h
      change x=y at e
      have e' : x=z := by omega
      subst y; subst z; rfl
    · intro _ _; rfl
  let flip : Tr → Tr := fun t => (t.2.2,t.2.1,t.1)
  have rc : R.card=(forward A).card := by
    apply card_nbij' flip flip
    · rintro ⟨x,y,z⟩ h
      obtain ⟨h,g⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hz,p⟩ := mem_ord.mp h
      change y<x at g
      exact mem_filter.mpr ⟨mem_ord.mpr ⟨hz,hy,hx,show z+x=2*y by omega⟩,show z<y by omega⟩
    · rintro ⟨x,y,z⟩ h
      obtain ⟨h,g⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hz,p⟩ := mem_ord.mp h
      change x<y at g
      exact mem_filter.mpr ⟨mem_ord.mpr ⟨hz,hy,hx,show z+x=2*y by omega⟩,show y<z by omega⟩
    · intro _ _; rfl
    · intro _ _; rfl
  have whole : ordered A = D ∪ R ∪ forward A := by
    ext t
    simp only [D,R,forward,mem_union,mem_filter]
    rcases lt_trichotomy t.1 t.2.1 with g|g|g <;> tauto
  have dr : Disjoint D R := disjoint_left.mpr (by intro t hd hr; have := (mem_filter.mp hd).2; have := (mem_filter.mp hr).2; omega)
  have ds : Disjoint (D∪R) (forward A) := disjoint_left.mpr (by
    intro t ht hs
    have := (mem_filter.mp hs).2
    rcases mem_union.mp ht with h|h <;> have := (mem_filter.mp h).2 <;> omega)
  calc
    _ = (D∪R∪forward A).card := congrArg card whole
    _ = _ := by rw [card_union_of_disjoint ds,card_union_of_disjoint dr,dc,rc]; omega

def edges (n : ℕ) : Finset (Finset ℕ) :=
  (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun ad => ad.1+2*ad.2≤n).image
    (fun ad => {ad.1,ad.1+ad.2,ad.1+2*ad.2})

theorem edge_count {n : ℕ} {A : Finset ℕ} (hs : A⊆Icc 1 n) :
    ((edges n).filter (·⊆A)).card=(forward A).card := by
  symm
  apply card_bij (fun t _ => ({t.1,t.2.1,t.2.2} : Finset ℕ))
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨hx,hy,hz,m⟩ := mem_ord.mp ht
    change x<y at lt
    have ⟨xl,xn⟩ := mem_Icc.mp (hs hx)
    have ⟨_,zn⟩ := mem_Icc.mp (hs hz)
    have y' : x+(y-x)=y := by omega
    have z' : x+2*(y-x)=z := by omega
    apply mem_filter.mpr
    constructor
    · apply mem_image.mpr
      refine ⟨(x,y-x),mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩,?_⟩
      · change x+2*(y-x)≤n; omega
      · simp [y',z']
    · exact (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩)
  · rintro ⟨x,y,z⟩ ht ⟨u,v,w⟩ hu eq
    obtain ⟨ht,l⟩ := mem_filter.mp ht
    obtain ⟨hu,r⟩ := mem_filter.mp hu
    obtain ⟨_,_,_,p⟩ := mem_ord.mp ht
    obtain ⟨_,_,_,q⟩ := mem_ord.mp hu
    change x<y at l
    change u<v at r
    change ({x,y,z}:Finset ℕ)={u,v,w} at eq
    have xm : x∈({u,v,w}:Finset ℕ) := eq ▸ (by simp : x∈({x,y,z}:Finset ℕ))
    have zm : z∈({u,v,w}:Finset ℕ) := eq ▸ (by simp : z∈({x,y,z}:Finset ℕ))
    have um : u∈({x,y,z}:Finset ℕ) := eq.symm ▸ (by simp : u∈({u,v,w}:Finset ℕ))
    have wm : w∈({x,y,z}:Finset ℕ) := eq.symm ▸ (by simp : w∈({u,v,w}:Finset ℕ))
    simp only [mem_insert,mem_singleton] at xm zm um wm
    have xu : x=u := by omega
    have yv : y=v := by omega
    have zw : z=w := by omega
    subst u; subst v; subst w; rfl
  · intro e he
    obtain ⟨he,hsub⟩ := mem_filter.mp he
    obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp he
    have hd := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2).1
    simp only [insert_subset_iff,singleton_subset_iff] at hsub
    refine ⟨(x,x+d,x+2*d),mem_filter.mpr ⟨mem_ord.mpr ⟨hsub.1,hsub.2.1,hsub.2.2,by omega⟩,?_⟩,rfl⟩
    change x<x+d; omega
open Filter Finset Real

theorem eventually_roth_mul_pow {B b : ℕ} (hb : 0<b) (h : b<B) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, k*b^j ≤ rothNumberNat (B^j) := by
  let g := log (B:ℝ)-log (b:ℝ)
  have gp : 0<g := sub_pos.mpr (Real.strictMonoOn_log (show (0:ℝ)<b by exact_mod_cast hb) (show (0:ℝ)<B by exact_mod_cast (hb.trans h)) (by exact_mod_cast h))
  have Bp : (0:ℝ)<B := by exact_mod_cast hb.trans h
  have bp : (0:ℝ)<b := by exact_mod_cast hb
  have logB : 0 ≤ log (B:ℝ) := log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (hb.trans h))
  let K : ℝ := k+1
  have kp : 0<K := by dsimp [K]; positivity
  let threshold := max (2*log K/g) (64*log (B:ℝ)/g^2)
  filter_upwards [eventually_ge_atTop ⌈threshold⌉₊] with j hj
  have ht : threshold ≤ (j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  obtain ⟨jK,jB⟩ := max_le_iff.mp ht
  have tK := (div_le_iff₀ gp).mp jK
  have tB := (div_le_iff₀ (sq_pos_of_pos gp)).mp jB
  have jp : (0:ℝ)≤ j := by positivity
  have jg := mul_nonneg jp gp.le
  have sq := Real.sq_sqrt (mul_nonneg jp logB)
  have gain : 8*sqrt ((j:ℝ)*log B) ≤ j*g := by
    nlinarith only [mul_nonneg jp (sub_nonneg.mpr tB),sq,jg,Real.sqrt_nonneg ((j:ℝ)*log B)]
  have rhs : log K + j*log b ≤ j*log B - 4*sqrt ((j:ℝ)*log B) := by
    dsimp [g] at tK gain; linarith
  have cmp := Real.exp_le_exp.mpr rhs
  rw [Real.exp_add, Real.exp_sub, ← Real.log_pow, ← Real.log_pow,
    Real.exp_log kp,Real.exp_log (pow_pos bp _),Real.exp_log (pow_pos Bp _)] at cmp
  have be := Behrend.roth_lower_bound (N:=B^j)
  push_cast at be
  have KK : (k:ℝ) ≤ K := by dsimp [K]; linarith
  have mid : (k:ℝ)*(b:ℝ)^j ≤ (rothNumberNat (B^j):ℝ) := by
    apply (mul_le_mul_of_nonneg_right KK (pow_nonneg bp.le j)).trans (cmp.trans ?_)
    simpa [Real.exp_neg,div_eq_mul_inv] using be
  exact_mod_cast mid

theorem eventual_width : ∀ᶠ j : ℕ in atTop, 2*570^j ≤ 576^j := by
  filter_upwards [eventually_roth_mul_pow (B:=576) (b:=570) (by decide) (by decide) 2] with j hj
  obtain ⟨S,sub,eq,_⟩ := rothNumberNat_spec (576^j)
  exact hj.trans (eq ▸ (by simpa using card_le_card sub))

theorem free_set_size {m b : ℕ} (h : b ≤ rothNumberNat m) :
    ∃ S ⊆ range m, S.card=b ∧ ThreeAPFree (S : Set ℕ) := by
  obtain ⟨T,hT,hcard,hf⟩ := rothNumberNat_spec m
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (s:=T) (hcard ▸ h)
  exact ⟨S,hs.trans hT,hc,hf.mono hs⟩

theorem glue_forward (M : ℕ) (C : Finset ℕ) (f : ℕ → Finset ℕ)
    (hm : 0<M) (small : ∀ i∈C, ∀ e∈f i, 2*e<M) (free : ThreeAPFree (C : Set ℕ)) :
    (forward (glue M C f)).card = ∑ i∈C, (forward (f i)).card := by
  have h := ordered_uniform_labels M C f hm small free
  rw [oriented_count,glue_card _ _ _ hm (fun i hi e he => by have := small i hi e he; omega)] at h
  simp only [oriented_count,Finset.sum_add_distrib,←Finset.mul_sum] at h
  omega

def shift (p : ℕ) (A : Finset ℕ) := A.image (p+·)

@[simp] theorem shift_card (p : ℕ) (A : Finset ℕ) : (shift p A).card=A.card :=
  card_image_of_injective _ (fun _ _ h=>Nat.add_left_cancel h)

theorem shift_four {A : Finset ℕ} (p : ℕ) (h : fourFree A) : fourFree (shift p A) := by
  rintro _ hx _ hy _ hz _ hw m n
  obtain ⟨x,memx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,memy,rfl⟩ := mem_image.mp hy
  obtain ⟨z,memz,rfl⟩ := mem_image.mp hz
  obtain ⟨w,memw,rfl⟩ := mem_image.mp hw
  exact congrArg (p+·) (h _ memx _ memy _ memz _ memw (by omega) (by omega))

theorem shift_forward (p : ℕ) (A : Finset ℕ) :
    (forward (shift p A)).card=(forward A).card := by
  symm
  apply card_nbij' (map3 (p+·)) (map3 (·-p))
  · rintro ⟨x,y,z⟩ h
    obtain ⟨h,l⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hz,m⟩ := mem_ord.mp h
    change x<y at l
    apply mem_filter.mpr
    exact ⟨mem_ord.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,mem_image_of_mem _ hz,
      show p+x+(p+z)=2*(p+y) by omega⟩,show p+x<p+y by omega⟩
  · rintro ⟨x,y,z⟩ h
    obtain ⟨h,l⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hz,m⟩ := mem_ord.mp h
    change x<y at l
    obtain ⟨x,memx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,memy,rfl⟩ := mem_image.mp hy
    obtain ⟨z,memz,rfl⟩ := mem_image.mp hz
    simp only [map3,Nat.add_sub_cancel_left]
    exact mem_filter.mpr ⟨mem_ord.mpr ⟨memx,memy,memz,by omega⟩,show x<y by omega⟩
  · rintro ⟨x,y,z⟩ _; simp [map3]
  · rintro ⟨x,y,z⟩ h
    obtain ⟨ht,_⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hz,_⟩ := mem_ord.mp ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    simp [map3]

theorem forward_free {A : Finset ℕ} (h : ThreeAPFree (A : Set ℕ)) : (forward A).card=0 := by
  have := oriented_count A
  rw [ordered_free h] at this
  omega

def emptyUnit : Finset ℕ := {0,1,3}
def fullUnit : Finset ℕ := {0,1,2}

theorem unit_four (b : Bool) : fourFree (if b then fullUnit else emptyUnit) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> unfold fourFree <;> decide

theorem unit_size (b : Bool) : (if b then fullUnit else emptyUnit).card=3 := by cases b <;> decide
theorem unit_ap (b : Bool) : (forward (if b then fullUnit else emptyUnit)).card=(if b then 1 else 0) := by
  cases b <;> decide

theorem sum_switch (C H : Finset ℕ) (h : H⊆C) (v w : ℕ) :
    (∑ i∈C, if i∈H then v else w) = H.card*v + (C.card-H.card)*w := by
  classical
  rw [← sum_sdiff h (f:=fun i => if i∈H then v else w)]
  have s₁ : (∑ i∈C\H, if i∈H then v else w) = (C\H).card*w := by
    calc
      _ = ∑ _i∈C\H,w := sum_congr rfl (fun i hi => if_neg (mem_sdiff.mp hi).2)
      _ = _ := by simp
  have s₂ : (∑ i∈H, if i∈H then v else w) = H.card*v := by
    calc
      _ = ∑ _i∈H,v := sum_congr rfl (fun i hi => if_pos hi)
      _ = _ := by simp
  rw [s₁,s₂,card_sdiff_of_subset h,add_comm]

theorem pack {j a L : ℕ} (hj : 0<j) (ha : a≤L)
    (hsmall : 2*570^j≤a) (hupper : a<576*(24^j)^2)
    (hlabels : 5185*24^j≤rothNumberNat (30^j))
    (hlow : 8^j≤rothNumberNat (19^j)) :
    ∃ b ≤ a, ∀ z ≤ 3*a, ∃ V : Finset ℕ,
      V⊆Icc (2*L+1) (3*L) ∧ fourFree V ∧ V.card=b ∧ (forward V).card=z := by
  classical
  let B := 19^j
  let X := 24^j
  let Y := 8^j
  let t := (forward (cube j)).card
  let k := 5184*X
  obtain ⟨C,cs,cc,cf⟩ := free_set_size hlabels
  obtain ⟨P,ps,pc,pf⟩ := free_set_size hlow
  have cp : k≤C.card := by rw [cc]; dsimp [k,X]; omega
  obtain ⟨G,gC,gc⟩ := exists_subset_card_eq cp
  let U := C\G
  have uc : U.card=X := by dsimp [U]; rw [card_sdiff_of_subset gC,gc,cc]; dsimp [k,X]; omega
  have bc : 8^j + 2*t = X := by simpa only [oriented_count,cube_card,X,t] using cube_ordered j
  have threeY : 3*Y≤X := by
    obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    change 3*8^j≤24^j
    rw [ei,pow_succ,pow_succ]
    have := Nat.pow_le_pow_left (by decide : 8≤24) i
    omega
  have xp : 0<X := by dsimp [X]; positivity
  have triple : X≤3*t := by change 3*8^j≤X at threeY; omega
  have tp : 0<t := by omega
  have maxt : 3*a≤k*t := by
    have := Nat.mul_le_mul_left X triple
    change a<576*X^2 at hupper
    dsimp [k]; nlinarith only [this,hupper]
  have Bbig : 4≤B := by
    obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    dsimp [B]; rw [ei,pow_succ]
    have : 0<(19:ℕ)^i := by positivity
    omega
  have assemble (z : ℕ) (hz : z≤3*a) :
      ∃ W : Finset ℕ, W⊆range a ∧ fourFree W ∧ W.card=k*Y+X*3 ∧ (forward W).card=z := by
    let q := z/t
    let r := z%t
    have hq : q≤G.card := by rw [gc]; apply Nat.div_le_of_le_mul; simpa [mul_comm] using hz.trans maxt
    have hr : r≤U.card := by rw [uc]; have := Nat.mod_lt z tp; dsimp [r]; omega
    obtain ⟨H,hG,hc⟩ := exists_subset_card_eq hq
    obtain ⟨J,hU,jc⟩ := exists_subset_card_eq hr
    let f := fun i : ℕ => if i∈G then (if i∈H then cube j else P) else
      (if i∈J then fullUnit else emptyUnit)
    have width (i e : ℕ) (he : e∈f i) : e<B := by
      dsimp [f] at he
      split at he
      · split at he
        · exact cube_width he
        · exact mem_range.mp (ps he)
      · split at he <;> simp [fullUnit,emptyUnit] at he <;> omega
    have small (i) (_ : i∈C) (e) (he:e∈f i) : 2*e<2*B := by have := width _ _ he; omega
    have ffree (i) (_ : i∈C) : fourFree (f i) := by
      dsimp [f]; split
      · split
        · exact cube_four j
        · exact three_four pf
      · by_cases h : i∈J <;> simpa [h] using unit_four (decide (i∈J))
    let W := glue (2*B) C f
    refine ⟨W,?_,four_glue (by omega) small (three_four cf) ffree,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
      obtain ⟨e,memE,rfl⟩ := mem_image.mp he
      have i_lt := mem_range.mp (cs hi)
      have ew := width i e memE
      have high := Nat.mul_le_mul_left (2*B) (Nat.succ_le_of_lt i_lt)
      have cap : 2*B*30^j≤a := by dsimp [B]; rw [mul_assoc,←mul_pow]; exact hsmall
      apply mem_range.mpr
      rw [Nat.mul_succ] at high; omega
    · rw [glue_card _ _ _ (by omega) (fun i hi e he => by have := width i e he; omega)]
      calc
        _ = ∑ i∈C, if i∈G then Y else 3 := by
          apply sum_congr rfl; intro i hi; dsimp [f]
          split <;> split <;> simp_all [cube_card,Y,fullUnit,emptyUnit]
        _ = _ := by rw [sum_switch C G gC,gc,cc]; dsimp [k,X]; congr 1; omega
    · rw [glue_forward _ _ _ (by omega) small cf,←sum_sdiff gC]
      have sg : (∑ i∈G, (forward (f i)).card)=q*t := by
        calc
          _ = ∑ i∈G, if i∈H then t else 0 := by
            apply sum_congr rfl; intro i hi; simp only [f,if_pos hi]
            split <;> simp_all [t,forward_free pf]
          _ = _ := by rw [sum_switch G H hG,hc]; simp
      have su : (∑ i∈U, (forward (f i)).card)=r := by
        calc
          _ = ∑ i∈U, if i∈J then 1 else 0 := by
            apply sum_congr rfl; intro i hi; have hn := (mem_sdiff.mp hi).2
            simpa [f,hn] using unit_ap (decide (i∈J))
          _ = _ := by rw [sum_switch U J hU,jc]; simp
      rw [sg,su]; dsimp [q,r]; have := Nat.div_add_mod z t; nlinarith
  obtain ⟨W,hW,_,wc,_⟩ := assemble 0 (Nat.zero_le _)
  have hb := card_le_card hW
  rw [card_range,wc] at hb
  refine ⟨_,hb,?_⟩
  intro z hz
  obtain ⟨W,hW,hf,wc,fc⟩ := assemble z hz
  refine ⟨shift (2*L+1) W,?_,shift_four _ hf,by simpa using wc,by rwa [shift_forward]⟩
  rintro _ h
  obtain ⟨x,memx,rfl⟩ := mem_image.mp h
  have := mem_range.mp (hW memx)
  apply mem_Icc.mpr; omega

theorem tuner : ∃ a₀ : ℕ, ∀ n a : ℕ, a₀ ≤ a → a ≤ n/4 →
    ∃ b ≤ a, ∀ z ≤ 3*a, ∃ V : Finset ℕ, V ⊆ Icc (2*(n/4)+1) (3*(n/4)) ∧
      fourFree V ∧ V.card=b ∧ ((edges n).filter (·⊆V)).card=z := by
  have hh : ∀ᶠ j : ℕ in atTop, 0<j ∧ 2*570^j ≤ 576^j ∧
      5185*24^j≤rothNumberNat (30^j) ∧ 8^j≤rothNumberNat (19^j) := by
    filter_upwards [eventually_ge_atTop 1,eventual_width,
      eventually_roth_mul_pow (B:=30) (b:=24) (by decide) (by decide) 5185,
      eventually_roth_mul_pow (B:=19) (b:=8) (by decide) (by decide) 1] with j hj hw hC hP
    exact ⟨hj,hw,hC,by simpa using hP⟩
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hh
  refine ⟨576^j₀,?_⟩
  intro n a ha hn
  let j := Nat.log 576 a
  have pos : 0<a := (pow_pos (by decide : 0<576) j₀).trans_le ha
  obtain ⟨hj,hw,hC,hP⟩ := hj₀ j (Nat.le_log_of_pow_le (by decide) ha)
  have hupper : a<576*(24^j)^2 := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<576) a
    change a < 576^(j+1) at this
    rwa [pow_succ,mul_comm,show (576:ℕ)=(24:ℕ)^2 by decide,←pow_mul,mul_comm 2 j,pow_mul] at this
  obtain ⟨b,hb,f⟩ := pack hj hn (hw.trans (Nat.pow_log_le_self 576 pos.ne')) hupper hC hP
  refine ⟨b,hb,?_⟩
  intro z hz
  obtain ⟨V,sub,fr,vc,nr⟩ := f z hz
  have vsub : V⊆Icc 1 n := by intro x hx; have := mem_Icc.mp (sub hx); apply mem_Icc.mpr; omega
  exact ⟨V,sub,fr,vc,(edge_count vsub).trans nr⟩

end Tuning70940

private theorem transportChild2 :
    Transport70940.H2 := by
  obtain ⟨a₀,h⟩ := Tuning70940.tuner
  refine ⟨a₀,?_⟩
  intro n a ha hn
  obtain ⟨b,hb,f⟩ := h n a ha hn
  refine ⟨b,hb,?_⟩
  intro z hz
  obtain ⟨V,sub,hf,hv,eq⟩ := f z hz
  refine ⟨V,sub,?_,hv,eq⟩
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1<4)
  rintro ⟨x,d,hd,run⟩
  have h₀ : x∈V := by simpa using run 0 (by decide)
  have h₁ : x+d∈V := by simpa using run 1 (by decide)
  have h₂ := run 2 (by decide)
  have h₃ := run 3 (by decide)
  have col := hf _ h₀ _ h₁ _ h₂ _ h₃ (by omega) (by omega)
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R4.H1 := Transport70940.main transportChild1 transportChild2
