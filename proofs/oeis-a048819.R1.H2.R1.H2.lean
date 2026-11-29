import OMAReductions.R_oeis_a048819_R1_H2_R1

/-!
The functional equations put exact bounds on the values of the question-mark function
on either side of certain rational breakpoints. These bounds give f(x) < x on
(1/4, 2/5] and f(x) > x on [3/7, 5/11).
-/

namespace MinkowskiBands

def MinkSep (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, (t ≤ a → f t ≤ b) ∧ (a ≤ t → b ≤ f t)

theorem minkSep_inverse {f : ℝ → ℝ}
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (y / (1 + y)) = f y / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    t / (1 - t) ∈ Set.Icc (0 : ℝ) 1 ∧ f t = f (t / (1 - t)) / 2 := by
  have hd : 0 < 1 - t := by linarith
  have hy : t / (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
  refine ⟨hy, ?_⟩
  convert hL _ hy using 2
  field_simp
  <;> ring

theorem minkSep_half {f : ℝ → ℝ}
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (y / (1 + y)) = f y / 2)
    (hS : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (1 - y) = 1 - f y)
    (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ 1) : MinkSep f (1 / 2) (1 / 2) := by
  have halfBound {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/2) : f t ≤ 1/2 := by
    obtain ⟨hy, eq⟩ := minkSep_inverse hL ht0 ht
    linarith [hB _ hy]
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  refine ⟨halfBound h0, ?_⟩
  intro h
  have hr := halfBound (t := 1 - t) (by linarith) (by linarith)
  linarith [hS t ⟨h0,h1⟩]

theorem minkSep_reflect {f : ℝ → ℝ}
    (hS : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (1 - y) = 1 - f y)
    {a b : ℝ} (h : MinkSep f a b) : MinkSep f (1 - a) (1 - b) := by
  intro t ht
  obtain ⟨h0,h1⟩ := ht
  obtain ⟨lo,hi⟩ := h (1 - t) ⟨by linarith, by linarith⟩
  have hr := hS t ⟨h0,h1⟩
  constructor
  · intro ht
    linarith [hi (by linarith)]
  · intro ht
    linarith [lo (by linarith)]

theorem minkSep_left {f : ℝ → ℝ}
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (y / (1 + y)) = f y / 2)
    (hmid : MinkSep f (1 / 2) (1 / 2))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ≤ 1)
    (h : MinkSep f a b) : MinkSep f (a / (1 + a)) (b / 2) := by
  obtain ⟨ha0,ha1⟩ := ha
  have hda : 0 < 1 + a := by linarith
  have haHalf : a / (1 + a) ≤ 1 / 2 := (div_le_iff₀ hda).2 (by linarith)
  intro t ht
  obtain ⟨h0,h1⟩ := ht
  by_cases half : t ≤ 1 / 2
  · have hdt : 0 < 1 - t := by linarith
    obtain ⟨hy, eq⟩ := minkSep_inverse hL h0 half
    obtain ⟨lo,hi⟩ := h _ hy
    constructor
    · intro ht
      have ht' := (le_div_iff₀ hda).1 ht
      have hya : t / (1 - t) ≤ a := (div_le_iff₀ hdt).2 (by nlinarith)
      linarith [lo hya]
    · intro ht
      have ht' := (div_le_iff₀ hda).1 ht
      have hya : a ≤ t / (1 - t) := (le_div_iff₀ hdt).2 (by nlinarith)
      linarith [hi hya]
  · constructor
    · intro lt
      exact (half (lt.trans haHalf)).elim
    · intro _
      linarith [(hmid t ⟨h0,h1⟩).2 (by linarith)]

lemma interior_bands (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc 0 1))
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (y / (1 + y)) = f y / 2)
    (hS : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (1 - y) = 1 - f y)
    (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ 1) (x : ℝ)
    (hx : x ∈ Set.Ioc (1/4 : ℝ) (2/5) ∨ x ∈ Set.Ico (3/7 : ℝ) (5/11)) : f x ≠ x := by
  have mid := minkSep_half hL hS hB
  have left {a b : ℝ} (h : MinkSep f a b) (ha : a ∈ Set.Icc 0 1) (hb : b ≤ 1) :=
    minkSep_left hL mid ha hb h
  have refl {a b : ℝ} (h : MinkSep f a b) := minkSep_reflect hS h
  have s13 : MinkSep f (1/3) (1/4) := by
    convert left mid (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s23 : MinkSep f (2/3) (3/4) := by
    convert refl s13 using 1 <;> norm_num
  have s25 : MinkSep f (2/5) (3/8) := by
    convert left s23 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s35 : MinkSep f (3/5) (5/8) := by
    convert refl s25 using 1 <;> norm_num
  have s38 : MinkSep f (3/8) (5/16) := by
    convert left s35 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s14 : MinkSep f (1/4) (1/8) := by
    convert left s13 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s34 : MinkSep f (3/4) (7/8) := by
    convert refl s14 using 1 <;> norm_num
  have s37 : MinkSep f (3/7) (7/16) := by
    convert left s34 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s27 : MinkSep f (2/7) (3/16) := by
    convert left s25 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s29 : MinkSep f (2/9) (3/32) := by
    convert left s27 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s79 : MinkSep f (7/9) (29/32) := by
    convert refl s29 using 1 <;> norm_num
  have s716 : MinkSep f (7/16) (29/64) := by
    convert left s79 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s15 : MinkSep f (1/5) (1/16) := by
    convert left s14 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  have s45 : MinkSep f (4/5) (15/16) := by
    convert refl s15 using 1 <;> norm_num
  have s49 : MinkSep f (4/9) (15/32) := by
    convert left s45 (by norm_num [Set.mem_Icc]) (by norm_num) using 1 <;> norm_num
  rcases hx with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have mem : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    apply ne_of_lt
    by_cases a : x ≤ 1/3
    · exact ((s13 _ mem).1 a).trans_lt lo
    by_cases b : x ≤ 3/8
    · linarith [(s38 _ mem).1 b]
    · linarith [(s25 _ mem).1 hi]
  · have mem : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    apply ne_of_gt
    by_cases a : 7/16 ≤ x
    · by_cases b : 4/9 ≤ x
      · linarith [(s49 _ mem).2 b]
      · linarith [(s716 _ mem).2 a]
    · linarith [(s37 _ mem).2 lo]

end MinkowskiBands

theorem OMA.solution : OMA.R_oeis_a048819_R1_H2_R1.H2 := by
  intro f hc hL hS x hx
  exact MinkowskiBands.interior_bands f hc hL hS
    (OMA.R_oeis_a048819_R1_H2_R1.minkBound f hc hL hS) x hx
