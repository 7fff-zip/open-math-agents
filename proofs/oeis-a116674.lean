import OMAStatements.S_oeis_a116674
import Mathlib

namespace OMA.A116674Proof

open OMA.S_oeis_a116674

/-!
Sylvester's fish-hook / Frobenius bijection proving `T n k = R n k` for `1 ≤ n`, `1 ≤ k`:
1. Odd-part partitions of `n` correspond to nonempty weakly decreasing positive lists `r`
   via `x ↦ (x + 1) / 2` and `y ↦ 2 * y - 1`.
2. Nonempty weakly decreasing positive lists `r` correspond to nonempty Frobenius symbols
   `f : List (ℕ × ℕ)` (strictly decreasing in both coordinates) via recursive outer-hook
   peeling (`peel` / `unpeel`).
3. Nonempty Frobenius symbols `f` correspond to nonempty strictly decreasing positive lists
   `lam` via `frobToStrict` / `strictToFrob`.
Both directions preserve the partition sum `n` (`oddSum r = frobSum f = lam.sum`) and the
statistic `k` (`r.toFinset.card = frobStat f = runs lam`).
-/

def IsPart (r : List ℕ) : Prop :=
  r ≠ [] ∧ (∀ x ∈ r, 0 < x) ∧ r.Pairwise (· ≥ ·)

def IsStrict (l : List ℕ) : Prop :=
  l ≠ [] ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· > ·)

def IsFrob (f : List (ℕ × ℕ)) : Prop :=
  f ≠ [] ∧ f.Pairwise (fun p q => p.1 > q.1 ∧ p.2 > q.2)

def frobStat : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(a, b)] => 1 + (if 0 < a ∧ 0 < b then 1 else 0)
  | (a₀, b₀) :: (a₁, b₁) :: rest =>
      (if a₁ + 2 ≤ a₀ then 1 else 0) + (if b₁ + 2 ≤ b₀ then 1 else 0) +
        frobStat ((a₁, b₁) :: rest)

def frobSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(a, b)] => 2 * a + b + 1
  | (a₀, b₀) :: (a₁, b₁) :: rest =>
      (a₀ + b₀ + 1) + (a₀ + b₁ + 1) + frobSum ((a₁, b₁) :: rest)

def oddSum (r : List ℕ) : ℕ :=
  (r.map (fun x => 2 * x - 1)).sum

def runs (l : List ℕ) : ℕ :=
  (l.toFinset.filter fun x => x + 1 ∉ l).card

def peel (r : List ℕ) : List (ℕ × ℕ) :=
  match r with
  | [] => []
  | r₀ :: rest =>
    let inner := (rest.filter (· > 1)).map (· - 1)
    if inner = [] then [(r₀ - 1, rest.length)]
    else (r₀ - 1, rest.length) :: peel inner
termination_by r.length
decreasing_by
  simp only [List.length_map]
  exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))

def unpeel : List (ℕ × ℕ) → List ℕ
  | [] => []
  | [(a, b)] => (a + 1) :: List.replicate b 1
  | (a₀, b₀) :: (a₁, b₁) :: rest =>
      (a₀ + 1) :: ((unpeel ((a₁, b₁) :: rest)).map (· + 1) ++ List.replicate (b₀ - (b₁ + 1)) 1)

def frobToStrict : List (ℕ × ℕ) → List ℕ
  | [] => []
  | [(a, b)] => if a = 0 then [b + 1] else [a + b + 1, a]
  | (a₀, b₀) :: (a₁, b₁) :: rest =>
      (a₀ + b₀ + 1) :: (a₀ + b₁ + 1) :: frobToStrict ((a₁, b₁) :: rest)

def strictToFrob : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [r] => [(0, r - 1)]
  | [r, l] => [(l, r - l - 1)]
  | r :: l :: r' :: rest =>
      match strictToFrob (r' :: rest) with
      | [] => []
      | (a₁, b₁) :: tail => (a₁ + (l - r'), b₁ + (r - l)) :: (a₁, b₁) :: tail

/-! ### Part 1: Basic properties of `unpeel` and `peel` -/

lemma isFrob_tail {p : ℕ × ℕ} {q : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (h : IsFrob (p :: q :: rest)) : IsFrob (q :: rest) :=
  ⟨List.cons_ne_nil _ _, (List.pairwise_cons.mp h.2).2⟩

lemma isFrob_head_gt {a₀ b₀ a₁ b₁ : ℕ} {rest : List (ℕ × ℕ)}
    (h : IsFrob ((a₀, b₀) :: (a₁, b₁) :: rest)) : a₀ > a₁ ∧ b₀ > b₁ :=
  (List.pairwise_cons.mp h.2).1 (a₁, b₁) List.mem_cons_self

lemma unpeel_cons_exists (a₀ b₀ : ℕ) (t : List (ℕ × ℕ)) :
    ∃ u, unpeel ((a₀, b₀) :: t) = (a₀ + 1) :: u := by
  cases t with
  | nil => exact ⟨List.replicate b₀ 1, rfl⟩
  | cons p rest => exact ⟨(unpeel (p :: rest)).map (· + 1) ++ List.replicate (b₀ - (p.2 + 1)) 1, rfl⟩

lemma unpeel_ne_nil {f : List (ℕ × ℕ)} (hf : IsFrob f) : unpeel f ≠ [] := by
  cases f with
  | nil => exact absurd rfl hf.1
  | cons p t =>
    obtain ⟨u, hu⟩ := unpeel_cons_exists p.1 p.2 t
    rw [hu]
    exact List.cons_ne_nil _ _

lemma unpeel_length : ∀ {a₀ b₀ : ℕ} {t : List (ℕ × ℕ)},
    IsFrob ((a₀, b₀) :: t) → (unpeel ((a₀, b₀) :: t)).length = b₀ + 1
  | a₀, b₀, [], _ => by simp [unpeel]
  | a₀, b₀, (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := unpeel_length ht
    simp only [unpeel, List.length_cons, List.length_append, List.length_map,
      List.length_replicate, ih]
    omega

lemma mem_unpeel_le : ∀ {a₀ b₀ : ℕ} {t : List (ℕ × ℕ)},
    IsFrob ((a₀, b₀) :: t) → ∀ x ∈ unpeel ((a₀, b₀) :: t), x ≤ a₀ + 1
  | a₀, b₀, [], _, x, hx => by
    simp only [unpeel, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> omega
  | a₀, b₀, (a₁, b₁) :: rest, hf, x, hx => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    simp only [unpeel, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
    · omega
    · have := mem_unpeel_le ht y hy
      omega
    · omega

lemma unpeel_isPart : ∀ {f : List (ℕ × ℕ)}, IsFrob f → IsPart (unpeel f)
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx
      simp only [unpeel, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega
    · simp only [unpeel, List.pairwise_cons]
      refine ⟨?_, List.pairwise_replicate.mpr (Or.inr (le_refl 1))⟩
      intro y hy
      rw [List.mem_replicate] at hy
      omega
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := unpeel_isPart ht
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx
      simp only [unpeel, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · simp only [unpeel, List.pairwise_cons, List.pairwise_append]
      refine ⟨?_, ?_, List.pairwise_replicate.mpr (Or.inr (le_refl 1)), ?_⟩
      · intro y hy
        simp only [List.mem_append, List.mem_map, List.mem_replicate] at hy
        rcases hy with ⟨z, hz, rfl⟩ | ⟨_, rfl⟩
        · have := mem_unpeel_le ht z hz
          omega
        · omega
      · exact List.pairwise_map.mpr (ih.2.2.imp fun h => by omega)
      · intro x hx y hy
        simp only [List.mem_map] at hx
        rw [List.mem_replicate] at hy
        rcases hx with ⟨z, hz, rfl⟩
        have := ih.2.1 z hz
        omega

lemma oddSum_map_succ {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    oddSum (l.map (· + 1)) = oddSum l + 2 * l.length := by
  induction l with
  | nil => simp [oddSum]
  | cons x t ih =>
    have hx : 0 < x := hl x List.mem_cons_self
    have ht : ∀ y ∈ t, 0 < y := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have h1 := ih ht
    simp only [oddSum, List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
    omega

lemma oddSum_replicate_one (m : ℕ) : oddSum (List.replicate m 1) = m := by
  simp [oddSum]

lemma oddSum_append (l₁ l₂ : List ℕ) : oddSum (l₁ ++ l₂) = oddSum l₁ + oddSum l₂ := by
  simp [oddSum]

lemma unpeel_oddSum : ∀ {f : List (ℕ × ℕ)}, IsFrob f → oddSum (unpeel f) = frobSum f
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    simp only [unpeel, frobSum, oddSum, List.map_cons, List.sum_cons, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    omega
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := unpeel_oddSum ht
    have hpart := unpeel_isPart ht
    have hlen := unpeel_length ht
    simp only [unpeel, frobSum]
    change (2 * (a₀ + 1) - 1) +
      oddSum ((unpeel ((a₁, b₁) :: rest)).map (· + 1) ++ List.replicate (b₀ - (b₁ + 1)) 1) = _
    rw [oddSum_append, oddSum_map_succ hpart.2.1, oddSum_replicate_one, ih, hlen]
    omega

lemma unpeel_card_toFinset : ∀ {f : List (ℕ × ℕ)},
    IsFrob f → (unpeel f).toFinset.card = frobStat f
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    simp only [unpeel, frobStat]
    by_cases hb : b = 0
    · subst hb
      simp
    · have hrep : (List.replicate b 1).toFinset = {1} := by
        ext x
        simp [List.mem_replicate, hb]
      rw [List.toFinset_cons, hrep]
      by_cases ha : a = 0
      · subst ha
        simp
      · rw [Finset.card_insert_of_notMem (by simp [ha])]
        simp [show 0 < a by omega, show 0 < b by omega]
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := unpeel_card_toFinset ht
    have hpart := unpeel_isPart ht
    set inner := unpeel ((a₁, b₁) :: rest) with hinner_def
    set S : Finset ℕ := (inner.map (· + 1)).toFinset with hS_def
    have hScard : S.card = inner.toFinset.card := by
      have hSeq : S = inner.toFinset.image (· + 1) := by
        ext x; simp [hS_def]
      rw [hSeq, Finset.card_image_of_injective _ Nat.succ_injective]
    have h1notS : 1 ∉ S := by
      simp only [hS_def, List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro y hy
      have := hpart.2.1 y hy
      omega
    have ha1mem : a₁ + 1 ∈ inner := by
      obtain ⟨u, hu⟩ := unpeel_cons_exists a₁ b₁ rest
      rw [hinner_def, hu]
      exact List.mem_cons_self
    have ha0memS : a₀ + 1 ∈ S ↔ ¬ (a₁ + 2 ≤ a₀) := by
      simp only [hS_def, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨y, hy, hyEq⟩
        have := mem_unpeel_le ht y hy
        omega
      · intro hnot
        refine ⟨a₁ + 1, ha1mem, by omega⟩
    have ha0ne1 : a₀ + 1 ≠ 1 := by omega
    simp only [unpeel, frobStat]
    rw [List.toFinset_cons, List.toFinset_append, ← hinner_def, ← hS_def]
    by_cases hbgap : b₁ + 2 ≤ b₀
    · have hrep : (List.replicate (b₀ - (b₁ + 1)) 1).toFinset = {1} := by
        ext x
        simp [List.mem_replicate, show b₀ - (b₁ + 1) ≠ 0 by omega]
      rw [hrep, Finset.union_singleton]
      have ha0mem : a₀ + 1 ∈ insert 1 S ↔ ¬ (a₁ + 2 ≤ a₀) := by
        rw [Finset.mem_insert, ha0memS]
        have ha0z : a₀ ≠ 0 := by omega
        simp [ha0z]
      by_cases hagap : a₁ + 2 ≤ a₀
      · have hnot : a₀ + 1 ∉ insert 1 S := by rw [ha0mem]; exact not_not.mpr hagap
        rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem h1notS, hScard, ih]
        simp [hagap, hbgap]
        omega
      · have hmem : a₀ + 1 ∈ insert 1 S := ha0mem.mpr hagap
        rw [Finset.insert_eq_of_mem hmem, Finset.card_insert_of_notMem h1notS, hScard, ih]
        simp [hagap, hbgap]
        omega
    · have hrep : (List.replicate (b₀ - (b₁ + 1)) 1).toFinset = ∅ := by
        have hzero : b₀ - (b₁ + 1) = 0 := by omega
        rw [hzero]
        simp
      rw [hrep, Finset.union_empty]
      by_cases hagap : a₁ + 2 ≤ a₀
      · have hnot : a₀ + 1 ∉ S := by rw [ha0memS]; exact not_not.mpr hagap
        rw [Finset.card_insert_of_notMem hnot, hScard, ih]
        simp [hagap, hbgap]
        omega
      · have hmem : a₀ + 1 ∈ S := ha0memS.mpr hagap
        rw [Finset.insert_eq_of_mem hmem, hScard, ih]
        simp [hagap, hbgap]

lemma peel_unpeel : ∀ {f : List (ℕ × ℕ)}, IsFrob f → peel (unpeel f) = f
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    have hfilt : (List.replicate b 1).filter (· > 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_replicate] at hx
      simp [hx.2]
    rw [unpeel, peel]
    simp [hfilt]
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := peel_unpeel ht
    have hpart := unpeel_isPart ht
    have hlen := unpeel_length ht
    set inner := unpeel ((a₁, b₁) :: rest) with hinner_def
    have hfilt1 : (inner.map (· + 1)).filter (· > 1) = inner.map (· + 1) := by
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have := hpart.2.1 y hy
      simp only [decide_eq_true_eq]
      omega
    have hfilt2 : (List.replicate (b₀ - (b₁ + 1)) 1).filter (· > 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_replicate] at hx
      simp [hx.2]
    have hmap : ((inner.map (· + 1) ++ List.replicate (b₀ - (b₁ + 1)) 1).filter (· > 1)).map (· - 1) =
        inner := by
      rw [List.filter_append, hfilt1, hfilt2, List.append_nil, List.map_map]
      have : ((fun x => x - 1) ∘ (fun x => x + 1)) = id := by
        funext x; simp
      rw [this, List.map_id]
    have hlen_tail : (inner.map (· + 1) ++ List.replicate (b₀ - (b₁ + 1)) 1).length = b₀ := by
      simp only [List.length_append, List.length_map, List.length_replicate, hlen]
      omega
    rw [unpeel, peel]
    simp only [← hinner_def, hmap, hpart.1, ↓reduceIte, Nat.add_sub_cancel, hlen_tail, ih]

lemma peel_cons_head (r₀ : ℕ) (rest : List ℕ) :
    ∃ tail, peel (r₀ :: rest) = (r₀ - 1, rest.length) :: tail := by
  rw [peel]
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨peel ((rest.filter (· > 1)).map (· - 1)), rfl⟩

lemma isPart_inner {r₀ : ℕ} {rest : List ℕ} (hr : IsPart (r₀ :: rest))
    (hne : (rest.filter (· > 1)).map (· - 1) ≠ []) :
    IsPart ((rest.filter (· > 1)).map (· - 1)) := by
  refine ⟨hne, ?_, ?_⟩
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [List.mem_filter] at hy
    simp only [decide_eq_true_eq] at hy
    omega
  · have hrest : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hr.2.2).2
    exact List.pairwise_map.mpr ((hrest.filter _).imp fun h => by omega)

lemma peel_isFrob_aux : ∀ n (r : List ℕ), r.length ≤ n → IsPart r → IsFrob (peel r)
  | 0, r, hlen, hr => by
    cases r with
    | nil => exact absurd rfl hr.1
    | cons _ _ => simp at hlen
  | n + 1, r, hlen, hr => by
    cases r with
    | nil => exact absurd rfl hr.1
    | cons r₀ rest =>
      rw [peel]
      set inner := (rest.filter (· > 1)).map (· - 1) with hinner_def
      by_cases hne : inner = []
      · simp only [hne, ↓reduceIte]
        exact ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩
      · simp only [hne, ↓reduceIte]
        have hinner_len : inner.length ≤ n := by
          simp only [hinner_def, List.length_map]
          have := List.length_filter_le (fun x => decide (x > 1)) rest
          simp only [List.length_cons] at hlen
          omega
        have hinner_part : IsPart inner := isPart_inner hr hne
        have ih : IsFrob (peel inner) := peel_isFrob_aux n inner hinner_len hinner_part
        refine ⟨List.cons_ne_nil _ _, List.pairwise_cons.mpr ⟨?_, ih.2⟩⟩
        cases hinner_eq : inner with
        | nil => exact absurd hinner_eq hne
        | cons i₀ itail =>
          obtain ⟨ptail, hpeel⟩ := peel_cons_head i₀ itail
          rw [hinner_eq] at ih
          rw [hpeel] at ih ⊢
          have hi₀_mem : i₀ ∈ inner := by rw [hinner_eq]; exact List.mem_cons_self
          rw [hinner_def, List.mem_map] at hi₀_mem
          rcases hi₀_mem with ⟨x, hx, hxEq⟩
          rw [List.mem_filter] at hx
          simp only [decide_eq_true_eq] at hx
          have hr₀_ge : r₀ ≥ x := (List.pairwise_cons.mp hr.2.2).1 x hx.1
          have hlen_le : (i₀ :: itail).length ≤ rest.length := by
            rw [← hinner_eq, hinner_def, List.length_map]
            exact List.length_filter_le _ _
          have hhead_gt : r₀ - 1 > i₀ - 1 ∧ rest.length > itail.length := by
            simp only [List.length_cons] at hlen_le
            omega
          intro q hq
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hhead_gt
          · have hq_lt := (List.pairwise_cons.mp ih.2).1 q hq
            omega

lemma peel_isFrob {r : List ℕ} (hr : IsPart r) : IsFrob (peel r) :=
  peel_isFrob_aux r.length r (le_refl _) hr

lemma eq_filter_gt_one_append_replicate : ∀ (l : List ℕ),
    (∀ x ∈ l, 0 < x) → l.Pairwise (· ≥ ·) →
    l = l.filter (· > 1) ++ List.replicate (l.length - (l.filter (· > 1)).length) 1
  | [], _, _ => rfl
  | x :: t, hpos, hpw => by
    have ht_pos : ∀ y ∈ t, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    have ht_pw : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpw).2
    by_cases hx : x > 1
    · have ih := eq_filter_gt_one_append_replicate t ht_pos ht_pw
      have hfx : (x :: t).filter (· > 1) = x :: t.filter (· > 1) := by
        simp [hx]
      rw [hfx, List.cons_append, List.length_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact congrArg (x :: ·) ih
    · have hx1 : x = 1 := by have := hpos x List.mem_cons_self; omega
      have hall1 : ∀ y ∈ t, y = 1 := by
        intro y hy
        have h1 := (List.pairwise_cons.mp hpw).1 y hy
        have h2 := ht_pos y hy
        omega
      have hft : (x :: t).filter (· > 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · simp [hx1]
        · simp [hall1 y hy]
      rw [hft, List.nil_append, List.length_nil, Nat.sub_zero]
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun y hy => ?_⟩
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx1
      · exact hall1 y hy

lemma unpeel_peel_aux : ∀ n (r : List ℕ), r.length ≤ n → IsPart r → unpeel (peel r) = r
  | 0, r, hlen, hr => by
    cases r with
    | nil => exact absurd rfl hr.1
    | cons _ _ => simp at hlen
  | n + 1, r, hlen, hr => by
    cases r with
    | nil => exact absurd rfl hr.1
    | cons r₀ rest =>
      have hr₀_pos : 0 < r₀ := hr.2.1 r₀ List.mem_cons_self
      have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hr.2.1 x (List.mem_cons_of_mem r₀ hx)
      have hrest_pw : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hr.2.2).2
      have hsplit := eq_filter_gt_one_append_replicate rest hrest_pos hrest_pw
      rw [peel]
      set inner := (rest.filter (· > 1)).map (· - 1) with hinner_def
      by_cases hne : inner = []
      · simp only [hne, ↓reduceIte, unpeel]
        have hfilt_nil : rest.filter (· > 1) = [] := by
          simpa [hinner_def] using hne
        rw [hfilt_nil, List.nil_append, List.length_nil, Nat.sub_zero] at hsplit
        rw [Nat.sub_add_cancel hr₀_pos, ← hsplit]
      · simp only [hne, ↓reduceIte]
        have hinner_len : inner.length ≤ n := by
          simp only [hinner_def, List.length_map]
          have := List.length_filter_le (fun x => decide (x > 1)) rest
          simp only [List.length_cons] at hlen
          omega
        have hinner_part : IsPart inner := isPart_inner hr hne
        have ih : unpeel (peel inner) = inner := unpeel_peel_aux n inner hinner_len hinner_part
        cases hinner_eq : inner with
        | nil => exact absurd hinner_eq hne
        | cons i₀ itail =>
          obtain ⟨ptail, hpeel⟩ := peel_cons_head i₀ itail
          rw [hinner_eq] at ih
          rw [hpeel] at ih ⊢
          simp only [unpeel, ih]
          have hlen_eq : itail.length + 1 = (rest.filter (· > 1)).length := by
            have : (i₀ :: itail).length = (rest.filter (· > 1)).length := by
              rw [← hinner_eq, hinner_def, List.length_map]
            simpa using this
          have hmap_back : (i₀ :: itail).map (· + 1) = rest.filter (· > 1) := by
            rw [← hinner_eq, hinner_def, List.map_map]
            conv_rhs => rw [← List.map_id (rest.filter (· > 1))]
            apply List.map_congr_left
            intro x hx
            rw [List.mem_filter] at hx
            simp only [decide_eq_true_eq] at hx
            simp only [Function.comp_apply, id_eq]
            omega
          rw [Nat.sub_add_cancel hr₀_pos, hmap_back, hlen_eq, ← hsplit]

lemma unpeel_peel {r : List ℕ} (hr : IsPart r) : unpeel (peel r) = r :=
  unpeel_peel_aux r.length r (le_refl _) hr

/-! ### Part 2: `frobToStrict` and `strictToFrob` -/

lemma frobToStrict_cons_exists (a₀ b₀ : ℕ) (t : List (ℕ × ℕ)) :
    ∃ u, frobToStrict ((a₀, b₀) :: t) = (a₀ + b₀ + 1) :: u := by
  cases t with
  | nil =>
    by_cases ha : a₀ = 0
    · exact ⟨[], by simp [frobToStrict, ha]⟩
    · exact ⟨[a₀], by simp [frobToStrict, ha]⟩
  | cons p rest =>
    exact ⟨(a₀ + p.2 + 1) :: frobToStrict (p :: rest), rfl⟩

lemma frobToStrict_sum : ∀ f : List (ℕ × ℕ), (frobToStrict f).sum = frobSum f
  | [] => rfl
  | [(a, b)] => by
    by_cases ha : a = 0
    · simp [frobToStrict, frobSum, ha]
    · simp [frobToStrict, frobSum, ha]; omega
  | (a₀, b₀) :: (a₁, b₁) :: rest => by
    simp only [frobToStrict, frobSum, List.sum_cons, frobToStrict_sum ((a₁, b₁) :: rest)]
    omega

lemma mem_frobToStrict_le : ∀ {a₀ b₀ : ℕ} {t : List (ℕ × ℕ)},
    IsFrob ((a₀, b₀) :: t) → ∀ x ∈ frobToStrict ((a₀, b₀) :: t), x ≤ a₀ + b₀ + 1
  | a₀, b₀, [], _, x, hx => by
    by_cases ha : a₀ = 0
    · simp [frobToStrict, ha] at hx; omega
    · simp [frobToStrict, ha] at hx; rcases hx with rfl | rfl <;> omega
  | a₀, b₀, (a₁, b₁) :: rest, hf, x, hx => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    simp only [frobToStrict, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := mem_frobToStrict_le ht x hx
      omega

lemma frobToStrict_isStrict : ∀ {f : List (ℕ × ℕ)}, IsFrob f → IsStrict (frobToStrict f)
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    by_cases ha : a = 0
    · refine ⟨by simp [frobToStrict, ha], ?_, by simp [frobToStrict, ha]⟩
      intro x hx; simp [frobToStrict, ha] at hx; omega
    · refine ⟨by simp [frobToStrict, ha], ?_, ?_⟩
      · intro x hx; simp [frobToStrict, ha] at hx; rcases hx with rfl | rfl <;> omega
      · simp [frobToStrict, ha]
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := frobToStrict_isStrict ht
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx
      simp only [frobToStrict, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact ih.2.1 x hx
    · simp only [frobToStrict, List.pairwise_cons]
      refine ⟨?_, ?_, ih.2.2⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := mem_frobToStrict_le ht x hx
          omega
      · intro x hx
        have := mem_frobToStrict_le ht x hx
        omega

lemma runs_singleton (x : ℕ) : runs [x] = 1 := by
  have h : ([x].toFinset.filter fun y => y + 1 ∉ [x]) = {x} := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    constructor
    · exact fun hy => hy.1
    · rintro rfl; exact ⟨rfl, by omega⟩
  rw [runs, h, Finset.card_singleton]

lemma runs_cons_cons {x y : ℕ} {t : List ℕ} (hpw : (x :: y :: t).Pairwise (· > ·)) :
    runs (x :: y :: t) = (if y + 2 ≤ x then 1 else 0) + runs (y :: t) := by
  have hxy : x > y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
  have hxt : ∀ z ∈ t, x > z := fun z hz => (List.pairwise_cons.mp hpw).1 z (List.mem_cons_of_mem y hz)
  have hyt : ∀ z ∈ t, y > z := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1
  set A : Finset ℕ := (y :: t).toFinset.filter (fun z => z + 1 ∉ y :: t) with hA_def
  set C : Finset ℕ := (x :: y :: t).toFinset.filter (fun z => z + 1 ∉ x :: y :: t) with hC_def
  have hx_notA : x ∉ A := by
    simp only [hA_def, Finset.mem_filter, List.mem_toFinset, List.mem_cons, not_and]
    intro hmem
    rcases hmem with rfl | hmem
    · omega
    · have := hxt x hmem; omega
  have hy_memA : y ∈ A := by
    simp only [hA_def, Finset.mem_filter, List.mem_toFinset, List.mem_cons, true_or, true_and, not_or]
    refine ⟨by omega, fun hmem => ?_⟩
    have := hyt (y + 1) hmem
    omega
  have hx_memC : x ∈ C := by
    simp only [hC_def, Finset.mem_filter, List.mem_toFinset, List.mem_cons, true_or, true_and, not_or]
    refine ⟨by omega, by omega, fun hmem => ?_⟩
    have := hxt (x + 1) hmem
    omega
  have hC_eq : ∀ z, z ∈ C ↔ z = x ∨ (z ∈ A ∧ z + 1 ≠ x) := by
    intro z
    simp only [hC_def, hA_def, Finset.mem_filter, List.mem_toFinset, List.mem_cons, not_or]
    constructor
    · rintro ⟨rfl | hz, hzx, hzy, hzt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hz, hzy, hzt⟩, hzx⟩
    · rintro (hzx | ⟨⟨hz, hzy, hzt⟩, hzx⟩)
      · subst hzx
        refine ⟨Or.inl rfl, by omega, by omega, fun h => ?_⟩
        have := hxt (z + 1) h; omega
      · exact ⟨Or.inr hz, hzx, hzy, hzt⟩
  by_cases hgap : y + 2 ≤ x
  · have hCA : C = insert x A := by
      ext z
      rw [hC_eq, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨hz, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hz
      · rintro (rfl | hz)
        · exact Or.inl rfl
        · refine Or.inr ⟨hz, ?_⟩
          simp only [hA_def, Finset.mem_filter, List.mem_toFinset, List.mem_cons] at hz
          rcases hz.1 with rfl | hzt
          · omega
          · have := hyt z hzt; omega
    change C.card = (if y + 2 ≤ x then 1 else 0) + A.card
    rw [hCA, Finset.card_insert_of_notMem hx_notA, if_pos hgap]
    omega
  · have hxy1 : x = y + 1 := by omega
    have hCB : C = insert x (A.erase y) := by
      ext z
      rw [hC_eq, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hz, hzx⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hzx (by omega), hz⟩
      · rintro (rfl | ⟨hzy, hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, by omega⟩
    have hx_notB : x ∉ A.erase y := fun h => hx_notA (Finset.mem_of_mem_erase h)
    change C.card = (if y + 2 ≤ x then 1 else 0) + A.card
    rw [hCB, Finset.card_insert_of_notMem hx_notB, Finset.card_erase_of_mem hy_memA, if_neg hgap]
    have hApos : 0 < A.card := Finset.card_pos.mpr ⟨y, hy_memA⟩
    omega

lemma runs_frobToStrict : ∀ {f : List (ℕ × ℕ)}, IsFrob f → runs (frobToStrict f) = frobStat f
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    by_cases ha : a = 0
    · simp [frobToStrict, frobStat, ha, runs_singleton]
    · simp only [frobToStrict, frobStat, ha, ↓reduceIte]
      have hpw : [a + b + 1, a].Pairwise (· > ·) := by simp
      rw [runs_cons_cons hpw, runs_singleton]
      by_cases hb : 0 < b
      · have h1 : a + 2 ≤ a + b + 1 := by omega
        have h2 : 0 < a ∧ 0 < b := ⟨by omega, hb⟩
        simp [h1, h2]
      · have h1 : ¬ (a + 2 ≤ a + b + 1) := by omega
        have h2 : ¬ (0 < a ∧ 0 < b) := by omega
        simp [h1, h2]
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have ih := runs_frobToStrict ht
    have hst := frobToStrict_isStrict hf
    obtain ⟨u, hu⟩ := frobToStrict_cons_exists a₁ b₁ rest
    have hst' : ((a₀ + b₀ + 1) :: (a₀ + b₁ + 1) :: (a₁ + b₁ + 1) :: u).Pairwise (· > ·) := by
      simpa [frobToStrict, hu] using hst.2.2
    have hst'' : ((a₀ + b₁ + 1) :: (a₁ + b₁ + 1) :: u).Pairwise (· > ·) :=
      (List.pairwise_cons.mp hst').2
    simp only [frobToStrict, frobStat, hu] at ih ⊢
    rw [runs_cons_cons hst', runs_cons_cons hst'', ih]
    have hcond1 : ((a₀ + b₁ + 1) + 2 ≤ a₀ + b₀ + 1) ↔ (b₁ + 2 ≤ b₀) := by omega
    have hcond2 : ((a₁ + b₁ + 1) + 2 ≤ a₀ + b₁ + 1) ↔ (a₁ + 2 ≤ a₀) := by omega
    simp only [hcond1, hcond2]
    omega

lemma strictToFrob_frobToStrict : ∀ {f : List (ℕ × ℕ)},
    IsFrob f → strictToFrob (frobToStrict f) = f
  | [], hf => absurd rfl hf.1
  | [(a, b)], _ => by
    by_cases ha : a = 0
    · subst ha; simp [frobToStrict, strictToFrob]
    · simp only [frobToStrict, ha, ↓reduceIte, strictToFrob, List.cons.injEq, Prod.mk.injEq,
        and_true, true_and]
      omega
  | (a₀, b₀) :: (a₁, b₁) :: rest, hf => by
    have ht : IsFrob ((a₁, b₁) :: rest) := isFrob_tail hf
    have hgt : a₀ > a₁ ∧ b₀ > b₁ := isFrob_head_gt hf
    have ih := strictToFrob_frobToStrict ht
    obtain ⟨u, hu⟩ := frobToStrict_cons_exists a₁ b₁ rest
    simp only [frobToStrict, hu]
    rw [strictToFrob, ← hu, ih]
    simp only [List.cons.injEq, Prod.mk.injEq, and_true]
    omega

lemma strictToFrob_spec : ∀ {l : List ℕ},
    IsStrict l → IsFrob (strictToFrob l) ∧ frobToStrict (strictToFrob l) = l
  | [], hl => absurd rfl hl.1
  | [r], hl => by
    have hr : 0 < r := hl.2.1 r List.mem_cons_self
    refine ⟨⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩, ?_⟩
    simp [strictToFrob, frobToStrict]
    omega
  | [r, l'], hl => by
    have hl' : 0 < l' := hl.2.1 l' (List.mem_cons_of_mem r List.mem_cons_self)
    have hrl' : r > l' := (List.pairwise_cons.mp hl.2.2).1 l' List.mem_cons_self
    refine ⟨⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩, ?_⟩
    simp only [strictToFrob, frobToStrict, show l' ≠ 0 by omega, ↓reduceIte, List.cons.injEq,
      and_true]
    omega
  | r :: l' :: r' :: rest, hl => by
    have hrl' : r > l' := (List.pairwise_cons.mp hl.2.2).1 l' List.mem_cons_self
    have hl'r' : l' > r' :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hl.2.2).2).1 r' List.mem_cons_self
    have hsub : IsStrict (r' :: rest) := by
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · intro x hx
        exact hl.2.1 x (List.mem_cons_of_mem r (List.mem_cons_of_mem l' hx))
      · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hl.2.2).2).2
    obtain ⟨ih_frob, ih_eq⟩ := strictToFrob_spec hsub
    cases hsf : strictToFrob (r' :: rest) with
    | nil => exact absurd hsf ih_frob.1
    | cons p tail =>
      rcases p with ⟨a₁, b₁⟩
      rw [hsf] at ih_frob ih_eq
      obtain ⟨u, hu⟩ := frobToStrict_cons_exists a₁ b₁ tail
      rw [hu, List.cons.injEq] at ih_eq
      have hr'eq : a₁ + b₁ + 1 = r' := ih_eq.1
      have hgt_head : a₁ + (l' - r') > a₁ ∧ b₁ + (r - l') > b₁ := by omega
      have hnew_frob : IsFrob ((a₁ + (l' - r'), b₁ + (r - l')) :: (a₁, b₁) :: tail) := by
        refine ⟨List.cons_ne_nil _ _, List.pairwise_cons.mpr ⟨?_, ih_frob.2⟩⟩
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hgt_head
        · have hq_lt := (List.pairwise_cons.mp ih_frob.2).1 q hq
          omega
      refine ⟨?_, ?_⟩
      · simpa [strictToFrob, hsf] using hnew_frob
      · simp only [strictToFrob, hsf, frobToStrict, hu, List.cons.injEq]
        refine ⟨by omega, by omega, hr'eq, ih_eq.2⟩

/-! ### Part 3: Glue to `Nat.Partition n` -/

lemma sort_ge_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (↑l : Multiset ℕ).sort (· ≥ ·) = l := by
  have hperm : ((↑l : Multiset ℕ).sort (· ≥ ·)).Perm l :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑l : Multiset ℕ) (· ≥ ·))
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hl

lemma pairwise_gt_of_ge_nodup {l : List ℕ} (hge : l.Pairwise (· ≥ ·)) (hnd : l.Nodup) :
    l.Pairwise (· > ·) := by
  have hne : l.Pairwise (· ≠ ·) := hnd
  exact (hge.and hne).imp fun h => by omega

lemma odd_to_pos_roundtrip {l : List ℕ} (hodd : ∀ x ∈ l, Odd x) :
    (l.map (fun x => (x + 1) / 2)).map (fun y => 2 * y - 1) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  obtain ⟨m, rfl⟩ := hodd x hx
  simp only [Function.comp_apply, id_eq]
  omega

lemma pos_to_odd_roundtrip {l : List ℕ} (hpos : ∀ y ∈ l, 0 < y) :
    (l.map (fun y => 2 * y - 1)).map (fun x => (x + 1) / 2) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro y hy
  have := hpos y hy
  simp only [Function.comp_apply, id_eq]
  omega

lemma card_toFinset_map_odd {r : List ℕ} (hpos : ∀ y ∈ r, 0 < y) :
    (r.map (fun y => 2 * y - 1)).toFinset.card = r.toFinset.card := by
  have heq : (r.map (fun y => 2 * y - 1)).toFinset = r.toFinset.image (fun y => 2 * y - 1) := by
    ext x; simp
  rw [heq]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  dsimp only at hab
  have ha' : 0 < a := hpos a (List.mem_toFinset.mp ha)
  have hb' : 0 < b := hpos b (List.mem_toFinset.mp hb)
  omega

lemma odd_of_pos (y : ℕ) (hy : 0 < y) : Odd (2 * y - 1) :=
  ⟨y - 1, by omega⟩

theorem sylvester_thm (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) : T n k = R n k := by
  unfold T R
  set S_odd := Finset.univ.filter fun p : Nat.Partition n =>
    (∀ i ∈ p.parts, Odd i) ∧ p.parts.toFinset.card = k
  set S_str := Finset.univ.filter fun p : Nat.Partition n =>
    p.parts.Nodup ∧ (p.parts.toFinset.filter fun x => x + 1 ∉ p.parts).card = k
  have hodd_to_part : ∀ p ∈ S_odd,
      let mu := p.parts.sort (· ≥ ·)
      let r := mu.map (fun x => (x + 1) / 2)
      IsPart r ∧ oddSum r = n ∧ r.toFinset.card = k ∧ r.map (fun y => 2 * y - 1) = mu := by
    intro p hp
    simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    set mu := p.parts.sort (· ≥ ·) with hmu_def
    have hmu_coe : (↑mu : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
    have hmu_mem : ∀ x, x ∈ mu ↔ x ∈ p.parts := fun x => Multiset.mem_sort (· ≥ ·)
    have hmu_sum : mu.sum = n := by
      rw [← Multiset.sum_coe, hmu_coe, p.parts_sum]
    have hmu_ne : mu ≠ [] := by
      intro h
      rw [h, List.sum_nil] at hmu_sum
      omega
    have hmu_odd : ∀ x ∈ mu, Odd x := fun x hx => hp.1 x ((hmu_mem x).mp hx)
    have hmu_pw : mu.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
    set r := mu.map (fun x => (x + 1) / 2) with hr_def
    have hr_part : IsPart r := by
      refine ⟨by simpa [hr_def] using hmu_ne, ?_, ?_⟩
      · intro y hy
        rw [hr_def, List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        obtain ⟨m, rfl⟩ := hmu_odd x hx
        omega
      · exact List.pairwise_map.mpr (hmu_pw.imp fun h => by omega)
    have hrt : r.map (fun y => 2 * y - 1) = mu := odd_to_pos_roundtrip hmu_odd
    have hr_sum : oddSum r = n := by
      rw [oddSum, hrt, hmu_sum]
    have hmu_fin : mu.toFinset = p.parts.toFinset := by
      ext x; simp [hmu_mem]
    have hr_card : r.toFinset.card = k := by
      have := card_toFinset_map_odd hr_part.2.1
      rw [hrt, hmu_fin, hp.2] at this
      exact this.symm
    exact ⟨hr_part, hr_sum, hr_card, hrt⟩
  have hstr_to_strict : ∀ q ∈ S_str,
      let lam := q.parts.sort (· ≥ ·)
      IsStrict lam ∧ lam.sum = n ∧ runs lam = k := by
    intro q hq
    simp only [S_str, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    set lam := q.parts.sort (· ≥ ·) with hlam_def
    have hlam_coe : (↑lam : Multiset ℕ) = q.parts := Multiset.sort_eq q.parts (· ≥ ·)
    have hlam_mem : ∀ x, x ∈ lam ↔ x ∈ q.parts := fun x => Multiset.mem_sort (· ≥ ·)
    have hlam_sum : lam.sum = n := by
      rw [← Multiset.sum_coe, hlam_coe, q.parts_sum]
    have hlam_ne : lam ≠ [] := by
      intro h
      rw [h, List.sum_nil] at hlam_sum
      omega
    have hlam_pos : ∀ x ∈ lam, 0 < x := fun x hx => q.parts_pos ((hlam_mem x).mp hx)
    have hlam_nodup : lam.Nodup := by
      rw [← Multiset.coe_nodup, hlam_coe]
      exact hq.1
    have hlam_pw : lam.Pairwise (· > ·) :=
      pairwise_gt_of_ge_nodup (Multiset.pairwise_sort q.parts (· ≥ ·)) hlam_nodup
    have hlam_runs : runs lam = k := by
      have hfin : lam.toFinset.filter (fun x => x + 1 ∉ lam) =
          q.parts.toFinset.filter (fun x => x + 1 ∉ q.parts) := by
        ext x
        simp [hlam_mem]
      rw [runs, hfin, hq.2]
    exact ⟨⟨hlam_ne, hlam_pos, hlam_pw⟩, hlam_sum, hlam_runs⟩
  let fwd : ∀ p ∈ S_odd, Nat.Partition n := fun p hp =>
    let r := (p.parts.sort (· ≥ ·)).map (fun x => (x + 1) / 2)
    let lam := frobToStrict (peel r)
    have h := hodd_to_part p hp
    have hf : IsFrob (peel r) := peel_isFrob h.1
    have hst : IsStrict lam := frobToStrict_isStrict hf
    { parts := (↑lam : Multiset ℕ)
      parts_pos := fun {i} hi => hst.2.1 i (Multiset.mem_coe.mp hi)
      parts_sum := by
        rw [Multiset.sum_coe, frobToStrict_sum, ← unpeel_oddSum hf, unpeel_peel h.1]
        exact h.2.1 }
  let bwd : ∀ q ∈ S_str, Nat.Partition n := fun q hq =>
    let lam := q.parts.sort (· ≥ ·)
    let r := unpeel (strictToFrob lam)
    let mu := r.map (fun y => 2 * y - 1)
    have h := hstr_to_strict q hq
    have hspec := strictToFrob_spec h.1
    have hr : IsPart r := unpeel_isPart hspec.1
    { parts := (↑mu : Multiset ℕ)
      parts_pos := fun {i} hi => by
        rw [Multiset.mem_coe, List.mem_map] at hi
        rcases hi with ⟨y, hy, rfl⟩
        have := hr.2.1 y hy
        omega
      parts_sum := by
        rw [Multiset.sum_coe]
        change oddSum r = n
        rw [unpeel_oddSum hspec.1, ← frobToStrict_sum, hspec.2]
        exact h.2.1 }
  refine Finset.card_bij' (fun p hp => fwd p hp) (fun q hq => bwd q hq) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S_str, Finset.mem_filter, Finset.mem_univ, true_and]
    set r := (p.parts.sort (· ≥ ·)).map (fun x => (x + 1) / 2)
    set lam := frobToStrict (peel r)
    have h := hodd_to_part p hp
    have hf : IsFrob (peel r) := peel_isFrob h.1
    have hst : IsStrict lam := frobToStrict_isStrict hf
    change (↑lam : Multiset ℕ).Nodup ∧
      ((↑lam : Multiset ℕ).toFinset.filter fun x => x + 1 ∉ (↑lam : Multiset ℕ)).card = k
    refine ⟨Multiset.coe_nodup.mpr (hst.2.2.imp fun hab => ne_of_gt hab), ?_⟩
    have hruns : ((↑lam : Multiset ℕ).toFinset.filter fun x => x + 1 ∉ (↑lam : Multiset ℕ)).card =
        runs lam := by
      congr 1
    rw [hruns, runs_frobToStrict hf, ← unpeel_card_toFinset hf, unpeel_peel h.1]
    exact h.2.2.1
  · intro q hq
    simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and]
    set lam := q.parts.sort (· ≥ ·)
    set r := unpeel (strictToFrob lam)
    set mu := r.map (fun y => 2 * y - 1)
    have h := hstr_to_strict q hq
    have hspec := strictToFrob_spec h.1
    have hr : IsPart r := unpeel_isPart hspec.1
    change (∀ i ∈ (↑mu : Multiset ℕ), Odd i) ∧ (↑mu : Multiset ℕ).toFinset.card = k
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Multiset.mem_coe, List.mem_map] at hi
      rcases hi with ⟨y, hy, rfl⟩
      exact odd_of_pos y (hr.2.1 y hy)
    · have hfin : (↑mu : Multiset ℕ).toFinset = mu.toFinset := by
        ext x; simp
      rw [hfin, card_toFinset_map_odd hr.2.1, unpeel_card_toFinset hspec.1,
        ← runs_frobToStrict hspec.1, hspec.2]
      exact h.2.2
  · intro p hp
    ext1
    change (↑((unpeel (strictToFrob ((↑(frobToStrict (peel ((p.parts.sort (· ≥ ·)).map (fun x => (x + 1) / 2)))) : Multiset ℕ).sort (· ≥ ·)))).map (fun y => 2 * y - 1)) : Multiset ℕ) = p.parts
    set r := (p.parts.sort (· ≥ ·)).map (fun x => (x + 1) / 2)
    have h := hodd_to_part p hp
    have hf : IsFrob (peel r) := peel_isFrob h.1
    have hst : IsStrict (frobToStrict (peel r)) := frobToStrict_isStrict hf
    have hsort : (↑(frobToStrict (peel r)) : Multiset ℕ).sort (· ≥ ·) = frobToStrict (peel r) :=
      sort_ge_of_pairwise (hst.2.2.imp fun hab => le_of_lt hab)
    rw [hsort, strictToFrob_frobToStrict hf, unpeel_peel h.1, h.2.2.2, Multiset.sort_eq]
  · intro q hq
    ext1
    change (↑(frobToStrict (peel (((↑((unpeel (strictToFrob (q.parts.sort (· ≥ ·)))).map (fun y => 2 * y - 1)) : Multiset ℕ).sort (· ≥ ·)).map (fun x => (x + 1) / 2)))) : Multiset ℕ) = q.parts
    set lam := q.parts.sort (· ≥ ·)
    set r := unpeel (strictToFrob lam)
    have h := hstr_to_strict q hq
    have hspec := strictToFrob_spec h.1
    have hr : IsPart r := unpeel_isPart hspec.1
    have hmu_pw : (r.map (fun y => 2 * y - 1)).Pairwise (· ≥ ·) :=
      List.pairwise_map.mpr (hr.2.2.imp fun hab => by omega)
    have hsort : (↑(r.map (fun y => 2 * y - 1)) : Multiset ℕ).sort (· ≥ ·) =
        r.map (fun y => 2 * y - 1) :=
      sort_ge_of_pairwise hmu_pw
    rw [hsort, pos_to_odd_roundtrip hr.2.1, peel_unpeel hspec.1, hspec.2, Multiset.sort_eq]

end OMA.A116674Proof

open OMA.A116674Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a116674.main :=
  sylvester_thm
