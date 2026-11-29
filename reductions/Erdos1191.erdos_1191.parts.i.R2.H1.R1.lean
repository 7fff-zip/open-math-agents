import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H1.R1 of step Erdos1191.erdos_1191.parts.i.R2.H1
-- Credit: @Narden91

/-!
# Compactness, Stride-Annulus Density, and Difference-Density Dichotomy for Erdős Problem 1191(i) (`R2.H1`)

Reduces `OMA.R_Erdos1191_erdos_1191_parts_i_R2.H1` (the finite regular-profile Sidon obstruction)
to an infinite regular Sidon dichotomy according to the upper dyadic density of the difference set
`D(A) ∩ [1, 2^m]`:

* `H1` (Zero upper difference density — tractable via Erdős 1956 / Halberstam–Roth block-collision
  energy): no infinite regular Sidon set with uniform stride-`s` annulus density and block collision
  bound can satisfy `limsup_{m → ∞} |D(A) ∩ [1, 2^m]| / 2^m = 0`.
* `H2` (Positive upper difference density — the open Erdős–Sárközy–Sós / 1191(i) core): no
  infinite regular Sidon set with uniform stride-`s` annulus density and block collision bound can
  satisfy `limsup_{m → ∞} |D(A) ∩ [1, 2^m]| / 2^m > 0`.

Inside `main`, we prove completely unconditionally:
1. Ultrafilter compactness (`compact_regular_sidon`): failure of the finite regular obstruction
   yields a single infinite positive Sidon set `A` satisfying `2^j < d * c_j(A)^2 * j` and
   `c_j(A)^2 * j ≤ C * 2^j` for all `j ≥ J`.
2. Infiniteness (`infinite_of_critical_lower`) via `n^2 ≤ 2^n` (`n ≥ 4`).
3. Explicit stride-`s` annulus extraction (`regular_stride_annulus`, `s = Nat.log 2 (8 * d * C) + 1`):
   proving `2^(j+s) < 4 * d * |A ∩ (2^j, 2^(j+s)]|^2 * (j+s)` for all `j ≥ max J (max s 1)`.
4. Sidon difference injectivity (`sidon_diff_inj`) and exact dyadic block-collision energy bound
   (`sidon_block_energy_le`): for every `m, T : ℕ`,
   `∑_{t < T} N_{2^m}(t) * (N_{2^m}(t) - 1) ≤ 2 * |D(A) ∩ [1, 2^m]|`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1

open Filter Set

private lemma sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 4 with hk | hk
    · have hk3 : k = 3 := by omega
      subst hk3
      decide
    · have hih := ih hk
      have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma sidon_diff_inj {A : Set ℕ} (hA : IsSidon A)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : b₁ < a₁) (h₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  rcases hA a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with ⟨ha, hb⟩ | ⟨hab, _⟩
  · exact ⟨ha, hb.symm⟩
  · omega

private lemma sidon_block_energy_le {A : Set ℕ} (hA : IsSidon A) (m T : ℕ) :
    ∑ t ∈ Finset.range T,
      (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
      ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
      2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard := by
  classical
  let B (t : ℕ) : Finset ℕ := (Finset.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).filter (· ∈ A)
  let P (t : ℕ) : Finset (ℕ × ℕ) := (B t ×ˢ B t).filter fun p => p.2 < p.1
  let Dset : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}
  have hDfin : Dset.Finite :=
    (Set.finite_Icc 1 (2 ^ m)).subset fun _ hk => ⟨hk.1, hk.2.1⟩
  let D : Finset ℕ := hDfin.toFinset
  have hB_card : ∀ t : ℕ, (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard = (B t).card := by
    intro t
    have heq : A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m) = (B t : Set ℕ) := by
      ext x
      simp only [B, Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Ioc,
        Set.mem_Ioc, and_comm]
    rw [heq, Set.ncard_coe_finset]
  have h2P : ∀ t : ℕ, 2 * (P t).card = (B t).card * ((B t).card - 1) := by
    intro t
    let Q : Finset (ℕ × ℕ) := (B t ×ˢ B t).filter fun p => p.1 < p.2
    have hdisj : Disjoint (P t) Q := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hunion : P t ∪ Q = (B t).offDiag := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
        · exact ⟨ha, hb, ne_of_gt hlt⟩
        · exact ⟨ha, hb, ne_of_lt hlt⟩
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
    have hPQ : (P t).card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hoff : (B t).offDiag.card = (B t).card * (B t).card - (B t).card :=
      Finset.offDiag_card (B t)
    have hsum : (P t).card + Q.card = (B t).offDiag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmul : (B t).card * ((B t).card - 1) = (B t).card * (B t).card - (B t).card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hPdisj : ((Finset.range T : Set ℕ)).PairwiseDisjoint P := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp₁ hp₂
    have h1 := hp₁.1.1.1
    have h2 := hp₂.1.1.1
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (t₁ + 1) * 2 ^ m ≤ t₂ * 2 ^ m := Nat.mul_le_mul_right _ hlt
      omega
    · have hle : (t₂ + 1) * 2 ^ m ≤ t₁ * 2 ^ m := Nat.mul_le_mul_right _ hlt
      omega
  let U : Finset (ℕ × ℕ) := (Finset.range T).biUnion P
  have hU_card : U.card = ∑ t ∈ Finset.range T, (P t).card :=
    Finset.card_biUnion hPdisj
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 - p.2) (U : Set (ℕ × ℕ)) (D : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.1 hp
    simp only [P, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hpt
    rw [Set.Finite.mem_toFinset]
    have hdiff_le : p.1 - p.2 ≤ 2 ^ m := by
      have h1 : p.1 ≤ (t + 1) * 2 ^ m := hpt.1.1.1.2
      have h2 : t * 2 ^ m < p.2 := hpt.1.2.1.1
      have hstep : (t + 1) * 2 ^ m = t * 2 ^ m + 2 ^ m := by rw [add_mul, one_mul]
      omega
    exact ⟨Nat.sub_pos_of_lt hpt.2, hdiff_le, p.1, hpt.1.1.2, p.2, hpt.1.2.2, hpt.2, rfl⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (U : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    obtain ⟨t₁, _, hpt₁⟩ := Finset.mem_biUnion.1 hp₁
    obtain ⟨t₂, _, hpt₂⟩ := Finset.mem_biUnion.1 hp₂
    simp only [P, B, Finset.mem_filter, Finset.mem_product] at hpt₁ hpt₂
    have ⟨ha, hb⟩ := sidon_diff_inj hA hpt₁.1.1.2 hpt₁.1.2.2 hpt₂.1.1.2 hpt₂.1.2.2 hpt₁.2 hpt₂.2 heq
    exact Prod.ext ha hb
  have hU_le : U.card ≤ D.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hD_card : D.card = Dset.ncard := by
    rw [← Set.ncard_coe_finset D, Set.Finite.coe_toFinset]
  calc
    ∑ t ∈ Finset.range T,
        (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
        ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1)
      = ∑ t ∈ Finset.range T, (B t).card * ((B t).card - 1) := by
          refine Finset.sum_congr rfl fun t _ => by rw [hB_card t]
    _ = ∑ t ∈ Finset.range T, 2 * (P t).card := by
          refine Finset.sum_congr rfl fun t _ => (h2P t).symm
    _ = 2 * ∑ t ∈ Finset.range T, (P t).card := by rw [Finset.mul_sum]
    _ = 2 * U.card := by rw [hU_card]
    _ ≤ 2 * D.card := Nat.mul_le_mul_left 2 hU_le
    _ = 2 * Dset.ncard := by rw [hD_card]

private lemma infinite_of_critical_lower {A : Set ℕ} {d J : ℕ}
    (hlow : ∀ j, J ≤ j → 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) :
    A.Infinite := by
  intro hfin
  let M := A.ncard
  let j := max J (max 4 (d * M ^ 2))
  have hjJ : J ≤ j := le_max_left _ _
  have hj4 : 4 ≤ j := (le_max_left _ _).trans (le_max_right _ _)
  have hjdM : d * M ^ 2 ≤ j := (le_max_right _ _).trans (le_max_right _ _)
  have hlt := hlow j hjJ
  have hcard : (A ∩ Set.Icc 1 (2 ^ j)).ncard ≤ M :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  have hsq : (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hcard 2
  have hle1 : d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ d * M ^ 2 * j :=
    Nat.mul_le_mul_right j (Nat.mul_le_mul_left d hsq)
  have hle2 : d * M ^ 2 * j ≤ j ^ 2 := by
    calc d * M ^ 2 * j ≤ j * j := Nat.mul_le_mul_right j hjdM
      _ = j ^ 2 := by ring
  have hle3 : j ^ 2 ≤ 2 ^ j := sq_le_two_pow j hj4
  omega

private lemma regular_stride_annulus {A : Set ℕ} {d C J : ℕ}
    (hlow : ∀ j, J ≤ j → 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j)
    (hup : ∀ j, J ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) :
    let s := Nat.log 2 (8 * d * C) + 1
    ∀ j, max J (max s 1) ≤ j →
      2 ^ (j + s) < 4 * d * (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))).ncard ^ 2 * (j + s) := by
  intro s j hj
  have hjJ : J ≤ j := (le_max_left _ _).trans hj
  have hjs : s ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have hj1 : 1 ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hpow_le : 2 ^ j ≤ 2 ^ (j + s) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right j s)
  have hsplit : A ∩ Set.Icc 1 (2 ^ (j + s)) =
      (A ∩ Set.Icc 1 (2 ^ j)) ∪ (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨hxA, hx1, hxu⟩
      by_cases hle : x ≤ 2 ^ j
      · exact Or.inl ⟨hxA, hx1, hle⟩
      · exact Or.inr ⟨hxA, Nat.lt_of_not_ge hle, hxu⟩
    · rintro (⟨hxA, hx1, hle⟩ | ⟨hxA, hgt, hxu⟩)
      · exact ⟨hxA, hx1, hle.trans hpow_le⟩
      · have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact ⟨hxA, by omega, hxu⟩
  have hdisj : Disjoint (A ∩ Set.Icc 1 (2 ^ j)) (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc] at h1 h2
    omega
  have hfin1 : (A ∩ Set.Icc 1 (2 ^ j)).Finite := (Set.finite_Icc 1 (2 ^ j)).subset Set.inter_subset_right
  have hfin2 : (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))).Finite :=
    (Set.finite_Ioc (2 ^ j) (2 ^ (j + s))).subset Set.inter_subset_right
  have hadd : (A ∩ Set.Icc 1 (2 ^ (j + s))).ncard =
      (A ∩ Set.Icc 1 (2 ^ j)).ncard + (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))).ncard := by
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2]
  set c₁ := (A ∩ Set.Icc 1 (2 ^ j)).ncard
  set c₂ := (A ∩ Set.Icc 1 (2 ^ (j + s))).ncard
  set a := (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))).ncard
  have h1 : c₁ ^ 2 * j ≤ C * 2 ^ j := hup j hjJ
  have h2 : 2 ^ (j + s) < d * c₂ ^ 2 * (j + s) := hlow (j + s) (hjJ.trans (Nat.le_add_right j s))
  have hs_gt : 8 * d * C < 2 ^ s := Nat.lt_pow_succ_log_self (by decide) (8 * d * C)
  have hpow_mul : 2 ^ (j + s) = 2 ^ s * 2 ^ j := by rw [pow_add, mul_comm]
  have h8d : 8 * d * (c₁ ^ 2 * j) < 2 ^ (j + s) := by
    calc 8 * d * (c₁ ^ 2 * j) ≤ 8 * d * (C * 2 ^ j) := Nat.mul_le_mul_left _ h1
      _ = (8 * d * C) * 2 ^ j := by ring
      _ < 2 ^ s * 2 ^ j := Nat.mul_lt_mul_of_pos_right hs_gt (Nat.two_pow_pos j)
      _ = 2 ^ (j + s) := hpow_mul.symm
  have h2j : d * c₂ ^ 2 * (j + s) ≤ 2 * d * c₂ ^ 2 * j := by
    have : j + s ≤ 2 * j := by omega
    calc d * c₂ ^ 2 * (j + s) ≤ d * c₂ ^ 2 * (2 * j) := Nat.mul_le_mul_left _ this
      _ = 2 * d * c₂ ^ 2 * j := by ring
  have hlt_sq : (2 * d * j) * (4 * c₁ ^ 2) < (2 * d * j) * c₂ ^ 2 := by
    have hL : (2 * d * j) * (4 * c₁ ^ 2) = 8 * d * (c₁ ^ 2 * j) := by ring
    have hR : (2 * d * j) * c₂ ^ 2 = 2 * d * c₂ ^ 2 * j := by ring
    rw [hL, hR]
    exact h8d.trans (h2.trans_le h2j)
  have h4sq : 4 * c₁ ^ 2 < c₂ ^ 2 := Nat.lt_of_mul_lt_mul_left hlt_sq
  have h2c : 2 * c₁ < c₂ := by nlinarith
  have hc2_lt : c₂ < 2 * a := by omega
  have hc2_sq : c₂ ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  calc 2 ^ (j + s) < d * c₂ ^ 2 * (j + s) := h2
    _ ≤ d * (4 * a ^ 2) * (j + s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc2_sq)
    _ = 4 * d * a ^ 2 * (j + s) := by ring

private lemma compact_regular_sidon {d C J : ℕ}
    (hfail : ∀ K, J ≤ K → ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) ∧ IsSidon (S : Set ℕ) ∧
      (∀ j ∈ Finset.Icc J K, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) ∧
      (∀ j ∈ Finset.Icc J K, 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j)) :
    ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ IsSidon A ∧
      (∀ j, J ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) ∧
      (∀ j, J ≤ j → 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) := by
  classical
  let W : ℕ → Finset ℕ := fun K => if hK : J ≤ K then (hfail K hK).choose else ∅
  have hW_sub : ∀ K, J ≤ K → (W K : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.1
  have hW_sid : ∀ K, J ≤ K → IsSidon (W K : Set ℕ) := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.2.1
  have hW_up : ∀ K, J ≤ K → ∀ j ∈ Finset.Icc J K,
      ((W K).filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.2.2.1
  have hW_low : ∀ K, J ≤ K → ∀ j ∈ Finset.Icc J K,
      2 ^ j < d * ((W K).filter (· ≤ 2 ^ j)).card ^ 2 * j := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.2.2.2
  let F : Ultrafilter ℕ := hyperfilter ℕ
  let A : Set ℕ := {a | ∀ᶠ K in (F : Filter ℕ), a ∈ W K}
  have hPoint : ∀ a : ℕ, ∀ᶠ K in (F : Filter ℕ), a ∈ W K ↔ a ∈ A := by
    intro a
    by_cases ha : a ∈ A
    · exact ha.mono fun _ hK => iff_of_true hK ha
    · exact (Ultrafilter.eventually_not.mpr ha).mono fun _ hK => iff_of_false hK ha
  have hAgree : ∀ N : ℕ, ∀ᶠ K in (F : Filter ℕ), ∀ a ∈ Finset.range (N + 1), a ∈ W K ↔ a ∈ A :=
    fun N => (eventually_all_finset (Finset.range (N + 1))).2 fun a _ => hPoint a
  have hLarge : ∀ N : ℕ, ∀ᶠ K in (F : Filter ℕ), N ≤ K :=
    fun N => Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨K, hKJ, haK⟩ := ((hLarge J).and ha).exists
    exact (hW_sub K hKJ (Finset.mem_coe.2 haK)).1
  · intro a ha b hb c hc e he hsum
    let N := a + b + c + e
    obtain ⟨K, hKJ, hAg⟩ := ((hLarge J).and (hAgree N)).exists
    have hm : ∀ x, x ≤ N → x ∈ A → x ∈ (W K : Set ℕ) := fun x hx hA =>
      Finset.mem_coe.2 ((hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hx))).2 hA)
    exact hW_sid K hKJ a (hm a (by omega) ha) b (hm b (by omega) hb)
      c (hm c (by omega) hc) e (hm e (by omega) he) hsum
  · intro j hjJ
    obtain ⟨K, hKj, hAg⟩ := ((hLarge j).and (hAgree (2 ^ j))).exists
    have hKJ : J ≤ K := hjJ.trans hKj
    have heq : A ∩ Set.Icc 1 (2 ^ j) = (((W K).filter (· ≤ 2 ^ j) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, _, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).2 hxA, hxle⟩
      · rintro ⟨hxW, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).1 hxW,
          (hW_sub K hKJ (Finset.mem_coe.2 hxW)).1, hxle⟩
    rw [heq, Set.ncard_coe_finset]
    exact hW_up K hKJ j (Finset.mem_Icc.2 ⟨hjJ, hKj⟩)
  · intro j hjJ
    obtain ⟨K, hKj, hAg⟩ := ((hLarge j).and (hAgree (2 ^ j))).exists
    have hKJ : J ≤ K := hjJ.trans hKj
    have heq : A ∩ Set.Icc 1 (2 ^ j) = (((W K).filter (· ≤ 2 ^ j) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, _, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).2 hxA, hxle⟩
      · rintro ⟨hxW, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).1 hxW,
          (hW_sub K hKJ (Finset.mem_coe.2 hxW)).1, hxle⟩
    rw [heq, Set.ncard_coe_finset]
    exact hW_low K hKJ j (Finset.mem_Icc.2 ⟨hjJ, hKj⟩)

/-- Zero upper difference density regime (Halberstam-Roth / Erdős 1956): an infinite regular
Sidon set satisfying the stride-`s` annulus density bound and exact block-collision bound cannot
have vanishing upper dyadic difference density `|D(A) ∩ [1, 2^m]| / 2^m → 0`. -/
def H1 : Prop :=
  ∀ d C J : ℕ, 0 < d →
    let s := Nat.log 2 (8 * d * C) + 1
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
      (∀ j, J ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) →
      (∀ j, max J (max s 1) ≤ j →
        2 ^ (j + s) < 4 * d * (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))).ncard ^ 2 * (j + s)) →
      (∀ m T : ℕ, ∑ t ∈ Finset.range T,
        (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
        ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
          2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      (∀ M : ℕ, 1 ≤ M → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
        M * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard ≤ 2 ^ m) →
      ∃ j, J ≤ j ∧ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

/-- Positive upper difference density regime (Erdős-Sárközy-Sós / 1191(i) core): an infinite
regular Sidon set satisfying the stride-`s` annulus density bound and exact block-collision bound
cannot have positive upper dyadic difference density `limsup |D(A) ∩ [1, 2^m]| / 2^m > 0`. -/
def H2 : Prop :=
  ∀ d C J : ℕ, 0 < d →
    let s := Nat.log 2 (8 * d * C) + 1
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
      (∀ j, J ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) →
      (∀ j, max J (max s 1) ≤ j →
        2 ^ (j + s) < 4 * d * (A ∩ Set.Ioc (2 ^ j) (2 ^ (j + s))).ncard ^ 2 * (j + s)) →
      (∀ m T : ℕ, ∑ t ∈ Finset.range T,
        (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
        ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
          2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      (∃ M : ℕ, 1 ≤ M ∧ ∀ m₀ : ℕ, ∃ m, m₀ ≤ m ∧
        2 ^ m < M * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      ∃ j, J ≤ j ∧ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2.H1 := by
  intro hH1 hH2 d C J hd
  by_contra hnone
  push Not at hnone
  have hfail : ∀ K, J ≤ K → ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) ∧ IsSidon (S : Set ℕ) ∧
      (∀ j ∈ Finset.Icc J K, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) ∧
      (∀ j ∈ Finset.Icc J K, 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) := by
    intro K hK
    obtain ⟨S, hsub, hsid, hreg, hviol⟩ := hnone K hK
    exact ⟨S, hsub, hsid, hreg, hviol⟩
  obtain ⟨A, hpos, hsid, hup, hlow⟩ := compact_regular_sidon hfail
  have hinf : A.Infinite := infinite_of_critical_lower hlow
  have hann := regular_stride_annulus hlow hup
  have henergy : ∀ m T : ℕ, ∑ t ∈ Finset.range T,
      (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
      ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
        2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard :=
    fun m T => sidon_block_energy_le hsid m T
  by_cases hzero : ∀ M : ℕ, 1 ≤ M → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      M * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard ≤ 2 ^ m
  · obtain ⟨j, hjJ, hle⟩ := hH1 d C J hd A hinf hpos hsid hup hann henergy hzero
    exact absurd hle (not_le_of_gt (hlow j hjJ))
  · push Not at hzero
    obtain ⟨j, hjJ, hle⟩ := hH2 d C J hd A hinf hpos hsid hup hann henergy hzero
    exact absurd hle (not_le_of_gt (hlow j hjJ))

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1
