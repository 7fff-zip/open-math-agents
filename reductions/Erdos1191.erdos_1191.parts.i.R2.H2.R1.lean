import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H2.R1 of step Erdos1191.erdos_1191.parts.i.R2.H2
-- Credit: @Narden91

/-!
# Compactness, Prefix-Plus-Block Difference Exhaustion, and Bounded-Tail / Unbounded-Spike Split for Erdős 1191(i) (`R2.H2`)

Reduces `OMA.R_Erdos1191_erdos_1191_parts_i_R2.H2` (the finite irregular-spike Sidon obstruction)
to an infinite spiked-Sidon dichotomy according to whether the dyadic profile `c_j(A)^2 * j / 2^j`
remains eventually bounded or blows up unboundedly after the initial spike `j₀`:

* `H1` (Transient-spike / eventually regular regime): for every `d > 0`, there is `C` such that
  any infinite positive Sidon set with a spike `C * 2^{j₀} < c_{j₀}^2 * j₀` (`j₀ ≥ J`), obeying
  the exact prefix-plus-block Sidon difference-exhaustion bound at every dyadic scale `m`, and
  having eventually bounded dyadic profile (`∃ B, ∀ j ≥ j₀, c_j^2 * j ≤ B * 2^j`), must drop below
  `1 / d` at some scale `j ≥ J`.
* `H2` (Recurrent unbounded-spike regime): for every `d > 0`, there is `C` such that any infinite
  positive Sidon set with a spike `C * 2^{j₀} < c_{j₀}^2 * j₀` (`j₀ ≥ J`), obeying the exact
  prefix-plus-block Sidon difference-exhaustion bound at every scale `m`, and having unbounded
  dyadic profile (`∀ B, ∃ j ≥ j₀, B * 2^j < c_j^2 * j`), must drop below `1 / d` at some scale
  `j ≥ J`.

Both `H1` and `H2` are direct consequences of `R2.H2` (zero over-strengthening).
Inside `main`, we prove completely unconditionally:
1. Ultrafilter compactness (`compact_irregular_sidon`): failure of `R2.H2` at `(d, C, J, K)` yields
   a single infinite positive Sidon set `A` and a fixed spike scale `j₀ ∈ [J, K]` with
   `C * 2^{j₀} < c_{j₀}(A)^2 * j₀` and `2^j < d * c_j(A)^2 * j` for all `j ≥ J`.
2. Infiniteness (`infinite_of_critical_lower`) via `n^2 ≤ 2^n` (`n ≥ 4`).
3. Exact prefix-plus-block Sidon difference exhaustion (`sidon_prefix_plus_block_energy_le`):
   at every dyadic scale `m` and horizon `T ≥ 1`, the intra-prefix pairs in `[1, 2^m]` and the
   intra-block pairs in `(t * 2^m, (t + 1) * 2^m]` (`1 ≤ t < T`) are pairwise disjoint and inject
   into `D(A) ∩ [1, 2^m]`, proving
   `c_m * (c_m - 1) + ∑_{t ∈ Ico 1 T} N_{2^m}(t) * (N_{2^m}(t) - 1) ≤ 2 * |D(A) ∩ [1, 2^m]|`.
4. Automatic spike-scale lower bound (`spike_scale_lower`): `C < 4 * j₀` from Sidon's prefix
   difference bound `c_{j₀} * (c_{j₀} - 1) ≤ 2 * 2^{j₀}`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1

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

private lemma sidon_prefix_plus_block_energy_le {A : Set ℕ} (hpos : ∀ a ∈ A, 1 ≤ a)
    (hA : IsSidon A) (m T : ℕ) (hT : 1 ≤ T) :
    (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
      ∑ t ∈ Finset.Ico 1 T,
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
  have hB0_eq : (A ∩ Set.Icc 1 (2 ^ m)) = (B 0 : Set ℕ) := by
    ext x
    simp only [B, zero_mul, zero_add, one_mul, Finset.coe_filter,
      Set.mem_inter_iff, Set.mem_Icc, Finset.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxA, hx1, hxu⟩
      exact ⟨⟨by omega, hxu⟩, hxA⟩
    · rintro ⟨⟨_, hxu⟩, hxA⟩
      exact ⟨hxA, hpos x hxA, hxu⟩
  have hB0_card : (A ∩ Set.Icc 1 (2 ^ m)).ncard = (B 0).card := by
    rw [hB0_eq, Set.ncard_coe_finset]
  have hB_card : ∀ t : ℕ, (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard = (B t).card := by
    intro t
    have heq : A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m) = (B t : Set ℕ) := by
      ext x
      simp only [B, Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_Ioc, Set.mem_Ioc, and_comm]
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
      have hp1_hi : p.1 ≤ (t + 1) * 2 ^ m := hpt.1.1.1.2
      have hp2_lo : t * 2 ^ m < p.2 := hpt.1.2.1.1
      have hmul_eq : (t + 1) * 2 ^ m = t * 2 ^ m + 2 ^ m := by rw [add_mul, one_mul]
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
  have hsplit_range : Finset.range T = insert 0 (Finset.Ico 1 T) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 T := by simp
  calc
    (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
        ∑ t ∈ Finset.Ico 1 T,
          (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
          ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1)
      = (B 0).card * ((B 0).card - 1) +
          ∑ t ∈ Finset.Ico 1 T, (B t).card * ((B t).card - 1) := by
          rw [hB0_card]
          congr 1
          exact Finset.sum_congr rfl fun t _ => by rw [hB_card t]
    _ = ∑ t ∈ Finset.range T, (B t).card * ((B t).card - 1) := by
          rw [hsplit_range, Finset.sum_insert h0_not]
    _ = ∑ t ∈ Finset.range T, 2 * (P t).card :=
          Finset.sum_congr rfl fun t _ => (h2P t).symm
    _ = 2 * ∑ t ∈ Finset.range T, (P t).card := by rw [Finset.mul_sum]
    _ = 2 * U.card := by rw [hU_card]
    _ ≤ 2 * D.card := Nat.mul_le_mul_left 2 hU_le
    _ = 2 * Dset.ncard := by rw [hD_card]

private lemma spike_scale_lower {A : Set ℕ} (hpos : ∀ a ∈ A, 1 ≤ a) (hA : IsSidon A)
    {C j₀ : ℕ} (hspike : C * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀) :
    C < 4 * j₀ := by
  have henergy := sidon_prefix_plus_block_energy_le hpos hA j₀ 1 le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at henergy
  have hDle : {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ j₀ ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard ≤ 2 ^ j₀ := by
    have hsub : {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ j₀ ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k} ⊆
        Set.Icc 1 (2 ^ j₀) := fun _ hk => ⟨hk.1, hk.2.1⟩
    calc {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ j₀ ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard
        ≤ (Set.Icc 1 (2 ^ j₀)).ncard := Set.ncard_le_ncard hsub (Set.finite_Icc 1 (2 ^ j₀))
      _ = 2 ^ j₀ := by
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
        have : 1 ≤ 2 ^ j₀ := Nat.one_le_two_pow
        omega
  set c := (A ∩ Set.Icc 1 (2 ^ j₀)).ncard
  have hc_pair : c * (c - 1) ≤ 2 * 2 ^ j₀ := henergy.trans (Nat.mul_le_mul_left 2 hDle)
  have hc_sq : c ^ 2 ≤ 4 * 2 ^ j₀ := by
    rcases Nat.lt_or_ge c 2 with hc | hc
    · have : c ^ 2 ≤ 1 := by interval_cases c <;> decide
      have : 1 ≤ 2 ^ j₀ := Nat.one_le_two_pow
      omega
    · have h2 : c ^ 2 ≤ 2 * (c * (c - 1)) := by
        have h1 : c ≤ 2 * (c - 1) := by omega
        calc c ^ 2 = c * c := by ring
          _ ≤ c * (2 * (c - 1)) := Nat.mul_le_mul_left c h1
          _ = 2 * (c * (c - 1)) := by ring
      omega
  have hmul : C * 2 ^ j₀ < (4 * j₀) * 2 ^ j₀ := by
    calc C * 2 ^ j₀ < c ^ 2 * j₀ := hspike
      _ ≤ (4 * 2 ^ j₀) * j₀ := Nat.mul_le_mul_right j₀ hc_sq
      _ = (4 * j₀) * 2 ^ j₀ := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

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

private lemma compact_irregular_sidon {d C J K : ℕ}
    (hfail : ∀ K', K ≤ K' → ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') ∧ IsSidon (S : Set ℕ) ∧
      (∃ j₀ ∈ Finset.Icc J K, C * 2 ^ j₀ < (S.filter (· ≤ 2 ^ j₀)).card ^ 2 * j₀) ∧
      (∀ j ∈ Finset.Icc J K', 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j)) :
    ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ IsSidon A ∧
      (∃ j₀ ∈ Finset.Icc J K, C * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀) ∧
      (∀ j, J ≤ j → 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) := by
  classical
  let W : ℕ → Finset ℕ := fun K' => if hK' : K ≤ K' then (hfail K' hK').choose else ∅
  have hW_sub : ∀ K', K ≤ K' → (W K' : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') := fun K' hK' => by
    dsimp [W]; rw [dif_pos hK']; exact (hfail K' hK').choose_spec.1
  have hW_sid : ∀ K', K ≤ K' → IsSidon (W K' : Set ℕ) := fun K' hK' => by
    dsimp [W]; rw [dif_pos hK']; exact (hfail K' hK').choose_spec.2.1
  have hW_spike : ∀ K', K ≤ K' →
      ∃ j₀ ∈ Finset.Icc J K, C * 2 ^ j₀ < ((W K').filter (· ≤ 2 ^ j₀)).card ^ 2 * j₀ :=
    fun K' hK' => by
      dsimp [W]; rw [dif_pos hK']; exact (hfail K' hK').choose_spec.2.2.1
  have hW_low : ∀ K', K ≤ K' → ∀ j ∈ Finset.Icc J K',
      2 ^ j < d * ((W K').filter (· ≤ 2 ^ j)).card ^ 2 * j := fun K' hK' => by
    dsimp [W]; rw [dif_pos hK']; exact (hfail K' hK').choose_spec.2.2.2
  let F : Ultrafilter ℕ := hyperfilter ℕ
  let A : Set ℕ := {a | ∀ᶠ K' in (F : Filter ℕ), a ∈ W K'}
  have hPoint : ∀ a : ℕ, ∀ᶠ K' in (F : Filter ℕ), a ∈ W K' ↔ a ∈ A := by
    intro a
    by_cases ha : a ∈ A
    · exact ha.mono fun _ hK' => iff_of_true hK' ha
    · exact (Ultrafilter.eventually_not.mpr ha).mono fun _ hK' => iff_of_false hK' ha
  have hAgree : ∀ N : ℕ, ∀ᶠ K' in (F : Filter ℕ), ∀ a ∈ Finset.range (N + 1), a ∈ W K' ↔ a ∈ A :=
    fun N => (eventually_all_finset (Finset.range (N + 1))).2 fun a _ => hPoint a
  have hLarge : ∀ N : ℕ, ∀ᶠ K' in (F : Filter ℕ), N ≤ K' :=
    fun N => Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨K', hKK', haK'⟩ := ((hLarge K).and ha).exists
    exact (hW_sub K' hKK' (Finset.mem_coe.2 haK')).1
  · intro a ha b hb c hc e he hsum
    let N := a + b + c + e
    obtain ⟨K', hKK', hAg⟩ := ((hLarge K).and (hAgree N)).exists
    have hm : ∀ x, x ≤ N → x ∈ A → x ∈ (W K' : Set ℕ) := fun x hx hA =>
      Finset.mem_coe.2 ((hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hx))).2 hA)
    exact hW_sid K' hKK' a (hm a (by omega) ha) b (hm b (by omega) hb)
      c (hm c (by omega) hc) e (hm e (by omega) he) hsum
  · obtain ⟨K', hKK', hAg⟩ := ((hLarge K).and (hAgree (2 ^ K))).exists
    obtain ⟨j₀, hj₀, hsp⟩ := hW_spike K' hKK'
    have hj₀K : j₀ ≤ K := (Finset.mem_Icc.1 hj₀).2
    have hpow : 2 ^ j₀ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hj₀K
    have heq : A ∩ Set.Icc 1 (2 ^ j₀) = (((W K').filter (· ≤ 2 ^ j₀) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, _, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le (hxle.trans hpow)))).2 hxA, hxle⟩
      · rintro ⟨hxW, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le (hxle.trans hpow)))).1 hxW,
          (hW_sub K' hKK' (Finset.mem_coe.2 hxW)).1, hxle⟩
    refine ⟨j₀, hj₀, ?_⟩
    rw [heq, Set.ncard_coe_finset]
    exact hsp
  · intro j hjJ
    obtain ⟨K', hK'max, hAg⟩ := ((hLarge (max K j)).and (hAgree (2 ^ j))).exists
    have hKK' : K ≤ K' := (le_max_left K j).trans hK'max
    have hjK' : j ≤ K' := (le_max_right K j).trans hK'max
    have heq : A ∩ Set.Icc 1 (2 ^ j) = (((W K').filter (· ≤ 2 ^ j) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, _, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).2 hxA, hxle⟩
      · rintro ⟨hxW, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).1 hxW,
          (hW_sub K' hKK' (Finset.mem_coe.2 hxW)).1, hxle⟩
    rw [heq, Set.ncard_coe_finset]
    exact hW_low K' hKK' j (Finset.mem_Icc.2 ⟨hjJ, hjK'⟩)

/-- Transient-spike / eventually regular regime: for every `d > 0`, there is a spike threshold `C`
such that any infinite positive Sidon set with a spike `C * 2^{j₀} < c_{j₀}^2 * j₀` (`j₀ ≥ J`,
`C < 4 * j₀`), obeying the exact prefix-plus-block Sidon difference-exhaustion bound at every
dyadic scale `m`, and having eventually bounded dyadic profile after `j₀`, drops below `1 / d`
at some scale `j ≥ J`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ J j₀ : ℕ, J ≤ j₀ → C < 4 * j₀ →
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
      C * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
      (∀ m T : ℕ, 1 ≤ T →
        (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
        ∑ t ∈ Finset.Ico 1 T,
          (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
          ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
          2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      (∃ B : ℕ, ∀ j, j₀ ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ B * 2 ^ j) →
      ∃ j, J ≤ j ∧ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

/-- Recurrent unbounded-spike regime: for every `d > 0`, there is a spike threshold `C` such that
any infinite positive Sidon set with a spike `C * 2^{j₀} < c_{j₀}^2 * j₀` (`j₀ ≥ J`,
`C < 4 * j₀`), obeying the exact prefix-plus-block Sidon difference-exhaustion bound at every
dyadic scale `m`, and having unbounded dyadic profile (`∀ B, ∃ j ≥ j₀, B * 2^j < c_j^2 * j`),
drops below `1 / d` at some scale `j ≥ J`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ J j₀ : ℕ, J ≤ j₀ → C < 4 * j₀ →
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
      C * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
      (∀ m T : ℕ, 1 ≤ T →
        (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
        ∑ t ∈ Finset.Ico 1 T,
          (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
          ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
          2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      (∀ B : ℕ, ∃ j, j₀ ≤ j ∧ B * 2 ^ j < (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) →
      ∃ j, J ≤ j ∧ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2.H2 := by
  intro hH1 hH2 d hd
  obtain ⟨C₁, hC₁⟩ := hH1 d hd
  obtain ⟨C₂, hC₂⟩ := hH2 d hd
  refine ⟨max C₁ C₂, fun J K _ => ?_⟩
  by_contra hnone
  push Not at hnone
  have hfail : ∀ K', K ≤ K' → ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') ∧ IsSidon (S : Set ℕ) ∧
      (∃ j₀ ∈ Finset.Icc J K, max C₁ C₂ * 2 ^ j₀ < (S.filter (· ≤ 2 ^ j₀)).card ^ 2 * j₀) ∧
      (∀ j ∈ Finset.Icc J K', 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) := by
    intro K' hK'
    obtain ⟨S, hsub, hsid, hsp, hviol⟩ := hnone K' hK'
    exact ⟨S, hsub, hsid, hsp, hviol⟩
  obtain ⟨A, hpos, hsid, ⟨j₀, hj₀, hsp⟩, hlow⟩ := compact_irregular_sidon hfail
  have hJj₀ : J ≤ j₀ := (Finset.mem_Icc.1 hj₀).1
  have hinf : A.Infinite := infinite_of_critical_lower hlow
  have hC_lt : max C₁ C₂ < 4 * j₀ := spike_scale_lower hpos hsid hsp
  have hsp₁ : C₁ * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left C₁ C₂)) hsp
  have hsp₂ : C₂ * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right C₁ C₂)) hsp
  have hC₁_lt : C₁ < 4 * j₀ := lt_of_le_of_lt (le_max_left C₁ C₂) hC_lt
  have hC₂_lt : C₂ < 4 * j₀ := lt_of_le_of_lt (le_max_right C₁ C₂) hC_lt
  have henergy : ∀ m T : ℕ, 1 ≤ T →
      (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
      ∑ t ∈ Finset.Ico 1 T,
        (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
        ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
        2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard :=
    fun m T hT => sidon_prefix_plus_block_energy_le hpos hsid m T hT
  by_cases hbdd : ∃ B : ℕ, ∀ j, j₀ ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ B * 2 ^ j
  · obtain ⟨j, hjJ, hle⟩ := hC₁ J j₀ hJj₀ hC₁_lt A hinf hpos hsid hsp₁ henergy hbdd
    exact absurd hle (not_le_of_gt (hlow j hjJ))
  · push Not at hbdd
    obtain ⟨j, hjJ, hle⟩ := hC₂ J j₀ hJj₀ hC₂_lt A hinf hpos hsid hsp₂ henergy hbdd
    exact absurd hle (not_le_of_gt (hlow j hjJ))

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1
