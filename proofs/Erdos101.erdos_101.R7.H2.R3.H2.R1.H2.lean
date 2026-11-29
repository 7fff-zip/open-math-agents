import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! Count edges whose four vertices are in distinct rank blocks.
Each edge with a repeated block maps injectively to a vertex and a rank
remainder. There are at most `2^m` block patterns for the other edges. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1.H2 := by
  classical
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  have hmδ : 4 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    norm_num [this] at hmδ
  let ε : ℝ := δ / (2 * 2 ^ m)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro α β X A e f n hX hf he hu hA
  by_cases hn : n = 0
  · refine ⟨fun _ => ∅, by simp, by simp, ∅, by simp, by simp, ?_⟩
    simp [hn]
  let rank (p : α) := (X.filter fun q => f q < f p).card
  have rank_lt {p q : α} (hp : p ∈ X) (h : f p < f q) : rank p < rank q := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans h⟩
    · intro eq
      have hq : p ∈ X.filter (fun x => f x < f q) := Finset.mem_filter.mpr ⟨hp, h⟩
      rw [← eq, Finset.mem_filter] at hq
      exact (lt_irrefl _) hq.2
  have rank_inj : Set.InjOn rank (X : Set α) := by
    intro p hp q hq h
    rcases lt_trichotomy (f p) (f q) with lt | eq | gt
    · exact (rank_lt hp lt |>.ne h).elim
    · exact hf hp hq eq
    · exact (rank_lt hq gt |>.ne h.symm).elim
  have rank_bound {p : α} (hp : p ∈ X) : rank p < n := by
    apply lt_of_lt_of_le _ hX
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro eq
    have h : p ∈ X.filter (fun q => f q < f p) := by rw [eq]; exact hp
    exact (lt_irrefl _) (Finset.mem_filter.mp h).2
  let d := n / m + 1
  have hd : 0 < d := Nat.succ_pos _
  have hdm : n < d * m := by
    exact (Nat.div_lt_iff_lt_mul hm0).mp (Nat.lt_succ_self (n / m))
  let bucket (p : α) := rank p / d
  have bucket_bound {p : α} (hp : p ∈ X) : bucket p < m := by
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact (rank_bound hp).trans hdm)
  have increasing {p q : α} (hp : p ∈ X) (hq : q ∈ X) (h : bucket p < bucket q) :
      f p < f q := by
    by_contra! hqp
    rcases hqp.lt_or_eq with lt | eq
    · exact (not_le_of_gt h) (Nat.div_le_div_right (rank_lt hq lt).le)
    · exact (lt_irrefl _) ((hf hq hp eq) ▸ h)
  let good := A.filter fun a => Set.InjOn bucket (e a : Set α)
  let bad := A.filter fun a => ¬ Set.InjOn bucket (e a : Set α)
  have bad_count : bad.card ≤ X.card * d := by
    have witness (a : {a // a ∈ bad}) : ∃ p ∈ e a.1, ∃ q ∈ e a.1,
        p ≠ q ∧ bucket p = bucket q := by
      have h := (Finset.mem_filter.mp a.2).2
      simp only [Set.InjOn, Finset.mem_coe, not_forall] at h
      obtain ⟨p, hp, q, hq, heq, hne⟩ := h
      exact ⟨p, hp, q, hq, hne, heq⟩
    choose p hp q hq hne heq using witness
    let code (a : {a // a ∈ bad}) := (p a, rank (q a) % d)
    have code_mem (a : {a // a ∈ bad}) : code a ∈ X ×ˢ Finset.range d := by
      exact Finset.mem_product.mpr
        ⟨(he a.1 (Finset.mem_filter.mp a.2).1).1 (hp a), Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩
    have code_inj : Function.Injective code := by
      intro a b h
      have hP : p a = p b := congrArg Prod.fst h
      have hR : rank (q a) % d = rank (q b) % d := congrArg Prod.snd h
      have hB : bucket (q a) = bucket (q b) := by rw [← heq a, ← heq b, hP]
      have hQ : q a = q b := by
        apply rank_inj ((he a.1 (Finset.mem_filter.mp a.2).1).1 (hq a))
          ((he b.1 (Finset.mem_filter.mp b.2).1).1 (hq b))
        calc
          rank (q a) = rank (q a) % d + d * bucket (q a) := (Nat.mod_add_div _ _).symm
          _ = rank (q b) % d + d * bucket (q b) := by rw [hR, hB]
          _ = rank (q b) := Nat.mod_add_div _ _
      apply Subtype.ext
      exact hu a.1 (Finset.mem_filter.mp a.2).1 b.1 (Finset.mem_filter.mp b.2).1
        (p a) (hp a) (q a) (hq a) (hne a) (hP ▸ hp b) (hQ ▸ hq b)
    have hb := Fintype.card_le_of_injective (fun a => (⟨code a, code_mem a⟩ : {x // x ∈ X ×ˢ Finset.range d}))
      (fun _ _ h => code_inj (congrArg Subtype.val h))
    simpa using hb
  have bad_small : (bad.card : ℝ) ≤ δ / 2 * (n : ℝ)^2 := by
    by_cases hmn : m ≤ n
    · have hd' : m * d ≤ 2 * n := by
        have h := Nat.mul_div_le n m
        dsimp [d]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
      have hnR : (0 : ℝ) ≤ n := by positivity
      have hdmR : (m : ℝ) * (d : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hd'
      have hc : (bad.card : ℝ) ≤ (n : ℝ) * d := by
        exact_mod_cast bad_count.trans (Nat.mul_le_mul_right d hX)
      have hmd : (d : ℝ) ≤ (δ / 2) * (n : ℝ) := by
        apply le_of_mul_le_mul_left _ hmR
        calc
          (m : ℝ) * d ≤ 2 * n := hdmR
          _ ≤ (m : ℝ) * (δ / 2 * n) := by
            have h := mul_le_mul_of_nonneg_right (le_of_lt hmδ) hnR
            nlinarith only [h]
      calc
        (bad.card : ℝ) ≤ (n : ℝ) * d := hc
        _ ≤ (n : ℝ) * (δ / 2 * n) := mul_le_mul_of_nonneg_left hmd hnR
        _ = δ / 2 * (n : ℝ)^2 := by ring
    · have hd1 : d = 1 := by simp [d, Nat.div_eq_of_lt (Nat.lt_of_not_ge hmn)]
      have hb : bad = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        apply (Finset.mem_filter.mp ha).2
        intro p hp q hq eq
        exact rank_inj ((he a (Finset.mem_filter.mp ha).1).1 hp)
          ((he a (Finset.mem_filter.mp ha).1).1 hq) (by simpa [bucket, hd1] using eq)
      simp only [hb, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum : good.card + bad.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun a => Set.InjOn bucket (e a : Set α))
  have hgood : δ / 2 * (n : ℝ)^2 ≤ good.card := by
    have hs : (good.card : ℝ) + bad.card = A.card := by exact_mod_cast hsum
    linarith only [hA, hs, bad_small]
  let pattern (a : β) := (e a).image bucket
  let patterns := (Finset.range m).powerset
  have pattern_mem (a : β) (ha : a ∈ good) : pattern a ∈ patterns := by
    apply Finset.mem_powerset.mpr
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (bucket_bound ((he a (Finset.mem_filter.mp ha).1).1 hp))
  let fiber (B : Finset ℕ) := good.filter (fun a => pattern a = B)
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image patterns (fun B => (fiber B).card)
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have havg : good.card ≤ 2 ^ m * (fiber B).card := by
    rw [Finset.card_eq_sum_card_fiberwise pattern_mem]
    change (∑ T ∈ patterns, (fiber T).card) ≤ _
    calc
      _ ≤ ∑ T ∈ patterns, (fiber B).card := Finset.sum_le_sum (fun T hT => hmax T hT)
      _ = _ := by simp [patterns]
  have htarget : ε * (n : ℝ)^2 ≤ (fiber B).card := by
    have havgR : (good.card : ℝ) ≤ (2 : ℝ) ^ m * (fiber B).card := by exact_mod_cast havg
    have hp : 0 < (2 : ℝ)^m := by positivity
    apply le_of_mul_le_mul_left _ hp
    calc
      (2 : ℝ)^m * (ε * (n : ℝ)^2) = δ / 2 * (n : ℝ)^2 := by
        dsimp [ε]
        field_simp
      _ ≤ _ := hgood.trans havgR
  have hnonempty : (fiber B).Nonempty := by
    apply Finset.card_pos.mp
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx : 0 < ((fiber B).card : ℝ) := lt_of_lt_of_le (by positivity) htarget
    exact_mod_cast hx
  obtain ⟨a, ha⟩ := hnonempty
  have hg := Finset.mem_filter.mp ha
  have haA := Finset.mem_filter.mp hg.1
  have hcard : B.card = 4 := by
    rw [← hg.2, Finset.card_image_iff.mpr haA.2, (he a haA.1).2]
  let index := B.orderEmbOfFin hcard
  let Y (i : Fin 4) := X.filter (fun p => bucket p = index i)
  refine ⟨Y, fun i => Finset.filter_subset _ _, ?_, fiber B, ?_, ?_, htarget⟩
  · intro i j hij p hp q hq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    exact increasing hp'.1 hq'.1 (by rw [hp'.2, hq'.2]; exact index.strictMono hij)
  · intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  · intro a ha i
    have ha' := Finset.mem_filter.mp ha
    have hi : index i ∈ pattern a := by rw [ha'.2]; exact B.orderEmbOfFin_mem hcard i
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp hi
    exact ⟨p, Finset.mem_filter.mpr ⟨(he a (Finset.mem_filter.mp ha'.1).1).1 hp, eq⟩, hp⟩
