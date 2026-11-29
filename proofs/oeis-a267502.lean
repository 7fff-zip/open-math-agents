import OMAStatements.S_oeis_a267502

/-!
Complete proof of A267502 for every base b>=5.
Credit: 7fff-zip with Codex (gpt-6-astra).

On a three-cycle the support is constant, with m<=b labels, and word lengths
are between 2m and 2m+1. Any count at least b has one of ten parameterized
forms. Their three-step evolution excludes a nonfixed three-cycle, including
all base-b carries. The resulting carry-free histogram classification leaves
exactly seven labels, including 1,2,3,4,5. Each choice of two other labels
gives three distinct periodic digit multisets. The proof establishes a
bijection with the actual ordered, normalized numeral strings and counts them.

Generic histogram helpers are adapted and extended from:
https://github.com/facebookresearch/atlas-lean/blob/4bc17706453e08c78e8df3d7cc50d9c25c3061e6/MathlibExt/Combinatorics/MultisetSequenceLoop.lean
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
That source proves eventual periods at most three for the infinite-base map.
Modifications include pinned imports, namespaces, exact histogram classification,
finite-base bounds and carry exclusion, support classification, and counting.
The original license is reproduced at the end of this file.
Kernel-checked finite tables cover bounded residual cases; symbolic lemmas
cover every larger base. No experimental check is a premise of the theorem.
-/

namespace OMA.P_oeis_a267502

open Multiset

/-- The multiset of positive multiplicities, one per distinct entry of the input. -/
def freq (s : Multiset ℕ) : Multiset ℕ := s.dedup.map (fun a => s.count a)

theorem mem_freq {s : Multiset ℕ} {v : ℕ} :
    v ∈ freq s ↔ ∃ a ∈ s, s.count a = v := by simp [freq]

theorem pos_freq {s : Multiset ℕ} {v : ℕ} (h : v ∈ freq s) : 0 < v := by
  obtain ⟨a, ha, rfl⟩ := mem_freq.mp h
  exact count_pos.mpr ha

theorem card_freq (s : Multiset ℕ) : (freq s).card = s.toFinset.card := by
  simp [freq, card_toFinset]

theorem sum_freq (s : Multiset ℕ) : (freq s).sum = s.card :=
  s.toFinset_sum_count_eq

def extra (k : ℕ) : Multiset ℕ := if k = 0 then 0 else {k}

/-- On a fixed set of `n` keys, OMA.S_oeis_a267502.encode a row of counts by subtracting one from
each count and discarding the zeros. Taking inventory of that row counts each
positive entry in the encoding and, if present, the omitted zeros. -/
def hist (n : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  freq s + extra (n - s.card)

theorem hist_width (n : ℕ) (s : Multiset ℕ) :
    (hist n s).card ≤ s.toFinset.card + 1 := by
  simp [hist, extra, apply_ite, card_add, card_freq]
  split <;> omega

-- At an iterate of minimum cardinality, taking the histogram cannot decrease the
-- cardinality. Thus there is at most one repeated entry beyond the distinct entries.
-- The next histogram uses only 1, 2 and the number of omitted zeros.
theorem reaches_small (n : ℕ) (s : Multiset ℕ) :
    ∃ i, ((hist n)^[i] s).card ≤ 4 := by
  classical
  obtain ⟨k, hk⟩ := Nat.find_spec (show ∃ k, ∃ i, ((hist n)^[i] s).card = k from
    ⟨_, 0, rfl⟩)
  let a := (hist n)^[k] s
  have hmin : a.card ≤ (hist n a).card := by
    rw [show a.card = _ from hk]
    apply Nat.find_min'
    exact ⟨k + 1, by simp [Function.iterate_succ_apply', a]⟩
  have hm := card_le_card_toFinset_add_one_iff.mp (hmin.trans (hist_width n a))
  have hf : ∀ v ∈ freq a, v = 1 ∨ v = 2 := by
    intro v hv
    have hp := pos_freq hv
    obtain ⟨x, hx, rfl⟩ := mem_freq.mp hv
    by_cases h : 1 < a.count x
    · exact Or.inr (hm x x h h).2
    · omega
  have hsub : (hist n a).toFinset ⊆ {1, 2, n - a.card} := by
    intro v hv
    simp only [mem_toFinset, hist, mem_add] at hv
    rcases hv with h | h
    · rcases hf v h with rfl | rfl <;> simp
    · by_cases he : n - a.card = 0 <;> simp_all [extra]
  have hc := Finset.card_le_card hsub
  have hi := hist_width n (hist n a)
  have h3 : ({1, 2, n - a.card} : Finset ℕ).card ≤ 3 := by
    have := Finset.card_insert_le 2 {n - a.card}
    simp at this
    exact (Finset.card_insert_le ..).trans (by omega)
  have hsmall : (hist n (hist n a)).card ≤ 4 := by omega
  exact ⟨k + 2, by simpa [Function.iterate_succ_apply', a] using hsmall⟩

-- Enumerate all multisets of positive entries with sum at most four.
def words : ℕ → List (Multiset ℕ)
  | 0 => [0]
  | n + 1 => 0 :: [1, 2, 3, 4].flatMap (fun x => (words n).map (cons x))

theorem mem_words (s : Multiset ℕ) (n : ℕ) (hc : s.card ≤ n)
    (hv : ∀ x ∈ s, x ∈ ([1, 2, 3, 4] : List ℕ)) : s ∈ words n := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := card_eq_zero.mp (by omega)
    simp [this, words]
  | succ n ih =>
    induction s using Multiset.induction_on with
    | empty => simp [words]
    | cons a s _ =>
      have ha := hv a (mem_cons_self ..)
      simp only [words, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      refine ⟨a, by simpa only [List.mem_cons] using ha, s, ih s (by simpa using hc) ?_, rfl⟩
      exact fun x hx => hv x (mem_cons_of_mem hx)

def patterns := (words 4).filter (fun p => p.sum ≤ 4)

theorem freq_pattern (s : Multiset ℕ) (hs : s.card ≤ 4) : freq s ∈ patterns := by
  apply List.mem_filter.mpr
  refine ⟨mem_words _ _ ((card_freq s) ▸ s.toFinset_card_le.trans hs) ?_, by simpa [sum_freq]⟩
  intro v hv
  have hp := pos_freq hv
  obtain ⟨x, hx, rfl⟩ := mem_freq.mp hv
  have h := count_le_card x s
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

-- For large supports, distinguish the single entry equal to `n - p.sum`. As long as
-- this exceeds every entry in `p`, the evolution of the other entries is independent of `n`.
def core (p : Multiset ℕ) : Multiset ℕ := 1 ::ₘ freq p

def liftCore (n : ℕ) (p : Multiset ℕ) : Multiset ℕ := (n - p.sum) ::ₘ p

theorem freq_cons_fresh (v : ℕ) (p : Multiset ℕ) (hv : v ∉ p) :
    freq (v ::ₘ p) = 1 ::ₘ freq p := by
  simp only [freq, dedup_cons_of_notMem hv, map_cons, count_cons_self, count_eq_zero.mpr hv,
    Nat.zero_add]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have h : x ≠ v := by rintro rfl; exact hv (mem_dedup.mp hx)
  simp [h]

theorem hist_lift (n : ℕ) (p : Multiset ℕ) (h : 2 * p.sum + p.card + 1 < n) :
    hist n (liftCore n p) = liftCore n (core p) := by
  have hv : n - p.sum ∉ p := by
    intro hm
    have := Multiset.le_sum_of_mem hm
    omega
  have hk : n - (p.card + 1) ≠ 0 := by omega
  simp [hist, liftCore, core, freq_cons_fresh _ _ hv, sum_freq, extra, hk, add_comm,
    Multiset.cons_swap] <;> rw [add_comm, singleton_add]

theorem large_table : patterns.all (fun p =>
    (List.range 6).all (fun i => let q := core^[i] p; 2 * q.sum + q.card + 1 < 14) &&
      core^[6] p == core^[4] p) := by decide

def histThree (n : ℕ) (s : Multiset ℕ) : Prop :=
  (n = 3 ∧ s ∈ ([{3}, {1, 2}, {1, 1, 1}] : List (Multiset ℕ))) ∨
  (n = 7 ∧ s ∈ ([{1, 1, 1, 4}, {1, 3, 3}, {1, 2, 4}] : List (Multiset ℕ)))

def allowed (n : ℕ) (s : Multiset ℕ) : Prop := hist n s = s ∨ histThree n s

instance (n : ℕ) (s : Multiset ℕ) : Decidable (histThree n s) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

instance (n : ℕ) (s : Multiset ℕ) : Decidable (allowed n s) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem allowed_step (n : ℕ) (s : Multiset ℕ) (h : allowed n s) :
    allowed n (hist n s) := by
  rcases h with h | h
  · rw [h]; exact Or.inl h
  · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | rfl <;> decide

theorem allowed_back (n : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (hist n) 3 s) (i : ℕ)
    (hi : allowed n ((hist n)^[i] s)) : allowed n s := by
  have ht : ∀ k, allowed n ((hist n)^[k] ((hist n)^[i] s)) := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using allowed_step n _ ih
  have he : (hist n)^[2 * i] ((hist n)^[i] s) = s := by
    rw [← Function.iterate_add_apply, show 2 * i + i = i * 3 by omega]
    exact h3.const_mul i
  simpa only [he] using ht (2 * i)

theorem small_three_table : (List.range 14).all (fun n => patterns.all (fun p =>
    let a := (hist n)^[6] (p + extra (n - p.sum))
    decide ((hist n)^[3] a = a → allowed n a))) := by decide

theorem hist_triple_cases (n : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (hist n) 3 s) : allowed n s := by
  obtain ⟨i, hi⟩ := reaches_small n s
  apply allowed_back n s h3 (i + 1)
  let a := (hist n)^[i] s
  let p := freq a
  have hp : p ∈ patterns := freq_pattern _ hi
  have he : hist n a = p + extra (n - p.sum) := by simp [p, hist, sum_freq]
  have h3a : Function.IsPeriodicPt (hist n) 3 (hist n a) :=
    (h3.apply_iterate i).apply
  rw [Function.iterate_succ_apply']
  change allowed n (hist n a)
  by_cases hn : n < 14
  · apply allowed_back n _ h3a 6
    rw [he]
    have ht := List.all_eq_true.mp
      (List.all_eq_true.mp small_three_table n (List.mem_range.mpr hn)) p hp
    simp only [decide_eq_true_eq] at ht
    apply ht
    exact (he ▸ h3a).apply_iterate 6
  have ht := List.all_eq_true.mp large_table p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range] at ht
  have hh : ∀ j ≤ 6, (hist n)^[j] (liftCore n p) = liftCore n (core^[j] p) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      exact hist_lift _ _ ((ht.1 j (by omega)).trans_le (by omega))
  have hsmall : p.sum ≤ 4 := by simpa [p, sum_freq] using hi
  have hk : n - p.sum ≠ 0 := by omega
  have hl : hist n a = liftCore n p := by
    rw [he]
    simp [extra, liftCore, hk, ← singleton_add, add_comm]
  apply allowed_back n _ h3a 4
  apply Or.inl
  have h2 : Function.IsPeriodicPt (hist n) 2 ((hist n)^[4] (hist n a)) := by
    change (hist n)^[2] ((hist n)^[4] (hist n a)) = _
    rw [← Function.iterate_add_apply, hl, hh 6 (by decide), hh 4 (by decide), ht.2]
  exact (h3a.apply_iterate 4).sub h2

-- Further generic count identities adapted from the same attributed source.
-- Restore the row of counts from its positive excesses, padding with ones.
def pack (n : ℕ) (c : Multiset ℕ) : Multiset ℕ :=
  c.map Nat.succ + replicate (n - c.card) 1

theorem freq_keys (r : Finset ℕ) (a : Multiset ℕ) (ha : a.toFinset ⊆ r) :
    freq (r.val + a) = pack r.card (freq a) := by
  have has : a ⊆ r.val := fun _ hx => ha (mem_toFinset.mpr hx)
  simp only [freq, has.dedup_add_left, dedup_eq_self.mpr r.nodup]
  let b := r \ a.toFinset
  have hr : a.dedup + b.val = r.val := by
    change a.toFinset.val + (r \ a.toFinset).val = _
    rw [Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.mpr ha)]
  have hm : r.val.map (fun x => (r.val + a).count x) = r.val.map (fun x => (a.count x).succ) := by
    apply map_congr rfl
    intro x hx
    have h1 := nodup_iff_count_le_one.mp r.nodup x
    have h2 := count_pos.mpr hx
    simp only [count_add]
    omega
  rw [hm, ← hr, map_add]
  simp only [pack, map_map, card_map]
  congr 1
  have hz (x : ℕ) (hx : x ∈ b.val) : a.count x = 0 := by
    exact count_eq_zero.mpr (fun h => (Finset.mem_sdiff.mp hx).2 (mem_toFinset.mpr h))
  rw [show b.val.map (fun x => (a.count x).succ) = b.val.map (fun _ => 1) from
    map_congr rfl (fun x hx => by simp [hz x hx]), map_const']
  exact congrArg (replicate · 1) (Finset.card_sdiff_of_subset ha)

theorem freq_disjoint (a b : Multiset ℕ) (h : Disjoint a b) :
    freq (a + b) = freq a + freq b := by
  simp only [freq, h.dedup_add, map_add, count_add]
  congr 1
  · apply map_congr rfl
    intro x hx
    simp [count_eq_zero.mpr (Multiset.disjoint_left.mp h (mem_dedup.mp hx))]
  · apply map_congr rfl
    intro x hx
    simp [count_eq_zero.mpr (Multiset.disjoint_left.mp h.symm (mem_dedup.mp hx))]

theorem freq_pack (n : ℕ) (c : Multiset ℕ) (hc : ∀ x ∈ c, 0 < x) :
    freq (pack n c) = hist n c := by
  have hd : Disjoint (c.map Nat.succ) (replicate (n - c.card) 1) := by
    apply Multiset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have := eq_of_mem_replicate hm
    have := hc y hy
    omega
  rw [pack, freq_disjoint _ _ hd, hist]
  congr 1
  · simp [freq, dedup_map_of_injective Nat.succ_injective, map_map,
      count_map_eq_count' _ _ Nat.succ_injective]
  · generalize n - c.card = k
    by_cases h : k = 0
    · simp [h, freq, extra]
    have he : (replicate k 1).dedup = {1} := by
      apply (Nodup.ext (nodup_dedup _) (nodup_singleton _)).mpr
      simp [mem_replicate, h]
    simp [freq, extra, he, h]

def digitBag (b : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s.bind (fun c => (Nat.digits b c : Multiset ℕ))

def baseNext (b : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s.dedup + digitBag b (freq s)

def countNext (b m : ℕ) (a : Multiset ℕ) : Multiset ℕ :=
  pack m (freq (digitBag b a))

theorem base_support_mono (b : ℕ) (s : Multiset ℕ) :
    s.toFinset ⊆ (baseNext b s).toFinset := by
  intro v hv
  simp_all [baseNext]

theorem freq_baseNext (b : ℕ) (s : Multiset ℕ)
    (h : (baseNext b s).toFinset = s.toFinset) :
    freq (baseNext b s) = countNext b s.toFinset.card (freq s) := by
  change freq (s.toFinset.val + digitBag b (freq s)) = _
  apply freq_keys s.toFinset (digitBag b (freq s))
  intro v hv
  rw [← h]
  simp only [mem_toFinset, baseNext, mem_add]
  exact Or.inr (mem_toFinset.mp hv)

theorem linear_le_pow (b k : ℕ) (hb : 1 ≤ b) :
    1 + k * (b - 1) ≤ b ^ k := by
  have he : 1 + (b - 1) = b := by omega
  simpa only [Nat.cast_id, he] using
    one_add_le_pow_of_two_add_nonneg (a := b - 1) (by omega) k

theorem digits_length_bound (b c : ℕ) (hb : 2 ≤ b) (hc : 0 < c) :
    (b - 1) * (Nat.digits b c).length ≤ c + b - 2 := by
  rw [Nat.length_digits _ _ (by omega) (by omega)]
  have h := (linear_le_pow b (Nat.log b c) (by omega)).trans
    (Nat.pow_log_le_self b (by omega : c ≠ 0))
  have hd : b - 1 + 1 = b := by omega
  have he : c + b - 2 + 1 = c + (b - 1) := by omega
  nlinarith

theorem digitBag_length_bound (b : ℕ) (s : Multiset ℕ) (hb : 2 ≤ b)
    (hs : ∀ c ∈ s, 0 < c) :
    (b - 1) * (digitBag b s).card ≤ s.sum + (b - 2) * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [digitBag]
  | cons c s ih =>
    have hc := hs c (mem_cons_self ..)
    have hi := ih (fun x hx => hs x (mem_cons_of_mem hx))
    have hd := digits_length_bound b c hb hc
    simp only [digitBag, cons_bind, card_add, coe_card, sum_cons, card_cons] at *
    have he : c + b - 2 = c + (b - 2) := by omega
    rw [he] at hd
    nlinarith

theorem baseNext_length_bound (b : ℕ) (s : Multiset ℕ) (hb : 2 ≤ b) :
    (b - 1) * (baseNext b s).card ≤ s.card + (2 * b - 3) * s.toFinset.card := by
  have h := digitBag_length_bound b (freq s) hb (fun _ hx => pos_freq hx)
  rw [sum_freq, card_freq] at h
  simp only [baseNext, card_add, ← card_toFinset]
  have hd : b - 1 + (b - 2) = 2 * b - 3 := by omega
  nlinarith

theorem base_support_eq (b : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (baseNext b) 3 s) :
    (baseNext b s).toFinset = s.toFinset := by
  have h1 := base_support_mono b s
  have h2 := base_support_mono b (baseNext b s)
  have h3' := base_support_mono b (baseNext b (baseNext b s))
  have he : baseNext b (baseNext b (baseNext b s)) = s := h3
  rw [he] at h3'
  exact Finset.Subset.antisymm (h2.trans h3') h1

theorem three_size_bound (b m x y z : ℕ) (hb : 5 ≤ b) (hm : m ≤ b)
    (hx : (b - 1) * x ≤ z + (2 * b - 3) * m)
    (hy : (b - 1) * y ≤ x + (2 * b - 3) * m)
    (hz : (b - 1) * z ≤ y + (2 * b - 3) * m) :
    x ≤ 2 * m + 1 ∧ y ≤ 2 * m + 1 ∧ z ≤ 2 * m + 1 := by
  have hd : b - 1 + 1 = b := by omega
  have he : 2 * b - 3 + 3 = 2 * b := by omega
  have bound (t u : ℕ) (htu : u ≤ t)
      (h : (b - 1) * t ≤ u + (2 * b - 3) * m) : t ≤ 2 * m + 1 := by
    by_contra! hnot
    have hp := Nat.mul_le_mul_left (b - 2) (show 2 * m + 2 ≤ t by omega)
    have hf : b - 2 + 2 = b := by omega
    nlinarith
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · have ht := bound z y hyz hz
      omega
    · have ht := bound y x hxy hy
      omega
  · by_cases hxz : x ≤ z
    · have ht := bound z y (by omega) hz
      omega
    · have ht := bound x z (by omega) hx
      omega

theorem base_periodic_size_bound (b : ℕ) (s : Multiset ℕ) (hb : 5 ≤ b)
    (hs : ∀ v ∈ s, v < b) (h3 : Function.IsPeriodicPt (baseNext b) 3 s) :
    s.card ≤ 2 * s.toFinset.card + 1 := by
  have he1 := base_support_eq b s h3
  have he2 := base_support_eq b _ h3.apply
  have he3 : baseNext b (baseNext b (baseNext b s)) = s := h3
  have hsub : s.toFinset ⊆ Finset.range b := by
    intro v hv
    exact Finset.mem_range.mpr (hs v (mem_toFinset.mp hv))
  have hm : s.toFinset.card ≤ b := by
    simpa using Finset.card_le_card hsub
  have h1 := baseNext_length_bound b s (by omega)
  have h2 := baseNext_length_bound b (baseNext b s) (by omega)
  have h0 := baseNext_length_bound b (baseNext b (baseNext b s)) (by omega)
  rw [he1] at h2
  rw [he3, he2, he1] at h0
  exact (three_size_bound b s.toFinset.card s.card (baseNext b s).card
    (baseNext b (baseNext b s)).card hb hm h0 h1 h2).1

theorem small_excess_cases (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x)
    (h : s.sum ≤ s.card + 2) :
    ∃ k t, t ∈ ([0, {2}, {2, 2}, {3}] : List (Multiset ℕ)) ∧
      s = replicate k 1 + t := by
  let t := s.filter (fun x => x ≠ 1)
  have he : replicate (s.count 1) 1 + t = s := by
    rw [← filter_eq']
    exact filter_add_not (fun x => x = 1) s
  have ht (x : ℕ) (hx : x ∈ t) : 2 ≤ x := by
    have hh := mem_filter.mp hx
    have := hs x hh.1
    omega
  have hc := congrArg card he
  have hsum := congrArg Multiset.sum he
  simp only [card_add, card_replicate, sum_add, sum_replicate, Nat.nsmul_eq_mul,
    mul_one] at hc hsum
  have hlo : 2 * t.card ≤ t.sum := by
    simpa [mul_comm] using (card_nsmul_le_sum (s := t) (a := 2) ht)
  have hb : t.card ≤ 2 := by omega
  have hp : t = 0 ∨ t = {2} ∨ t = {2, 2} ∨ t = {3} := by
    interval_cases hh : t.card
    · left; exact card_eq_zero.mp hh
    · obtain ⟨x, hx⟩ := card_eq_one.mp hh
      have hx2 := ht x (by simp [hx])
      have hxs : t.sum = x := by simp [hx]
      have hxx : x = 2 ∨ x = 3 := by omega
      rcases hxx with rfl | rfl <;> simp [hx]
    · obtain ⟨x, y, hxy⟩ := card_eq_two.mp hh
      have hx2 := ht x (by simp [hxy])
      have hy2 := ht y (by simp [hxy])
      have hxs : t.sum = x + y := by simp [hxy]
      have hx : x = 2 := by omega
      have hy : y = 2 := by omega
      simp [hxy, hx, hy]
  exact ⟨s.count 1, t, by simpa using hp, he.symm⟩

theorem overflow_shape (b m : ℕ) (a : Multiset ℕ) (hm : m ≤ b)
    (ha : a.card = m) (hp : ∀ x ∈ a, 0 < x)
    (hs : a.sum ≤ 2 * m + 1) (hover : ∃ c ∈ a, b ≤ c) :
    ∃ r k t, r ≤ 2 ∧
      t ∈ ([0, {2}, {2, 2}, {3}] : List (Multiset ℕ)) ∧
      a = (b + r) ::ₘ (replicate k 1 + t) := by
  obtain ⟨c, hc, hbc⟩ := hover
  obtain ⟨s, rfl⟩ := exists_cons_of_mem hc
  have hps : ∀ x ∈ s, 0 < x := fun x hx => hp x (mem_cons_of_mem hx)
  have hlo : s.card ≤ s.sum := by
    simpa using (card_nsmul_le_sum (s := s) (a := 1) hps)
  simp only [card_cons, sum_cons] at ha hs
  have hr : c - b ≤ 2 := by omega
  obtain ⟨k, t, ht, he⟩ := small_excess_cases s hps (by omega)
  refine ⟨c - b, k, t, hr, ht, ?_⟩
  rw [show b + (c - b) = c by omega, ← he]

open Multiset

theorem digitBag_eq_self (b : ℕ) (s : Multiset ℕ)
    (hs : ∀ c ∈ s, 0 < c ∧ c < b) : digitBag b s = s := by
  unfold digitBag
  calc
    s.bind (fun c => (Nat.digits b c : Multiset ℕ)) = s.bind (fun c => ({c} : Multiset ℕ)) := by
      apply Multiset.bind_congr
      intro c hc
      rw [Nat.digits_of_lt _ _ (by have := (hs c hc).1; omega) (hs c hc).2]
      rfl
    _ = s := by rw [Multiset.bind_singleton, Multiset.map_id']

theorem digitBag_replicate_one (b k : ℕ) (hb : 2 ≤ b) :
    digitBag b (replicate k 1) = replicate k 1 := by
  apply digitBag_eq_self
  intro c hc
  have := eq_of_mem_replicate hc
  subst c
  omega

theorem digitBag_add (b : ℕ) (s t : Multiset ℕ) :
    digitBag b (s + t) = digitBag b s + digitBag b t := by
  simp [digitBag]

theorem digitBag_cons_small (b c : ℕ) (s : Multiset ℕ) (hc : 0 < c) (hcb : c < b) :
    digitBag b (c ::ₘ s) = c ::ₘ digitBag b s := by
  simp [digitBag, Nat.digits_of_lt _ _ (by omega) hcb, singleton_add]

theorem digitBag_cons_large (b r : ℕ) (s : Multiset ℕ) (hb : 2 ≤ b) (hr : r < b) :
    digitBag b ((b + r) ::ₘ s) = r ::ₘ 1 ::ₘ digitBag b s := by
  have hd : Nat.digits b (b + r) = [r, 1] := by
    rw [show b + r = r + b * 1 by omega,
      Nat.digits_add b (by omega) r 1 hr (by simp)]
    rw [Nat.digits_of_lt _ _ (by decide) (by omega)]
  simp only [digitBag, cons_bind, hd]
  change (r ::ₘ 1 ::ₘ (0 : Multiset ℕ)) + _ = _
  simp

theorem freq_replicate (k v : ℕ) (hk : 0 < k) :
    freq (replicate k v) = {k} := by
  have he : (replicate k v).dedup = {v} := by
    apply (Nodup.ext (nodup_dedup _) (nodup_singleton _)).mpr
    simp [mem_replicate, Nat.ne_of_gt hk]
  simp [freq, he]

theorem dedup_replicate_pos (k v : ℕ) (hk : 0 < k) :
    (replicate k v).dedup = {v} := by
  apply (Nodup.ext (nodup_dedup _) (nodup_singleton _)).mpr
  simp [mem_replicate, Nat.ne_of_gt hk]

theorem digitBag_cons_base (b : ℕ) (s : Multiset ℕ) (hb : 2 ≤ b) :
    digitBag b (b ::ₘ s) = 0 ::ₘ 1 ::ₘ digitBag b s := by
  simpa using digitBag_cons_large b 0 s hb (by omega)

theorem freq_ones (k : ℕ) (s : Multiset ℕ) (hk : 0 < k) (hs : 1 ∉ s) :
    freq (replicate k 1 + s) = k ::ₘ freq s := by
  have hd : Disjoint (replicate k 1) s := by
    apply Multiset.disjoint_left.mpr
    intro x hx
    have := eq_of_mem_replicate hx
    subst x
    exact hs
  rw [freq_disjoint _ _ hd, freq_replicate _ _ hk, singleton_add]

theorem add_single (s : Multiset ℕ) (x : ℕ) : s + {x} = x ::ₘ s := by
  rw [add_comm, singleton_add]

def overflowTemplates (b : ℕ) : List (ℕ × Multiset ℕ) :=
  [(b-2, b ::ₘ replicate (b-3) 1),
   (b-1, b ::ₘ replicate (b-2) 1),
   (b-1, b ::ₘ 2 ::ₘ replicate (b-3) 1),
   (b-1, (b+1) ::ₘ replicate (b-2) 1),
   (b, b ::ₘ 2 ::ₘ replicate (b-2) 1),
   (b, b ::ₘ 2 ::ₘ 2 ::ₘ replicate (b-3) 1),
   (b, b ::ₘ 3 ::ₘ replicate (b-2) 1),
   (b, (b+1) ::ₘ replicate (b-1) 1),
   (b, (b+1) ::ₘ 2 ::ₘ replicate (b-2) 1),
   (b, (b+2) ::ₘ replicate (b-1) 1)]

theorem overflow_mem_templates (b m : ℕ) (a : Multiset ℕ) (hb : 5 ≤ b) (hm : m ≤ b)
    (ha : a.card = m) (hp : ∀ x ∈ a, 0 < x)
    (hlo : 2 * m ≤ a.sum) (hhi : a.sum ≤ 2 * m + 1) (hover : ∃ c ∈ a, b ≤ c) :
    (m, a) ∈ overflowTemplates b := by
  obtain ⟨r, k, t, hr, ht, rfl⟩ := overflow_shape b m a hm ha hp hhi hover
  have hk : k = m - (t.card + 1) := by
    simp only [card_cons, card_add, card_replicate] at ha
    omega
  subst k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp only [insert_eq_cons, card_zero, card_singleton, card_cons, card_add,
      card_replicate, Nat.zero_add, add_zero,
      add_cons, sum_cons, sum_add, sum_replicate, Nat.nsmul_eq_mul,
      mul_one, sum_zero, sum_singleton] at ha hlo hhi ⊢
  all_goals
    have hm' : m = b - 2 ∨ m = b - 1 ∨ m = b := by omega
    rcases hm' with rfl | rfl | rfl <;> interval_cases r <;>
      first | omega | simp [overflowTemplates, Nat.sub_sub, add_single, add_cons]

theorem small_overflow_table : (List.range 10).all (fun b =>
    b < 5 || (overflowTemplates b).all (fun ma =>
      decide ((countNext b ma.1)^[3] ma.2 = ma.2 → countNext b ma.1 ma.2 = ma.2))) := by
  decide

theorem large_overflow_step_0 (k : ℕ) :
    countNext (k+10) (k+8) ((k+10) ::ₘ replicate (k+7) 1) =
      (k+9) ::ₘ 2 ::ₘ replicate (k+6) 1 := by
  unfold countNext
  rw [digitBag_cons_base _ _ (by omega), digitBag_replicate_one _ _ (by omega)]
  rw [← replicate_succ, freq_cons_fresh _ _ (by simp [mem_replicate])]
  rw [freq_replicate _ _ (by omega)]
  simp only [pack, map_cons, map_singleton, card_cons, card_singleton]
  simp [Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

theorem countNext_small (b m : ℕ) (a : Multiset ℕ)
    (ha : ∀ c ∈ a, 0 < c ∧ c < b) :
    countNext b m a = pack m (freq a) := by
  rw [countNext, digitBag_eq_self _ _ ha]

theorem freq_group (j k v : ℕ) (hj : 0 < j) (hk : 0 < k) (hv : v ≠ 1) :
    freq (replicate j v + replicate k 1) = {j, k} := by
  have hd : Disjoint (replicate j v) (replicate k 1) := by
    apply Multiset.disjoint_left.mpr
    intro x hx hx1
    have := eq_of_mem_replicate hx
    have := eq_of_mem_replicate hx1
    omega
  rw [freq_disjoint _ _ hd, freq_replicate _ _ hj, freq_replicate _ _ hk]
  simp [insert_eq_cons, singleton_add]

theorem countNext_group (b m k j v w : ℕ) (hk : 0 < k) (hj : 0 < j)
    (hv : 0 < v) (hw : 0 < w) (hvb : v < b) (hwb : w < b)
    (hv1 : v ≠ 1) (hw1 : w ≠ 1) (hvw : v ≠ w) :
    countNext b m (v ::ₘ (replicate j w + replicate k 1)) =
      (k+1) ::ₘ (j+1) ::ₘ 2 ::ₘ replicate (m-3) 1 := by
  rw [countNext_small _ _ _ (by
    intro c hc
    simp only [mem_cons, mem_add, mem_replicate] at hc
    omega)]
  rw [freq_cons_fresh _ _ (by simp only [mem_add, mem_replicate]; omega),
    freq_group _ _ _ hj hk hw1]
  simp [pack, insert_eq_cons, Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

theorem countNext_unique3 (b m k v w u : ℕ) (hk : 0 < k)
    (hv : 0 < v) (hw : 0 < w) (hu : 0 < u)
    (hvb : v < b) (hwb : w < b) (hub : u < b)
    (hv1 : v ≠ 1) (hw1 : w ≠ 1) (hu1 : u ≠ 1)
    (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u) :
    countNext b m (v ::ₘ w ::ₘ u ::ₘ replicate k 1) =
      (k+1) ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ replicate (m-4) 1 := by
  rw [countNext_small _ _ _ (by
    intro c hc
    simp only [mem_cons, mem_replicate] at hc
    omega)]
  rw [freq_cons_fresh _ _ (by simp only [mem_cons, mem_replicate]; omega),
    freq_cons_fresh _ _ (by simp only [mem_cons, mem_replicate]; omega),
    freq_cons_fresh _ _ (by simp only [mem_replicate]; omega),
    freq_replicate _ _ hk]
  simp [pack, Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

theorem countNext_carry_simple (b m k r : ℕ) (hb : 2 ≤ b) (hr : r < b) (hr1 : r ≠ 1) :
    countNext b m ((b+r) ::ₘ replicate k 1) =
      (k+2) ::ₘ 2 ::ₘ replicate (m-2) 1 := by
  unfold countNext
  rw [digitBag_cons_large _ _ _ hb hr, digitBag_replicate_one _ _ hb,
    ← replicate_succ, freq_cons_fresh _ _ (by simp only [mem_replicate]; omega),
    freq_replicate _ _ (by omega)]
  simp [pack, Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

theorem countNext_carry_ones (b m k : ℕ) (hb : 2 ≤ b) :
    countNext b m ((b+1) ::ₘ replicate k 1) =
      (k+3) ::ₘ replicate (m-1) 1 := by
  unfold countNext
  rw [digitBag_cons_large _ _ _ hb (by omega), digitBag_replicate_one _ _ hb,
    ← replicate_succ, ← replicate_succ, freq_replicate _ _ (by omega)]
  simp [pack, Nat.succ_eq_add_one]

theorem countNext_carry_group (b m k j w : ℕ) (hb : 2 ≤ b) (hj : 0 < j)
    (hw : 0 < w) (hwb : w < b) (hw1 : w ≠ 1) :
    countNext b m (b ::ₘ (replicate j w + replicate k 1)) =
      (k+2) ::ₘ (j+1) ::ₘ 2 ::ₘ replicate (m-3) 1 := by
  have hd : digitBag b (replicate j w) = replicate j w := by
    apply digitBag_eq_self
    intro c hc
    have := eq_of_mem_replicate hc
    omega
  unfold countNext
  rw [digitBag_cons_base _ _ hb, digitBag_add, hd, digitBag_replicate_one _ _ hb]
  rw [show 1 ::ₘ (replicate j w + replicate k 1) =
      replicate j w + replicate (k+1) 1 by simp [replicate_succ]]
  rw [freq_cons_fresh _ _ (by simp only [mem_add, mem_replicate]; omega),
    freq_group _ _ _ hj (by omega) hw1]
  simp [pack, insert_eq_cons, Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

theorem countNext_carry_ones_group (b m k j w : ℕ) (hb : 2 ≤ b) (hj : 0 < j)
    (hw : 0 < w) (hwb : w < b) (hw1 : w ≠ 1) :
    countNext b m ((b+1) ::ₘ (replicate j w + replicate k 1)) =
      (k+3) ::ₘ (j+1) ::ₘ replicate (m-2) 1 := by
  have hd : digitBag b (replicate j w) = replicate j w := by
    apply digitBag_eq_self
    intro c hc
    have := eq_of_mem_replicate hc
    omega
  unfold countNext
  rw [digitBag_cons_large _ _ _ hb (by omega), digitBag_add, hd,
    digitBag_replicate_one _ _ hb]
  rw [show 1 ::ₘ 1 ::ₘ (replicate j w + replicate k 1) =
      replicate j w + replicate (k+2) 1 by simp [replicate_succ]]
  rw [freq_group _ _ _ hj (by omega) hw1]
  simp [pack, insert_eq_cons, Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

theorem large_overflow_step_1 (k : ℕ) :
    countNext (k+10) (k+8) ((k+9) ::ₘ 2 ::ₘ replicate (k+6) 1) =
      (k+7) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+5) 1 := by
  rw [countNext_small _ _ _ (by
    intro c hc
    simp only [mem_cons, mem_replicate] at hc
    omega)]
  rw [freq_cons_fresh _ _ (by simp only [mem_cons, mem_replicate]; omega),
    freq_cons_fresh _ _ (by simp [mem_replicate]), freq_replicate _ _ (by omega)]
  simp [pack, Nat.succ_eq_add_one, Nat.add_assoc, Multiset.cons_swap]

-- Generated by pea_generate_large_steps.py; each identity is proved in Lean.
theorem overflow_transition_0 (k : ℕ) :
    countNext (k+10) (k+8) ((k+10) ::ₘ replicate (k+7) 1) = ((k+9) ::ₘ 2 ::ₘ replicate (k+6) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_simple (k+10) (k+8) (k+7) 0 (by omega) (by omega) (by omega))

theorem overflow_transition_1 (k : ℕ) :
    countNext (k+10) (k+8) ((k+9) ::ₘ 2 ::ₘ replicate (k+6) 1) = ((k+7) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+5) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_group (k+10) (k+8) (k+6) 1 (k+9) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_2 (k : ℕ) :
    countNext (k+10) (k+8) ((k+7) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+5) 1) = ((k+6) ::ₘ 2 ::ₘ 3 ::ₘ replicate (k+5) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_group (k+10) (k+8) (k+5) 2 (k+7) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_3 (k : ℕ) :
    countNext (k+10) (k+9) ((k+10) ::ₘ replicate (k+8) 1) = ((k+10) ::ₘ 2 ::ₘ replicate (k+7) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_simple (k+10) (k+9) (k+8) 0 (by omega) (by omega) (by omega))

theorem overflow_transition_4 (k : ℕ) :
    countNext (k+10) (k+9) ((k+10) ::ₘ 2 ::ₘ replicate (k+7) 1) = ((k+9) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+6) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_group (k+10) (k+9) (k+7) 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_5 (k : ℕ) :
    countNext (k+10) (k+9) ((k+9) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+6) 1) = ((k+7) ::ₘ 2 ::ₘ 3 ::ₘ replicate (k+6) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_group (k+10) (k+9) (k+6) 2 (k+9) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_6 (k : ℕ) :
    countNext (k+10) (k+9) ((k+7) ::ₘ 2 ::ₘ 3 ::ₘ replicate (k+6) 1) = ((k+7) ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+5) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_unique3 (k+10) (k+9) (k+6) (k+7) 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_7 (k : ℕ) :
    countNext (k+10) (k+9) ((k+11) ::ₘ replicate (k+8) 1) = ((k+11) ::ₘ replicate (k+8) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_ones (k+10) (k+9) (k+8) (by omega))

theorem overflow_transition_8 (k : ℕ) :
    countNext (k+10) (k+10) ((k+10) ::ₘ 2 ::ₘ replicate (k+8) 1) = ((k+10) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+7) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_group (k+10) (k+10) (k+8) 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_9 (k : ℕ) :
    countNext (k+10) (k+10) ((k+10) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+7) 1) = ((k+9) ::ₘ 2 ::ₘ 3 ::ₘ replicate (k+7) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_group (k+10) (k+10) (k+7) 2 2 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_10 (k : ℕ) :
    countNext (k+10) (k+10) ((k+9) ::ₘ 2 ::ₘ 3 ::ₘ replicate (k+7) 1) = ((k+8) ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+6) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_unique3 (k+10) (k+10) (k+7) (k+9) 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_11 (k : ℕ) :
    countNext (k+10) (k+10) ((k+8) ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+6) 1) = ((k+7) ::ₘ 2 ::ₘ 4 ::ₘ replicate (k+7) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_group (k+10) (k+10) (k+6) 3 (k+8) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_12 (k : ℕ) :
    countNext (k+10) (k+10) ((k+10) ::ₘ 3 ::ₘ replicate (k+8) 1) = ((k+10) ::ₘ 2 ::ₘ 2 ::ₘ replicate (k+7) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_group (k+10) (k+10) (k+8) 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem overflow_transition_13 (k : ℕ) :
    countNext (k+10) (k+10) ((k+11) ::ₘ replicate (k+9) 1) = ((k+12) ::ₘ replicate (k+9) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_ones (k+10) (k+10) (k+9) (by omega))

theorem overflow_transition_14 (k : ℕ) :
    countNext (k+10) (k+10) ((k+12) ::ₘ replicate (k+9) 1) = ((k+11) ::ₘ 2 ::ₘ replicate (k+8) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_simple (k+10) (k+10) (k+9) 2 (by omega) (by omega) (by omega))

theorem overflow_transition_15 (k : ℕ) :
    countNext (k+10) (k+10) ((k+11) ::ₘ 2 ::ₘ replicate (k+8) 1) = ((k+11) ::ₘ 2 ::ₘ replicate (k+8) 1) := by
  simpa [Nat.add_assoc, Nat.add_sub_assoc, Multiset.cons_swap] using
    (countNext_carry_ones_group (k+10) (k+10) (k+8) 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem large_overflow_cases (k m : ℕ) (a : Multiset ℕ)
    (hm : (m, a) ∈ overflowTemplates (k+10))
    (h : (countNext (k+10) m)^[3] a = a) : countNext (k+10) m a = a := by
  have he1 : k + 10 - 1 = k + 9 := by omega
  have he2 : k + 10 - 2 = k + 8 := by omega
  have he3 : k + 10 - 3 = k + 7 := by omega
  simp only [overflowTemplates, he1, he2, he3, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      overflow_transition_0, overflow_transition_1, overflow_transition_2, overflow_transition_3, overflow_transition_4, overflow_transition_5, overflow_transition_6, overflow_transition_7, overflow_transition_8, overflow_transition_9, overflow_transition_10, overflow_transition_11, overflow_transition_12, overflow_transition_13, overflow_transition_14, overflow_transition_15] at h ⊢
    try rfl
  all_goals
    have h0 := congrArg (Multiset.count (k+10)) h
    have h1 := congrArg (Multiset.count 2) h
    have h2 := congrArg (Multiset.count (k+12)) h
    simp (disch := omega) [Multiset.count_cons, Multiset.count_replicate] at h0 h1 h2

open Multiset

theorem overflow_periodic_fixed (b m : ℕ) (a : Multiset ℕ) (hb : 5 ≤ b)
    (hm : (m, a) ∈ overflowTemplates b)
    (h3 : Function.IsPeriodicPt (countNext b m) 3 a) : countNext b m a = a := by
  by_cases hsmall : b < 10
  · have ht := List.all_eq_true.mp small_overflow_table b (List.mem_range.mpr hsmall)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with ht | ht
    · omega
    · have ht := List.all_eq_true.mp ht (m,a) hm
      exact (of_decide_eq_true ht) h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 10 ≤ b)
    change (countNext (10+k) m)^[3] a = a at h3
    have hh := large_overflow_cases k m a (by simpa only [Nat.add_comm 10 k] using hm)
      (by simpa only [Nat.add_comm 10 k] using h3)
    simpa only [Nat.add_comm 10 k] using hh

theorem digitBag_card_lower (b : ℕ) (s : Multiset ℕ) (hs : ∀ c ∈ s, 0 < c) :
    s.card ≤ (digitBag b s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [digitBag]
  | cons c s ih =>
    have hc := hs c (mem_cons_self ..)
    have hi := ih (fun x hx => hs x (mem_cons_of_mem hx))
    have hd : 0 < (Nat.digits b c).length :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    simp only [digitBag, cons_bind, card_add, coe_card, card_cons] at *
    omega

theorem baseNext_card_lower (b : ℕ) (s : Multiset ℕ) :
    2 * s.toFinset.card ≤ (baseNext b s).card := by
  have h := digitBag_card_lower b (freq s) (fun _ hx => pos_freq hx)
  rw [card_freq] at h
  simp only [baseNext, card_add, ← card_toFinset]
  omega

theorem base_periodic_card_lower (b : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (baseNext b) 3 s) : 2 * s.toFinset.card ≤ s.card := by
  have h := baseNext_card_lower b (baseNext b (baseNext b s))
  have he : baseNext b (baseNext b (baseNext b s)) = s := h3
  rw [he, base_support_eq b _ h3.apply, base_support_eq b s h3] at h
  exact h

theorem freq_base_periodic (b : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (baseNext b) 3 s) :
    Function.IsPeriodicPt (countNext b s.toFinset.card) 3 (freq s) := by
  have he1 := base_support_eq b s h3
  have he2 := base_support_eq b _ h3.apply
  have he3 := base_support_eq b _ h3.apply.apply
  have hf1 := freq_baseNext b s he1
  have hf2 := freq_baseNext b _ he2
  have hf3 := freq_baseNext b _ he3
  rw [he1, hf1] at hf2
  rw [he2, he1, hf2] at hf3
  have he : baseNext b (baseNext b (baseNext b s)) = s := h3
  rw [he] at hf3
  exact hf3.symm

theorem base_fixed_of_freq_fixed (b : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (baseNext b) 3 s)
    (hf : countNext b s.toFinset.card (freq s) = freq s) : baseNext b s = s := by
  have he1 := base_support_eq b s h3
  have he2 := base_support_eq b _ h3.apply
  have hc1 : freq (baseNext b s) = freq s := (freq_baseNext b s he1).trans hf
  have he : baseNext b (baseNext b s) = baseNext b s := by
    change (baseNext b s).dedup + digitBag b (freq (baseNext b s)) =
      s.dedup + digitBag b (freq s)
    rw [hc1]
    exact congrArg (· + digitBag b (freq s)) (congrArg Finset.val he1)
  have he3 : baseNext b (baseNext b (baseNext b s)) = s := h3
  rwa [he, he] at he3

theorem no_overflow (b : ℕ) (s : Multiset ℕ) (hb : 5 ≤ b)
    (hs : ∀ v ∈ s, v < b) (h3 : Function.IsPeriodicPt (baseNext b) 3 s)
    (hn : baseNext b s ≠ s) : ∀ c ∈ freq s, c < b := by
  by_contra! hover
  have hm : s.toFinset.card ≤ b := by
    have hsub : s.toFinset ⊆ Finset.range b := by
      intro v hv
      exact Finset.mem_range.mpr (hs v (mem_toFinset.mp hv))
    simpa using Finset.card_le_card hsub
  have ht := overflow_mem_templates b s.toFinset.card (freq s) hb hm
    (card_freq s) (fun _ hx => pos_freq hx)
    (by simpa [sum_freq] using base_periodic_card_lower b s h3)
    (by simpa [sum_freq] using base_periodic_size_bound b s hb hs h3) hover
  exact hn (base_fixed_of_freq_fixed b s h3
    (overflow_periodic_fixed b _ _ hb ht (freq_base_periodic b s h3)))

theorem nonfixed_next (b : ℕ) (s : Multiset ℕ)
    (h3 : Function.IsPeriodicPt (baseNext b) 3 s) (hn : baseNext b s ≠ s) :
    baseNext b (baseNext b s) ≠ baseNext b s := by
  intro he
  have he3 : baseNext b (baseNext b (baseNext b s)) = s := h3
  rw [he, he] at he3
  exact hn he3

theorem base_periodic_no_carry (b : ℕ) (s : Multiset ℕ) (hb : 5 ≤ b)
    (hs : ∀ v ∈ s, v < b) (h3 : Function.IsPeriodicPt (baseNext b) 3 s)
    (hn : baseNext b s ≠ s) : baseNext b s = s.toFinset.val + freq s := by
  rw [baseNext, digitBag_eq_self _ _ (fun c hc => ⟨pos_freq hc, no_overflow b s hb hs h3 hn c hc⟩)]
  rfl

def cycleCounts (i : Fin 3) : Multiset ℕ :=
  ![{1,1,1,1,2,4,4}, {1,1,1,1,2,3,5}, {1,1,1,2,2,2,5}] i

theorem base_three_shape (b : ℕ) (s : Multiset ℕ) (hb : 5 ≤ b)
    (hs : ∀ v ∈ s, v < b) (h3 : Function.IsPeriodicPt (baseNext b) 3 s)
    (hn : baseNext b s ≠ s) :
    s.toFinset.card = 7 ∧ ∃ i : Fin 3, s = s.toFinset.val + cycleCounts i := by
  let a (i : ℕ) := (baseNext b)^[i] s
  let r := s.toFinset
  have hper (i : ℕ) : Function.IsPeriodicPt (baseNext b) 3 (a i) := h3.apply_iterate i
  have hstep (i : ℕ) : a (i+1) = baseNext b (a i) := Function.iterate_succ_apply' ..
  have hsupport (i : ℕ) : (a i).toFinset = r := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hstep, base_support_eq b _ (hper i), ih]
  have hnon (i : ℕ) : baseNext b (a i) ≠ a i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [hstep]; exact nonfixed_next b _ (hper i) ih
  have hbound (i : ℕ) : ∀ v ∈ a i, v < b := by
    intro v hv
    apply hs v
    rw [← mem_toFinset]
    change v ∈ r
    rw [← hsupport i]
    exact mem_toFinset.mpr hv
  have hadd (i : ℕ) : a (i+1) = r.val + freq (a i) := by
    rw [hstep, base_periodic_no_carry b _ hb (hbound i) (hper i) (hnon i), hsupport i]
  have hsub (i : ℕ) : (freq (a i)).toFinset ⊆ r := by
    intro v hv
    rw [← hsupport (i+1), mem_toFinset, hadd, mem_add]
    exact Or.inr (mem_toFinset.mp hv)
  let c := freq (freq s)
  have hh (i : ℕ) : freq (freq (a i)) = (hist r.card)^[i] c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hadd, freq_keys _ _ (hsub i), freq_pack _ _ (fun _ hx => pos_freq hx),
        ih, Function.iterate_succ_apply']
  have hpack (i : ℕ) : freq (a (i+1)) = pack r.card ((hist r.card)^[i] c) := by
    rw [hadd, freq_keys _ _ (hsub i), hh]
  have htwo (i : ℕ) : a (i+2) = r.val + pack r.card ((hist r.card)^[i] c) := by
    rw [show i+2 = (i+1)+1 by omega, hadd, hpack]
  have ha3 : a 3 = s := h3
  have ha4 : a 4 = baseNext b s := by rw [show 4=3+1 by decide, hstep, ha3]
  have hc : Function.IsPeriodicPt (hist r.card) 3 c := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hh, ha3]
  have hclass := hist_triple_cases r.card c hc
  rcases hclass with hfix | hclass
  · exfalso
    apply hn
    rw [← ha4, ← ha3, htwo 2, htwo 1]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hfix]
  have hpsub (i : ℕ) : (pack r.card ((hist r.card)^[i] c)).toFinset ⊆ r := by
    rw [← hpack]
    exact hsub (i+1)
  rcases hclass with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · have hsub4 : ({1,2,3,4} : Finset ℕ) ⊆ r := by
      have hp0 := hpsub 0
      have hp1 := hpsub 1
      have hp2 := hpsub 2
      rw [hr] at hp0 hp1 hp2
      have hcover : ({1,2,3,4} : Finset ℕ) ⊆
          (pack 3 c).toFinset ∪ (pack 3 (hist 3 c)).toFinset ∪
            (pack 3 (hist 3 (hist 3 c))).toFinset := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc <;> rw [hc] <;> decide
      exact hcover.trans (Finset.union_subset (Finset.union_subset hp0 hp1) hp2)
    have hcard := Finset.card_le_card hsub4
    norm_num [hr] at hcard
  · refine ⟨hr, ?_⟩
    have he := htwo 1
    rw [ha3, hr] at he
    simp only [Function.iterate_one] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc
    · refine ⟨0, he.trans ?_⟩
      rw [hc]
      congr 1
      decide
    · refine ⟨1, he.trans ?_⟩
      rw [hc]
      congr 1
      decide
    · refine ⟨2, he.trans ?_⟩
      rw [hc]
      congr 1
      decide

def requiredDigits : Finset ℕ := {1,2,3,4,5}

theorem cycleCounts_step (i : Fin 3) : pack 7 (freq (cycleCounts i)) = cycleCounts (i+1) := by
  fin_cases i <;> decide

theorem cycleCounts_required (i : Fin 3) : (cycleCounts i).toFinset ⊆ requiredDigits := by
  fin_cases i <;> decide

theorem cycleCounts_bounds (i : Fin 3) : ∀ c ∈ cycleCounts i, 0 < c ∧ c ≤ 5 := by
  fin_cases i <;> decide

theorem cycleCounts_injective : Function.Injective cycleCounts := by decide

theorem keys_add_support (r : Finset ℕ) (t : Multiset ℕ) (ht : t.toFinset ⊆ r) :
    (r.val + t).toFinset = r := by
  ext x
  simp only [mem_toFinset, mem_add, Finset.mem_val]
  exact ⟨fun h => h.elim id (fun hx => ht (mem_toFinset.mpr hx)), Or.inl⟩

theorem cycleCounts_next (b : ℕ) (r : Finset ℕ) (i : Fin 3) (hb : 6 ≤ b)
    (hr : r.card = 7) (hi : (cycleCounts i).toFinset ⊆ r) :
    baseNext b (r.val + cycleCounts i) = r.val + cycleCounts (i+1) := by
  have hd := congrArg Finset.val (keys_add_support r _ hi)
  change (r.val + cycleCounts i).dedup = r.val at hd
  rw [baseNext, hd, freq_keys r _ hi, hr, cycleCounts_step,
    digitBag_eq_self _ _ (fun c hc => ⟨(cycleCounts_bounds (i+1) c hc).1,
      by have := (cycleCounts_bounds (i+1) c hc).2; omega⟩)]

theorem base_three_required (b : ℕ) (s : Multiset ℕ) (hb : 5 ≤ b)
    (hs : ∀ v ∈ s, v < b) (h3 : Function.IsPeriodicPt (baseNext b) 3 s)
    (hn : baseNext b s ≠ s) : requiredDigits ⊆ s.toFinset := by
  obtain ⟨hr, i, hi⟩ := base_three_shape b s hb hs h3 hn
  let r := s.toFinset
  have hbr : r ⊆ Finset.range b := fun v hv => Finset.mem_range.mpr (hs v (mem_toFinset.mp hv))
  have hb7 : 7 ≤ b := by simpa [r, hr] using Finset.card_le_card hbr
  have hi0 : (cycleCounts i).toFinset ⊆ r := by
    intro v hv
    rw [mem_toFinset, hi, mem_add]
    exact Or.inr (mem_toFinset.mp hv)
  have he1 : baseNext b s = r.val + cycleCounts (i+1) := by
    conv_lhs => rw [hi]
    exact cycleCounts_next b r i (by omega) hr hi0
  have hi1 : (cycleCounts (i+1)).toFinset ⊆ r := by
    intro v hv
    change v ∈ s.toFinset
    rw [← base_support_eq b s h3, he1, mem_toFinset, mem_add]
    exact Or.inr (mem_toFinset.mp hv)
  have he2 : baseNext b (baseNext b s) = r.val + cycleCounts (i+1+1) := by
    rw [he1]
    exact cycleCounts_next b r (i+1) (by omega) hr hi1
  have hi2 : (cycleCounts (i+1+1)).toFinset ⊆ r := by
    intro v hv
    change v ∈ s.toFinset
    rw [← base_support_eq b s h3, ← base_support_eq b _ h3.apply,
      he2, mem_toFinset, mem_add]
    exact Or.inr (mem_toFinset.mp hv)
  have hcover : requiredDigits ⊆ (cycleCounts i).toFinset ∪
      (cycleCounts (i+1)).toFinset ∪ (cycleCounts (i+1+1)).toFinset := by
    fin_cases i <;> decide
  exact hcover.trans (Finset.union_subset (Finset.union_subset hi0 hi1) hi2)

theorem cycleCounts_periodic (b : ℕ) (r : Finset ℕ) (i : Fin 3) (hb : 6 ≤ b)
    (hr : r.card = 7) (hreq : requiredDigits ⊆ r) :
    Function.IsPeriodicPt (baseNext b) 3 (r.val + cycleCounts i) ∧
      baseNext b (r.val + cycleCounts i) ≠ r.val + cycleCounts i := by
  have ht (j : Fin 3) := cycleCounts_next b r j hb hr ((cycleCounts_required j).trans hreq)
  constructor
  · change baseNext b (baseNext b (baseNext b (r.val + cycleCounts i))) = _
    rw [ht, ht, ht]
    congr 2
    omega
  · rw [ht]
    intro he
    have hf := cycleCounts_injective (add_left_cancel he)
    omega

open Multiset

def supports (b : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range b).powersetCard 7).filter (requiredDigits ⊆ ·)

def candidates (b : ℕ) : Finset (Multiset ℕ) :=
  ((supports b) ×ˢ (Finset.univ : Finset (Fin 3))).image
    (fun p => p.1.val + cycleCounts p.2)

def BagPeriodic (b : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ v ∈ s, v < b) ∧ Function.IsPeriodicPt (baseNext b) 3 s ∧ baseNext b s ≠ s

theorem mem_supports (b : ℕ) (r : Finset ℕ) :
    r ∈ supports b ↔ r ⊆ Finset.range b ∧ r.card = 7 ∧ requiredDigits ⊆ r := by
  simp only [supports, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

theorem support_bound (b : ℕ) (r : Finset ℕ) (hr : r ∈ supports b) : 7 ≤ b := by
  obtain ⟨hsub, hc, _⟩ := (mem_supports b r).mp hr
  simpa [hc] using Finset.card_le_card hsub

theorem candidate_periodic (b : ℕ) (r : Finset ℕ) (i : Fin 3) (hr : r ∈ supports b) :
    BagPeriodic b (r.val + cycleCounts i) := by
  obtain ⟨hsub, hc, hreq⟩ := (mem_supports b r).mp hr
  refine ⟨?_, cycleCounts_periodic b r i (by have := support_bound b r hr; omega) hc hreq⟩
  intro v hv
  apply Finset.mem_range.mp (hsub _)
  have he := keys_add_support r _ ((cycleCounts_required i).trans hreq)
  rw [← he]
  exact mem_toFinset.mpr hv

theorem mem_candidates (b : ℕ) (s : Multiset ℕ) (hb : 5 ≤ b) :
    s ∈ candidates b ↔ BagPeriodic b s := by
  constructor
  · intro h
    obtain ⟨⟨r,i⟩, hri, rfl⟩ := Finset.mem_image.mp h
    exact candidate_periodic b r i (Finset.mem_product.mp hri).1
  · rintro ⟨hs,h3,hn⟩
    obtain ⟨hr, i, hi⟩ := base_three_shape b s hb hs h3 hn
    apply Finset.mem_image.mpr
    refine ⟨(s.toFinset,i), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hi.symm⟩
    apply (mem_supports b _).mpr
    exact ⟨fun v hv => Finset.mem_range.mpr (hs v (mem_toFinset.mp hv)), hr,
      base_three_required b s hb hs h3 hn⟩

theorem candidate_injective (b : ℕ) :
    Set.InjOn (fun p : Finset ℕ × Fin 3 => p.1.val + cycleCounts p.2)
      (((supports b) ×ˢ (Finset.univ : Finset (Fin 3))) : Finset (Finset ℕ × Fin 3)) := by
  rintro ⟨r,i⟩ hri ⟨t,j⟩ htj he
  obtain ⟨_, _, hr⟩ := (mem_supports b r).mp (Finset.mem_product.mp hri).1
  obtain ⟨_, _, ht⟩ := (mem_supports b t).mp (Finset.mem_product.mp htj).1
  have hr' := keys_add_support r _ ((cycleCounts_required i).trans hr)
  have ht' := keys_add_support t _ ((cycleCounts_required j).trans ht)
  have hrt := congrArg Multiset.toFinset he
  rw [hr', ht'] at hrt
  subst t
  have hij := cycleCounts_injective (add_left_cancel he)
  change i = j at hij
  subst j
  rfl

theorem supports_card (b : ℕ) (hb : 5 ≤ b) : (supports b).card = (b-5).choose 2 := by
  by_cases he : b = 5
  · subst b; decide
  have hsub : requiredDigits ⊆ Finset.range b := by
    intro v hv
    simp only [requiredDigits, Finset.mem_insert, Finset.mem_singleton] at hv
    apply Finset.mem_range.mpr
    omega
  have hc : requiredDigits.card = 5 := by decide
  simpa only [supports, Finset.card_range, hc] using
    Finset.card_filter_powersetCard_subset requiredDigits (Finset.range b) 7 hsub (by rw [hc]; omega)

theorem candidates_card (b : ℕ) (hb : 5 ≤ b) :
    (candidates b).card = 3 * (b-5).choose 2 := by
  rw [candidates, Finset.card_image_of_injOn (candidate_injective b),
    Finset.card_product, supports_card b hb]
  simp [Nat.mul_comm]

theorem encode_bag (b : ℕ) (s : Multiset ℕ) :
    (OMA.S_oeis_a267502.encode b s : Multiset ℕ) = baseNext b s := by
  unfold OMA.S_oeis_a267502.encode
  rw [← Multiset.coe_bind, Finset.sort_eq]
  simp only [← Multiset.coe_add, Multiset.coe_reverse, Multiset.coe_singleton]
  rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.map_id']
  rw [baseNext, digitBag, freq, Multiset.bind_map]
  exact add_comm _ _

theorem wordNext_bag (b : ℕ) (w : List ℕ) :
    (OMA.S_oeis_a267502.wordNext b w : Multiset ℕ) = baseNext b (w : Multiset ℕ) := encode_bag b _

theorem BagPeriodic.step {b : ℕ} {s : Multiset ℕ} (h : BagPeriodic b s) :
    BagPeriodic b (baseNext b s) := by
  refine ⟨?_, h.2.1.apply, nonfixed_next b s h.2.1 h.2.2⟩
  intro v hv
  apply h.1 v
  rw [← mem_toFinset, ← base_support_eq b s h.2.1]
  exact mem_toFinset.mpr hv

theorem word_periodic_bag (b : ℕ) (w : List ℕ) (h : OMA.S_oeis_a267502.WordPeriodic b w) :
    BagPeriodic b (w : Multiset ℕ) := by
  refine ⟨by simpa using h.1, h.2.1.map (g := fun w : List ℕ => (w : Multiset ℕ))
    (wordNext_bag b), ?_⟩
  intro hf
  have he : OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b w) = OMA.S_oeis_a267502.wordNext b w := by
    change OMA.S_oeis_a267502.encode b (OMA.S_oeis_a267502.wordNext b w : Multiset ℕ) = OMA.S_oeis_a267502.encode b (w : Multiset ℕ)
    rw [wordNext_bag, hf]
  have he3 : OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b w)) = w := h.2.1
  rw [he, he] at he3
  exact h.2.2 he3

theorem encode_periodic (b : ℕ) (s : Multiset ℕ) (h : BagPeriodic b s) :
    OMA.S_oeis_a267502.WordPeriodic b (OMA.S_oeis_a267502.encode b s) := by
  refine ⟨?_, h.2.1.map (g := OMA.S_oeis_a267502.encode b) ?_, ?_⟩
  · intro v hv
    have hm : v ∈ (OMA.S_oeis_a267502.encode b s : Multiset ℕ) := by simpa using hv
    rw [encode_bag] at hm
    exact h.step.1 v hm
  · intro t
    change OMA.S_oeis_a267502.encode b (baseNext b t) = OMA.S_oeis_a267502.encode b (OMA.S_oeis_a267502.encode b t : Multiset ℕ)
    rw [encode_bag]
  · intro he
    have hf := congrArg (fun w : List ℕ => (w : Multiset ℕ)) he
    rw [wordNext_bag, encode_bag] at hf
    exact h.step.2.2 hf

def wordCandidates (b : ℕ) : Finset (List ℕ) := (candidates b).image (OMA.S_oeis_a267502.encode b)

theorem mem_wordCandidates (b : ℕ) (w : List ℕ) (hb : 5 ≤ b) :
    w ∈ wordCandidates b ↔ OMA.S_oeis_a267502.WordPeriodic b w := by
  constructor
  · intro hw
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    exact encode_periodic b s ((mem_candidates b s hb).mp hs)
  · intro hw
    have hs := (word_periodic_bag b w hw).step.step
    apply Finset.mem_image.mpr
    refine ⟨baseNext b (baseNext b (w : Multiset ℕ)), (mem_candidates b _ hb).mpr hs, ?_⟩
    have he : OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b w)) = w := hw.2.1
    simpa only [OMA.S_oeis_a267502.wordNext, encode_bag] using he

theorem encode_injective_on_candidates (b : ℕ) (hb : 5 ≤ b) :
    Set.InjOn (OMA.S_oeis_a267502.encode b) (candidates b) := by
  intro s hs t ht he
  have hs3 := ((mem_candidates b s hb).mp hs).2.1
  have ht3 := ((mem_candidates b t hb).mp ht).2.1
  apply hs3.eq_of_apply_eq_same ht3 (by decide)
  simpa only [encode_bag] using congrArg (fun w : List ℕ => (w : Multiset ℕ)) he

theorem wordCandidates_card (b : ℕ) (hb : 5 ≤ b) :
    (wordCandidates b).card = 3 * (b-5).choose 2 := by
  rw [wordCandidates, Finset.card_image_of_injOn (encode_injective_on_candidates b hb),
    candidates_card b hb]

theorem word_periodic_count (b : ℕ) (hb : 5 ≤ b) :
    {w : List ℕ | OMA.S_oeis_a267502.WordPeriodic b w}.Finite ∧
      {w : List ℕ | OMA.S_oeis_a267502.WordPeriodic b w}.ncard = 3 * (b-5).choose 2 := by
  have he : {w : List ℕ | OMA.S_oeis_a267502.WordPeriodic b w} = (wordCandidates b : Set (List ℕ)) := by
    ext w
    exact (mem_wordCandidates b w hb).symm
  rw [he]
  exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, wordCandidates_card b hb]⟩

theorem encode_head_nonzero (b : ℕ) (s : Multiset ℕ) (hs : s ≠ 0) :
    (OMA.S_oeis_a267502.encode b s).headD 0 ≠ 0 := by
  have hsort : (s.toFinset.sort (· ≤ ·) : Multiset ℕ) = s.dedup := Finset.sort_eq _ _
  unfold OMA.S_oeis_a267502.encode
  generalize he : s.toFinset.sort (· ≤ ·) = l at hsort ⊢
  cases l with
  | nil =>
    have hz : s = 0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro v hv
      have hm : v ∈ s.dedup := mem_dedup.mpr hv
      rw [← hsort] at hm
      simpa using hm
    exact (hs hz).elim
  | cons d l =>
    have hd : d ∈ s := by
      rw [← mem_dedup, ← hsort]
      simp
    have hc : s.count d ≠ 0 := by exact Nat.ne_of_gt (count_pos.mpr hd)
    have hn : Nat.digits b (s.count d) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hc
    have hlast := Nat.getLast_digit_ne_zero b hc
    simpa [List.flatMap_cons, List.headD_eq_head?_getD, List.head?_reverse,
      List.getLast?_eq_some_getLast hn] using hlast

theorem word_periodic_normalized (b : ℕ) (w : List ℕ) (h : OMA.S_oeis_a267502.WordPeriodic b w) :
    w.headD 0 ≠ 0 := by
  have hp := (word_periodic_bag b w h).step.step
  have hn : baseNext b (baseNext b (w : Multiset ℕ)) ≠ 0 := by
    intro he
    have hf := hp.2.2
    rw [he] at hf
    exact hf (by simp [baseNext, freq, digitBag])
  have he : OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b (OMA.S_oeis_a267502.wordNext b w)) = w := h.2.1
  have he' : OMA.S_oeis_a267502.encode b (baseNext b (baseNext b (w : Multiset ℕ))) = w := by
    simpa only [OMA.S_oeis_a267502.wordNext, encode_bag] using he
  rw [← he']
  exact encode_head_nonzero b _ hn

theorem complete_solution : ∀ b : ℕ, 5 ≤ b →
    (OMA.S_oeis_a267502.numeralPoints b).Finite ∧ (OMA.S_oeis_a267502.numeralPoints b).ncard = 3 * (b-5).choose 2 := by
  intro b hb
  have he : OMA.S_oeis_a267502.numeralPoints b = {w : List ℕ | OMA.S_oeis_a267502.WordPeriodic b w} := by
    ext w
    exact ⟨fun h => h.2, fun h => ⟨word_periodic_normalized b w h, h⟩⟩
  rw [he]
  exact word_periodic_count b hb

end OMA.P_oeis_a267502

theorem OMA.solution : type_of% @OMA.S_oeis_a267502.main :=
  OMA.P_oeis_a267502.complete_solution

/-
Original source license, reproduced verbatim:
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
