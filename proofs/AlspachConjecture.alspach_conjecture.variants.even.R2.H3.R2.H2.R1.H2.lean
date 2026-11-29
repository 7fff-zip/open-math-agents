import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H2_R1

/-! # Alspach ancestor lists and local cycle transfers -/

namespace OMA.AlspachTransfer

open SimpleGraph AlspachConjecture Multiset

abbrev Realizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

abbrev Bounded (n : ℕ) (m : Multiset ℕ) : Prop := ∀ x ∈ m, 3 ≤ x ∧ x ≤ n

abbrev Ancestor (n : ℕ) (m : Multiset ℕ) : Prop :=
  (m.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
  (3 ≤ m.count 5 → 2 * m.count 4 + 6 ≤ n) ∧
  (2 ≤ m.count 5 → 3 * m.count 3 + 10 ≤ n) ∧
  (1 ≤ m.count 4 → 1 ≤ m.count 5 → 3 * m.count 3 + 9 ≤ n) ∧
  (1 ≤ m.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → m.count x = 0) ∧
  (1 ≤ m.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → m.count x = 0)

abbrev OddTarget : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n →
    (∀ a : Multiset ℕ, Bounded n a → a.sum = n.choose 2 → Ancestor n a → Realizes n a) →
    ∀ m : Multiset ℕ, Bounded n m → m.sum = n.choose 2 → Realizes n m

/-- The first argument is the requested list. The second is a list to solve first. -/
inductive Move (n : ℕ) (r : Multiset ℕ) : Multiset ℕ → Multiset ℕ → Prop
  | equalise (a b : ℕ) (ha : 3 ≤ a) (hab : a + 1 ≤ b) (hb : b < n)
      (overlap : n + 2 ≤ a + 1 + b) :
      Move n r ((a + 1) ::ₘ b ::ₘ r) (a ::ₘ (b + 1) ::ₘ r)
  | joinCycles (a b : ℕ) (ha : 3 ≤ a) (hab : 3 + a ≤ b) (hb : b < n)
      (room : 3 + a + b ≤ n + 1) :
      Move n r ((3 + a) ::ₘ b ::ₘ r) (3 ::ₘ a ::ₘ b ::ₘ r)
  | fiveLong (b : ℕ) (hb : b + 4 = n) :
      Move n r (5 ::ₘ b ::ₘ r) (4 ::ₘ (b + 1) ::ₘ r)
  | threeFives (crowded : n < 2 * r.count 4 + 6) :
      Move n r (5 ::ₘ 5 ::ₘ 5 ::ₘ r) (4 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ r)
  | twoFives (crowded : n < 3 * r.count 3 + 10) :
      Move n r (5 ::ₘ 5 ::ₘ r) (4 ::ₘ 3 ::ₘ 3 ::ₘ r)
  | fourFive (crowded : n < 3 * r.count 3 + 9) :
      Move n r (4 ::ₘ 5 ::ₘ r) (3 ::ₘ 3 ::ₘ 3 ::ₘ r)

private theorem two_filtered {p : ℕ → Prop} [DecidablePred p] {m : Multiset ℕ}
    (h : 1 < (m.filter p).card) :
    ∃ x y r, p x ∧ p y ∧ x ≤ y ∧ m = x ::ₘ y ::ₘ r := by
  obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < (m.filter p).card)
  obtain ⟨hx, px⟩ := mem_filter.mp hx
  obtain ⟨s, rfl⟩ := exists_cons_of_mem hx
  simp [px] at h
  obtain ⟨y, hy⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < (s.filter p).card)
  obtain ⟨hy, py⟩ := mem_filter.mp hy
  obtain ⟨r, rfl⟩ := exists_cons_of_mem hy
  rcases le_total x y with hxy | hyx
  · exact ⟨x, y, r, px, py, hxy, rfl⟩
  · exact ⟨y, x, r, py, px, hyx, cons_swap ..⟩

private theorem peel {m : Multiset ℕ} {x : ℕ} (h : 0 < m.count x) :
    ∃ r, m = x ::ₘ r := exists_cons_of_mem (count_pos.mp h)

private theorem nearMove {n k x : ℕ} {m : Multiset ℕ} (hn : 15 ≤ n)
    (hk : 0 < m.count k) (hx : 0 < m.count x) (hxn : x < n)
    (h : (k = 4 ∧ n ≤ x + 2) ∨ (k = 5 ∧ n ≤ x + 4)) :
    ∃ r m', Move n r m m' := by
  have hne : x ≠ k := by rcases h with h | h <;> omega
  obtain ⟨s, rfl⟩ := peel hk
  simp [hne] at hx
  obtain ⟨r, rfl⟩ := peel hx
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨_, _, .equalise 3 x (by decide) (by omega) hxn (by omega)⟩
  · by_cases heq : x + 4 = n
    · exact ⟨_, _, .fiveLong x heq⟩
    · exact ⟨_, _, .equalise 4 x (by decide) (by omega) hxn (by omega)⟩

theorem ancestor_or_move {n : ℕ} (hn : 15 ≤ n) (m : Multiset ℕ) :
    Ancestor n m ∨ ∃ r m', Move n r m m' := by
  classical
  by_cases ha : Ancestor n m
  · exact Or.inl ha
  right
  unfold Ancestor at ha
  push +distrib Not at ha
  rcases ha with h | ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, hd, h⟩ | ⟨hc, x, h, hxn, hx⟩ | ⟨hc, x, h, hxn, hx⟩
  · obtain ⟨x, y, r, ⟨hx, _⟩, ⟨_, hy⟩, hxy, rfl⟩ := two_filtered h
    by_cases hl : n + 2 ≤ x + y
    · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
      exact ⟨_, _, .equalise a y (by omega) hxy hy hl⟩
    · obtain ⟨a, rfl⟩ : ∃ a, x = 3 + a := ⟨x - 3, by omega⟩
      exact ⟨_, _, .joinCycles a y (by omega) hxy hy (by omega)⟩
  · obtain ⟨s, rfl⟩ := peel (by omega : 0 < m.count 5)
    simp at hc h
    obtain ⟨t, rfl⟩ := peel (by omega : 0 < s.count 5)
    simp at hc h
    obtain ⟨r, rfl⟩ := peel (by omega : 0 < t.count 5)
    exact ⟨_, _, .threeFives (by simpa using h)⟩
  · obtain ⟨s, rfl⟩ := peel (by omega : 0 < m.count 5)
    simp at hc h
    obtain ⟨r, rfl⟩ := peel (by omega : 0 < s.count 5)
    exact ⟨_, _, .twoFives (by simpa using h)⟩
  · obtain ⟨s, rfl⟩ := peel hc
    simp at hd h
    obtain ⟨r, rfl⟩ := peel hd
    exact ⟨_, _, .fourFive (by simpa using h)⟩
  · exact nearMove hn hc (by omega) hxn (Or.inl ⟨rfl, h⟩)
  · exact nearMove hn hc (by omega) hxn (Or.inr ⟨rfl, h⟩)

private abbrev RankLt := Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)

/-- On a fixed total, the first coordinate decreases whenever a length splits.
At fixed cardinality, spreading two lengths decreases the second coordinate. -/
private def rank (n : ℕ) (m : Multiset ℕ) : ℕ × ℕ :=
  ((m.map (fun x => x - 1)).sum, (m.map (fun x => x * (n - x))).sum)

private theorem spread {a b n : ℕ} (hab : a < b) (hb : b < n) :
    a * (n - a) + (b + 1) * (n - (b + 1)) <
      (a + 1) * (n - (a + 1)) + b * (n - b) := by
  have h₁ : n - a = n - (a + 1) + 1 := by omega
  have h₂ : n - b = n - (b + 1) + 1 := by omega
  have h₃ : n - (a + 1) + a = n - (b + 1) + b := by omega
  rw [h₁, h₂]
  nlinarith

private theorem rank_spread {a b n : ℕ} (r : Multiset ℕ)
    (ha : 1 ≤ a) (hab : a < b) (hb : b < n) :
    RankLt (rank n (a ::ₘ (b + 1) ::ₘ r)) (rank n ((a + 1) ::ₘ b ::ₘ r)) := by
  simp only [rank, Multiset.map_cons, sum_cons, Nat.add_sub_cancel]
  have he : a - 1 + (b + (r.map (fun x => x - 1)).sum) =
      a + (b - 1 + (r.map (fun x => x - 1)).sum) := by omega
  rw [he]
  apply Prod.Lex.right
  have := spread hab hb
  omega

theorem Move.decreases {n : ℕ} {r m m' : Multiset ℕ} (hn : 15 ≤ n)
    (h : Move n r m m') : RankLt (rank n m') (rank n m) := by
  cases h with
  | equalise a b ha hab hb _ => exact rank_spread r (by omega) (by omega) hb
  | fiveLong b hb => exact rank_spread (a := 4) r (by decide) (by omega) (by omega)
  | _ =>
    apply Prod.Lex.left
    simp
    omega

theorem Move.preserves {n : ℕ} {r m m' : Multiset ℕ} (hn : 15 ≤ n)
    (h : Move n r m m') (hb : Bounded n m) : Bounded n m' ∧ m'.sum = m.sum := by
  cases h <;> simp [Bounded] at * <;> grind

/-- The outstanding graph statements require constructing a decomposition after
a specified local replacement of cycle lengths. -/
def GraphTransfers : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ r m m', Move n r m m' →
    Realizes n m' → Realizes n m

theorem h2_of_transfers (transfer : GraphTransfers) :
    OMA.AlspachTransfer.OddTarget := by
  intro n hodd hn ancestors
  have solve (m : Multiset ℕ) (hb : Bounded n m) (hs : m.sum = n.choose 2) :
      Realizes n m := by
    induction m using (InvImage.wf (rank n)
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf).induction with
    | h m ih =>
      obtain ha | ⟨r, m', h⟩ := ancestor_or_move hn m
      · exact ancestors m hb hs ha
      · obtain ⟨hb', hs'⟩ := h.preserves hn hb
        exact transfer n hodd hn r m m' h (ih m' (h.decreases hn) hb' (hs'.trans hs))
  exact solve

abbrev KCycle (n : ℕ) := Cycle (completeGraph (Fin n))

def vertices {n : ℕ} (c : KCycle n) : Finset (Fin n) :=
  c.walk.support.tail.toFinset

@[simp] theorem card_vertices {n : ℕ} (c : KCycle n) : (vertices c).card = c.length := by
  rw [vertices, List.toFinset_card_of_nodup c.isCycle.support_nodup,
    List.length_tail, c.walk.length_support, Nat.add_sub_cancel]
  rfl

private theorem overlap_bound {n : ℕ} (a b : KCycle n) :
    a.length + b.length ≤ n + ((vertices a) ∩ (vertices b)).card := by
  have h := Finset.card_union_add_card_inter (vertices a) (vertices b)
  have hu := Finset.card_le_univ (vertices a ∪ vertices b)
  simp only [Fintype.card_fin, card_vertices] at hu h
  omega

def load {n : ℕ} (C : Multiset (KCycle n)) (v : Fin n) : ℕ :=
  (C.map (fun c => if v ∈ vertices c then 1 else 0)).sum

private theorem sum_load {n : ℕ} (C : Multiset (KCycle n)) :
    ∑ v, load C v = (lengths C).sum := by
  induction C using Multiset.induction_on with
  | empty => simp [load, lengths]
  | cons c C ih =>
    have hc : (∑ v : Fin n, if v ∈ vertices c then 1 else 0 : ℕ) = c.length := by
      simp
    simpa only [load, lengths, Multiset.map_cons, sum_cons, Finset.sum_add_distrib, hc] using
      congrArg (c.length + ·) ih

theorem crowded_vertex {n k : ℕ} (C : Multiset (KCycle n))
    (h : n * k < (lengths C).sum) : ∃ v, k < load C v := by
  by_contra! hnone
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun (v : Fin n) _ => hnone v)
  rw [sum_load] at hle
  simp at hle
  omega

def ofLength {n : ℕ} (k : ℕ) (C : Multiset (KCycle n)) := C.filter (fun c => c.length = k)

private theorem length_sum_ofLength {n : ℕ} (k : ℕ) (C : Multiset (KCycle n)) :
    (lengths (ofLength k C)).sum = k * (lengths C).count k := by
  induction C using Multiset.induction_on with
  | empty => simp [ofLength, lengths]
  | cons c C ih =>
    by_cases hc : c.length = k
    · simpa [ofLength, lengths, hc, Nat.mul_add, Nat.add_comm] using
        congrArg (k + ·) ih
    · simpa [ofLength, lengths, hc, Ne.symm hc] using ih

private theorem take_cycle {n k : ℕ} {C : Multiset (KCycle n)} {r : Multiset ℕ}
    (h : lengths C = k ::ₘ r) :
    ∃ c P, C = c ::ₘ P ∧ c.length = k ∧ lengths P = r := by
  classical
  obtain ⟨c, hc, hl, hr⟩ := (map_eq_cons SimpleGraph.Cycle.length C r k).mpr h
  exact ⟨c, C.erase c, (cons_erase hc).symm, hl, hr⟩

private theorem hit_cons {n : ℕ} (k : ℕ) (v : Fin n) (A : KCycle n)
    (P : Multiset (KCycle n)) :
    load (ofLength k (A ::ₘ P)) v =
      (if A.length = k ∧ v ∈ vertices A then 1 else 0) + load (ofLength k P) v := by
  by_cases hl : A.length = k <;> simp [ofLength, load, hl]

private theorem hit_exists {n k : ℕ} (v : Fin n) (C : Multiset (KCycle n))
    (h : 0 < load (ofLength k C) v) : ∃ a ∈ C, a.length = k ∧ v ∈ vertices a := by
  induction C using Multiset.induction_on with
  | empty => simp [ofLength, load] at h
  | cons a P ih =>
    by_cases ha : a.length = k ∧ v ∈ vertices a
    · exact ⟨a, mem_cons_self .., ha⟩
    · rw [hit_cons, if_neg ha, zero_add] at h
      obtain ⟨b, hb, hrest⟩ := ih h
      exact ⟨b, mem_cons_of_mem hb, hrest⟩

private theorem take_hit {n k t : ℕ} {C : Multiset (KCycle n)} {r : Multiset ℕ}
    {v : Fin n} (hl : lengths C = k ::ₘ r) (hv : t + 1 ≤ load (ofLength k C) v) :
    ∃ a P, C = a ::ₘ P ∧ a.length = k ∧ lengths P = r ∧
      v ∈ vertices a ∧ t ≤ load (ofLength k P) v := by
  obtain ⟨a, ha, hak, hav⟩ := hit_exists v C (by omega : 0 < load (ofLength k C) v)
  obtain ⟨P, rfl⟩ := exists_cons_of_mem ha
  have hlen : lengths P = r := by simpa [lengths, hak] using hl
  rw [hit_cons, if_pos ⟨hak, hav⟩] at hv
  exact ⟨a, P, rfl, hak, hlen, hav, by omega⟩

abbrev Decomposes {n : ℕ} := IsCycleDecomposition (completeGraph (Fin n))

/-- Local cycle constructions sufficient for the ancestor-list reduction.
The intersection and common-vertex witnesses are inputs to the constructions. -/
structure CycleTransfers (n : ℕ) : Prop where
  equalise (P : Multiset (KCycle n)) (a b : KCycle n) :
    Decomposes (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (vertices a ∩ vertices b).card →
    Realizes n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  joinCycles (r : Multiset ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Realizes n (3 ::ₘ a ::ₘ b ::ₘ r) → Realizes n ((3 + a) ::ₘ b ::ₘ r)
  flower (P : Multiset (KCycle n)) (a b : KCycle n) :
    Decomposes (a ::ₘ b ::ₘ P) → a.length = 4 → b.length + 3 = n →
    (vertices a ∩ vertices b).card = 1 →
    Realizes n (5 ::ₘ (b.length - 1) ::ₘ lengths P)
  threeFives (P : Multiset (KCycle n)) (a b c d : KCycle n) (v : Fin n) :
    Decomposes (a ::ₘ b ::ₘ c ::ₘ d ::ₘ P) →
    a.length = 4 → b.length = 4 → c.length = 4 → d.length = 3 →
    v ∈ vertices a → v ∈ vertices b → v ∈ vertices c →
    Realizes n (5 ::ₘ 5 ::ₘ 5 ::ₘ lengths P)
  twoFives (P : Multiset (KCycle n)) (a b c : KCycle n) (v : Fin n) :
    Decomposes (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 4 → b.length = 3 → c.length = 3 →
    v ∈ vertices b → (v ∈ vertices a ∨ v ∈ vertices c) →
    Realizes n (5 ::ₘ 5 ::ₘ lengths P)
  fourFive (P : Multiset (KCycle n)) (a b c : KCycle n) (v : Fin n) :
    Decomposes (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 3 → b.length = 3 → c.length = 3 →
    v ∈ vertices a → v ∈ vertices b → Realizes n (4 ::ₘ 5 ::ₘ lengths P)

/-- It suffices to prove the indicated cycle constructions on the actual cycles
picked out of a decomposition. -/
theorem h2_of_cycle_transfers (switches : ∀ n, Odd n → 15 ≤ n → CycleTransfers n) :
    OMA.AlspachTransfer.OddTarget := by
  apply h2_of_transfers
  intro n hodd hn r m m' h src
  have sw := switches n hodd hn
  cases h with
  | equalise a b _ hab _ hover =>
    obtain ⟨C, hd, hl⟩ := src
    obtain ⟨A, S, rfl, hA, hS⟩ := take_cycle hl
    obtain ⟨B, P, rfl, hB, hP⟩ := take_cycle hS
    have hbound := overlap_bound A B
    simpa [hA, hB, hP] using sw.equalise P A B hd (by omega) (by omega)
  | joinCycles a b ha hab hb room => exact sw.joinCycles r a b ha hab hb room src
  | fiveLong b hb =>
    obtain ⟨C, hd, hl⟩ := src
    obtain ⟨A, S, rfl, hA, hS⟩ := take_cycle hl
    obtain ⟨B, P, rfl, hB, hP⟩ := take_cycle hS
    have hbound := overlap_bound A B
    by_cases hint : 2 ≤ (vertices A ∩ vertices B).card
    · simpa [hA, hB, hP] using sw.equalise P A B hd (by omega) hint
    · simpa [hB, hP] using sw.flower P A B hd hA (by omega) (by omega)
  | threeFives crowded =>
    obtain ⟨C, hd, hl⟩ := src
    obtain ⟨v, hv⟩ := crowded_vertex (k := 2) (ofLength 4 C) (by
      rw [length_sum_ofLength, hl]
      simp
      omega)
    obtain ⟨A, S, rfl, hA, hS, va, vS⟩ := take_hit hl hv
    obtain ⟨B, T, rfl, hB, hT, vb, vT⟩ := take_hit hS vS
    obtain ⟨E, U, rfl, hE, hU, ve, _⟩ := take_hit hT vT
    obtain ⟨F, P, rfl, hF, rfl⟩ := take_cycle hU
    exact sw.threeFives P A B E F v hd hA hB hE hF va vb ve
  | twoFives crowded =>
    obtain ⟨C, hd, hl⟩ := src
    obtain ⟨A, P, rfl, hA, hP⟩ := take_cycle hl
    obtain ⟨v, hv⟩ := crowded_vertex (k := 1) (A ::ₘ ofLength 3 P) (by
      rw [show lengths (A ::ₘ ofLength 3 P) = A.length ::ₘ lengths (ofLength 3 P) from
        Multiset.map_cons ..]
      rw [sum_cons, length_sum_ofLength, hA, hP]
      simp
      omega)
    rw [show load (A ::ₘ ofLength 3 P) v = (if v ∈ vertices A then 1 else 0) +
        load (ofLength 3 P) v by simp [load]] at hv
    by_cases va : v ∈ vertices A
    · rw [if_pos va] at hv
      obtain ⟨B, T, rfl, hB, hT, vb, _⟩ := take_hit (t := 0) (v := v) hP (by omega)
      obtain ⟨E, U, rfl, hE, rfl⟩ := take_cycle hT
      exact sw.twoFives U A B E v hd hA hB hE vb (Or.inl va)
    · rw [if_neg va, zero_add] at hv
      obtain ⟨B, T, rfl, hB, hT, vb, vT⟩ := take_hit hP hv
      obtain ⟨E, U, rfl, hE, rfl, ve, _⟩ := take_hit hT vT
      exact sw.twoFives U A B E v hd hA hB hE vb (Or.inr ve)
  | fourFive crowded =>
    obtain ⟨C, hd, hl⟩ := src
    obtain ⟨v, hv⟩ := crowded_vertex (k := 1) (ofLength 3 C) (by
      rw [length_sum_ofLength, hl]
      simp
      omega)
    obtain ⟨A, S, rfl, hA, hS, va, vS⟩ := take_hit hl hv
    obtain ⟨B, T, rfl, hB, hT, vb, _⟩ := take_hit hS vS
    obtain ⟨E, P, rfl, hE, rfl⟩ := take_cycle hT
    exact sw.fourFive P A B E v hd hA hB hE va vb

end OMA.AlspachTransfer

/- # Endpoint labels of paired incidences -/

namespace OMA.AlspachSwitch

/-- Record the two incidences of every switchable pair, including repeats. -/
def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch

/- # The two ends of a switching path

In the auxiliary graph used for a two-vertex switch, each vertex has degree
at most two. Each degree-one vertex pairs with the unique other degree-one
vertex of its component. This file proves that combinatorial step. -/

namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch

/- # Modifying the two arcs of a polygon independently -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

/-- Edges encountered in going from the first endpoint to the last through
the specified interior vertices. The order of traversal is forgotten. -/
def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

/-- Turn a cyclic vertex word into a mathlib cycle, with its length and all
edge multiplicities recorded by the word. -/
theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

/-- Read a cycle at any chosen base vertex. -/
theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

/-- The two arcs between the distinguished vertices may be reversed
independently, even when one arc consists of a single edge. -/
theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end OMA.AlspachSwitch

/- # Which incidences constrain a switch on a single cycle -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

/-- Number of edges from an external label to the two poles. -/
def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

private theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

private theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

/-- All edges whose two endpoints are interior to an arc. -/
private def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
private theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

/-- A map of undirected edges implementing the prescribed pole exchange at
each selected external vertex. -/
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

/-- An arc supplies one pair, unless it is the direct edge between poles. -/
theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

/-- A certificate for one cycle records exactly its two-pole incidences
and the edge maps that preserve this cycle's length. -/
def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch

/- # Switching paired incidences of a cycle packing -/

namespace OMA.AlspachSwitch

open SimpleGraph

/-- Each switchable pair has two distinct incidences. Their external vertex labels
may coincide, and different pairs may have the same labels. Keeping the
incidences as vertices represents both possibilities in a simple graph. -/
private def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

/-- A union of entire switchable pairs meets exactly two vertices of
multiplicity one, one of which can be prescribed. -/
theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)



open Multiset

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

private theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered]⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP'⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP']⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

private theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

/-- The packing switch. At an external vertex, incidence one means that exactly
one of its two edges to the poles belongs to the packing. The new packing
exchanges those two edges at the prescribed vertex and at one other such vertex. -/
theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

/-- Among more prescribed origins than forbidden partners, one switch avoids
all forbidden partners. Two selections ending at the same forbidden partner
can be combined by taking their symmetric difference. -/
theorem packing_switch_avoiding [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x (covered P) = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  classical
  obtain ⟨ps,hc,hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans (odd x x.property)))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {x.val,z}) := by
    obtain ⟨P',lP,eP⟩ := hp S _ (edgeSwap_rule ..) c
    refine ⟨P',lP,eP.trans (equal_swap_image _ pack _ _ ?_)⟩
    intro t ht
    simpa using h t ((hc t).trans ht)
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(hc _).symm.trans (hm x),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end OMA.AlspachSwitch

/- # Removing cycles, switching the leave, and restoring a decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

private theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

private theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

/-- Perform a switch directly on the leave, described by an edge multiset. -/
theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨z, hz, h1, P', _, hl, hp⟩ := packing_switch hne P pack w ((diff w).mp hw)
  exact ⟨z, hz, (diff z).mpr h1, P', hl, by rw [hp, ← Multiset.map_add, full, full_swap]⟩

theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x E = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨w,hw,z,hz,ne,hi,Q,lQ,hQ⟩ := packing_switch_avoiding hne P pack O F cut sep
    (fun x hx => (diff x).mp (odd x hx))
  exact ⟨w,hw,z,hz,ne,(diff z).mpr hi,Q,lQ,by rw [hQ,← Multiset.map_add,full,full_swap]⟩

end OMA.AlspachSwitch

/- # Removing cycles, switching the leave, and restoring a decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem decomposes_iff_covered (P : Family V) :
    IsCycleDecomposition (completeGraph V) P ↔ covered P = allEdges V := by
  classical
  have cnt (e : Sym2 V) (Q : Family V) :
      (covered Q).count e = (Q.filter fun c => e ∈ c.edges).card := by
    induction Q using Multiset.induction_on with
    | empty => simp [covered]
    | cons C Q ih =>
      rw [show covered (C ::ₘ Q) = (C.edges : Multiset (Sym2 V)) + covered Q by simp [covered]]
      rw [count_add, ih]
      by_cases h : e ∈ C.edges
      · have nd : (C.edges : Multiset (Sym2 V)).Nodup := C.isCycle.isTrail.edges_nodup
        rw [nodup_iff_count_eq_one.mp nd e h]
        simp [h, Nat.add_comm]
      · simp [h]
  constructor
  · intro hd
    apply Multiset.ext.mpr
    intro e
    by_cases he : e ∈ (completeGraph V).edgeFinset
    · rw [cnt, hd e he]
      exact (nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup e he).symm
    · have hnone (c : Cycle (completeGraph V)) : e ∉ c.edges :=
        fun h => he (mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet h))
      rw [count_eq_zero_of_notMem (show e ∉ allEdges V from he), cnt]
      simp [hnone]
  · intro eq e he
    rw [← cnt, eq]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup e he

end OMA.AlspachSwitch

/- # A one-switch construction for the four-cycle flower

The two cycles have words 0123 and 04567 followed by an arbitrary return
path from 7 to 0. Poles 2 and 6 are outside that return path. This finite
certificate checks the edges on the named vertices for every possible partner.
-/

namespace OMA.AlspachSwitch

open Multiset

/-- A decidable version of the switch on explicit pairs, used by the kernel
to check a finite configuration. -/
def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

abbrev flowerCore : Multiset (Sym2 (Fin 8)) :=
  route 0 [1,2,3] 0 + route 0 [4,5,6] 7

theorem flower_partners : ∀ t : Fin 8,
    t ≠ 2 ∧ t ≠ 6 ∧ flowerCore.count s(2,t) + flowerCore.count s(6,t) = 1 ↔
      t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide

theorem flower_switch_three :
    flowerCore.map (pairSwitch 2 6 1 3) = route 0 [1,6,5,4] 0 + route 0 [3,6] 7 := by decide

theorem flower_switch_five :
    flowerCore.map (pairSwitch 2 6 1 5) = route 0 [3,2,5,4] 0 + route 0 [1,6] 7 := by decide

theorem flower_switch_seven :
    flowerCore.map (pairSwitch 2 6 1 7) = route 0 [1,6,5,4] 0 + route 0 [3,2] 7 := by decide

end OMA.AlspachSwitch

/- # Switching on a finite labelled part of a leave -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs, Outside u v t) :
    (∀ x, incidence u v x (route a xs b) = 0) ∧
      ∀ S : Set V, (route a xs b).map (edgeSwap u v S) = route a xs b := by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      incidence u v x {s(i,j)} = 0 := by
    simp [incidence, Outside, count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb, fun S => by simp [route, (edgeSwap_rule u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc := hx c (by simp)
    obtain ⟨h₁, h₂⟩ := ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_, fun S => ?_⟩
    · rw [route, ← singleton_add, incidence_add, one _ _ ha hc, h₁, zero_add]
    · rw [route, map_cons, (edgeSwap_rule u v S).fixed _ _ (Or.inl ⟨ha,hc⟩), h₂]

/-- Switch a finite core. The untouched remainder has no incidence at either
pole. Hence every possible partner lies in the embedded copy. -/
theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', hl, hf⟩ := switch_leave (fun e => hne (f.injective e)) P _ full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end OMA.AlspachSwitch

/- # Lengthening a four-cycle by one in a two-cycle flower -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

theorem flower_words {n : ℕ} (f : Fin 8 ↪ Fin n) (T : List (Fin n))
    (nd : T.Nodup) (fresh : ∀ i, f i ∉ T) (P : Family (Fin n))
    (full : covered P + (flowerCore.map (Sym2.map f) + route (f 7) T (f 0)) = allEdges (Fin n)) :
    ∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = 5 ::ₘ (T.length + 4) ::ₘ P.map SimpleGraph.Cycle.length := by
  have oth (i : Fin 8) (h₁ : i ≠ 2) (h₂ : i ≠ 6) : Outside (f 2) (f 6) (f i) :=
    ⟨fun e => h₁ (f.injective e), fun e => h₂ (f.injective e)⟩
  have ot (t : Fin n) (h : t ∈ T) : Outside (f 2) (f 6) t :=
    ⟨fun e => fresh 2 (e ▸ h), fun e => fresh 6 (e ▸ h)⟩
  obtain ⟨clear,fixed⟩ := route_avoids_poles T (oth 7 (by decide) (by decide))
    (oth 0 (by decide) (by decide)) ot
  obtain ⟨z, hz, one, Q, lQ, hQ⟩ := embedded_switch f 2 6 1 (by decide) flowerCore
    (by decide) _ clear fixed P full
  have out : Outside 2 6 z := by
    by_contra h
    simp [incidence, h] at one
  have partners := (flower_partners z).mp ⟨out.1, out.2, by simpa [incidence,out] using one⟩
  have finish (A B : List (Fin 8)) (nA : (0 :: A).Nodup) (nB : (0 :: (B ++ [7])).Nodup)
      (lA : A.length = 4) (lB : B.length = 2)
      (eq : flowerCore.map (pairSwitch 2 6 1 z) = route 0 A 0 + route 0 B 7) :
      ∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = 5 ::ₘ (T.length + 4) ::ₘ P.map SimpleGraph.Cycle.length := by
    obtain ⟨C, hc, ec⟩ := realize_polygon (f 0) (A.map f)
      ((List.nodup_map_iff f.injective).mpr nA) (by simp [lA])
    have hnd : ((0 :: (B ++ [7])).map f ++ T).Nodup := by
      rw [List.nodup_append]
      exact ⟨(List.nodup_map_iff f.injective).mpr nB, nd,
        fun t ht _ he hEq => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact fresh i (hEq ▸ he)⟩
    obtain ⟨C', hc', ec'⟩ := realize_polygon (f 0) (B.map f ++ f 7 :: T)
      (by simpa using hnd) (by simp [lB])
    refine ⟨C ::ₘ C' ::ₘ Q, ?_, ?_⟩
    · rw [eq, Multiset.map_add, map_route, map_route] at hQ
      simp only [covered, cons_bind] at hQ ⊢
      rw [ec, ec', route_split]
      convert hQ using 1
      ac_rfl
    · have h₁ : C.length = 5 := by simpa [lA] using hc
      have h₂ : C'.length = T.length + 4 := by simp [lB] at hc'; omega
      simp [h₁,h₂,lQ]
  rcases partners with e | rfl | rfl | rfl
  · contradiction
  · exact finish [1,6,5,4] [3,6] (by decide) (by decide) rfl rfl flower_switch_three
  · exact finish [3,2,5,4] [1,6] (by decide) (by decide) rfl rfl flower_switch_five
  · exact finish [1,6,5,4] [3,2] (by decide) (by decide) rfl rfl flower_switch_seven

end OMA.AlspachSwitch

/- # Exposing the two polygon words of a flower at their common vertex -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

theorem flower_support {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (C D : SimpleGraph.Cycle (completeGraph (Fin n))) (u : Fin n)
    (all : covered (C ::ₘ D ::ₘ P) = allEdges (Fin n))
    (hC : C.length = 4) (hD : D.length + 3 = n)
    (hc : u ∈ C.walk.support) (hd : u ∈ D.walk.support)
    (only : ∀ t, t ∈ C.walk.support → t ∈ D.walk.support → t = u) :
    ∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = 5 ::ₘ (D.length - 1) ::ₘ P.map SimpleGraph.Cycle.length := by
  obtain ⟨A, ndA, _, lA, eA, mA⟩ := read_polygon C u hc
  obtain ⟨B, ndB, _, lB, eB, mB⟩ := read_polygon D u hd
  have disj : ∀ t ∈ u :: A, t ∉ B := by
    intro t ht h
    have e := only t ((mA t).mp ht) ((mB t).mp (List.mem_cons_of_mem _ h))
    exact (List.nodup_cons.mp ndB).1 (e ▸ h)
  have ndAll : ((u :: A) ++ B).Nodup := by
    rw [List.nodup_append]
    exact ⟨ndA, (List.nodup_cons.mp ndB).2, fun _ ht _ h e => disj _ ht (e ▸ h)⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, A = [a,b,c] :=
    ⟨_, _, _, List.eq_getElem_of_length_eq_three A (by omega)⟩
  obtain ⟨d,e,k,g,T,rfl⟩ : ∃ d e k g T, B = d :: e :: k :: g :: T := by
    have minB : 4 ≤ B.length := by omega
    cases B with
    | nil => simp at minB
    | cons d B =>
      cases B with
      | nil => simp at minB
      | cons e B =>
        cases B with
        | nil => simp at minB
        | cons k B =>
          cases B with
          | nil => simp at minB
          | cons g T => exact ⟨d,e,k,g,T,rfl⟩
  let names := [u,a,b,c,d,e,k,g]
  change (names ++ T).Nodup at ndAll
  have nds := List.nodup_append.mp ndAll
  let f : Fin 8 ↪ Fin n := ⟨names.get, List.nodup_iff_injective_get.mp nds.1⟩
  have fresh (i : Fin 8) : f i ∉ T := fun h =>
    nds.2.2 _ (List.get_mem names i) _ h rfl
  simp only [covered, cons_bind] at all
  change (C.edges : Multiset _) + ((D.edges : Multiset _) + covered P) = _ at all
  rw [eA,eB, show route u (d :: e :: k :: g :: T) u =
    route u [d,e,k] g + route g T u from route_split u g u [d,e,k] T] at all
  obtain ⟨Q,hQ,lQ⟩ := flower_words f T nds.2.1 fresh P (by
    unfold flowerCore
    rw [Multiset.map_add, map_route, map_route]
    change covered P + ((route u [a,b,c] u + route u [d,e,k] g) + route g T u) = _
    convert all using 1
    ac_rfl)
  have lb : D.length - 1 = T.length + 4 := by simp at lB; omega
  exact ⟨Q, hQ, by simpa only [lb] using lQ⟩

end OMA.AlspachSwitch

/- # Lengthening a four-cycle by one in a two-cycle flower -/

namespace OMA.AlspachSwitch

open SimpleGraph AlspachConjecture Multiset AlspachTransfer

private theorem mem_vertices_iff {n : ℕ} (C : KCycle n) (t : Fin n) :
    t ∈ vertices C ↔ t ∈ C.walk.support := by
  simp only [vertices, List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← C.walk.cons_tail_support, List.mem_cons] at h
    rcases h with rfl | h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h

/-- Field `CycleTransfers.flower` for all orders at least fifteen. -/
theorem flower_transfer {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n)) (C D : KCycle n)
    (dec : Decomposes (C ::ₘ D ::ₘ P)) (hC : C.length = 4) (hD : D.length + 3 = n)
    (inter : (vertices C ∩ vertices D).card = 1) :
    Realizes n (5 ::ₘ (D.length - 1) ::ₘ lengths P) := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp inter
  have only (x : Fin n) : (x ∈ vertices C ∧ x ∈ vertices D) ↔ x = u := by
    rw [← Finset.mem_inter, hu, Finset.mem_singleton]
  obtain ⟨hc, hd⟩ := (only u).mpr rfl
  obtain ⟨Q, hQ, hl⟩ := flower_support hn P C D u ((decomposes_iff_covered _).mp dec)
    hC hD ((mem_vertices_iff C u).mp hc) ((mem_vertices_iff D u).mp hd)
    (fun t h₁ h₂ => (only t).mp ⟨(mem_vertices_iff C t).mpr h₁, (mem_vertices_iff D t).mpr h₂⟩)
  exact ⟨Q, (decomposes_iff_covered _).mpr hQ, hl⟩

end OMA.AlspachSwitch

/- # Extending a partial labelling to a fixed-size copy -/

namespace OMA.AlspachSwitch

/-- Extend a prescribed initial word to a labelled copy containing `S`. -/
theorem embed_front {n k : ℕ} (front : List (Fin n)) (nodup : front.Nodup)
    (S : Finset (Fin n)) (sub : front.toFinset ⊆ S) (small : S.card ≤ k) (kn : k ≤ n) :
    ∃ f : Fin k ↪ Fin n, (∀ (i : ℕ) (hi : i < front.length),
      ∃ h : i < k, f ⟨i,h⟩ = front[i]) ∧ ∀ x ∈ S, x ∈ Set.range f := by
  classical
  obtain ⟨U, hSU, _, hk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using kn)
  let rem := U \ front.toFinset
  let names := front ++ rem.toList
  have subU : front.toFinset ⊆ U := sub.trans hSU
  have nr : names.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup, rem.nodup_toList, ?_⟩
    intro x hx y hy e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : names.length = k := by
    simp only [names, List.length_append, Finset.length_toList, rem,
      Finset.card_sdiff_of_subset subU, List.toFinset_card_of_nodup nodup, hk]
    have hle := Finset.card_le_card subU
    rw [List.toFinset_card_of_nodup nodup, hk] at hle
    omega
  let f : Fin k ↪ Fin n :=
    ⟨fun i => names.get (i.cast len.symm), fun i j h => Fin.ext (congrArg (fun t : Fin names.length => t.val) (nr.injective_get h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    have hi' : i < k := by rw [← len]; exact Nat.lt_of_lt_of_le hi (by simp [names])
    exact ⟨hi', by simp [f,names, List.getElem_append_left hi]⟩
  · intro x hx
    have mem : x ∈ names := by
      by_cases h : x ∈ front
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hSU hx, by simpa using h⟩))
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, by omega⟩, e⟩

end OMA.AlspachSwitch

/- # Kernel-checkable switch strategies for small leaves -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

structure Word (V : Type*) where
  first : V
  rest : List V
deriving DecidableEq

def Word.edges {V : Type*} (p : Word V) := route p.first p.rest p.first

def Word.valid {V : Type*} [DecidableEq V] (p : Word V) : Bool :=
  decide ((p.first :: p.rest).Nodup ∧ 2 ≤ p.rest.length)

def wordEdges {V : Type*} (ps : List (Word V)) : Multiset (Sym2 V) := (ps.map Word.edges).sum

def wordLengths {V : Type*} (ps : List (Word V)) : Multiset ℕ :=
  (ps.map (fun p => p.rest.length + 1) : List ℕ)

private theorem realize_words {k n : ℕ} (f : Fin k ↪ Fin n) (ps : List (Word (Fin k)))
    (ok : ps.all Word.valid = true) :
    ∃ C : Family (Fin n), C.map SimpleGraph.Cycle.length = wordLengths ps ∧
      covered C = (wordEdges ps).map (Sym2.map f) := by
  induction ps with
  | nil => exact ⟨0, rfl, by simp [covered, wordEdges]⟩
  | cons p ps ih =>
    obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,sz⟩ := of_decide_eq_true hp
    obtain ⟨C, hc, ec⟩ := ih hs
    obtain ⟨c, hl, he⟩ := realize_polygon (f p.first) (p.rest.map f)
      ((List.nodup_map_iff f.injective).mpr nd) (by simpa using sz)
    refine ⟨c ::ₘ C, ?_, ?_⟩
    · simp [wordLengths, hc, hl]
    · simp only [covered, cons_bind] at ec ⊢
      rw [ec, he]
      simp [wordEdges, Word.edges, map_route]

inductive Strategy (k : ℕ)
  | finish (ps : List (Word (Fin k)))
  | switch (u v w : Fin k) (next : Fin k → Strategy k)

def Strategy.check {k : ℕ} (M : Multiset ℕ) (E : Multiset (Sym2 (Fin k))) :
    Strategy k → Bool
  | .finish ps => ps.all Word.valid && decide (wordLengths ps = M ∧ wordEdges ps = E)
  | .switch u v w next =>
    decide (u ≠ v ∧ incidence u v w E = 1) &&
      decide (∀ z : Fin k, z ≠ w → incidence u v z E = 1 →
        (next z).check M (E.map (pairSwitch u v w z)) = true)

theorem Strategy.sound {k n : ℕ} (f : Fin k ↪ Fin n) (M : Multiset ℕ)
    (E : Multiset (Sym2 (Fin k))) (s : Strategy k) (ok : s.check M E = true)
    (P : Family (Fin n)) (full : covered P + E.map (Sym2.map f) = allEdges (Fin n)) :
    ∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = M + P.map SimpleGraph.Cycle.length := by
  induction s generalizing P E with
  | finish ps =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨C, hc, ec⟩ := realize_words f ps ok.1
    refine ⟨C + P, ?_, ?_⟩
    · rw [show covered (C + P) = covered C + covered P by simp [covered], ec, ok.2.2, add_comm, full]
    · simp only [Multiset.map_add]
      rw [hc, ok.2.1]
  | switch u v w next ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨z, hz, hi, Q, hl, hQ⟩ := embedded_switch f u v w ok.1.1 E ok.1.2 0
      (by simp [incidence]) (by simp) P (by simpa using full)
    have hbranch := ok.2 z hz hi
    simpa [hl] using ih z _ hbranch Q (by simpa using hQ)

end OMA.AlspachSwitch

/- # Three triangular holes, two meeting, can be filled by lengths four and five -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

def triangleEdges {V : Type*} (a b c : V) := route a [b,c] a

def fourFiveEdges (a b c : Fin 8) :=
  triangleEdges 0 1 2 + triangleEdges 0 3 4 + triangleEdges a b c

private theorem triangle_at {n : ℕ} (C : SimpleGraph.Cycle (completeGraph (Fin n))) (u : Fin n)
    (hu : u ∈ C.walk.support) (hc : C.length = 3) :
    ∃ a b, [u,a,b].Nodup ∧ (C.edges : Multiset (Sym2 (Fin n))) = triangleEdges u a b := by
  obtain ⟨L, nd, _, hs, e, _⟩ := read_polygon C u hu
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_, List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,nd,e⟩

private theorem sort_triangle (i j k : Fin 8) (nd : [i,j,k].Nodup) :
    ∃ a b c, a < b ∧ b < c ∧ triangleEdges i j k = triangleEdges a b c := by
  have rev (x y z : Fin 8) : triangleEdges x y z = triangleEdges x z y := by
    simpa [triangleEdges] using (route_reverse x x [y,z]).symm
  have rot (x y z : Fin 8) : triangleEdges x y z = triangleEdges y z x := by
    simp only [triangleEdges, route, ← singleton_add]
    ac_rfl
  simp at nd
  by_cases hij : i < j <;> by_cases hjk : j < k <;> by_cases hik : i < k
  all_goals first
    | exact ⟨i,j,k,by omega,by omega,rfl⟩
    | exact ⟨i,k,j,by omega,by omega,rev ..⟩
    | exact ⟨j,k,i,by omega,by omega,rot ..⟩
    | exact ⟨j,i,k,by omega,by omega,(rot i j k).trans (rev ..)⟩
    | exact ⟨k,i,j,by omega,by omega,(rot k i j).symm⟩
    | exact ⟨k,j,i,by omega,by omega,(rot k i j).symm.trans (rev ..)⟩

theorem fourFive_support {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (u : Fin n)
    (dec : covered (A ::ₘ B ::ₘ C ::ₘ P) = allEdges (Fin n))
    (hA : A.length = 3) (hB : B.length = 3) (hC : C.length = 3)
    (ha : u ∈ A.walk.support) (hb : u ∈ B.walk.support)
    (cert : ∀ a b c : Fin 8, a < b → b < c → (fourFiveEdges a b c).Nodup → ∃ s : Strategy 8,
      s.check (4 ::ₘ 5 ::ₘ 0) (fourFiveEdges a b c) = true) :
    ∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = 4 ::ₘ 5 ::ₘ P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,ndA,eA⟩ := triangle_at A u ha hA
  obtain ⟨c,d,ndB,eB⟩ := triangle_at B u hb hB
  let x := C.base
  obtain ⟨y,z,ndC,eC⟩ := triangle_at C x C.walk.start_mem_support hC
  let core := triangleEdges u a b + triangleEdges u c d + triangleEdges x y z
  have total : covered P + core = allEdges (Fin n) := by
    have h := dec
    simp only [covered, cons_bind] at h
    rw [eA,eB,eC] at h
    unfold core covered
    convert h using 1
    ac_rfl
  have ndcore : core.Nodup := by
    apply nodup_iff_count_le_one.mpr
    intro e
    have h := nodup_iff_count_le_one.mp (completeGraph (Fin n)).edgeFinset.nodup e
    change (allEdges (Fin n)).count e ≤ 1 at h
    rw [← total, count_add] at h
    omega
  let front := [u,a,b,c,d]
  have ndf : front.Nodup := by
    have different (i j : Fin n) (hi : i = a ∨ i = b) (hj : j = c ∨ j = d) : i ≠ j := by
      intro eq
      subst j
      have h := nodup_iff_count_le_one.mp ndcore s(u,i)
      have h₁ : s(u,i) ∈ triangleEdges u a b := by
        rcases hi with rfl | rfl <;> simp [triangleEdges,route,Sym2.eq_swap]
      have h₂ : s(u,i) ∈ triangleEdges u c d := by
        rcases hj with rfl | rfl <;> simp [triangleEdges,route,Sym2.eq_swap]
      have := count_pos.mpr h₁
      have := count_pos.mpr h₂
      simp only [core,count_add] at h
      omega
    simp [front] at *
    grind
  let named := (front ++ [x,y,z]).toFinset
  obtain ⟨f, pref, hit⟩ := embed_front front ndf named
    (by intro t ht; simp [named, List.mem_toFinset.mp ht])
    (show named.card ≤ 8 from (List.toFinset_card_le _).trans (by rfl))
    (show 8 ≤ n by omega)
  have named_eq (i : Fin 5) : f ⟨i,by omega⟩ = front[i] := (pref i i.isLt).choose_spec
  obtain ⟨i, hi⟩ := hit x (by simp [named])
  obtain ⟨j, hj⟩ := hit y (by simp [named])
  obtain ⟨k, hk⟩ := hit z (by simp [named])
  obtain ⟨i',j',k',ij,jk,eq⟩ := sort_triangle i j k ((List.nodup_map_iff f.injective).mp (by simpa [hi,hj,hk] using ndC))
  have image : (fourFiveEdges i' j' k').map (Sym2.map f) = core := by
    unfold fourFiveEdges core
    rw [← eq]
    simp only [triangleEdges, Multiset.map_add, map_route, List.map_cons, List.map_nil]
    change route (f 0) [f 1,f 2] (f 0) + route (f 0) [f 3,f 4] (f 0) + route (f i) [f j,f k] (f i) = _
    rw [show f 0 = u from named_eq 0, show f 1 = a from named_eq 1, show f 2 = b from named_eq 2,
      show f 3 = c from named_eq 3, show f 4 = d from named_eq 4, hi, hj, hk]
  have valid := (nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mp (image ▸ ndcore)
  obtain ⟨s,hs⟩ := cert i' j' k' ij jk valid
  obtain ⟨Q,hQ,lQ⟩ := Strategy.sound f _ _ s hs P (image ▸ total)
  exact ⟨Q, hQ, by simpa using lQ⟩

end OMA.AlspachSwitch

/- # Finite certificates for replacing three triangles with a square and a pentagon -/

namespace OMA.AlspachSwitch

open Multiset

private def fourFiveStrategy0 : Strategy 8 :=
  .finish [⟨0, [1,4,3]⟩, ⟨0, [2,1,5,6]⟩]

private def fourFiveStrategy1 : Strategy 8 :=
  .finish [⟨0, [2,1,3]⟩, ⟨0, [1,4,5,6]⟩]

private def fourFiveStrategy2 : Strategy 8 :=
  .finish [⟨0, [1,3,6]⟩, ⟨0, [2,1,4,3]⟩]

private def fourFiveStrategy3 : Strategy 8 :=
  .switch 3 5 0 (fun z => match z.val with | 1 => fourFiveStrategy0 | 4 => fourFiveStrategy1 | 6 => fourFiveStrategy2 | _ => .finish [])

private def fourFiveStrategy4 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,5,6]⟩]

private def fourFiveStrategy5 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,6,5]⟩]

private def fourFiveStrategy6 : Strategy 8 :=
  .switch 0 1 3 (fun z => match z.val with | 4 => fourFiveStrategy3 | 5 => fourFiveStrategy4 | 6 => fourFiveStrategy5 | _ => .finish [])

private def fourFiveStrategy7 : Strategy 8 :=
  .finish [⟨0, [1,4,3]⟩, ⟨0, [2,1,5,7]⟩]

private def fourFiveStrategy8 : Strategy 8 :=
  .finish [⟨0, [2,1,3]⟩, ⟨0, [1,4,5,7]⟩]

private def fourFiveStrategy9 : Strategy 8 :=
  .finish [⟨0, [1,3,7]⟩, ⟨0, [2,1,4,3]⟩]

private def fourFiveStrategy10 : Strategy 8 :=
  .switch 3 5 0 (fun z => match z.val with | 1 => fourFiveStrategy7 | 4 => fourFiveStrategy8 | 7 => fourFiveStrategy9 | _ => .finish [])

private def fourFiveStrategy11 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,5,7]⟩]

private def fourFiveStrategy12 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,7,5]⟩]

private def fourFiveStrategy13 : Strategy 8 :=
  .switch 0 1 3 (fun z => match z.val with | 4 => fourFiveStrategy10 | 5 => fourFiveStrategy11 | 7 => fourFiveStrategy12 | _ => .finish [])

private def fourFiveStrategy14 : Strategy 8 :=
  .finish [⟨0, [1,4,3]⟩, ⟨0, [2,1,6,7]⟩]

private def fourFiveStrategy15 : Strategy 8 :=
  .finish [⟨0, [2,1,3]⟩, ⟨0, [1,4,6,7]⟩]

private def fourFiveStrategy16 : Strategy 8 :=
  .switch 3 6 0 (fun z => match z.val with | 1 => fourFiveStrategy14 | 4 => fourFiveStrategy15 | 7 => fourFiveStrategy9 | _ => .finish [])

private def fourFiveStrategy17 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,6,7]⟩]

private def fourFiveStrategy18 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,7,6]⟩]

private def fourFiveStrategy19 : Strategy 8 :=
  .switch 0 1 3 (fun z => match z.val with | 4 => fourFiveStrategy16 | 6 => fourFiveStrategy17 | 7 => fourFiveStrategy18 | _ => .finish [])

private def fourFiveStrategy20 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,5,3]⟩]

private def fourFiveStrategy21 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,6,3]⟩]

private def fourFiveStrategy22 : Strategy 8 :=
  .finish [⟨0, [1,3,4]⟩, ⟨0, [2,1,7,3]⟩]

private def fourFiveStrategy23 : Strategy 8 :=
  .finish [⟨0, [1,4,3]⟩, ⟨0, [2,1,5,4]⟩]

private def fourFiveStrategy24 : Strategy 8 :=
  .finish [⟨0, [1,4,3]⟩, ⟨0, [2,1,6,4]⟩]

private def fourFiveStrategy25 : Strategy 8 :=
  .finish [⟨0, [1,4,3]⟩, ⟨0, [2,1,7,4]⟩]

private def fourFiveStrategy26 : Strategy 8 :=
  .finish [⟨0, [1,5,4]⟩, ⟨0, [2,1,6,5]⟩]

private def fourFiveStrategy27 : Strategy 8 :=
  .finish [⟨0, [2,1,5]⟩, ⟨0, [1,6,3,4]⟩]

private def fourFiveStrategy28 : Strategy 8 :=
  .switch 3 5 0 (fun z => match z.val with | 1 => fourFiveStrategy5 | 4 => fourFiveStrategy26 | 6 => fourFiveStrategy27 | _ => .finish [])

private def fourFiveStrategy29 : Strategy 8 :=
  .finish [⟨0, [1,5,4]⟩, ⟨0, [2,1,7,5]⟩]

private def fourFiveStrategy30 : Strategy 8 :=
  .finish [⟨0, [2,1,5]⟩, ⟨0, [1,7,3,4]⟩]

private def fourFiveStrategy31 : Strategy 8 :=
  .switch 3 5 0 (fun z => match z.val with | 1 => fourFiveStrategy12 | 4 => fourFiveStrategy29 | 7 => fourFiveStrategy30 | _ => .finish [])

private def fourFiveStrategy32 : Strategy 8 :=
  .finish [⟨0, [1,6,4]⟩, ⟨0, [2,1,7,6]⟩]

private def fourFiveStrategy33 : Strategy 8 :=
  .finish [⟨0, [2,1,6]⟩, ⟨0, [1,7,3,4]⟩]

private def fourFiveStrategy34 : Strategy 8 :=
  .switch 3 6 0 (fun z => match z.val with | 1 => fourFiveStrategy18 | 4 => fourFiveStrategy32 | 7 => fourFiveStrategy33 | _ => .finish [])

private def fourFiveStrategy35 : Strategy 8 :=
  .finish [⟨0, [1,2,3]⟩, ⟨0, [2,5,3,4]⟩]

private def fourFiveStrategy36 : Strategy 8 :=
  .finish [⟨0, [1,2,3]⟩, ⟨0, [2,6,3,4]⟩]

private def fourFiveStrategy37 : Strategy 8 :=
  .finish [⟨0, [1,2,3]⟩, ⟨0, [2,7,3,4]⟩]

private def fourFiveStrategy38 : Strategy 8 :=
  .finish [⟨0, [1,2,4]⟩, ⟨0, [2,5,4,3]⟩]

private def fourFiveStrategy39 : Strategy 8 :=
  .finish [⟨0, [1,2,4]⟩, ⟨0, [2,6,4,3]⟩]

private def fourFiveStrategy40 : Strategy 8 :=
  .finish [⟨0, [1,2,4]⟩, ⟨0, [2,7,4,3]⟩]

private def fourFiveStrategy41 : Strategy 8 :=
  .finish [⟨0, [2,3,4]⟩, ⟨0, [1,2,6,5]⟩]

private def fourFiveStrategy42 : Strategy 8 :=
  .finish [⟨0, [1,2,5]⟩, ⟨0, [2,6,5,4]⟩]

private def fourFiveStrategy43 : Strategy 8 :=
  .finish [⟨0, [1,2,5]⟩, ⟨0, [2,6,3,4]⟩]

private def fourFiveStrategy44 : Strategy 8 :=
  .switch 3 5 0 (fun z => match z.val with | 2 => fourFiveStrategy41 | 4 => fourFiveStrategy42 | 6 => fourFiveStrategy43 | _ => .finish [])

private def fourFiveStrategy45 : Strategy 8 :=
  .finish [⟨0, [2,3,4]⟩, ⟨0, [1,2,7,5]⟩]

private def fourFiveStrategy46 : Strategy 8 :=
  .finish [⟨0, [1,2,5]⟩, ⟨0, [2,7,5,4]⟩]

private def fourFiveStrategy47 : Strategy 8 :=
  .finish [⟨0, [1,2,5]⟩, ⟨0, [2,7,3,4]⟩]

private def fourFiveStrategy48 : Strategy 8 :=
  .switch 3 5 0 (fun z => match z.val with | 2 => fourFiveStrategy45 | 4 => fourFiveStrategy46 | 7 => fourFiveStrategy47 | _ => .finish [])

private def fourFiveStrategy49 : Strategy 8 :=
  .finish [⟨0, [2,3,4]⟩, ⟨0, [1,2,7,6]⟩]

private def fourFiveStrategy50 : Strategy 8 :=
  .finish [⟨0, [1,2,6]⟩, ⟨0, [2,7,6,4]⟩]

private def fourFiveStrategy51 : Strategy 8 :=
  .finish [⟨0, [1,2,6]⟩, ⟨0, [2,7,3,4]⟩]

private def fourFiveStrategy52 : Strategy 8 :=
  .switch 3 6 0 (fun z => match z.val with | 2 => fourFiveStrategy49 | 4 => fourFiveStrategy50 | 7 => fourFiveStrategy51 | _ => .finish [])

private def fourFiveStrategy53 : Strategy 8 :=
  .finish [⟨0, [2,5,3]⟩, ⟨0, [4,3,6,5]⟩]

private def fourFiveStrategy54 : Strategy 8 :=
  .finish [⟨0, [2,1,3]⟩, ⟨0, [4,3,6,5]⟩]

private def fourFiveStrategy55 : Strategy 8 :=
  .finish [⟨0, [4,3,5]⟩, ⟨0, [2,1,6,3]⟩]

private def fourFiveStrategy56 : Strategy 8 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => fourFiveStrategy53 | 3 => fourFiveStrategy54 | 6 => fourFiveStrategy55 | _ => .finish [])

private def fourFiveStrategy57 : Strategy 8 :=
  .finish [⟨0, [2,5,3]⟩, ⟨0, [4,3,7,5]⟩]

private def fourFiveStrategy58 : Strategy 8 :=
  .finish [⟨0, [2,1,3]⟩, ⟨0, [4,3,7,5]⟩]

private def fourFiveStrategy59 : Strategy 8 :=
  .finish [⟨0, [4,3,5]⟩, ⟨0, [2,1,7,3]⟩]

private def fourFiveStrategy60 : Strategy 8 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => fourFiveStrategy57 | 3 => fourFiveStrategy58 | 7 => fourFiveStrategy59 | _ => .finish [])

private def fourFiveStrategy61 : Strategy 8 :=
  .finish [⟨0, [2,6,3]⟩, ⟨0, [4,3,7,6]⟩]

private def fourFiveStrategy62 : Strategy 8 :=
  .finish [⟨0, [2,1,3]⟩, ⟨0, [4,3,7,6]⟩]

private def fourFiveStrategy63 : Strategy 8 :=
  .finish [⟨0, [4,3,6]⟩, ⟨0, [2,1,7,3]⟩]

private def fourFiveStrategy64 : Strategy 8 :=
  .switch 1 6 0 (fun z => match z.val with | 2 => fourFiveStrategy61 | 3 => fourFiveStrategy62 | 7 => fourFiveStrategy63 | _ => .finish [])

private def fourFiveStrategy65 : Strategy 8 :=
  .finish [⟨0, [2,5,4]⟩, ⟨0, [3,4,6,5]⟩]

private def fourFiveStrategy66 : Strategy 8 :=
  .finish [⟨0, [2,1,4]⟩, ⟨0, [3,4,6,5]⟩]

private def fourFiveStrategy67 : Strategy 8 :=
  .finish [⟨0, [3,4,5]⟩, ⟨0, [2,1,6,4]⟩]

private def fourFiveStrategy68 : Strategy 8 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => fourFiveStrategy65 | 4 => fourFiveStrategy66 | 6 => fourFiveStrategy67 | _ => .finish [])

private def fourFiveStrategy69 : Strategy 8 :=
  .finish [⟨0, [2,5,4]⟩, ⟨0, [3,4,7,5]⟩]

private def fourFiveStrategy70 : Strategy 8 :=
  .finish [⟨0, [2,1,4]⟩, ⟨0, [3,4,7,5]⟩]

private def fourFiveStrategy71 : Strategy 8 :=
  .finish [⟨0, [3,4,5]⟩, ⟨0, [2,1,7,4]⟩]

private def fourFiveStrategy72 : Strategy 8 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => fourFiveStrategy69 | 4 => fourFiveStrategy70 | 7 => fourFiveStrategy71 | _ => .finish [])

private def fourFiveStrategy73 : Strategy 8 :=
  .finish [⟨0, [2,6,4]⟩, ⟨0, [3,4,7,6]⟩]

private def fourFiveStrategy74 : Strategy 8 :=
  .finish [⟨0, [2,1,4]⟩, ⟨0, [3,4,7,6]⟩]

private def fourFiveStrategy75 : Strategy 8 :=
  .finish [⟨0, [3,4,6]⟩, ⟨0, [2,1,7,4]⟩]

private def fourFiveStrategy76 : Strategy 8 :=
  .switch 1 6 0 (fun z => match z.val with | 2 => fourFiveStrategy73 | 4 => fourFiveStrategy74 | 7 => fourFiveStrategy75 | _ => .finish [])

private def fourFiveStrategy77 : Strategy 8 :=
  .finish [⟨0, [2,5,6]⟩, ⟨0, [4,6,7,5]⟩]

private def fourFiveStrategy78 : Strategy 8 :=
  .finish [⟨0, [4,3,5]⟩, ⟨0, [2,5,7,6]⟩]

private def fourFiveStrategy79 : Strategy 8 :=
  .finish [⟨0, [2,5,6]⟩, ⟨0, [4,3,7,5]⟩]

private def fourFiveStrategy80 : Strategy 8 :=
  .switch 3 6 0 (fun z => match z.val with | 4 => fourFiveStrategy77 | 5 => fourFiveStrategy78 | 7 => fourFiveStrategy79 | _ => .finish [])

private def fourFiveStrategy81 : Strategy 8 :=
  .finish [⟨0, [5,7,6]⟩, ⟨0, [2,1,3,4]⟩]

private def fourFiveStrategy82 : Strategy 8 :=
  .finish [⟨0, [2,1,6]⟩, ⟨0, [4,6,7,5]⟩]

private def fourFiveStrategy83 : Strategy 8 :=
  .finish [⟨0, [2,1,6]⟩, ⟨0, [4,3,7,5]⟩]

private def fourFiveStrategy84 : Strategy 8 :=
  .switch 3 6 0 (fun z => match z.val with | 1 => fourFiveStrategy81 | 4 => fourFiveStrategy82 | 7 => fourFiveStrategy83 | _ => .finish [])

private def fourFiveStrategy85 : Strategy 8 :=
  .finish [⟨0, [5,6,7]⟩, ⟨0, [2,1,3,4]⟩]

private def fourFiveStrategy86 : Strategy 8 :=
  .finish [⟨0, [2,1,7]⟩, ⟨0, [4,7,6,5]⟩]

private def fourFiveStrategy87 : Strategy 8 :=
  .finish [⟨0, [2,1,7]⟩, ⟨0, [4,3,6,5]⟩]

private def fourFiveStrategy88 : Strategy 8 :=
  .switch 3 7 0 (fun z => match z.val with | 1 => fourFiveStrategy85 | 4 => fourFiveStrategy86 | 6 => fourFiveStrategy87 | _ => .finish [])

private def fourFiveStrategy89 : Strategy 8 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => fourFiveStrategy80 | 6 => fourFiveStrategy84 | 7 => fourFiveStrategy88 | _ => .finish [])

private def fourFiveStrategy (a b c : Fin 8) : Strategy 8 :=
  match a.val, b.val, c.val with
  | 0, 5, 6 => fourFiveStrategy6
  | 0, 5, 7 => fourFiveStrategy13
  | 0, 6, 7 => fourFiveStrategy19
  | 1, 3, 5 => fourFiveStrategy20
  | 1, 3, 6 => fourFiveStrategy21
  | 1, 3, 7 => fourFiveStrategy22
  | 1, 4, 5 => fourFiveStrategy23
  | 1, 4, 6 => fourFiveStrategy24
  | 1, 4, 7 => fourFiveStrategy25
  | 1, 5, 6 => fourFiveStrategy28
  | 1, 5, 7 => fourFiveStrategy31
  | 1, 6, 7 => fourFiveStrategy34
  | 2, 3, 5 => fourFiveStrategy35
  | 2, 3, 6 => fourFiveStrategy36
  | 2, 3, 7 => fourFiveStrategy37
  | 2, 4, 5 => fourFiveStrategy38
  | 2, 4, 6 => fourFiveStrategy39
  | 2, 4, 7 => fourFiveStrategy40
  | 2, 5, 6 => fourFiveStrategy44
  | 2, 5, 7 => fourFiveStrategy48
  | 2, 6, 7 => fourFiveStrategy52
  | 3, 5, 6 => fourFiveStrategy56
  | 3, 5, 7 => fourFiveStrategy60
  | 3, 6, 7 => fourFiveStrategy64
  | 4, 5, 6 => fourFiveStrategy68
  | 4, 5, 7 => fourFiveStrategy72
  | 4, 6, 7 => fourFiveStrategy76
  | 5, 6, 7 => fourFiveStrategy89
  | _, _, _ => .finish []

theorem fourFiveCertificate : ∀ a b c : Fin 8, a < b → b < c → (fourFiveEdges a b c).Nodup →
    (fourFiveStrategy a b c).check (4 ::ₘ 5 ::ₘ 0) (fourFiveEdges a b c) = true := by
  intro a
  fin_cases a <;> decide

end OMA.AlspachSwitch

/- # Three triangular holes, two meeting, can be filled by lengths four and five -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture AlspachTransfer

theorem fourFive_transfer {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n)) (A B C : KCycle n)
    (u : Fin n) (dec : Decomposes (A ::ₘ B ::ₘ C ::ₘ P))
    (hA : A.length = 3) (hB : B.length = 3) (hC : C.length = 3)
    (ha : u ∈ vertices A) (hb : u ∈ vertices B) :
    Realizes n (4 ::ₘ 5 ::ₘ lengths P) := by
  obtain ⟨Q,full,hl⟩ := fourFive_support hn P A B C u ((decomposes_iff_covered _).mp dec)
    hA hB hC (List.mem_of_mem_tail (List.mem_toFinset.mp ha))
    (List.mem_of_mem_tail (List.mem_toFinset.mp hb))
    (fun i j k ij jk h => ⟨_, fourFiveCertificate i j k ij jk h⟩)
  exact ⟨Q, (decomposes_iff_covered _).mpr full, hl⟩

end OMA.AlspachSwitch

/- # Transporting a small leave to a fixed set of fifteen labels -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

def Word.vertices {V : Type*} (w : Word V) := w.first :: w.rest

def Word.map {V W : Type*} (f : V → W) (p : Word V) : Word W := ⟨f p.first, p.rest.map f⟩

@[simp] theorem Word.vertices_map {V W : Type*} (f : V → W) (p : Word V) :
    (p.map f).vertices = p.vertices.map f := rfl

theorem Word.edges_map {V W : Type*} (f : V → W) (p : Word V) :
    (p.map f).edges = p.edges.map (Sym2.map f) := (map_route f p.first p.first p.rest).symm

theorem map_wordEdges {V W : Type*} (f : V → W) (ps : List (Word V)) :
    wordEdges (ps.map (Word.map f)) = (wordEdges ps).map (Sym2.map f) := by
  induction ps with
  | nil => simp [wordEdges]
  | cons p ps ih =>
    simp only [wordEdges,List.map_cons,List.sum_cons,Multiset.map_add] at ih ⊢
    rw [Word.edges_map,ih]

/-- Number all vertices visited by a short list of polygons. A single
injection transports every polygon back to the original graph. -/
theorem number_words {k n : ℕ} (hk : k ≤ n) (ps : List (Word (Fin n)))
    (size : (ps.flatMap Word.vertices).length ≤ k) :
    ∃ (f : Fin k ↪ Fin n) (qs : List (Word (Fin k))), ps = qs.map (Word.map f) := by
  classical
  let S := (ps.flatMap Word.vertices).toFinset
  obtain ⟨f, _, hits⟩ := embed_front [] List.nodup_nil S (by simp)
    ((List.toFinset_card_le _).trans size) hk
  by_cases h : 0 < k
  · let : Nonempty (Fin k) := ⟨⟨0,h⟩⟩
    let g := Function.invFun f
    have left (x : Fin n) (hx : x ∈ S) : f (g x) = x :=
      Function.invFun_eq (hits x hx)
    refine ⟨f, ps.map (.map g), ?_⟩
    rw [List.map_map]
    conv_lhs => rw [← List.map_id ps]
    apply List.map_congr_left
    intro p hp
    obtain ⟨a, xs⟩ := p
    have visit (t : Fin n) (ht : t ∈ a :: xs) : t ∈ S :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, hp, ht⟩)
    dsimp [Word.map]
    congr 1
    · exact (left a (visit a (by simp))).symm
    · rw [List.map_map]
      conv_lhs => rw [← List.map_id xs]
      exact List.map_congr_left fun t ht => (left t (visit t (List.mem_cons_of_mem _ ht))).symm
  · cases ps with
    | nil => exact ⟨f, [], rfl⟩
    | cons p ps => simp [Word.vertices] at size; omega

theorem solve_numbered {k n : ℕ} (f : Fin k ↪ Fin n) (qs : List (Word (Fin k)))
    (P : Family (Fin n)) (full : covered P + wordEdges (qs.map (.map f)) = allEdges (Fin n))
    (m : Multiset ℕ) (cert : ∃ s : Strategy k, s.check m (wordEdges qs) = true) :
    ∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = m + P.map SimpleGraph.Cycle.length := by
  obtain ⟨s, hs⟩ := cert
  exact s.sound f m _ hs P ((map_wordEdges f qs) ▸ full)

theorem word_of_cycle {n : ℕ} (C : SimpleGraph.Cycle (completeGraph (Fin n))) :
    ∃ p : Word (Fin n), p.valid = true ∧ p.rest.length + 1 = C.length ∧
      (C.edges : Multiset (Sym2 (Fin n))) = p.edges ∧
      ∀ x, x ∈ p.vertices ↔ x ∈ C.walk.support := by
  obtain ⟨xs, nd, size, len, ed, mem⟩ := read_polygon C C.base C.walk.start_mem_support
  exact ⟨⟨C.base,xs⟩, decide_eq_true ⟨nd,size⟩, len.symm, ed, mem⟩

def marks {V : Type*} [DecidableEq V] (ps : List (Word V)) (v : V) : List Bool :=
  ps.map fun p => decide (v ∈ p.vertices)

def accepts {k : ℕ} (src : List ℕ) (allowed : List (List Bool)) (m : Multiset ℕ) : Prop :=
  ∀ (ps : List (Word (Fin k))) (v : Fin k), (ps.map fun p => p.rest.length + 1) = src →
    ps.all Word.valid = true → marks ps v ∈ allowed → (wordEdges ps).Nodup →
    ∃ s : Strategy k, s.check m (wordEdges ps) = true

theorem accepts_lift {n k : ℕ} (kn : k ≤ n) {src : List ℕ} {allowed : List (List Bool)}
    {m : Multiset ℕ} (solve : accepts (k := k) src allowed m)
    (P : Family (Fin n)) (ps : List (Word (Fin n))) (v : Fin n)
    (full : covered P + wordEdges ps = allEdges (Fin n)) (ok : ps.all Word.valid = true)
    (lens : (ps.map fun p => p.rest.length + 1) = src) (mark : marks ps v ∈ allowed)
    (someHit : v ∈ ps.flatMap Word.vertices) (size : (ps.flatMap Word.vertices).length ≤ k) :
    ∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = m + P.map SimpleGraph.Cycle.length := by
  obtain ⟨f,qs,rfl⟩ := number_words kn ps size
  obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp someHit
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (show v ∈ q.vertices.map f from hv)
  apply solve_numbered f qs P full m
  apply solve qs z
  · simpa [List.map_map, Word.map, Function.comp_def] using lens
  · apply List.all_eq_true.mpr
    intro p h
    have := List.all_eq_true.mp ok (p.map f) (List.mem_map_of_mem h)
    exact decide_eq_true (show p.vertices.Nodup ∧ 2 ≤ p.rest.length from
      ⟨(List.nodup_map_iff f.injective).mp (of_decide_eq_true this).1,
        by simpa [Word.map] using (of_decide_eq_true this).2⟩)
  · simpa [marks, List.map_map, Function.comp_def] using mark
  · rw [map_wordEdges] at full
    apply (nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mp
    apply nodup_iff_count_le_one.mpr
    intro e
    have h := nodup_iff_count_le_one.mp (completeGraph (Fin n)).edgeFinset.nodup e
    change (allEdges (Fin n)).count e ≤ 1 at h
    rw [← full, count_add] at h
    omega

abbrev TwoFivesFinite := accepts (k := 15) [4,3,3]
  [[true,true,false],[false,true,true],[true,true,true]] (5 ::ₘ 5 ::ₘ 0)

abbrev ThreeFivesFinite := accepts (k := 15) [4,4,4,3]
  [[true,true,true,false],[true,true,true,true]] (5 ::ₘ 5 ::ₘ 5 ::ₘ 0)

end OMA.AlspachSwitch

/- # Numbered leaves for the two remaining small transfers -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

theorem twoFives_of_finite {n : ℕ} (hn : 15 ≤ n) (solve : TwoFivesFinite)
    (P : Family (Fin n)) (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (v : Fin n)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) = allEdges (Fin n))
    (hA : A.length = 4) (hB : B.length = 3) (hC : C.length = 3)
    (vb : v ∈ B.walk.support) (other : v ∈ A.walk.support ∨ v ∈ C.walk.support) :
    ∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = 5 ::ₘ 5 ::ₘ P.map SimpleGraph.Cycle.length := by
  obtain ⟨a, oka, lena, eda, mema⟩ := word_of_cycle A
  have la : a.rest.length = 3 := by omega
  obtain ⟨b, okb, lenb, edb, memb⟩ := word_of_cycle B
  have lb : b.rest.length = 2 := by omega
  obtain ⟨c, okc, lenc, edc, memc⟩ := word_of_cycle C
  have lc : c.rest.length = 2 := by omega
  have hitB := (memb v).mpr vb
  have cover : covered P + wordEdges [a, b, c] = allEdges (Fin n) := by
    simp only [covered, cons_bind, eda, edb, edc] at full
    simp only [covered, wordEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    convert full using 1
    ac_rfl
  apply (show (∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
    Q.map SimpleGraph.Cycle.length = (5 ::ₘ 5 ::ₘ 0) + P.map SimpleGraph.Cycle.length) → _ by simp)
  apply accepts_lift hn solve P [a, b, c] v cover (by simp [oka, okb, okc])
    (by simp [la, lb, lc])
  · rcases other with ha | hc
    · have h := (mema v).mpr ha
      by_cases e : v ∈ c.vertices <;> simp [marks, h, hitB, e]
    · have h := (memc v).mpr hc
      by_cases e : v ∈ a.vertices <;> simp [marks, h, hitB, e]
  · simp [hitB]
  · simp [Word.vertices, la, lb, lc]

theorem threeFives_of_finite {n : ℕ} (hn : 15 ≤ n) (solve : ThreeFivesFinite)
    (P : Family (Fin n)) (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (v : Fin n)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) = allEdges (Fin n))
    (hA : A.length = 4) (hB : B.length = 4) (hC : C.length = 4) (hD : D.length = 3)
    (va : v ∈ A.walk.support) (vb : v ∈ B.walk.support) (vc : v ∈ C.walk.support) :
    ∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = 5 ::ₘ 5 ::ₘ 5 ::ₘ P.map SimpleGraph.Cycle.length := by
  obtain ⟨a, oka, lena, eda, mema⟩ := word_of_cycle A
  have la : a.rest.length = 3 := by omega
  obtain ⟨b, okb, lenb, edb, memb⟩ := word_of_cycle B
  have lb : b.rest.length = 3 := by omega
  obtain ⟨c, okc, lenc, edc, memc⟩ := word_of_cycle C
  have lc : c.rest.length = 3 := by omega
  obtain ⟨d, okd, lend, edd, memd⟩ := word_of_cycle D
  have ld : d.rest.length = 2 := by omega
  have hitB := (memb v).mpr vb
  have hitA := (mema v).mpr va
  have hitC := (memc v).mpr vc
  have cover : covered P + wordEdges [a, b, c, d] = allEdges (Fin n) := by
    simp only [covered, cons_bind, eda, edb, edc, edd] at full
    simp only [covered, wordEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    convert full using 1
    ac_rfl
  apply (show (∃ Q : Family (Fin n), covered Q = allEdges (Fin n) ∧
    Q.map SimpleGraph.Cycle.length = (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) + P.map SimpleGraph.Cycle.length) → _ by simp)
  apply accepts_lift hn solve P [a, b, c, d] v cover (by simp [oka, okb, okc, okd])
    (by simp [la, lb, lc, ld])
  · by_cases e : v ∈ d.vertices <;> simp [marks, hitA, hitB, hitC, e]
  · simp [hitB]
  · simp [Word.vertices, la, lb, lc, ld]

end OMA.AlspachSwitch

/- # The four remaining transfer statements -/

namespace OMA.AlspachTransfer

open SimpleGraph AlspachConjecture Multiset

structure RemainingTransfers (n : ℕ) : Prop where
  equalise (P : Multiset (KCycle n)) (a b : KCycle n) :
    Decomposes (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (vertices a ∩ vertices b).card →
    Realizes n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  joinCycles (r : Multiset ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Realizes n (3 ::ₘ a ::ₘ b ::ₘ r) → Realizes n ((3 + a) ::ₘ b ::ₘ r)
  threeFives (P : Multiset (KCycle n)) (a b c d : KCycle n) (v : Fin n) :
    Decomposes (a ::ₘ b ::ₘ c ::ₘ d ::ₘ P) →
    a.length = 4 → b.length = 4 → c.length = 4 → d.length = 3 →
    v ∈ vertices a → v ∈ vertices b → v ∈ vertices c →
    Realizes n (5 ::ₘ 5 ::ₘ 5 ::ₘ lengths P)
  twoFives (P : Multiset (KCycle n)) (a b c : KCycle n) (v : Fin n) :
    Decomposes (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 4 → b.length = 3 → c.length = 3 →
    v ∈ vertices b → (v ∈ vertices a ∨ v ∈ vertices c) →
    Realizes n (5 ::ₘ 5 ::ₘ lengths P)

theorem h2_of_remaining_transfers (remaining : ∀ n, Odd n → 15 ≤ n → RemainingTransfers n) :
    OMA.AlspachTransfer.OddTarget := by
  apply h2_of_cycle_transfers
  intro n hodd hn
  have r := remaining n hodd hn
  exact ⟨r.equalise, r.joinCycles, OMA.AlspachSwitch.flower_transfer hn,
    r.threeFives, r.twoFives, OMA.AlspachSwitch.fourFive_transfer hn⟩

/-- The two length transformations involving arbitrarily long cycles. -/
structure LongTransfers (n : ℕ) : Prop where
  equalise (P : Multiset (KCycle n)) (a b : KCycle n) :
    Decomposes (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (vertices a ∩ vertices b).card →
    Realizes n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  joinCycles (r : Multiset ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Realizes n (3 ::ₘ a ::ₘ b ::ₘ r) → Realizes n ((3 + a) ::ₘ b ::ₘ r)

/-- A reduction to two finite, fifteen-label switch games and the two
unbounded transformations. -/
theorem h2_of_long_and_finite (long : ∀ n, Odd n → 15 ≤ n → LongTransfers n)
    (two : OMA.AlspachSwitch.TwoFivesFinite) (three : OMA.AlspachSwitch.ThreeFivesFinite) :
    OMA.AlspachTransfer.OddTarget := by
  apply h2_of_remaining_transfers
  intro n ho hn
  have r := long n ho hn
  refine ⟨r.equalise, r.joinCycles, ?_, ?_⟩
  · intro P A B C D v hd hA hB hC hD va vb vc
    obtain ⟨Q,hQ,hL⟩ := OMA.AlspachSwitch.threeFives_of_finite hn three P A B C D v
      ((OMA.AlspachSwitch.decomposes_iff_covered _).mp hd) hA hB hC hD
      (List.mem_of_mem_tail (List.mem_toFinset.mp va))
      (List.mem_of_mem_tail (List.mem_toFinset.mp vb))
      (List.mem_of_mem_tail (List.mem_toFinset.mp vc))
    exact ⟨Q, (OMA.AlspachSwitch.decomposes_iff_covered _).mpr hQ, hL⟩
  · intro P A B C v hd hA hB hC vb oth
    obtain ⟨Q,hQ,hL⟩ := OMA.AlspachSwitch.twoFives_of_finite hn two P A B C v
      ((OMA.AlspachSwitch.decomposes_iff_covered _).mp hd) hA hB hC
      (List.mem_of_mem_tail (List.mem_toFinset.mp vb))
      (oth.imp (fun h => List.mem_of_mem_tail (List.mem_toFinset.mp h))
        (fun h => List.mem_of_mem_tail (List.mem_toFinset.mp h)))
    exact ⟨Q, (OMA.AlspachSwitch.decomposes_iff_covered _).mpr hQ, hL⟩

end OMA.AlspachTransfer


/- # Transporting certified strategies between vertex labellings -/

namespace OMA.AlspachSwitch

open Multiset

theorem Strategy.embed_win {k l : ℕ} (f : Fin k ↪ Fin l) (s : Strategy k)
    (m : Multiset ℕ) (E : Multiset (Sym2 (Fin k))) (ok : s.check m E = true) :
    ∃ t : Strategy l, t.check m (E.map (Sym2.map f)) = true := by
  classical
  induction s generalizing E with
  | finish ps =>
    refine ⟨.finish (ps.map (Word.map f)), ?_⟩
    simp only [Strategy.check, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    refine ⟨List.all_eq_true.mpr ?_, ?_, (map_wordEdges f ps).trans (congrArg _ ok.2.2)⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      obtain ⟨nd,sz⟩ := of_decide_eq_true (List.all_eq_true.mp ok.1 q hq)
      exact decide_eq_true ⟨(List.nodup_map_iff f.injective).mpr nd, by simpa [Word.map] using sz⟩
    · simpa [wordLengths,Word.map,Function.comp_def] using ok.2.1
  | switch u v w next ih =>
    simp only [Strategy.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    let F := E.map (Sym2.map f)
    have replies (x : Fin l) (hne : x ≠ f w) (hx : incidence (f u) (f v) x F = 1) :
        ∃ t : Strategy l, t.check m (F.map (pairSwitch (f u) (f v) (f w) x)) = true := by
      have inRange : x ∈ Set.range f := by
        by_contra off
        have h := no_incidence_off_image f u v x off E
        change incidence (f u) (f v) x F = 0 at h
        omega
      obtain ⟨z,rfl⟩ := inRange
      have hz : incidence u v z E = 1 := (incidence_embed f u v z E).symm.trans hx
      rw [show F.map (pairSwitch (f u) (f v) (f w) (f z)) = _ from pairSwitch_embed f u v w z E]
      exact ih z _ (ok.2 z (fun e => hne (congrArg f e)) hz)
    let branch (x : Fin l) := if h : x ≠ f w ∧ incidence (f u) (f v) x F = 1 then
      (replies x h.1 h.2).choose else Strategy.finish []
    refine ⟨.switch (f u) (f v) (f w) branch, ?_⟩
    simp only [Strategy.check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun h => ok.1.1 (f.injective h), (incidence_embed ..).trans ok.1.2⟩, ?_⟩
    intro x h hx
    simpa only [branch, dif_pos (show x ≠ f w ∧ incidence (f u) (f v) x F = 1 from ⟨h,hx⟩)]
      using (replies x h hx).choose_spec

abbrev Certified (k : ℕ) (m : Multiset ℕ) :=
  {E : Multiset (Sym2 (Fin k)) // ∃ s : Strategy k, s.check m E = true}

/-- This condition only concerns the initial polygons and the finite list
of labelled edge sets. Each entry already contains its checked strategy. -/
def covers {k : ℕ} {m : Multiset ℕ} (book : List (Certified k m))
    (src : List ℕ) (allowed : List (List Bool)) : Prop :=
  ∀ (ps : List (Word (Fin k))) (v : Fin k), (ps.map fun p => p.rest.length + 1) = src →
    ps.all Word.valid = true → marks ps v ∈ allowed → (wordEdges ps).Nodup →
    ∃ c ∈ book, ∃ f : Fin k ↪ Fin k, wordEdges ps = c.val.map (Sym2.map f)

theorem accepts_of_covers {k : ℕ} {m src allowed} (book : List (Certified k m))
    (h : covers book src allowed) : accepts (k := k) src allowed m := by
  intro ps v hl hv hm hd
  obtain ⟨c,_,f,he⟩ := h ps v hl hv hm hd
  obtain ⟨s,hs⟩ := c.property
  rw [he]
  exact s.embed_win f m c.val hs

end OMA.AlspachSwitch

/- # Checked switch strategies for representative two-pentagon leaves -/

namespace OMA.AlspachSwitch.TwoFivesCertificates

open Multiset

private def t0 : Strategy 15 :=
  .finish [⟨0, [3,2,1,5]⟩, ⟨0, [4,3,1,6]⟩]

private def t1 : Strategy 15 :=
  .finish [⟨0, [2,1,3,4]⟩, ⟨0, [3,5,1,6]⟩]

private def t2 : Strategy 15 :=
  .finish [⟨0, [2,1,3,4]⟩, ⟨0, [3,6,1,5]⟩]

private def t3 : Strategy 15 :=
  .switch 0 3 1 (fun z => match z.val with | 2 => t0 | 5 => t1 | 6 => t2 | _ => .finish [])

private def t4 : Strategy 15 :=
  .finish [⟨0, [1,4,6,5]⟩, ⟨0, [2,1,6,7]⟩]

private def t5 : Strategy 15 :=
  .finish [⟨0, [1,4,3,5]⟩, ⟨0, [2,1,6,7]⟩]

private def t6 : Strategy 15 :=
  .finish [⟨0, [1,4,3,7]⟩, ⟨0, [2,1,6,5]⟩]

private def t7 : Strategy 15 :=
  .switch 3 6 1 (fun z => match z.val with | 4 => t4 | 5 => t5 | 7 => t6 | _ => .finish [])

private def t8 : Strategy 15 :=
  .finish [⟨0, [1,5,6,7]⟩, ⟨0, [2,1,3,4]⟩]

private def t9 : Strategy 15 :=
  .finish [⟨0, [1,7,6,5]⟩, ⟨0, [2,1,3,4]⟩]

private def t10 : Strategy 15 :=
  .switch 0 1 3 (fun z => match z.val with | 4 => t7 | 5 => t8 | 7 => t9 | _ => .finish [])

private def t11 : Strategy 15 :=
  .finish [⟨0, [1,2,3,4]⟩, ⟨0, [2,4,1,3]⟩]

private def t12 : Strategy 15 :=
  .finish [⟨0, [1,2,3,4]⟩, ⟨0, [2,5,1,3]⟩]

private def t13 : Strategy 15 :=
  .finish [⟨0, [1,6,5,3]⟩, ⟨0, [2,1,3,4]⟩]

private def t14 : Strategy 15 :=
  .finish [⟨0, [1,5,2,3]⟩, ⟨0, [2,6,1,4]⟩]

private def t15 : Strategy 15 :=
  .finish [⟨0, [1,6,2,3]⟩, ⟨0, [2,5,3,4]⟩]

private def t16 : Strategy 15 :=
  .finish [⟨0, [1,5,2,3]⟩, ⟨0, [2,6,3,4]⟩]

private def t17 : Strategy 15 :=
  .switch 1 3 2 (fun z => match z.val with | 4 => t14 | 5 => t15 | 6 => t16 | _ => .finish [])

private def t18 : Strategy 15 :=
  .finish [⟨0, [1,5,3,4]⟩, ⟨0, [2,1,6,3]⟩]

private def t19 : Strategy 15 :=
  .finish [⟨0, [1,5,6,4]⟩, ⟨0, [2,1,7,6]⟩]

private def t20 : Strategy 15 :=
  .finish [⟨0, [1,5,3,4]⟩, ⟨0, [2,1,7,6]⟩]

private def t21 : Strategy 15 :=
  .finish [⟨0, [1,7,3,4]⟩, ⟨0, [2,1,5,6]⟩]

private def t22 : Strategy 15 :=
  .switch 3 6 0 (fun z => match z.val with | 4 => t19 | 5 => t20 | 7 => t21 | _ => .finish [])

private def t23 : Strategy 15 :=
  .finish [⟨0, [2,5,6,7]⟩, ⟨0, [4,7,8,5]⟩]

private def t24 : Strategy 15 :=
  .finish [⟨0, [2,5,8,7]⟩, ⟨0, [4,3,6,5]⟩]

private def t25 : Strategy 15 :=
  .finish [⟨0, [2,5,6,7]⟩, ⟨0, [4,3,8,5]⟩]

private def t26 : Strategy 15 :=
  .switch 3 7 0 (fun z => match z.val with | 4 => t23 | 6 => t24 | 8 => t25 | _ => .finish [])

private def t27 : Strategy 15 :=
  .finish [⟨0, [2,1,3,4]⟩, ⟨0, [5,8,7,6]⟩]

private def t28 : Strategy 15 :=
  .finish [⟨0, [2,1,6,4]⟩, ⟨0, [5,8,7,6]⟩]

private def t29 : Strategy 15 :=
  .finish [⟨0, [2,7,8,5]⟩, ⟨0, [4,3,1,6]⟩]

private def t30 : Strategy 15 :=
  .finish [⟨0, [2,7,3,4]⟩, ⟨0, [5,8,7,6]⟩]

private def t31 : Strategy 15 :=
  .finish [⟨0, [2,7,3,4]⟩, ⟨0, [5,8,1,6]⟩]

private def t32 : Strategy 15 :=
  .switch 1 7 2 (fun z => match z.val with | 3 => t29 | 6 => t30 | 8 => t31 | _ => .finish [])

private def t33 : Strategy 15 :=
  .switch 3 6 0 (fun z => match z.val with | 1 => t27 | 4 => t28 | 7 => t32 | _ => .finish [])

private def t34 : Strategy 15 :=
  .finish [⟨0, [2,1,8,7]⟩, ⟨0, [4,7,6,5]⟩]

private def t35 : Strategy 15 :=
  .finish [⟨0, [2,1,8,7]⟩, ⟨0, [4,3,6,5]⟩]

private def t36 : Strategy 15 :=
  .finish [⟨0, [2,1,6,5]⟩, ⟨0, [4,3,6,7]⟩]

private def t37 : Strategy 15 :=
  .finish [⟨0, [2,1,6,7]⟩, ⟨0, [4,3,8,5]⟩]

private def t38 : Strategy 15 :=
  .finish [⟨0, [2,1,6,5]⟩, ⟨0, [4,3,8,7]⟩]

private def t39 : Strategy 15 :=
  .switch 6 8 1 (fun z => match z.val with | 3 => t36 | 5 => t37 | 7 => t38 | _ => .finish [])

private def t40 : Strategy 15 :=
  .switch 3 7 0 (fun z => match z.val with | 4 => t34 | 6 => t35 | 8 => t39 | _ => .finish [])

private def t41 : Strategy 15 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => t26 | 6 => t33 | 8 => t40 | _ => .finish [])

private def t42 : Strategy 15 :=
  .finish [⟨0, [4,2,6,5]⟩, ⟨2, [3,6,7,5]⟩]

private def t43 : Strategy 15 :=
  .finish [⟨0, [3,2,6,5]⟩, ⟨2, [4,6,7,5]⟩]

private def t44 : Strategy 15 :=
  .finish [⟨0, [3,2,5,7]⟩, ⟨0, [4,2,6,5]⟩]

private def t45 : Strategy 15 :=
  .switch 0 6 2 (fun z => match z.val with | 3 => t42 | 4 => t43 | 7 => t44 | _ => .finish [])

private def t46 : Strategy 15 :=
  .finish [⟨0, [4,2,7,5]⟩, ⟨1, [2,3,7,6]⟩]

private def t47 : Strategy 15 :=
  .finish [⟨0, [3,2,7,5]⟩, ⟨1, [2,4,7,6]⟩]

private def t48 : Strategy 15 :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [4,2,7,5]⟩]

private def t49 : Strategy 15 :=
  .switch 0 7 2 (fun z => match z.val with | 3 => t46 | 4 => t47 | 6 => t48 | _ => .finish [])

private def t50 : Strategy 15 :=
  .finish [⟨0, [4,2,6,5]⟩, ⟨1, [2,3,6,7]⟩]

private def t51 : Strategy 15 :=
  .finish [⟨0, [3,2,6,5]⟩, ⟨1, [2,4,6,7]⟩]

private def t52 : Strategy 15 :=
  .finish [⟨0, [3,2,1,7]⟩, ⟨0, [4,2,6,5]⟩]

private def t53 : Strategy 15 :=
  .switch 0 6 2 (fun z => match z.val with | 3 => t50 | 4 => t51 | 7 => t52 | _ => .finish [])

private def t54 : Strategy 15 :=
  .switch 1 5 0 (fun z => match z.val with | 2 => t45 | 6 => t49 | 7 => t53 | _ => .finish [])

private def t55 : Strategy 15 :=
  .finish [⟨0, [1,6,4,5]⟩, ⟨1, [2,3,6,7]⟩]

private def t56 : Strategy 15 :=
  .finish [⟨0, [1,6,5,4]⟩, ⟨1, [2,3,6,7]⟩]

private def t57 : Strategy 15 :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,6,1,7]⟩]

private def t58 : Strategy 15 :=
  .finish [⟨0, [1,2,3,5]⟩, ⟨0, [3,6,1,7]⟩]

private def t59 : Strategy 15 :=
  .finish [⟨0, [1,6,4,5]⟩, ⟨0, [3,2,1,7]⟩]

private def t60 : Strategy 15 :=
  .switch 3 4 0 (fun z => match z.val with | 2 => t57 | 5 => t58 | 6 => t59 | _ => .finish [])

private def t61 : Strategy 15 :=
  .switch 0 6 3 (fun z => match z.val with | 4 => t55 | 5 => t56 | 7 => t60 | _ => .finish [])

private def t62 : Strategy 15 :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,2,7,6]⟩]

private def t63 : Strategy 15 :=
  .finish [⟨0, [1,2,6,5]⟩, ⟨0, [3,2,7,6]⟩]

private def t64 : Strategy 15 :=
  .finish [⟨0, [5,1,2,6]⟩, ⟨2, [3,5,4,7]⟩]

private def t65 : Strategy 15 :=
  .finish [⟨0, [3,2,1,5]⟩, ⟨0, [4,7,2,6]⟩]

private def t66 : Strategy 15 :=
  .finish [⟨0, [3,2,1,5]⟩, ⟨2, [6,5,4,7]⟩]

private def t67 : Strategy 15 :=
  .switch 0 5 1 (fun z => match z.val with | 3 => t64 | 4 => t65 | 6 => t66 | _ => .finish [])

private def t68 : Strategy 15 :=
  .switch 4 6 0 (fun z => match z.val with | 2 => t62 | 5 => t63 | 7 => t67 | _ => .finish [])

private def t69 : Strategy 15 :=
  .finish [⟨0, [1,7,6,5]⟩, ⟨0, [3,7,8,6]⟩]

private def t70 : Strategy 15 :=
  .finish [⟨0, [1,7,8,6]⟩, ⟨0, [3,2,6,5]⟩]

private def t71 : Strategy 15 :=
  .finish [⟨0, [1,7,6,5]⟩, ⟨0, [3,2,8,6]⟩]

private def t72 : Strategy 15 :=
  .switch 2 7 1 (fun z => match z.val with | 3 => t69 | 6 => t70 | 8 => t71 | _ => .finish [])

private def t73 : Strategy 15 :=
  .finish [⟨0, [1,7,4,5]⟩, ⟨0, [3,7,8,6]⟩]

private def t74 : Strategy 15 :=
  .finish [⟨0, [1,7,8,6]⟩, ⟨0, [3,2,4,5]⟩]

private def t75 : Strategy 15 :=
  .finish [⟨0, [1,7,4,5]⟩, ⟨0, [3,2,8,6]⟩]

private def t76 : Strategy 15 :=
  .switch 2 7 1 (fun z => match z.val with | 3 => t73 | 4 => t74 | 8 => t75 | _ => .finish [])

private def t77 : Strategy 15 :=
  .finish [⟨0, [1,8,4,5]⟩, ⟨0, [3,8,7,6]⟩]

private def t78 : Strategy 15 :=
  .finish [⟨0, [1,8,7,6]⟩, ⟨0, [3,2,4,5]⟩]

private def t79 : Strategy 15 :=
  .finish [⟨0, [1,8,4,5]⟩, ⟨0, [3,2,7,6]⟩]

private def t80 : Strategy 15 :=
  .switch 2 8 1 (fun z => match z.val with | 3 => t77 | 4 => t78 | 7 => t79 | _ => .finish [])

private def t81 : Strategy 15 :=
  .switch 4 6 0 (fun z => match z.val with | 5 => t72 | 7 => t76 | 8 => t80 | _ => .finish [])

def leave0 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,5), s(1,6), s(3,4)] : List (Sym2 (Fin 15)))

theorem wins0 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave0 = true :=
  ⟨t3, by decide⟩

def leave1 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(3,4), s(5,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins1 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave1 = true :=
  ⟨t10, by decide⟩

def leave2 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4)] : List (Sym2 (Fin 15)))

theorem wins2 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave2 = true :=
  ⟨t11, by decide⟩

def leave3 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,3), s(1,5), s(2,3), s(2,5), s(3,4)] : List (Sym2 (Fin 15)))

theorem wins3 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave3 = true :=
  ⟨t12, by decide⟩

def leave4 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,3), s(1,6), s(3,4), s(3,5), s(5,6)] : List (Sym2 (Fin 15)))

theorem wins4 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave4 = true :=
  ⟨t13, by decide⟩

def leave5 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,5), s(1,6), s(2,5), s(2,6), s(3,4)] : List (Sym2 (Fin 15)))

theorem wins5 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave5 = true :=
  ⟨t17, by decide⟩

def leave6 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,5), s(1,6), s(3,4), s(3,5), s(3,6)] : List (Sym2 (Fin 15)))

theorem wins6 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave6 = true :=
  ⟨t18, by decide⟩

def leave7 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,5), s(1,7), s(3,4), s(5,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins7 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave7 = true :=
  ⟨t22, by decide⟩

def leave8 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(3,4), s(5,6), s(5,8), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins8 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave8 = true :=
  ⟨t41, by decide⟩

def leave9 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(2,3), s(2,4), s(5,6), s(5,7), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins9 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave9 = true :=
  ⟨t54, by decide⟩

def leave10 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(1,2), s(1,6), s(1,7), s(2,3), s(4,5), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins10 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave10 = true :=
  ⟨t61, by decide⟩

def leave11 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(1,2), s(2,3), s(2,6), s(2,7), s(4,5), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins11 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave11 = true :=
  ⟨t68, by decide⟩

def leave12 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(1,2), s(2,3), s(4,5), s(6,7), s(6,8), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins12 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 0) leave12 = true :=
  ⟨t81, by decide⟩

end OMA.AlspachSwitch.TwoFivesCertificates

/- # Checked switch strategies for representative three-pentagon leaves -/

namespace OMA.AlspachSwitch.ThreeFivesCertificates

open Multiset
private abbrev St := Strategy 15

private def t0 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [5,4,2,7]⟩, ⟨0, [6,1,7,8]⟩]

private def t1 : St :=
  .finish [⟨0, [2,1,4,5]⟩, ⟨0, [4,2,3,7]⟩, ⟨0, [6,1,7,8]⟩]

private def t2 : St :=
  .finish [⟨0, [2,1,4,5]⟩, ⟨0, [3,2,4,7]⟩, ⟨0, [6,1,7,8]⟩]

private def t3 : St :=
  .finish [⟨0, [2,4,1,6]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [4,5,7,8]⟩]

private def t4 : St :=
  .finish [⟨0, [2,1,6,7]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,1,7,8]⟩]

private def t5 : St :=
  .switch 0 7 1 (fun z => match z.val with | 2 => t0 | 3 => t1 | 4 => t2 | 5 => t3 | 6 => t4 | _ => .finish [])

private def t6 : St :=
  .finish [⟨0, [1,2,3,5]⟩, ⟨0, [2,4,1,3]⟩, ⟨0, [4,5,1,6]⟩]

private def t7 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,1,4]⟩, ⟨0, [3,7,1,6]⟩]

private def t8 : St :=
  .finish [⟨0, [2,7,1,4]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,1,8,7]⟩]

private def t9 : St :=
  .finish [⟨0, [2,1,7,4]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,1,8,7]⟩]

private def t10 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,1,8,7]⟩]

private def t11 : St :=
  .switch 1 7 0 (fun z => match z.val with | 2 => t8 | 4 => t9 | 6 => t10 | _ => .finish [])

private def t12 : St :=
  .finish [⟨0, [1,2,3,5]⟩, ⟨0, [2,4,1,6]⟩, ⟨0, [3,6,5,4]⟩]

private def t13 : St :=
  .finish [⟨0, [1,2,3,5]⟩, ⟨0, [2,4,1,6]⟩, ⟨0, [3,7,5,4]⟩]

private def t14 : St :=
  .finish [⟨0, [1,7,8,3]⟩, ⟨0, [4,2,3,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t15 : St :=
  .finish [⟨0, [1,2,3,7]⟩, ⟨0, [3,8,7,4]⟩, ⟨0, [5,4,1,6]⟩]

private def t16 : St :=
  .finish [⟨0, [1,2,3,7]⟩, ⟨0, [3,8,2,4]⟩, ⟨0, [5,4,1,6]⟩]

private def t17 : St :=
  .switch 2 7 0 (fun z => match z.val with | 1 => t14 | 4 => t15 | 8 => t16 | _ => .finish [])

private def t18 : St :=
  .finish [⟨0, [1,8,9,7]⟩, ⟨0, [4,2,7,8]⟩, ⟨0, [5,4,1,6]⟩]

private def t19 : St :=
  .finish [⟨0, [1,2,7,8]⟩, ⟨0, [4,8,9,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t20 : St :=
  .finish [⟨0, [1,2,7,8]⟩, ⟨0, [4,2,9,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t21 : St :=
  .switch 2 8 0 (fun z => match z.val with | 1 => t18 | 4 => t19 | 9 => t20 | _ => .finish [])

private def t22 : St :=
  .finish [⟨0, [1,8,9,7]⟩, ⟨0, [4,2,3,8]⟩, ⟨0, [5,4,1,6]⟩]

private def t23 : St :=
  .finish [⟨0, [1,2,3,8]⟩, ⟨0, [4,8,9,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t24 : St :=
  .finish [⟨0, [1,2,3,8]⟩, ⟨0, [4,2,9,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t25 : St :=
  .switch 2 8 0 (fun z => match z.val with | 1 => t22 | 4 => t23 | 9 => t24 | _ => .finish [])

private def t26 : St :=
  .finish [⟨0, [1,9,8,7]⟩, ⟨0, [4,2,3,9]⟩, ⟨0, [5,4,1,6]⟩]

private def t27 : St :=
  .finish [⟨0, [1,2,3,9]⟩, ⟨0, [4,9,8,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t28 : St :=
  .finish [⟨0, [1,2,3,9]⟩, ⟨0, [4,2,8,7]⟩, ⟨0, [5,4,1,6]⟩]

private def t29 : St :=
  .switch 2 9 0 (fun z => match z.val with | 1 => t26 | 4 => t27 | 8 => t28 | _ => .finish [])

private def t30 : St :=
  .switch 3 7 0 (fun z => match z.val with | 2 => t21 | 8 => t25 | 9 => t29 | _ => .finish [])

private def t31 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [2,4,6,7]⟩, ⟨0, [3,2,6,8]⟩]

private def t32 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,7,6,8]⟩, ⟨0, [3,2,5,4]⟩]

private def t33 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,8,6,7]⟩, ⟨0, [3,2,5,4]⟩]

private def t34 : St :=
  .switch 0 2 5 (fun z => match z.val with | 6 => t31 | 7 => t32 | 8 => t33 | _ => .finish [])

private def t35 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [4,2,8,9]⟩, ⟨0, [5,4,6,7]⟩]

private def t36 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [4,2,3,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t37 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,6,4,8]⟩]

private def t38 : St :=
  .finish [⟨0, [2,4,6,7]⟩, ⟨0, [3,2,1,8]⟩, ⟨0, [4,5,8,9]⟩]

private def t39 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,6,7,8]⟩]

private def t40 : St :=
  .switch 0 8 1 (fun z => match z.val with | 2 => t35 | 3 => t36 | 4 => t37 | 5 => t38 | 7 => t39 | _ => .finish [])

private def t41 : St :=
  .finish [⟨0, [1,2,3,4]⟩, ⟨0, [2,4,1,3]⟩, ⟨0, [5,4,6,7]⟩]

private def t42 : St :=
  .finish [⟨0, [1,2,3,5]⟩, ⟨0, [2,4,6,7]⟩, ⟨0, [3,1,5,4]⟩]

private def t43 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,6,4]⟩, ⟨0, [3,1,6,7]⟩]

private def t44 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,1,7]⟩, ⟨0, [3,7,6,4]⟩]

private def t45 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [2,1,8,3]⟩, ⟨0, [5,4,6,7]⟩]

private def t46 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,1,8,4]⟩, ⟨0, [5,4,6,7]⟩]

private def t47 : St :=
  .finish [⟨0, [1,5,6,4]⟩, ⟨0, [2,1,6,7]⟩, ⟨0, [3,2,4,5]⟩]

private def t48 : St :=
  .finish [⟨0, [1,5,4,2]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [4,6,7,5]⟩]

private def t49 : St :=
  .finish [⟨0, [1,8,5,4]⟩, ⟨0, [2,4,6,7]⟩, ⟨0, [3,2,1,5]⟩]

private def t50 : St :=
  .finish [⟨0, [1,8,6,4]⟩, ⟨0, [2,1,6,7]⟩, ⟨0, [3,2,4,5]⟩]

private def t51 : St :=
  .finish [⟨0, [1,7,6,4]⟩, ⟨0, [2,1,8,7]⟩, ⟨0, [3,2,4,5]⟩]

private def t52 : St :=
  .finish [⟨0, [1,9,8,3]⟩, ⟨0, [4,2,1,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t53 : St :=
  .finish [⟨0, [1,9,8,4]⟩, ⟨0, [3,2,1,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t54 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,2,1,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t55 : St :=
  .switch 2 8 0 (fun z => match z.val with | 3 => t52 | 4 => t53 | 9 => t54 | _ => .finish [])

private def t56 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,5,6,4]⟩, ⟨0, [3,2,6,7]⟩]

private def t57 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,7,6,4]⟩, ⟨0, [3,2,5,7]⟩]

private def t58 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [2,4,6,7]⟩, ⟨0, [3,2,8,5]⟩]

private def t59 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,8,6,4]⟩, ⟨0, [3,2,6,7]⟩]

private def t60 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,7,6,4]⟩, ⟨0, [3,2,8,7]⟩]

private def t61 : St :=
  .finish [⟨0, [1,8,2,3]⟩, ⟨0, [4,2,9,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t62 : St :=
  .finish [⟨0, [1,2,8,3]⟩, ⟨0, [4,2,9,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t63 : St :=
  .finish [⟨0, [1,2,8,4]⟩, ⟨0, [3,2,9,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t64 : St :=
  .switch 2 8 0 (fun z => match z.val with | 1 => t61 | 3 => t62 | 4 => t63 | _ => .finish [])

private def t65 : St :=
  .finish [⟨0, [3,2,6,4]⟩, ⟨0, [5,4,8,7]⟩, ⟨1, [2,4,7,6]⟩]

private def t66 : St :=
  .finish [⟨0, [2,1,6,4]⟩, ⟨0, [5,4,8,7]⟩, ⟨2, [3,6,7,4]⟩]

private def t67 : St :=
  .finish [⟨0, [2,1,6,4]⟩, ⟨0, [3,2,4,7]⟩, ⟨4, [5,6,7,8]⟩]

private def t68 : St :=
  .switch 0 6 1 (fun z => match z.val with | 2 => t65 | 3 => t66 | 5 => t67 | _ => .finish [])

private def t69 : St :=
  .finish [⟨0, [2,4,6,7]⟩, ⟨0, [3,2,8,4]⟩, ⟨0, [5,4,9,8]⟩]

private def t70 : St :=
  .finish [⟨0, [2,4,6,7]⟩, ⟨0, [3,2,1,4]⟩, ⟨0, [5,4,9,8]⟩]

private def t71 : St :=
  .finish [⟨0, [2,1,9,4]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,6,4,8]⟩]

private def t72 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t69 | 4 => t70 | 9 => t71 | _ => .finish [])

private def t73 : St :=
  .finish [⟨0, [3,2,6,4]⟩, ⟨0, [5,8,6,7]⟩, ⟨1, [2,4,5,6]⟩]

private def t74 : St :=
  .finish [⟨0, [2,1,6,4]⟩, ⟨0, [5,8,6,7]⟩, ⟨2, [3,6,5,4]⟩]

private def t75 : St :=
  .finish [⟨0, [2,1,6,4]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,6,5,8]⟩]

private def t76 : St :=
  .switch 0 6 1 (fun z => match z.val with | 2 => t73 | 3 => t74 | 8 => t75 | _ => .finish [])

private def t77 : St :=
  .finish [⟨0, [3,2,1,5]⟩, ⟨0, [4,2,5,7]⟩, ⟨4, [5,8,7,6]⟩]

private def t78 : St :=
  .finish [⟨0, [2,1,5,7]⟩, ⟨0, [4,2,3,5]⟩, ⟨4, [5,8,7,6]⟩]

private def t79 : St :=
  .finish [⟨0, [2,1,5,7]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,6,7,8]⟩]

private def t80 : St :=
  .switch 0 5 1 (fun z => match z.val with | 2 => t77 | 3 => t78 | 8 => t79 | _ => .finish [])

private def t81 : St :=
  .finish [⟨0, [1,4,6,7]⟩, ⟨0, [3,8,9,5]⟩, ⟨0, [4,2,5,8]⟩]

private def t82 : St :=
  .finish [⟨0, [1,4,6,7]⟩, ⟨0, [3,2,5,8]⟩, ⟨0, [4,8,9,5]⟩]

private def t83 : St :=
  .finish [⟨0, [1,4,6,7]⟩, ⟨0, [3,2,5,8]⟩, ⟨0, [4,2,9,5]⟩]

private def t84 : St :=
  .switch 2 8 0 (fun z => match z.val with | 3 => t81 | 4 => t82 | 9 => t83 | _ => .finish [])

private def t85 : St :=
  .finish [⟨0, [1,8,9,5]⟩, ⟨0, [2,4,6,7]⟩, ⟨0, [3,2,5,4]⟩]

private def t86 : St :=
  .finish [⟨0, [1,9,8,5]⟩, ⟨0, [2,4,6,7]⟩, ⟨0, [3,2,5,4]⟩]

private def t87 : St :=
  .switch 1 5 2 (fun z => match z.val with | 4 => t84 | 8 => t85 | 9 => t86 | _ => .finish [])

private def t88 : St :=
  .finish [⟨0, [2,8,6,4]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,6,9,8]⟩]

private def t89 : St :=
  .finish [⟨0, [2,1,6,4]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,6,9,8]⟩]

private def t90 : St :=
  .finish [⟨0, [1,9,6,7]⟩, ⟨0, [2,4,6,8]⟩, ⟨0, [3,2,5,4]⟩]

private def t91 : St :=
  .finish [⟨0, [1,9,6,4]⟩, ⟨0, [2,7,6,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t92 : St :=
  .finish [⟨0, [1,9,6,4]⟩, ⟨0, [2,8,6,7]⟩, ⟨0, [3,2,4,5]⟩]

private def t93 : St :=
  .switch 0 2 1 (fun z => match z.val with | 5 => t90 | 7 => t91 | 8 => t92 | _ => .finish [])

private def t94 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t88 | 6 => t89 | 9 => t93 | _ => .finish [])

private def t95 : St :=
  .finish [⟨0, [1,6,4,5]⟩, ⟨0, [3,8,9,7]⟩, ⟨0, [4,2,7,8]⟩]

private def t96 : St :=
  .finish [⟨0, [1,6,4,5]⟩, ⟨0, [3,2,7,8]⟩, ⟨0, [4,8,9,7]⟩]

private def t97 : St :=
  .finish [⟨0, [1,6,4,5]⟩, ⟨0, [3,2,7,8]⟩, ⟨0, [4,2,9,7]⟩]

private def t98 : St :=
  .switch 2 8 0 (fun z => match z.val with | 3 => t95 | 4 => t96 | 9 => t97 | _ => .finish [])

private def t99 : St :=
  .finish [⟨0, [1,8,9,7]⟩, ⟨0, [2,7,6,4]⟩, ⟨0, [3,2,4,5]⟩]

private def t100 : St :=
  .finish [⟨0, [1,9,8,7]⟩, ⟨0, [2,7,6,4]⟩, ⟨0, [3,2,4,5]⟩]

private def t101 : St :=
  .switch 1 7 2 (fun z => match z.val with | 6 => t98 | 8 => t99 | 9 => t100 | _ => .finish [])

private def t102 : St :=
  .finish [⟨0, [3,9,10,8]⟩, ⟨0, [4,2,8,9]⟩, ⟨0, [5,4,6,7]⟩]

private def t103 : St :=
  .finish [⟨0, [3,2,8,9]⟩, ⟨0, [4,9,10,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t104 : St :=
  .finish [⟨0, [3,2,8,9]⟩, ⟨0, [4,2,10,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t105 : St :=
  .switch 2 9 0 (fun z => match z.val with | 3 => t102 | 4 => t103 | 10 => t104 | _ => .finish [])

private def t106 : St :=
  .finish [⟨0, [3,9,10,8]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,4,6,7]⟩]

private def t107 : St :=
  .finish [⟨0, [3,2,1,9]⟩, ⟨0, [4,9,10,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t108 : St :=
  .finish [⟨0, [3,2,1,9]⟩, ⟨0, [4,2,10,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t109 : St :=
  .switch 2 9 0 (fun z => match z.val with | 3 => t106 | 4 => t107 | 10 => t108 | _ => .finish [])

private def t110 : St :=
  .finish [⟨0, [3,10,9,8]⟩, ⟨0, [4,2,1,10]⟩, ⟨0, [5,4,6,7]⟩]

private def t111 : St :=
  .finish [⟨0, [3,2,1,10]⟩, ⟨0, [4,10,9,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t112 : St :=
  .finish [⟨0, [3,2,1,10]⟩, ⟨0, [4,2,9,8]⟩, ⟨0, [5,4,6,7]⟩]

private def t113 : St :=
  .switch 2 10 0 (fun z => match z.val with | 3 => t110 | 4 => t111 | 9 => t112 | _ => .finish [])

private def t114 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t105 | 9 => t109 | 10 => t113 | _ => .finish [])

private def t115 : St :=
  .finish [⟨0, [2,1,4,5]⟩, ⟨0, [4,3,2,6]⟩, ⟨0, [7,2,4,8]⟩]

private def t116 : St :=
  .finish [⟨0, [2,1,4,5]⟩, ⟨0, [3,2,4,8]⟩, ⟨0, [4,6,2,7]⟩]

private def t117 : St :=
  .finish [⟨0, [2,1,4,5]⟩, ⟨0, [3,2,4,8]⟩, ⟨0, [4,7,2,6]⟩]

private def t118 : St :=
  .switch 0 4 1 (fun z => match z.val with | 3 => t115 | 6 => t116 | 7 => t117 | _ => .finish [])

private def t119 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,8,9]⟩]

private def t120 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,3,8]⟩]

private def t121 : St :=
  .finish [⟨0, [6,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [4,5,8,9]⟩]

private def t122 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [7,2,6,9]⟩, ⟨2, [4,5,8,9]⟩]

private def t123 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [6,2,7,9]⟩, ⟨2, [4,5,8,9]⟩]

private def t124 : St :=
  .switch 0 9 2 (fun z => match z.val with | 3 => t121 | 6 => t122 | 7 => t123 | _ => .finish [])

private def t125 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,2,6,8]⟩]

private def t126 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,2,7,8]⟩]

private def t127 : St :=
  .switch 0 8 1 (fun z => match z.val with | 2 => t119 | 3 => t120 | 5 => t124 | 6 => t125 | 7 => t126 | _ => .finish [])

private def t128 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,1,8,3]⟩, ⟨0, [5,4,2,7]⟩]

private def t129 : St :=
  .finish [⟨0, [1,4,2,7]⟩, ⟨0, [2,3,4,5]⟩, ⟨1, [2,6,4,8]⟩]

private def t130 : St :=
  .finish [⟨0, [1,4,2,6]⟩, ⟨0, [2,3,4,5]⟩, ⟨1, [2,7,4,8]⟩]

private def t131 : St :=
  .finish [⟨0, [1,4,2,6]⟩, ⟨0, [2,3,4,5]⟩, ⟨0, [7,2,1,8]⟩]

private def t132 : St :=
  .switch 0 4 3 (fun z => match z.val with | 6 => t129 | 7 => t130 | 8 => t131 | _ => .finish [])

private def t133 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,1,9,8]⟩, ⟨0, [5,4,2,7]⟩]

private def t134 : St :=
  .finish [⟨0, [1,8,2,6]⟩, ⟨0, [2,1,9,8]⟩, ⟨0, [5,4,2,7]⟩]

private def t135 : St :=
  .finish [⟨0, [1,9,3,2]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,1,8]⟩]

private def t136 : St :=
  .switch 3 8 0 (fun z => match z.val with | 1 => t133 | 2 => t134 | 9 => t135 | _ => .finish [])

private def t137 : St :=
  .finish [⟨0, [2,4,9,8]⟩, ⟨0, [4,8,2,6]⟩, ⟨0, [5,1,2,7]⟩]

private def t138 : St :=
  .finish [⟨0, [2,4,9,8]⟩, ⟨0, [4,3,2,6]⟩, ⟨0, [5,1,2,7]⟩]

private def t139 : St :=
  .finish [⟨0, [2,3,9,4]⟩, ⟨0, [5,1,2,6]⟩, ⟨0, [7,2,4,8]⟩]

private def t140 : St :=
  .switch 3 8 0 (fun z => match z.val with | 2 => t137 | 4 => t138 | 9 => t139 | _ => .finish [])

private def t141 : St :=
  .finish [⟨0, [2,3,4,5]⟩, ⟨0, [4,6,2,7]⟩, ⟨1, [2,4,9,8]⟩]

private def t142 : St :=
  .finish [⟨0, [2,3,4,5]⟩, ⟨0, [4,7,2,6]⟩, ⟨1, [2,4,9,8]⟩]

private def t143 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [4,3,2,6]⟩, ⟨0, [5,4,2,7]⟩]

private def t144 : St :=
  .switch 0 4 3 (fun z => match z.val with | 6 => t141 | 7 => t142 | 9 => t143 | _ => .finish [])

private def t145 : St :=
  .finish [⟨0, [2,3,4,5]⟩, ⟨0, [4,6,2,7]⟩, ⟨1, [2,4,8,9]⟩]

private def t146 : St :=
  .finish [⟨0, [2,3,4,5]⟩, ⟨0, [4,7,2,6]⟩, ⟨1, [2,4,8,9]⟩]

private def t147 : St :=
  .finish [⟨0, [2,1,9,8]⟩, ⟨0, [4,3,2,6]⟩, ⟨0, [5,4,2,7]⟩]

private def t148 : St :=
  .switch 0 4 3 (fun z => match z.val with | 6 => t145 | 7 => t146 | 8 => t147 | _ => .finish [])

private def t149 : St :=
  .switch 1 4 0 (fun z => match z.val with | 5 => t140 | 8 => t144 | 9 => t148 | _ => .finish [])

private def t150 : St :=
  .finish [⟨0, [2,8,10,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,9,8]⟩]

private def t151 : St :=
  .finish [⟨0, [2,8,10,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,3,8]⟩]

private def t152 : St :=
  .finish [⟨0, [2,3,10,8]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,8,9]⟩]

private def t153 : St :=
  .switch 3 9 0 (fun z => match z.val with | 2 => t150 | 8 => t151 | 10 => t152 | _ => .finish [])

private def t154 : St :=
  .finish [⟨0, [2,3,10,8]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,10,9]⟩]

private def t155 : St :=
  .finish [⟨0, [2,3,1,8]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,10,9]⟩]

private def t156 : St :=
  .finish [⟨0, [2,3,1,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,10,8]⟩]

private def t157 : St :=
  .switch 1 10 2 (fun z => match z.val with | 3 => t154 | 8 => t155 | 9 => t156 | _ => .finish [])

private def t158 : St :=
  .finish [⟨0, [2,9,10,8]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,1,9]⟩]

private def t159 : St :=
  .finish [⟨0, [2,3,10,8]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,1,9]⟩]

private def t160 : St :=
  .switch 3 9 0 (fun z => match z.val with | 1 => t157 | 2 => t158 | 10 => t159 | _ => .finish [])

private def t161 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,9,8]⟩]

private def t162 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,3,8]⟩]

private def t163 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,3,10]⟩]

private def t164 : St :=
  .finish [⟨0, [2,3,8,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,1,10]⟩]

private def t165 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [5,4,2,6]⟩, ⟨0, [7,2,3,10]⟩]

private def t166 : St :=
  .switch 8 10 0 (fun z => match z.val with | 1 => t163 | 3 => t164 | 9 => t165 | _ => .finish [])

private def t167 : St :=
  .switch 3 9 0 (fun z => match z.val with | 2 => t161 | 8 => t162 | 10 => t166 | _ => .finish [])

private def t168 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t153 | 9 => t160 | 10 => t167 | _ => .finish [])

private def t169 : St :=
  .finish [⟨0, [6,4,2,8]⟩, ⟨0, [7,4,5,9]⟩, ⟨1, [2,3,9,8]⟩]

private def t170 : St :=
  .finish [⟨0, [5,4,2,8]⟩, ⟨0, [7,4,6,9]⟩, ⟨1, [2,3,9,8]⟩]

private def t171 : St :=
  .finish [⟨0, [5,4,2,8]⟩, ⟨0, [6,4,7,9]⟩, ⟨1, [2,3,9,8]⟩]

private def t172 : St :=
  .switch 0 9 3 (fun z => match z.val with | 5 => t169 | 6 => t170 | 7 => t171 | _ => .finish [])

private def t173 : St :=
  .finish [⟨0, [6,4,2,8]⟩, ⟨0, [7,4,5,9]⟩, ⟨1, [2,3,8,9]⟩]

private def t174 : St :=
  .finish [⟨0, [5,4,2,8]⟩, ⟨0, [7,4,6,9]⟩, ⟨1, [2,3,8,9]⟩]

private def t175 : St :=
  .finish [⟨0, [5,4,2,8]⟩, ⟨0, [6,4,7,9]⟩, ⟨1, [2,3,8,9]⟩]

private def t176 : St :=
  .switch 0 9 1 (fun z => match z.val with | 5 => t173 | 6 => t174 | 7 => t175 | _ => .finish [])

private def t177 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [7,4,5,8]⟩]

private def t178 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [7,4,6,8]⟩]

private def t179 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [6,4,7,8]⟩]

private def t180 : St :=
  .switch 0 8 2 (fun z => match z.val with | 1 => t172 | 3 => t176 | 5 => t177 | 6 => t178 | 7 => t179 | _ => .finish [])

private def t181 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,4,6]⟩, ⟨0, [3,1,4,7]⟩]

private def t182 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,3,1,5]⟩, ⟨0, [3,5,4,7]⟩]

private def t183 : St :=
  .finish [⟨0, [1,5,4,7]⟩, ⟨0, [2,1,8,3]⟩, ⟨1, [3,2,4,6]⟩]

private def t184 : St :=
  .finish [⟨0, [1,5,4,6]⟩, ⟨0, [2,1,8,3]⟩, ⟨1, [3,2,4,7]⟩]

private def t185 : St :=
  .finish [⟨0, [1,5,4,6]⟩, ⟨0, [2,1,3,8]⟩, ⟨0, [3,2,4,7]⟩]

private def t186 : St :=
  .switch 0 1 5 (fun z => match z.val with | 6 => t183 | 7 => t184 | 8 => t185 | _ => .finish [])

private def t187 : St :=
  .finish [⟨0, [1,8,4,5]⟩, ⟨0, [2,1,4,6]⟩, ⟨0, [3,2,4,7]⟩]

private def t188 : St :=
  .finish [⟨0, [1,5,4,6]⟩, ⟨0, [2,1,8,5]⟩, ⟨0, [3,2,4,7]⟩]

private def t189 : St :=
  .finish [⟨0, [1,5,4,6]⟩, ⟨0, [2,1,9,8]⟩, ⟨0, [3,2,4,7]⟩]

private def t190 : St :=
  .finish [⟨0, [1,8,4,6]⟩, ⟨0, [2,1,9,8]⟩, ⟨0, [3,2,4,7]⟩]

private def t191 : St :=
  .finish [⟨0, [1,2,4,7]⟩, ⟨0, [2,3,1,8]⟩, ⟨1, [6,4,5,9]⟩]

private def t192 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,3,1,8]⟩, ⟨1, [7,4,5,9]⟩]

private def t193 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,3,1,8]⟩, ⟨0, [7,4,5,9]⟩]

private def t194 : St :=
  .switch 0 1 3 (fun z => match z.val with | 6 => t191 | 7 => t192 | 9 => t193 | _ => .finish [])

private def t195 : St :=
  .switch 5 8 0 (fun z => match z.val with | 1 => t189 | 4 => t190 | 9 => t194 | _ => .finish [])

private def t196 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,5,4,7]⟩, ⟨0, [3,2,8,5]⟩]

private def t197 : St :=
  .finish [⟨0, [1,2,4,7]⟩, ⟨0, [2,9,8,5]⟩, ⟨0, [3,2,8,6]⟩]

private def t198 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,9,8,5]⟩, ⟨0, [3,2,8,7]⟩]

private def t199 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [2,9,4,7]⟩, ⟨0, [3,2,8,5]⟩]

private def t200 : St :=
  .switch 4 8 5 (fun z => match z.val with | 6 => t197 | 7 => t198 | 9 => t199 | _ => .finish [])

private def t201 : St :=
  .finish [⟨0, [1,8,4,5]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,9,8]⟩]

private def t202 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,8,4,6]⟩, ⟨0, [7,4,9,8]⟩]

private def t203 : St :=
  .finish [⟨0, [1,2,4,7]⟩, ⟨0, [3,2,9,5]⟩, ⟨0, [6,9,4,8]⟩]

private def t204 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [3,2,9,5]⟩, ⟨0, [7,9,4,8]⟩]

private def t205 : St :=
  .finish [⟨0, [1,2,4,6]⟩, ⟨0, [3,2,9,5]⟩, ⟨0, [7,4,9,8]⟩]

private def t206 : St :=
  .switch 4 9 5 (fun z => match z.val with | 6 => t203 | 7 => t204 | 8 => t205 | _ => .finish [])

private def t207 : St :=
  .switch 2 8 0 (fun z => match z.val with | 1 => t201 | 3 => t202 | 9 => t206 | _ => .finish [])

private def t208 : St :=
  .finish [⟨0, [3,2,1,5]⟩, ⟨0, [6,4,5,7]⟩, ⟨2, [4,7,6,5]⟩]

private def t209 : St :=
  .finish [⟨0, [2,1,5,6]⟩, ⟨0, [5,4,6,7]⟩, ⟨2, [3,5,7,4]⟩]

private def t210 : St :=
  .finish [⟨0, [2,1,5,6]⟩, ⟨0, [3,2,4,7]⟩, ⟨0, [4,6,7,5]⟩]

private def t211 : St :=
  .switch 0 5 1 (fun z => match z.val with | 2 => t208 | 3 => t209 | 4 => t210 | _ => .finish [])

private def t212 : St :=
  .finish [⟨0, [3,2,8,5]⟩, ⟨0, [6,5,4,7]⟩, ⟨1, [2,4,6,8]⟩]

private def t213 : St :=
  .finish [⟨0, [2,1,8,5]⟩, ⟨0, [6,5,4,7]⟩, ⟨2, [3,8,6,4]⟩]

private def t214 : St :=
  .finish [⟨0, [2,1,8,5]⟩, ⟨0, [3,2,4,6]⟩, ⟨4, [5,6,8,7]⟩]

private def t215 : St :=
  .switch 0 8 1 (fun z => match z.val with | 2 => t212 | 3 => t213 | 7 => t214 | _ => .finish [])

private def t216 : St :=
  .finish [⟨0, [2,8,9,5]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,8]⟩]

private def t217 : St :=
  .finish [⟨0, [1,5,4,6]⟩, ⟨0, [2,5,9,8]⟩, ⟨0, [3,2,4,7]⟩]

private def t218 : St :=
  .finish [⟨0, [1,5,9,8]⟩, ⟨0, [2,1,4,6]⟩, ⟨0, [3,2,4,7]⟩]

private def t219 : St :=
  .switch 1 5 0 (fun z => match z.val with | 2 => t217 | 4 => t218 | 9 => t189 | _ => .finish [])

private def t220 : St :=
  .finish [⟨0, [2,1,9,5]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,8]⟩]

private def t221 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t216 | 5 => t219 | 9 => t220 | _ => .finish [])

private def t222 : St :=
  .finish [⟨0, [2,9,10,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,8,9]⟩]

private def t223 : St :=
  .finish [⟨0, [1,8,4,6]⟩, ⟨0, [2,8,10,9]⟩, ⟨0, [3,2,4,7]⟩]

private def t224 : St :=
  .finish [⟨0, [1,8,10,9]⟩, ⟨0, [2,1,4,6]⟩, ⟨0, [3,2,4,7]⟩]

private def t225 : St :=
  .finish [⟨0, [1,8,4,6]⟩, ⟨0, [2,1,10,9]⟩, ⟨0, [3,2,4,7]⟩]

private def t226 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t223 | 4 => t224 | 10 => t225 | _ => .finish [])

private def t227 : St :=
  .finish [⟨0, [2,1,10,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,8,9]⟩]

private def t228 : St :=
  .switch 1 9 0 (fun z => match z.val with | 2 => t222 | 8 => t226 | 10 => t227 | _ => .finish [])

private def t229 : St :=
  .finish [⟨0, [2,9,10,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,9]⟩]

private def t230 : St :=
  .finish [⟨0, [2,1,10,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,10,9]⟩]

private def t231 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,8]⟩]

private def t232 : St :=
  .finish [⟨0, [2,1,10,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,9]⟩]

private def t233 : St :=
  .switch 5 10 1 (fun z => match z.val with | 4 => t230 | 8 => t231 | 9 => t232 | _ => .finish [])

private def t234 : St :=
  .switch 1 9 0 (fun z => match z.val with | 2 => t229 | 5 => t233 | 10 => t232 | _ => .finish [])

private def t235 : St :=
  .finish [⟨0, [2,10,9,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,10]⟩]

private def t236 : St :=
  .finish [⟨0, [2,1,9,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,9,10]⟩]

private def t237 : St :=
  .finish [⟨0, [2,1,9,10]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,8]⟩]

private def t238 : St :=
  .finish [⟨0, [2,1,9,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨0, [7,4,5,10]⟩]

private def t239 : St :=
  .switch 5 9 1 (fun z => match z.val with | 4 => t236 | 8 => t237 | 10 => t238 | _ => .finish [])

private def t240 : St :=
  .switch 1 10 0 (fun z => match z.val with | 2 => t235 | 5 => t239 | 9 => t238 | _ => .finish [])

private def t241 : St :=
  .switch 5 8 0 (fun z => match z.val with | 4 => t228 | 9 => t234 | 10 => t240 | _ => .finish [])

private def t242 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [5,6,1,8]⟩]

private def t243 : St :=
  .finish [⟨0, [3,6,5,7]⟩, ⟨0, [5,4,2,8]⟩, ⟨0, [6,1,8,9]⟩]

private def t244 : St :=
  .finish [⟨0, [3,2,8,9]⟩, ⟨0, [5,6,1,8]⟩, ⟨0, [6,4,5,7]⟩]

private def t245 : St :=
  .finish [⟨0, [3,2,4,5]⟩, ⟨0, [6,1,8,9]⟩, ⟨0, [7,5,2,8]⟩]

private def t246 : St :=
  .finish [⟨0, [3,2,4,5]⟩, ⟨0, [6,1,8,9]⟩, ⟨0, [7,5,6,8]⟩]

private def t247 : St :=
  .switch 2 6 1 (fun z => match z.val with | 0 => t242 | 3 => t243 | 4 => t244 | 5 => t245 | 8 => t246 | _ => .finish [])

private def t248 : St :=
  .finish [⟨0, [2,3,8,9]⟩, ⟨0, [7,5,1,8]⟩, ⟨1, [2,4,5,6]⟩]

private def t249 : St :=
  .finish [⟨0, [2,3,8,9]⟩, ⟨0, [6,5,1,8]⟩, ⟨1, [2,4,5,7]⟩]

private def t250 : St :=
  .finish [⟨0, [2,4,5,6]⟩, ⟨0, [7,5,1,8]⟩, ⟨1, [2,3,8,9]⟩]

private def t251 : St :=
  .switch 0 1 5 (fun z => match z.val with | 6 => t248 | 7 => t249 | 9 => t250 | _ => .finish [])

private def t252 : St :=
  .finish [⟨0, [2,4,5,6]⟩, ⟨0, [3,2,1,8]⟩, ⟨0, [7,5,8,9]⟩]

private def t253 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,5,6,8]⟩]

private def t254 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,5,7,8]⟩]

private def t255 : St :=
  .switch 0 8 1 (fun z => match z.val with | 2 => t247 | 3 => t251 | 5 => t252 | 6 => t253 | 7 => t254 | _ => .finish [])

private def t256 : St :=
  .finish [⟨0, [1,6,5,7]⟩, ⟨0, [2,1,8,3]⟩, ⟨1, [3,2,4,5]⟩]

private def t257 : St :=
  .finish [⟨0, [1,7,5,6]⟩, ⟨0, [2,1,8,3]⟩, ⟨1, [3,2,4,5]⟩]

private def t258 : St :=
  .finish [⟨0, [1,2,3,8]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,1,5,7]⟩]

private def t259 : St :=
  .switch 0 1 5 (fun z => match z.val with | 6 => t256 | 7 => t257 | 8 => t258 | _ => .finish [])

private def t260 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,1,6,5]⟩, ⟨0, [6,4,5,7]⟩]

private def t261 : St :=
  .finish [⟨0, [1,4,5,6]⟩, ⟨0, [2,1,8,4]⟩, ⟨0, [3,2,5,7]⟩]

private def t262 : St :=
  .finish [⟨0, [1,4,5,7]⟩, ⟨0, [2,1,8,4]⟩, ⟨0, [3,2,6,5]⟩]

private def t263 : St :=
  .finish [⟨0, [1,4,5,6]⟩, ⟨0, [2,1,8,4]⟩, ⟨0, [3,2,7,5]⟩]

private def t264 : St :=
  .switch 0 2 4 (fun z => match z.val with | 5 => t261 | 6 => t262 | 7 => t263 | _ => .finish [])

private def t265 : St :=
  .finish [⟨0, [1,6,5,7]⟩, ⟨0, [2,1,8,6]⟩, ⟨0, [3,2,4,5]⟩]

private def t266 : St :=
  .finish [⟨0, [1,6,5,7]⟩, ⟨0, [2,1,9,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t267 : St :=
  .finish [⟨0, [1,8,5,7]⟩, ⟨0, [2,1,9,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t268 : St :=
  .finish [⟨0, [1,9,6,5]⟩, ⟨0, [2,4,5,7]⟩, ⟨0, [3,2,1,8]⟩]

private def t269 : St :=
  .switch 6 8 0 (fun z => match z.val with | 1 => t266 | 5 => t267 | 9 => t268 | _ => .finish [])

private def t270 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,8,5,6]⟩, ⟨0, [3,2,5,7]⟩]

private def t271 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,6,5,7]⟩, ⟨0, [3,2,9,8]⟩]

private def t272 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,8,5,7]⟩, ⟨0, [3,2,9,8]⟩]

private def t273 : St :=
  .finish [⟨0, [3,2,1,7]⟩, ⟨0, [5,4,2,8]⟩, ⟨2, [7,5,6,9]⟩]

private def t274 : St :=
  .finish [⟨0, [2,1,7,5]⟩, ⟨0, [7,3,2,8]⟩, ⟨2, [4,5,6,9]⟩]

private def t275 : St :=
  .finish [⟨0, [2,1,7,5]⟩, ⟨0, [3,2,8,7]⟩, ⟨2, [4,5,6,9]⟩]

private def t276 : St :=
  .switch 0 7 1 (fun z => match z.val with | 2 => t273 | 3 => t274 | 8 => t275 | _ => .finish [])

private def t277 : St :=
  .switch 6 8 0 (fun z => match z.val with | 2 => t271 | 5 => t272 | 9 => t276 | _ => .finish [])

private def t278 : St :=
  .finish [⟨0, [2,4,9,8]⟩, ⟨0, [3,2,1,5]⟩, ⟨0, [4,6,5,7]⟩]

private def t279 : St :=
  .finish [⟨0, [2,1,5,7]⟩, ⟨0, [3,2,4,8]⟩, ⟨0, [4,9,8,5]⟩]

private def t280 : St :=
  .finish [⟨0, [2,1,5,7]⟩, ⟨0, [3,2,4,8]⟩, ⟨0, [4,9,6,5]⟩]

private def t281 : St :=
  .switch 6 8 0 (fun z => match z.val with | 4 => t278 | 5 => t279 | 9 => t280 | _ => .finish [])

private def t282 : St :=
  .finish [⟨0, [1,8,9,4]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,2,5,7]⟩]

private def t283 : St :=
  .finish [⟨0, [1,8,9,4]⟩, ⟨0, [2,4,5,7]⟩, ⟨0, [3,2,6,5]⟩]

private def t284 : St :=
  .finish [⟨0, [1,8,9,4]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,2,7,5]⟩]

private def t285 : St :=
  .switch 0 2 1 (fun z => match z.val with | 5 => t282 | 6 => t283 | 7 => t284 | _ => .finish [])

private def t286 : St :=
  .finish [⟨0, [1,9,8,4]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,2,5,7]⟩]

private def t287 : St :=
  .finish [⟨0, [1,9,8,4]⟩, ⟨0, [2,4,5,7]⟩, ⟨0, [3,2,6,5]⟩]

private def t288 : St :=
  .finish [⟨0, [1,9,8,4]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,2,7,5]⟩]

private def t289 : St :=
  .switch 0 2 1 (fun z => match z.val with | 5 => t286 | 6 => t287 | 7 => t288 | _ => .finish [])

private def t290 : St :=
  .switch 1 4 0 (fun z => match z.val with | 5 => t281 | 8 => t285 | 9 => t289 | _ => .finish [])

private def t291 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [5,9,10,8]⟩]

private def t292 : St :=
  .finish [⟨0, [2,8,10,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,5,6,8]⟩]

private def t293 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [5,6,10,8]⟩]

private def t294 : St :=
  .switch 6 9 0 (fun z => match z.val with | 5 => t291 | 8 => t292 | 10 => t293 | _ => .finish [])

private def t295 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,10,8]⟩, ⟨0, [5,6,10,9]⟩]

private def t296 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,10,9]⟩, ⟨0, [5,6,1,8]⟩]

private def t297 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,10,8]⟩, ⟨0, [5,6,1,9]⟩]

private def t298 : St :=
  .switch 1 10 2 (fun z => match z.val with | 6 => t295 | 8 => t296 | 9 => t297 | _ => .finish [])

private def t299 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,1,9]⟩, ⟨0, [5,9,10,8]⟩]

private def t300 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,1,9]⟩, ⟨0, [5,6,10,8]⟩]

private def t301 : St :=
  .switch 6 9 0 (fun z => match z.val with | 1 => t298 | 5 => t299 | 10 => t300 | _ => .finish [])

private def t302 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,5,9,8]⟩]

private def t303 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,5,6,8]⟩]

private def t304 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,5,6,10]⟩]

private def t305 : St :=
  .finish [⟨0, [2,4,5,7]⟩, ⟨0, [3,2,1,10]⟩, ⟨0, [5,6,8,9]⟩]

private def t306 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,5,6,10]⟩]

private def t307 : St :=
  .switch 8 10 0 (fun z => match z.val with | 1 => t304 | 6 => t305 | 9 => t306 | _ => .finish [])

private def t308 : St :=
  .switch 6 9 0 (fun z => match z.val with | 5 => t302 | 8 => t303 | 10 => t307 | _ => .finish [])

private def t309 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t294 | 9 => t301 | 10 => t308 | _ => .finish [])

private def t310 : St :=
  .finish [⟨0, [1,2,4,9]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,5,4]⟩]

private def t311 : St :=
  .finish [⟨0, [1,2,4,9]⟩, ⟨0, [2,8,7,6]⟩, ⟨0, [3,2,5,4]⟩]

private def t312 : St :=
  .finish [⟨0, [1,2,7,6]⟩, ⟨0, [2,4,7,8]⟩, ⟨0, [3,2,9,4]⟩]

private def t313 : St :=
  .finish [⟨0, [1,2,7,8]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,2,9,4]⟩]

private def t314 : St :=
  .finish [⟨0, [1,2,7,6]⟩, ⟨0, [2,4,5,8]⟩, ⟨0, [3,2,9,4]⟩]

private def t315 : St :=
  .switch 5 7 2 (fun z => match z.val with | 4 => t312 | 6 => t313 | 8 => t314 | _ => .finish [])

private def t316 : St :=
  .switch 0 2 5 (fun z => match z.val with | 6 => t310 | 8 => t311 | 9 => t315 | _ => .finish [])

private def t317 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,3,7,9]⟩, ⟨1, [2,4,5,3]⟩]

private def t318 : St :=
  .finish [⟨0, [1,6,7,9]⟩, ⟨0, [2,3,8,7]⟩, ⟨1, [2,4,5,3]⟩]

private def t319 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,3,9,7]⟩, ⟨1, [2,4,5,3]⟩]

private def t320 : St :=
  .switch 0 3 5 (fun z => match z.val with | 7 => t317 | 8 => t318 | 9 => t319 | _ => .finish [])

private def t321 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,1,5,4]⟩, ⟨0, [3,2,7,9]⟩]

private def t322 : St :=
  .finish [⟨0, [1,6,7,9]⟩, ⟨0, [2,1,5,4]⟩, ⟨0, [3,2,8,7]⟩]

private def t323 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,1,5,4]⟩, ⟨0, [3,2,9,7]⟩]

private def t324 : St :=
  .switch 0 2 4 (fun z => match z.val with | 7 => t321 | 8 => t322 | 9 => t323 | _ => .finish [])

private def t325 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,1,7,9]⟩, ⟨0, [3,2,4,5]⟩]

private def t326 : St :=
  .finish [⟨0, [1,6,7,9]⟩, ⟨0, [2,1,8,7]⟩, ⟨0, [3,2,4,5]⟩]

private def t327 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,1,9,7]⟩, ⟨0, [3,2,4,5]⟩]

private def t328 : St :=
  .switch 0 1 6 (fun z => match z.val with | 3 => t320 | 5 => t324 | 7 => t325 | 8 => t326 | 9 => t327 | _ => .finish [])

private def t329 : St :=
  .finish [⟨0, [2,1,9,10]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,6,9]⟩]

private def t330 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,2,9,10]⟩, ⟨0, [8,7,6,9]⟩]

private def t331 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,9,10]⟩, ⟨0, [8,7,6,9]⟩]

private def t332 : St :=
  .finish [⟨0, [1,5,9,10]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,6,9]⟩]

private def t333 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,5,9,10]⟩, ⟨0, [8,7,6,9]⟩]

private def t334 : St :=
  .switch 2 5 0 (fun z => match z.val with | 1 => t332 | 3 => t333 | 9 => t330 | _ => .finish [])

private def t335 : St :=
  .finish [⟨0, [2,7,6,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,8,9,10]⟩]

private def t336 : St :=
  .finish [⟨0, [2,1,6,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,8,9,10]⟩]

private def t337 : St :=
  .finish [⟨0, [2,1,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [7,6,9,10]⟩]

private def t338 : St :=
  .switch 1 7 0 (fun z => match z.val with | 2 => t335 | 6 => t336 | 8 => t337 | _ => .finish [])

private def t339 : St :=
  .switch 0 9 6 (fun z => match z.val with | 1 => t329 | 2 => t330 | 3 => t331 | 5 => t334 | 8 => t338 | _ => .finish [])

private def t340 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [5,4,3,6]⟩]

private def t341 : St :=
  .finish [⟨0, [1,3,4,5]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,4,6]⟩]

private def t342 : St :=
  .finish [⟨0, [1,4,2,6]⟩, ⟨0, [2,3,4,5]⟩, ⟨0, [3,1,7,8]⟩]

private def t343 : St :=
  .switch 1 6 2 (fun z => match z.val with | 3 => t340 | 4 => t341 | 7 => t342 | _ => .finish [])

private def t344 : St :=
  .finish [⟨0, [3,2,7,6]⟩, ⟨0, [5,1,7,8]⟩, ⟨1, [2,4,5,3]⟩]

private def t345 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [5,3,7,8]⟩, ⟨1, [3,2,4,5]⟩]

private def t346 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,5,7,8]⟩, ⟨1, [3,2,4,5]⟩]

private def t347 : St :=
  .switch 0 7 1 (fun z => match z.val with | 2 => t344 | 3 => t345 | 5 => t346 | _ => .finish [])

private def t348 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,1,6]⟩, ⟨0, [3,6,7,8]⟩]

private def t349 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,3,7,6]⟩, ⟨0, [3,1,7,8]⟩]

private def t350 : St :=
  .finish [⟨0, [1,9,3,2]⟩, ⟨0, [3,6,7,8]⟩, ⟨0, [5,4,2,6]⟩]

private def t351 : St :=
  .finish [⟨0, [1,9,3,2]⟩, ⟨0, [3,1,7,8]⟩, ⟨0, [5,4,2,6]⟩]

private def t352 : St :=
  .finish [⟨0, [1,3,9,6]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t353 : St :=
  .switch 1 6 2 (fun z => match z.val with | 3 => t350 | 7 => t351 | 9 => t352 | _ => .finish [])

private def t354 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,1,4,5]⟩, ⟨0, [3,2,4,6]⟩]

private def t355 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [5,4,7,8]⟩]

private def t356 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [5,4,9,6]⟩]

private def t357 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [5,4,9,8]⟩]

private def t358 : St :=
  .switch 7 9 1 (fun z => match z.val with | 4 => t355 | 6 => t356 | 8 => t357 | _ => .finish [])

private def t359 : St :=
  .finish [⟨0, [1,5,4,2]⟩, ⟨0, [3,2,1,6]⟩, ⟨0, [5,6,7,8]⟩]

private def t360 : St :=
  .finish [⟨0, [1,5,7,6]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t361 : St :=
  .finish [⟨0, [1,5,7,6]⟩, ⟨0, [2,1,9,5]⟩, ⟨0, [3,2,7,8]⟩]

private def t362 : St :=
  .finish [⟨0, [1,5,4,6]⟩, ⟨0, [2,1,9,5]⟩, ⟨0, [3,2,7,8]⟩]

private def t363 : St :=
  .finish [⟨0, [1,5,4,8]⟩, ⟨0, [2,1,9,5]⟩, ⟨0, [3,2,7,6]⟩]

private def t364 : St :=
  .switch 4 7 2 (fun z => match z.val with | 5 => t361 | 6 => t362 | 8 => t363 | _ => .finish [])

private def t365 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,1,9,6]⟩, ⟨0, [3,2,4,5]⟩]

private def t366 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t367 : St :=
  .finish [⟨0, [1,10,9,6]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t368 : St :=
  .finish [⟨0, [1,10,9,8]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩]

private def t369 : St :=
  .finish [⟨0, [1,10,7,6]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t370 : St :=
  .switch 7 9 1 (fun z => match z.val with | 6 => t367 | 8 => t368 | 10 => t369 | _ => .finish [])

private def t371 : St :=
  .finish [⟨0, [1,2,7,6]⟩, ⟨0, [2,5,7,8]⟩, ⟨0, [3,2,9,5]⟩]

private def t372 : St :=
  .finish [⟨0, [1,2,7,8]⟩, ⟨0, [2,5,4,6]⟩, ⟨0, [3,2,9,5]⟩]

private def t373 : St :=
  .finish [⟨0, [1,2,7,6]⟩, ⟨0, [2,5,4,8]⟩, ⟨0, [3,2,9,5]⟩]

private def t374 : St :=
  .switch 4 7 2 (fun z => match z.val with | 5 => t371 | 6 => t372 | 8 => t373 | _ => .finish [])

private def t375 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,9,6]⟩]

private def t376 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,9,7,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t377 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,10,9,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t378 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,10,9,8]⟩, ⟨0, [3,2,7,6]⟩]

private def t379 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [2,10,7,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t380 : St :=
  .switch 7 9 2 (fun z => match z.val with | 6 => t377 | 8 => t378 | 10 => t379 | _ => .finish [])

private def t381 : St :=
  .finish [⟨0, [3,2,7,8]⟩, ⟨0, [5,4,9,6]⟩, ⟨1, [2,4,6,7]⟩]

private def t382 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [5,4,9,6]⟩, ⟨2, [3,7,6,4]⟩]

private def t383 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,6]⟩, ⟨4, [5,7,6,9]⟩]

private def t384 : St :=
  .switch 0 7 1 (fun z => match z.val with | 2 => t381 | 3 => t382 | 5 => t383 | _ => .finish [])

private def t385 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,4,9]⟩]

private def t386 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,9,7,6]⟩, ⟨0, [8,7,4,9]⟩]

private def t387 : St :=
  .finish [⟨0, [1,2,4,5]⟩, ⟨0, [3,2,7,6]⟩, ⟨0, [8,7,4,9]⟩]

private def t388 : St :=
  .switch 2 9 0 (fun z => match z.val with | 1 => t385 | 3 => t386 | 7 => t387 | _ => .finish [])

private def t389 : St :=
  .finish [⟨0, [2,4,7,8]⟩, ⟨0, [3,2,1,5]⟩, ⟨0, [4,10,9,6]⟩]

private def t390 : St :=
  .finish [⟨0, [2,4,7,6]⟩, ⟨0, [3,2,1,5]⟩, ⟨0, [4,10,9,8]⟩]

private def t391 : St :=
  .finish [⟨0, [2,4,7,6]⟩, ⟨0, [3,2,1,5]⟩, ⟨0, [4,10,7,8]⟩]

private def t392 : St :=
  .switch 7 9 4 (fun z => match z.val with | 6 => t389 | 8 => t390 | 10 => t391 | _ => .finish [])

private def t393 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,10,9,6]⟩]

private def t394 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,10,9,8]⟩]

private def t395 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,10,7,8]⟩]

private def t396 : St :=
  .switch 7 9 1 (fun z => match z.val with | 6 => t393 | 8 => t394 | 10 => t395 | _ => .finish [])

private def t397 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,9,10,6]⟩]

private def t398 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,9,10,8]⟩]

private def t399 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [4,9,7,8]⟩]

private def t400 : St :=
  .switch 7 10 1 (fun z => match z.val with | 6 => t397 | 8 => t398 | 9 => t399 | _ => .finish [])

private def t401 : St :=
  .switch 1 4 0 (fun z => match z.val with | 5 => t392 | 9 => t396 | 10 => t400 | _ => .finish [])

private def t402 : St :=
  .finish [⟨0, [3,2,9,6]⟩, ⟨0, [5,6,7,8]⟩, ⟨1, [2,4,5,9]⟩]

private def t403 : St :=
  .finish [⟨0, [2,1,9,6]⟩, ⟨0, [5,6,7,8]⟩, ⟨2, [3,9,5,4]⟩]

private def t404 : St :=
  .finish [⟨0, [2,1,9,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨5, [6,7,8,9]⟩]

private def t405 : St :=
  .switch 0 9 1 (fun z => match z.val with | 2 => t402 | 3 => t403 | 8 => t404 | _ => .finish [])

private def t406 : St :=
  .finish [⟨0, [3,2,7,6]⟩, ⟨0, [5,9,7,8]⟩, ⟨1, [2,4,5,7]⟩]

private def t407 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [5,9,7,8]⟩, ⟨2, [3,7,5,4]⟩]

private def t408 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,5,9]⟩]

private def t409 : St :=
  .switch 0 7 1 (fun z => match z.val with | 2 => t406 | 3 => t407 | 9 => t408 | _ => .finish [])

private def t410 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,5,7,8]⟩, ⟨0, [5,10,9,6]⟩]

private def t411 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,5,7,6]⟩, ⟨0, [5,10,9,8]⟩]

private def t412 : St :=
  .finish [⟨0, [1,4,2,3]⟩, ⟨0, [2,5,7,6]⟩, ⟨0, [5,10,7,8]⟩]

private def t413 : St :=
  .switch 7 9 5 (fun z => match z.val with | 6 => t410 | 8 => t411 | 10 => t412 | _ => .finish [])

private def t414 : St :=
  .finish [⟨0, [1,9,10,5]⟩, ⟨0, [2,5,7,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t415 : St :=
  .finish [⟨0, [1,9,10,5]⟩, ⟨0, [2,5,4,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t416 : St :=
  .finish [⟨0, [1,9,10,5]⟩, ⟨0, [2,5,4,8]⟩, ⟨0, [3,2,7,6]⟩]

private def t417 : St :=
  .switch 4 7 2 (fun z => match z.val with | 5 => t414 | 6 => t415 | 8 => t416 | _ => .finish [])

private def t418 : St :=
  .finish [⟨0, [1,10,9,5]⟩, ⟨0, [2,5,7,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t419 : St :=
  .finish [⟨0, [1,10,9,5]⟩, ⟨0, [2,5,4,6]⟩, ⟨0, [3,2,7,8]⟩]

private def t420 : St :=
  .finish [⟨0, [1,10,9,5]⟩, ⟨0, [2,5,4,8]⟩, ⟨0, [3,2,7,6]⟩]

private def t421 : St :=
  .switch 4 7 2 (fun z => match z.val with | 5 => t418 | 6 => t419 | 8 => t420 | _ => .finish [])

private def t422 : St :=
  .switch 1 5 2 (fun z => match z.val with | 4 => t413 | 9 => t417 | 10 => t421 | _ => .finish [])

private def t423 : St :=
  .finish [⟨0, [1,7,8,6]⟩, ⟨0, [2,6,9,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t424 : St :=
  .finish [⟨0, [1,8,7,6]⟩, ⟨0, [2,6,9,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t425 : St :=
  .finish [⟨0, [1,9,8,6]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t426 : St :=
  .switch 1 6 2 (fun z => match z.val with | 7 => t423 | 8 => t424 | 9 => t425 | _ => .finish [])

private def t427 : St :=
  .finish [⟨0, [1,9,10,6]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t428 : St :=
  .finish [⟨0, [1,9,6,2]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,10,9,8]⟩]

private def t429 : St :=
  .finish [⟨0, [1,9,6,2]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,10,7,8]⟩]

private def t430 : St :=
  .switch 7 9 1 (fun z => match z.val with | 6 => t427 | 8 => t428 | 10 => t429 | _ => .finish [])

private def t431 : St :=
  .finish [⟨0, [1,10,9,6]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [3,2,4,5]⟩]

private def t432 : St :=
  .switch 1 6 2 (fun z => match z.val with | 7 => t430 | 9 => t427 | 10 => t431 | _ => .finish [])

private def t433 : St :=
  .finish [⟨0, [2,9,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,10,9]⟩]

private def t434 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,10,9]⟩]

private def t435 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,10,7,9]⟩]

private def t436 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,10,7,9]⟩]

private def t437 : St :=
  .switch 7 10 1 (fun z => match z.val with | 6 => t435 | 8 => t436 | 9 => t434 | _ => .finish [])

private def t438 : St :=
  .switch 1 9 0 (fun z => match z.val with | 2 => t433 | 7 => t434 | 10 => t437 | _ => .finish [])

private def t439 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t440 : St :=
  .finish [⟨0, [2,9,7,8]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t441 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t442 : St :=
  .switch 7 10 6 (fun z => match z.val with | 8 => t439 | 9 => t440 | 11 => t441 | _ => .finish [])

private def t443 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t444 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t445 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t446 : St :=
  .switch 7 10 1 (fun z => match z.val with | 6 => t443 | 8 => t444 | 11 => t445 | _ => .finish [])

private def t447 : St :=
  .finish [⟨0, [2,1,7,8]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [6,11,10,9]⟩]

private def t448 : St :=
  .finish [⟨0, [2,1,7,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨0, [8,11,10,9]⟩]

private def t449 : St :=
  .switch 7 11 1 (fun z => match z.val with | 6 => t447 | 8 => t448 | 10 => t434 | _ => .finish [])

private def t450 : St :=
  .switch 1 9 0 (fun z => match z.val with | 2 => t442 | 10 => t446 | 11 => t449 | _ => .finish [])

private def t451 : St :=
  .finish [⟨0, [1,3,2,7]⟩, ⟨0, [2,4,1,5]⟩, ⟨0, [6,1,2,8]⟩]

private def t452 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,4,1,5]⟩, ⟨0, [7,1,2,8]⟩]

private def t453 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,4,1,5]⟩, ⟨0, [7,2,1,8]⟩]

private def t454 : St :=
  .switch 1 2 5 (fun z => match z.val with | 6 => t451 | 7 => t452 | 8 => t453 | _ => .finish [])

private def t455 : St :=
  .finish [⟨0, [1,3,2,7]⟩, ⟨0, [2,5,1,4]⟩, ⟨0, [6,1,2,8]⟩]

private def t456 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,5,1,4]⟩, ⟨0, [7,1,2,8]⟩]

private def t457 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,5,1,4]⟩, ⟨0, [7,2,1,8]⟩]

private def t458 : St :=
  .switch 1 2 4 (fun z => match z.val with | 6 => t455 | 7 => t456 | 8 => t457 | _ => .finish [])

private def t459 : St :=
  .finish [⟨0, [1,3,2,7]⟩, ⟨0, [2,6,1,4]⟩, ⟨0, [5,1,2,8]⟩]

private def t460 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,6,1,4]⟩, ⟨0, [7,1,2,8]⟩]

private def t461 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,6,1,4]⟩, ⟨0, [7,2,1,8]⟩]

private def t462 : St :=
  .switch 1 2 4 (fun z => match z.val with | 5 => t459 | 7 => t460 | 8 => t461 | _ => .finish [])

private def t463 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,7,1,4]⟩, ⟨0, [5,1,2,8]⟩]

private def t464 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,7,1,4]⟩, ⟨0, [6,1,2,8]⟩]

private def t465 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,7,1,4]⟩, ⟨0, [6,2,1,8]⟩]

private def t466 : St :=
  .switch 1 2 4 (fun z => match z.val with | 5 => t463 | 6 => t464 | 8 => t465 | _ => .finish [])

private def t467 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [2,8,1,4]⟩, ⟨0, [5,1,2,7]⟩]

private def t468 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,8,1,4]⟩, ⟨0, [6,1,2,7]⟩]

private def t469 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,8,1,4]⟩, ⟨0, [6,2,1,7]⟩]

private def t470 : St :=
  .switch 1 2 4 (fun z => match z.val with | 5 => t467 | 6 => t468 | 7 => t469 | _ => .finish [])

private def t471 : St :=
  .switch 0 1 3 (fun z => match z.val with | 4 => t454 | 5 => t458 | 6 => t462 | 7 => t466 | 8 => t470 | _ => .finish [])

private def t472 : St :=
  .finish [⟨0, [6,2,1,8]⟩, ⟨0, [7,2,4,9]⟩, ⟨2, [3,8,9,5]⟩]

private def t473 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨0, [7,2,4,9]⟩, ⟨2, [3,8,9,6]⟩]

private def t474 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨0, [6,2,4,9]⟩, ⟨2, [3,8,9,7]⟩]

private def t475 : St :=
  .switch 0 9 4 (fun z => match z.val with | 5 => t472 | 6 => t473 | 7 => t474 | _ => .finish [])

private def t476 : St :=
  .finish [⟨0, [6,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [4,8,9,5]⟩]

private def t477 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [4,8,9,6]⟩]

private def t478 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨0, [6,2,3,9]⟩, ⟨2, [4,8,9,7]⟩]

private def t479 : St :=
  .switch 0 9 3 (fun z => match z.val with | 5 => t476 | 6 => t477 | 7 => t478 | _ => .finish [])

private def t480 : St :=
  .finish [⟨0, [6,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [4,9,8,5]⟩]

private def t481 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [5,8,9,6]⟩]

private def t482 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [6,2,3,9]⟩, ⟨2, [5,8,9,7]⟩]

private def t483 : St :=
  .switch 0 9 3 (fun z => match z.val with | 4 => t480 | 6 => t481 | 7 => t482 | _ => .finish [])

private def t484 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [4,9,8,6]⟩]

private def t485 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [7,2,3,9]⟩, ⟨2, [5,9,8,6]⟩]

private def t486 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [5,2,3,9]⟩, ⟨2, [6,8,9,7]⟩]

private def t487 : St :=
  .switch 0 9 3 (fun z => match z.val with | 4 => t484 | 5 => t485 | 7 => t486 | _ => .finish [])

private def t488 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨0, [6,2,3,9]⟩, ⟨2, [4,9,8,7]⟩]

private def t489 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [6,2,3,9]⟩, ⟨2, [5,9,8,7]⟩]

private def t490 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [5,2,3,9]⟩, ⟨2, [6,9,8,7]⟩]

private def t491 : St :=
  .switch 0 9 3 (fun z => match z.val with | 4 => t488 | 5 => t489 | 6 => t490 | _ => .finish [])

private def t492 : St :=
  .switch 0 8 1 (fun z => match z.val with | 3 => t475 | 4 => t479 | 5 => t483 | 6 => t487 | 7 => t491 | _ => .finish [])

private def t493 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [3,1,2,6]⟩, ⟨0, [7,2,3,8]⟩]

private def t494 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [3,8,2,6]⟩, ⟨0, [7,2,1,8]⟩]

private def t495 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [3,4,2,6]⟩, ⟨0, [7,2,1,8]⟩]

private def t496 : St :=
  .switch 4 8 0 (fun z => match z.val with | 1 => t493 | 2 => t494 | 3 => t495 | _ => .finish [])

private def t497 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [7,2,1,8]⟩, ⟨2, [4,8,9,5]⟩]

private def t498 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [7,2,1,8]⟩, ⟨2, [4,8,9,6]⟩]

private def t499 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [6,2,1,8]⟩, ⟨2, [4,8,9,7]⟩]

private def t500 : St :=
  .switch 0 9 1 (fun z => match z.val with | 5 => t497 | 6 => t498 | 7 => t499 | _ => .finish [])

private def t501 : St :=
  .finish [⟨0, [1,3,2,6]⟩, ⟨0, [7,2,4,8]⟩, ⟨1, [2,5,8,9]⟩]

private def t502 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [7,2,4,8]⟩, ⟨1, [2,6,8,9]⟩]

private def t503 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [6,2,4,8]⟩, ⟨1, [2,7,8,9]⟩]

private def t504 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [6,2,1,9]⟩, ⟨0, [7,2,4,8]⟩]

private def t505 : St :=
  .switch 0 8 4 (fun z => match z.val with | 1 => t500 | 5 => t501 | 6 => t502 | 7 => t503 | 9 => t504 | _ => .finish [])

private def t506 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [6,2,1,8]⟩, ⟨0, [7,2,8,9]⟩]

private def t507 : St :=
  .finish [⟨0, [1,8,2,5]⟩, ⟨0, [6,2,1,9]⟩, ⟨0, [7,2,9,8]⟩]

private def t508 : St :=
  .finish [⟨0, [1,8,2,5]⟩, ⟨0, [6,2,1,9]⟩, ⟨0, [7,2,4,8]⟩]

private def t509 : St :=
  .switch 4 9 0 (fun z => match z.val with | 1 => t506 | 2 => t507 | 8 => t508 | _ => .finish [])

private def t510 : St :=
  .finish [⟨0, [1,4,2,6]⟩, ⟨0, [7,2,5,8]⟩, ⟨1, [8,2,3,9]⟩]

private def t511 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [7,2,6,8]⟩, ⟨1, [8,2,3,9]⟩]

private def t512 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [6,2,7,8]⟩, ⟨1, [8,2,3,9]⟩]

private def t513 : St :=
  .switch 0 8 2 (fun z => match z.val with | 5 => t510 | 6 => t511 | 7 => t512 | _ => .finish [])

private def t514 : St :=
  .finish [⟨0, [1,4,2,6]⟩, ⟨0, [7,2,1,8]⟩, ⟨1, [5,2,3,9]⟩]

private def t515 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [7,2,1,8]⟩, ⟨1, [6,2,3,9]⟩]

private def t516 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [6,2,1,8]⟩, ⟨1, [7,2,3,9]⟩]

private def t517 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [6,2,1,8]⟩, ⟨0, [7,2,3,9]⟩]

private def t518 : St :=
  .switch 0 1 4 (fun z => match z.val with | 2 => t513 | 5 => t514 | 6 => t515 | 7 => t516 | 9 => t517 | _ => .finish [])

private def t519 : St :=
  .switch 3 8 0 (fun z => match z.val with | 1 => t505 | 2 => t509 | 9 => t518 | _ => .finish [])

private def t520 : St :=
  .finish [⟨0, [5,2,8,9]⟩, ⟨0, [6,2,9,10]⟩, ⟨0, [7,2,10,8]⟩]

private def t521 : St :=
  .finish [⟨0, [5,2,4,8]⟩, ⟨0, [6,2,8,9]⟩, ⟨0, [7,2,9,10]⟩]

private def t522 : St :=
  .finish [⟨0, [5,2,4,9]⟩, ⟨0, [6,2,8,10]⟩, ⟨0, [7,2,9,8]⟩]

private def t523 : St :=
  .switch 4 10 0 (fun z => match z.val with | 2 => t520 | 8 => t521 | 9 => t522 | _ => .finish [])

private def t524 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨0, [7,2,4,9]⟩, ⟨2, [5,9,10,8]⟩]

private def t525 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨0, [7,2,4,9]⟩, ⟨2, [6,9,10,8]⟩]

private def t526 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨0, [6,2,4,9]⟩, ⟨2, [7,9,10,8]⟩]

private def t527 : St :=
  .finish [⟨0, [7,2,4,9]⟩, ⟨2, [3,8,10,5]⟩, ⟨2, [6,10,9,8]⟩]

private def t528 : St :=
  .finish [⟨0, [6,2,4,9]⟩, ⟨2, [3,8,10,5]⟩, ⟨2, [7,10,9,8]⟩]

private def t529 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨0, [7,2,4,9]⟩, ⟨2, [5,10,9,8]⟩]

private def t530 : St :=
  .switch 0 10 5 (fun z => match z.val with | 6 => t527 | 7 => t528 | 8 => t529 | _ => .finish [])

private def t531 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨0, [6,2,4,9]⟩, ⟨0, [7,2,8,10]⟩]

private def t532 : St :=
  .switch 0 9 4 (fun z => match z.val with | 5 => t524 | 6 => t525 | 7 => t526 | 8 => t530 | 10 => t531 | _ => .finish [])

private def t533 : St :=
  .finish [⟨0, [6,2,4,8]⟩, ⟨0, [7,2,5,9]⟩, ⟨2, [3,10,8,9]⟩]

private def t534 : St :=
  .finish [⟨0, [5,2,4,8]⟩, ⟨0, [7,2,6,9]⟩, ⟨2, [3,10,8,9]⟩]

private def t535 : St :=
  .finish [⟨0, [5,2,4,8]⟩, ⟨0, [6,2,7,9]⟩, ⟨2, [3,10,8,9]⟩]

private def t536 : St :=
  .switch 0 9 2 (fun z => match z.val with | 5 => t533 | 6 => t534 | 7 => t535 | _ => .finish [])

private def t537 : St :=
  .finish [⟨0, [6,2,4,8]⟩, ⟨0, [7,2,8,9]⟩, ⟨2, [3,10,8,5]⟩]

private def t538 : St :=
  .finish [⟨0, [5,2,4,8]⟩, ⟨0, [7,2,8,9]⟩, ⟨2, [3,10,8,6]⟩]

private def t539 : St :=
  .finish [⟨0, [5,2,4,8]⟩, ⟨0, [6,2,8,9]⟩, ⟨2, [3,10,8,7]⟩]

private def t540 : St :=
  .finish [⟨0, [5,2,3,10]⟩, ⟨0, [6,2,4,8]⟩, ⟨0, [7,2,8,9]⟩]

private def t541 : St :=
  .switch 0 8 4 (fun z => match z.val with | 2 => t536 | 5 => t537 | 6 => t538 | 7 => t539 | 10 => t540 | _ => .finish [])

private def t542 : St :=
  .switch 3 9 0 (fun z => match z.val with | 2 => t523 | 8 => t532 | 10 => t541 | _ => .finish [])

private def t543 : St :=
  .finish [⟨0, [7,2,3,8]⟩, ⟨1, [2,5,10,9]⟩, ⟨2, [4,8,10,6]⟩]

private def t544 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨1, [2,5,10,9]⟩, ⟨2, [4,8,10,7]⟩]

private def t545 : St :=
  .finish [⟨0, [6,2,1,9]⟩, ⟨0, [7,2,3,8]⟩, ⟨2, [4,8,10,5]⟩]

private def t546 : St :=
  .switch 0 10 5 (fun z => match z.val with | 6 => t543 | 7 => t544 | 9 => t545 | _ => .finish [])

private def t547 : St :=
  .finish [⟨0, [7,2,3,8]⟩, ⟨1, [2,4,10,9]⟩, ⟨2, [5,8,10,6]⟩]

private def t548 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨1, [2,4,10,9]⟩, ⟨2, [5,8,10,7]⟩]

private def t549 : St :=
  .finish [⟨0, [6,2,1,9]⟩, ⟨0, [7,2,3,8]⟩, ⟨2, [4,10,8,5]⟩]

private def t550 : St :=
  .switch 0 10 4 (fun z => match z.val with | 6 => t547 | 7 => t548 | 9 => t549 | _ => .finish [])

private def t551 : St :=
  .finish [⟨0, [7,2,3,8]⟩, ⟨1, [2,4,10,9]⟩, ⟨2, [5,10,8,6]⟩]

private def t552 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨1, [2,4,10,9]⟩, ⟨2, [6,8,10,7]⟩]

private def t553 : St :=
  .finish [⟨0, [5,2,1,9]⟩, ⟨0, [7,2,3,8]⟩, ⟨2, [4,10,8,6]⟩]

private def t554 : St :=
  .switch 0 10 4 (fun z => match z.val with | 5 => t551 | 7 => t552 | 9 => t553 | _ => .finish [])

private def t555 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨1, [2,4,10,9]⟩, ⟨2, [5,10,8,7]⟩]

private def t556 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨1, [2,4,10,9]⟩, ⟨2, [6,10,8,7]⟩]

private def t557 : St :=
  .finish [⟨0, [5,2,1,9]⟩, ⟨0, [6,2,3,8]⟩, ⟨2, [4,10,8,7]⟩]

private def t558 : St :=
  .switch 0 10 4 (fun z => match z.val with | 5 => t555 | 6 => t556 | 9 => t557 | _ => .finish [])

private def t559 : St :=
  .finish [⟨0, [2,1,9,10]⟩, ⟨0, [4,5,2,6]⟩, ⟨0, [7,2,3,8]⟩]

private def t560 : St :=
  .finish [⟨0, [4,6,2,7]⟩, ⟨0, [8,3,2,10]⟩, ⟨1, [2,5,10,9]⟩]

private def t561 : St :=
  .finish [⟨0, [4,5,2,7]⟩, ⟨0, [8,3,2,10]⟩, ⟨1, [2,6,10,9]⟩]

private def t562 : St :=
  .finish [⟨0, [4,5,2,7]⟩, ⟨0, [8,3,2,10]⟩, ⟨1, [2,6,4,9]⟩]

private def t563 : St :=
  .switch 4 10 2 (fun z => match z.val with | 5 => t560 | 6 => t561 | 9 => t562 | _ => .finish [])

private def t564 : St :=
  .finish [⟨0, [4,7,2,6]⟩, ⟨0, [8,3,2,10]⟩, ⟨1, [2,5,10,9]⟩]

private def t565 : St :=
  .finish [⟨0, [4,5,2,6]⟩, ⟨0, [8,3,2,10]⟩, ⟨1, [2,7,10,9]⟩]

private def t566 : St :=
  .finish [⟨0, [4,5,2,6]⟩, ⟨0, [8,3,2,10]⟩, ⟨1, [2,7,4,9]⟩]

private def t567 : St :=
  .switch 4 10 2 (fun z => match z.val with | 5 => t564 | 7 => t565 | 9 => t566 | _ => .finish [])

private def t568 : St :=
  .finish [⟨0, [7,2,4,10]⟩, ⟨1, [2,6,10,9]⟩, ⟨2, [3,8,4,5]⟩]

private def t569 : St :=
  .finish [⟨0, [6,2,4,10]⟩, ⟨1, [2,7,10,9]⟩, ⟨2, [3,8,4,5]⟩]

private def t570 : St :=
  .finish [⟨0, [6,2,1,9]⟩, ⟨0, [7,2,4,10]⟩, ⟨2, [3,8,4,5]⟩]

private def t571 : St :=
  .switch 0 10 4 (fun z => match z.val with | 6 => t568 | 7 => t569 | 9 => t570 | _ => .finish [])

private def t572 : St :=
  .finish [⟨0, [4,5,2,6]⟩, ⟨0, [7,2,3,8]⟩, ⟨1, [2,4,10,9]⟩]

private def t573 : St :=
  .switch 0 4 5 (fun z => match z.val with | 2 => t559 | 6 => t563 | 7 => t567 | 8 => t571 | 10 => t572 | _ => .finish [])

private def t574 : St :=
  .switch 0 8 3 (fun z => match z.val with | 4 => t546 | 5 => t550 | 6 => t554 | 7 => t558 | 10 => t573 | _ => .finish [])

private def t575 : St :=
  .finish [⟨0, [7,2,3,8]⟩, ⟨1, [2,5,9,10]⟩, ⟨2, [4,8,9,6]⟩]

private def t576 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨1, [2,5,9,10]⟩, ⟨2, [4,8,9,7]⟩]

private def t577 : St :=
  .finish [⟨0, [6,2,1,10]⟩, ⟨0, [7,2,3,8]⟩, ⟨2, [4,8,9,5]⟩]

private def t578 : St :=
  .switch 0 9 5 (fun z => match z.val with | 6 => t575 | 7 => t576 | 10 => t577 | _ => .finish [])

private def t579 : St :=
  .finish [⟨0, [7,2,3,8]⟩, ⟨1, [2,4,9,10]⟩, ⟨2, [5,8,9,6]⟩]

private def t580 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨1, [2,4,9,10]⟩, ⟨2, [5,8,9,7]⟩]

private def t581 : St :=
  .finish [⟨0, [6,2,1,10]⟩, ⟨0, [7,2,3,8]⟩, ⟨2, [4,9,8,5]⟩]

private def t582 : St :=
  .switch 0 9 4 (fun z => match z.val with | 6 => t579 | 7 => t580 | 10 => t581 | _ => .finish [])

private def t583 : St :=
  .finish [⟨0, [7,2,3,8]⟩, ⟨1, [2,4,9,10]⟩, ⟨2, [5,9,8,6]⟩]

private def t584 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨1, [2,4,9,10]⟩, ⟨2, [6,8,9,7]⟩]

private def t585 : St :=
  .finish [⟨0, [5,2,1,10]⟩, ⟨0, [7,2,3,8]⟩, ⟨2, [4,9,8,6]⟩]

private def t586 : St :=
  .switch 0 9 4 (fun z => match z.val with | 5 => t583 | 7 => t584 | 10 => t585 | _ => .finish [])

private def t587 : St :=
  .finish [⟨0, [6,2,3,8]⟩, ⟨1, [2,4,9,10]⟩, ⟨2, [5,9,8,7]⟩]

private def t588 : St :=
  .finish [⟨0, [5,2,3,8]⟩, ⟨1, [2,4,9,10]⟩, ⟨2, [6,9,8,7]⟩]

private def t589 : St :=
  .finish [⟨0, [5,2,1,10]⟩, ⟨0, [6,2,3,8]⟩, ⟨2, [4,9,8,7]⟩]

private def t590 : St :=
  .switch 0 9 4 (fun z => match z.val with | 5 => t587 | 6 => t588 | 10 => t589 | _ => .finish [])

private def t591 : St :=
  .finish [⟨0, [2,1,10,9]⟩, ⟨0, [4,5,2,6]⟩, ⟨0, [7,2,3,8]⟩]

private def t592 : St :=
  .finish [⟨0, [4,6,2,7]⟩, ⟨0, [8,3,2,9]⟩, ⟨1, [2,5,9,10]⟩]

private def t593 : St :=
  .finish [⟨0, [4,5,2,7]⟩, ⟨0, [8,3,2,9]⟩, ⟨1, [2,6,9,10]⟩]

private def t594 : St :=
  .finish [⟨0, [4,5,2,7]⟩, ⟨0, [8,3,2,9]⟩, ⟨1, [2,6,4,10]⟩]

private def t595 : St :=
  .switch 4 9 2 (fun z => match z.val with | 5 => t592 | 6 => t593 | 10 => t594 | _ => .finish [])

private def t596 : St :=
  .finish [⟨0, [4,7,2,6]⟩, ⟨0, [8,3,2,9]⟩, ⟨1, [2,5,9,10]⟩]

private def t597 : St :=
  .finish [⟨0, [4,5,2,6]⟩, ⟨0, [8,3,2,9]⟩, ⟨1, [2,7,9,10]⟩]

private def t598 : St :=
  .finish [⟨0, [4,5,2,6]⟩, ⟨0, [8,3,2,9]⟩, ⟨1, [2,7,4,10]⟩]

private def t599 : St :=
  .switch 4 9 2 (fun z => match z.val with | 5 => t596 | 7 => t597 | 10 => t598 | _ => .finish [])

private def t600 : St :=
  .finish [⟨0, [7,2,4,9]⟩, ⟨1, [2,6,9,10]⟩, ⟨2, [3,8,4,5]⟩]

private def t601 : St :=
  .finish [⟨0, [6,2,4,9]⟩, ⟨1, [2,7,9,10]⟩, ⟨2, [3,8,4,5]⟩]

private def t602 : St :=
  .finish [⟨0, [6,2,1,10]⟩, ⟨0, [7,2,4,9]⟩, ⟨2, [3,8,4,5]⟩]

private def t603 : St :=
  .switch 0 9 4 (fun z => match z.val with | 6 => t600 | 7 => t601 | 10 => t602 | _ => .finish [])

private def t604 : St :=
  .finish [⟨0, [4,5,2,6]⟩, ⟨0, [7,2,3,8]⟩, ⟨1, [2,4,9,10]⟩]

private def t605 : St :=
  .switch 0 4 5 (fun z => match z.val with | 2 => t591 | 6 => t595 | 7 => t599 | 8 => t603 | 9 => t604 | _ => .finish [])

private def t606 : St :=
  .switch 0 8 3 (fun z => match z.val with | 4 => t578 | 5 => t582 | 6 => t586 | 7 => t590 | 9 => t605 | _ => .finish [])

private def t607 : St :=
  .switch 1 8 0 (fun z => match z.val with | 2 => t542 | 9 => t574 | 10 => t606 | _ => .finish [])

private def t608 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [8,7,2,9]⟩]

private def t609 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [6,3,2,9]⟩]

private def t610 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [8,3,2,9]⟩]

private def t611 : St :=
  .switch 3 7 1 (fun z => match z.val with | 2 => t608 | 6 => t609 | 8 => t610 | _ => .finish [])

private def t612 : St :=
  .finish [⟨0, [1,5,2,4]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [8,7,2,9]⟩]

private def t613 : St :=
  .finish [⟨0, [1,5,2,4]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [6,3,2,9]⟩]

private def t614 : St :=
  .finish [⟨0, [1,5,2,4]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [8,3,2,9]⟩]

private def t615 : St :=
  .switch 3 7 1 (fun z => match z.val with | 2 => t612 | 6 => t613 | 8 => t614 | _ => .finish [])

private def t616 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,3,1,4]⟩, ⟨0, [5,1,2,9]⟩]

private def t617 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,6,7,8]⟩, ⟨0, [4,1,2,9]⟩]

private def t618 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [2,3,1,4]⟩, ⟨0, [5,2,1,9]⟩]

private def t619 : St :=
  .switch 1 2 4 (fun z => match z.val with | 5 => t616 | 6 => t617 | 9 => t618 | _ => .finish [])

private def t620 : St :=
  .finish [⟨0, [1,8,7,6]⟩, ⟨0, [2,3,1,4]⟩, ⟨0, [5,1,2,9]⟩]

private def t621 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [2,8,7,6]⟩, ⟨0, [4,1,2,9]⟩]

private def t622 : St :=
  .finish [⟨0, [1,8,7,6]⟩, ⟨0, [2,3,1,4]⟩, ⟨0, [5,2,1,9]⟩]

private def t623 : St :=
  .switch 1 2 4 (fun z => match z.val with | 5 => t620 | 8 => t621 | 9 => t622 | _ => .finish [])

private def t624 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t625 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [5,2,3,6]⟩]

private def t626 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [2,1,7,6]⟩, ⟨0, [5,2,3,8]⟩]

private def t627 : St :=
  .switch 3 7 1 (fun z => match z.val with | 2 => t624 | 6 => t625 | 8 => t626 | _ => .finish [])

private def t628 : St :=
  .switch 0 1 3 (fun z => match z.val with | 4 => t611 | 5 => t615 | 6 => t619 | 8 => t623 | 9 => t627 | _ => .finish [])

private def t629 : St :=
  .finish [⟨0, [1,6,2,4]⟩, ⟨0, [3,6,7,8]⟩, ⟨0, [5,2,7,9]⟩]

private def t630 : St :=
  .finish [⟨0, [1,6,2,3]⟩, ⟨0, [4,6,7,8]⟩, ⟨0, [5,2,7,9]⟩]

private def t631 : St :=
  .finish [⟨0, [1,6,2,3]⟩, ⟨0, [4,2,7,8]⟩, ⟨0, [5,6,7,9]⟩]

private def t632 : St :=
  .switch 2 6 1 (fun z => match z.val with | 3 => t629 | 4 => t630 | 5 => t631 | _ => .finish [])

private def t633 : St :=
  .finish [⟨0, [4,2,1,9]⟩, ⟨0, [5,2,6,7]⟩, ⟨2, [3,9,7,8]⟩]

private def t634 : St :=
  .finish [⟨0, [3,2,1,9]⟩, ⟨0, [5,2,6,7]⟩, ⟨2, [4,9,7,8]⟩]

private def t635 : St :=
  .finish [⟨0, [3,2,1,9]⟩, ⟨0, [4,2,6,7]⟩, ⟨2, [5,9,7,8]⟩]

private def t636 : St :=
  .switch 0 9 1 (fun z => match z.val with | 3 => t633 | 4 => t634 | 5 => t635 | _ => .finish [])

private def t637 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [5,2,6,7]⟩, ⟨2, [3,8,7,9]⟩]

private def t638 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [5,2,6,7]⟩, ⟨2, [4,8,7,9]⟩]

private def t639 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [4,2,6,7]⟩, ⟨2, [5,8,7,9]⟩]

private def t640 : St :=
  .switch 0 8 1 (fun z => match z.val with | 3 => t637 | 4 => t638 | 5 => t639 | _ => .finish [])

private def t641 : St :=
  .switch 0 2 6 (fun z => match z.val with | 7 => t632 | 8 => t636 | 9 => t640 | _ => .finish [])

private def t642 : St :=
  .finish [⟨0, [4,2,3,9]⟩, ⟨0, [5,2,7,8]⟩, ⟨0, [6,1,9,10]⟩]

private def t643 : St :=
  .finish [⟨0, [4,2,3,9]⟩, ⟨0, [5,2,7,6]⟩, ⟨0, [8,1,9,10]⟩]

private def t644 : St :=
  .finish [⟨0, [4,2,3,9]⟩, ⟨0, [5,2,7,6]⟩, ⟨0, [8,7,9,10]⟩]

private def t645 : St :=
  .switch 1 7 2 (fun z => match z.val with | 6 => t642 | 8 => t643 | 9 => t644 | _ => .finish [])

private def t646 : St :=
  .finish [⟨0, [3,2,4,9]⟩, ⟨0, [5,2,7,8]⟩, ⟨0, [6,1,9,10]⟩]

private def t647 : St :=
  .finish [⟨0, [3,2,4,9]⟩, ⟨0, [5,2,7,6]⟩, ⟨0, [8,1,9,10]⟩]

private def t648 : St :=
  .finish [⟨0, [3,2,4,9]⟩, ⟨0, [5,2,7,6]⟩, ⟨0, [8,7,9,10]⟩]

private def t649 : St :=
  .switch 1 7 2 (fun z => match z.val with | 6 => t646 | 8 => t647 | 9 => t648 | _ => .finish [])

private def t650 : St :=
  .finish [⟨0, [3,2,5,9]⟩, ⟨0, [4,2,7,8]⟩, ⟨0, [6,1,9,10]⟩]

private def t651 : St :=
  .finish [⟨0, [3,2,5,9]⟩, ⟨0, [4,2,7,6]⟩, ⟨0, [8,1,9,10]⟩]

private def t652 : St :=
  .finish [⟨0, [3,2,5,9]⟩, ⟨0, [4,2,7,6]⟩, ⟨0, [8,7,9,10]⟩]

private def t653 : St :=
  .switch 1 7 2 (fun z => match z.val with | 6 => t650 | 8 => t651 | 9 => t652 | _ => .finish [])

private def t654 : St :=
  .finish [⟨0, [5,2,3,10]⟩, ⟨0, [8,7,6,9]⟩, ⟨1, [2,4,10,9]⟩]

private def t655 : St :=
  .finish [⟨0, [4,2,3,10]⟩, ⟨0, [8,7,6,9]⟩, ⟨1, [2,5,10,9]⟩]

private def t656 : St :=
  .finish [⟨0, [4,2,1,9]⟩, ⟨0, [5,2,3,10]⟩, ⟨6, [7,8,10,9]⟩]

private def t657 : St :=
  .switch 0 10 3 (fun z => match z.val with | 4 => t654 | 5 => t655 | 8 => t656 | _ => .finish [])

private def t658 : St :=
  .finish [⟨0, [5,2,3,10]⟩, ⟨0, [6,7,8,9]⟩, ⟨1, [2,4,10,9]⟩]

private def t659 : St :=
  .finish [⟨0, [4,2,3,10]⟩, ⟨0, [6,7,8,9]⟩, ⟨1, [2,5,10,9]⟩]

private def t660 : St :=
  .finish [⟨0, [4,2,1,9]⟩, ⟨0, [5,2,3,10]⟩, ⟨6, [7,8,9,10]⟩]

private def t661 : St :=
  .switch 0 10 3 (fun z => match z.val with | 4 => t658 | 5 => t659 | 6 => t660 | _ => .finish [])

private def t662 : St :=
  .switch 0 9 1 (fun z => match z.val with | 3 => t645 | 4 => t649 | 5 => t653 | 6 => t657 | 8 => t661 | _ => .finish [])

private def t663 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [4,1,7,8]⟩]

private def t664 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [3,1,2,4]⟩, ⟨0, [5,1,7,8]⟩]

private def t665 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [3,1,2,4]⟩, ⟨0, [5,2,7,8]⟩]

private def t666 : St :=
  .switch 1 2 0 (fun z => match z.val with | 4 => t663 | 5 => t664 | 7 => t665 | _ => .finish [])

private def t667 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [3,1,2,4]⟩, ⟨0, [5,2,3,9]⟩]

private def t668 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [3,6,7,8]⟩, ⟨0, [5,2,1,9]⟩]

private def t669 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [3,9,7,8]⟩, ⟨0, [5,2,1,9]⟩]

private def t670 : St :=
  .switch 6 9 0 (fun z => match z.val with | 1 => t667 | 3 => t668 | 7 => t669 | _ => .finish [])

private def t671 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [5,2,1,6]⟩, ⟨0, [8,7,6,9]⟩]

private def t672 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,2,9,6]⟩]

private def t673 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,2,3,6]⟩]

private def t674 : St :=
  .switch 3 9 0 (fun z => match z.val with | 1 => t671 | 2 => t672 | 6 => t673 | _ => .finish [])

private def t675 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [5,2,7,8]⟩, ⟨1, [3,2,4,7]⟩]

private def t676 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [4,2,7,8]⟩, ⟨1, [3,2,5,7]⟩]

private def t677 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [5,2,7,6]⟩, ⟨0, [8,7,1,9]⟩]

private def t678 : St :=
  .switch 0 7 2 (fun z => match z.val with | 4 => t675 | 5 => t676 | 9 => t677 | _ => .finish [])

private def t679 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [4,3,2,5]⟩]

private def t680 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [2,1,7,8]⟩, ⟨0, [4,2,3,5]⟩]

private def t681 : St :=
  .switch 2 3 0 (fun z => match z.val with | 1 => t678 | 4 => t679 | 5 => t680 | _ => .finish [])

private def t682 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [5,2,10,9]⟩, ⟨1, [3,2,4,10]⟩]

private def t683 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [4,2,10,9]⟩, ⟨1, [3,2,5,10]⟩]

private def t684 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [5,2,10,9]⟩, ⟨1, [6,7,8,10]⟩]

private def t685 : St :=
  .switch 0 10 2 (fun z => match z.val with | 4 => t682 | 5 => t683 | 8 => t684 | _ => .finish [])

private def t686 : St :=
  .finish [⟨0, [1,4,2,5]⟩, ⟨0, [3,6,7,8]⟩, ⟨0, [6,1,10,9]⟩]

private def t687 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [3,6,7,8]⟩, ⟨0, [6,1,10,9]⟩]

private def t688 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [3,1,10,9]⟩, ⟨0, [5,2,4,6]⟩]

private def t689 : St :=
  .switch 3 4 0 (fun z => match z.val with | 1 => t686 | 2 => t687 | 6 => t688 | _ => .finish [])

private def t690 : St :=
  .finish [⟨0, [1,3,2,5]⟩, ⟨0, [4,6,7,8]⟩, ⟨0, [6,1,10,9]⟩]

private def t691 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [5,6,7,8]⟩, ⟨0, [6,1,10,9]⟩]

private def t692 : St :=
  .finish [⟨0, [1,3,2,4]⟩, ⟨0, [5,2,7,8]⟩, ⟨0, [6,1,10,9]⟩]

private def t693 : St :=
  .switch 2 6 1 (fun z => match z.val with | 0 => t685 | 3 => t689 | 4 => t690 | 5 => t691 | 7 => t692 | _ => .finish [])

private def t694 : St :=
  .finish [⟨0, [1,6,7,8]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,2,9,10]⟩]

private def t695 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [5,2,1,10]⟩, ⟨0, [8,7,10,9]⟩]

private def t696 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [5,2,1,10]⟩, ⟨0, [8,7,6,9]⟩]

private def t697 : St :=
  .switch 6 10 0 (fun z => match z.val with | 1 => t694 | 7 => t695 | 9 => t696 | _ => .finish [])

private def t698 : St :=
  .finish [⟨0, [1,10,3,6]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,2,7,8]⟩]

private def t699 : St :=
  .finish [⟨0, [1,10,3,8]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,2,7,6]⟩]

private def t700 : St :=
  .finish [⟨0, [1,10,7,6]⟩, ⟨0, [4,2,1,9]⟩, ⟨0, [5,2,7,8]⟩]

private def t701 : St :=
  .switch 3 7 2 (fun z => match z.val with | 6 => t698 | 8 => t699 | 10 => t700 | _ => .finish [])

private def t702 : St :=
  .switch 3 9 0 (fun z => match z.val with | 1 => t693 | 2 => t697 | 10 => t701 | _ => .finish [])

private def t703 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [5,2,9,6]⟩, ⟨2, [3,8,7,6]⟩]

private def t704 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [5,2,9,6]⟩, ⟨2, [4,8,7,6]⟩]

private def t705 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [4,2,9,6]⟩, ⟨2, [5,8,7,6]⟩]

private def t706 : St :=
  .finish [⟨0, [5,2,1,8]⟩, ⟨2, [3,7,6,9]⟩, ⟨2, [4,7,8,6]⟩]

private def t707 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨2, [3,7,6,9]⟩, ⟨2, [5,7,8,6]⟩]

private def t708 : St :=
  .finish [⟨0, [4,2,1,8]⟩, ⟨0, [5,2,9,6]⟩, ⟨2, [3,7,8,6]⟩]

private def t709 : St :=
  .switch 0 7 3 (fun z => match z.val with | 4 => t706 | 5 => t707 | 6 => t708 | _ => .finish [])

private def t710 : St :=
  .finish [⟨0, [3,2,1,8]⟩, ⟨0, [4,2,6,7]⟩, ⟨0, [5,2,9,6]⟩]

private def t711 : St :=
  .switch 0 8 1 (fun z => match z.val with | 3 => t703 | 4 => t704 | 5 => t705 | 6 => t709 | 7 => t710 | _ => .finish [])

private def t712 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [3,9,7,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t713 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,9,7,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t714 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,2,7,6]⟩, ⟨0, [5,9,7,8]⟩]

private def t715 : St :=
  .switch 2 9 1 (fun z => match z.val with | 3 => t712 | 4 => t713 | 5 => t714 | _ => .finish [])

private def t716 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [3,9,10,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t717 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [3,9,10,8]⟩, ⟨0, [5,2,7,6]⟩]

private def t718 : St :=
  .switch 7 10 2 (fun z => match z.val with | 6 => t716 | 8 => t717 | 9 => t712 | _ => .finish [])

private def t719 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,9,10,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t720 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,9,10,8]⟩, ⟨0, [5,2,7,6]⟩]

private def t721 : St :=
  .switch 7 10 2 (fun z => match z.val with | 6 => t719 | 8 => t720 | 9 => t713 | _ => .finish [])

private def t722 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,2,7,8]⟩, ⟨0, [5,9,10,6]⟩]

private def t723 : St :=
  .finish [⟨0, [1,9,2,3]⟩, ⟨0, [4,2,7,6]⟩, ⟨0, [5,9,10,8]⟩]

private def t724 : St :=
  .switch 7 10 2 (fun z => match z.val with | 6 => t722 | 8 => t723 | 9 => t714 | _ => .finish [])

private def t725 : St :=
  .switch 2 9 1 (fun z => match z.val with | 3 => t718 | 4 => t721 | 5 => t724 | _ => .finish [])

private def t726 : St :=
  .finish [⟨0, [2,6,9,8]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [4,7,8,6]⟩]

private def t727 : St :=
  .finish [⟨0, [2,6,7,8]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [4,8,9,6]⟩]

private def t728 : St :=
  .finish [⟨0, [2,6,7,8]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [4,9,8,6]⟩]

private def t729 : St :=
  .switch 4 6 2 (fun z => match z.val with | 7 => t726 | 8 => t727 | 9 => t728 | _ => .finish [])

private def t730 : St :=
  .finish [⟨0, [2,6,9,8]⟩, ⟨0, [3,7,8,6]⟩, ⟨0, [4,1,2,5]⟩]

private def t731 : St :=
  .finish [⟨0, [2,6,7,8]⟩, ⟨0, [3,8,9,6]⟩, ⟨0, [4,1,2,5]⟩]

private def t732 : St :=
  .finish [⟨0, [2,6,7,8]⟩, ⟨0, [3,9,8,6]⟩, ⟨0, [4,1,2,5]⟩]

private def t733 : St :=
  .switch 3 6 2 (fun z => match z.val with | 7 => t730 | 8 => t731 | 9 => t732 | _ => .finish [])

private def t734 : St :=
  .finish [⟨0, [2,6,9,8]⟩, ⟨0, [3,7,8,6]⟩, ⟨0, [4,2,1,5]⟩]

private def t735 : St :=
  .finish [⟨0, [2,6,7,8]⟩, ⟨0, [3,8,9,6]⟩, ⟨0, [4,2,1,5]⟩]

private def t736 : St :=
  .finish [⟨0, [2,6,7,8]⟩, ⟨0, [3,9,8,6]⟩, ⟨0, [4,2,1,5]⟩]

private def t737 : St :=
  .switch 3 6 2 (fun z => match z.val with | 7 => t734 | 8 => t735 | 9 => t736 | _ => .finish [])

private def t738 : St :=
  .switch 1 2 0 (fun z => match z.val with | 3 => t729 | 4 => t733 | 5 => t737 | _ => .finish [])

private def t739 : St :=
  .finish [⟨0, [4,2,9,6]⟩, ⟨0, [5,2,10,9]⟩, ⟨0, [8,7,6,10]⟩]

private def t740 : St :=
  .finish [⟨0, [4,2,3,6]⟩, ⟨0, [5,2,9,10]⟩, ⟨0, [8,7,6,9]⟩]

private def t741 : St :=
  .finish [⟨0, [4,2,3,9]⟩, ⟨0, [5,2,9,6]⟩, ⟨0, [8,7,6,10]⟩]

private def t742 : St :=
  .switch 3 10 0 (fun z => match z.val with | 2 => t739 | 6 => t740 | 9 => t741 | _ => .finish [])

private def t743 : St :=
  .finish [⟨0, [4,2,1,6]⟩, ⟨0, [5,2,3,8]⟩, ⟨0, [7,6,10,9]⟩]

private def t744 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,2,4,8]⟩, ⟨0, [7,6,10,9]⟩]

private def t745 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [4,2,5,8]⟩, ⟨0, [7,6,10,9]⟩]

private def t746 : St :=
  .finish [⟨0, [3,1,2,5]⟩, ⟨0, [4,1,6,7]⟩, ⟨0, [8,6,10,9]⟩]

private def t747 : St :=
  .finish [⟨0, [3,1,2,4]⟩, ⟨0, [5,1,6,7]⟩, ⟨0, [8,6,10,9]⟩]

private def t748 : St :=
  .finish [⟨0, [3,1,2,4]⟩, ⟨0, [5,2,6,7]⟩, ⟨0, [8,6,10,9]⟩]

private def t749 : St :=
  .switch 1 2 3 (fun z => match z.val with | 4 => t746 | 5 => t747 | 6 => t748 | _ => .finish [])

private def t750 : St :=
  .finish [⟨0, [5,2,3,7]⟩, ⟨0, [6,10,9,8]⟩, ⟨1, [2,4,7,6]⟩]

private def t751 : St :=
  .finish [⟨0, [4,2,3,7]⟩, ⟨0, [6,10,9,8]⟩, ⟨1, [2,5,7,6]⟩]

private def t752 : St :=
  .finish [⟨0, [4,2,1,6]⟩, ⟨0, [5,2,3,7]⟩, ⟨6, [7,8,9,10]⟩]

private def t753 : St :=
  .switch 0 7 3 (fun z => match z.val with | 4 => t750 | 5 => t751 | 8 => t752 | _ => .finish [])

private def t754 : St :=
  .switch 0 8 7 (fun z => match z.val with | 3 => t743 | 4 => t744 | 5 => t745 | 6 => t749 | 9 => t753 | _ => .finish [])

private def t755 : St :=
  .finish [⟨0, [3,1,2,5]⟩, ⟨0, [4,1,10,6]⟩, ⟨0, [8,7,6,9]⟩]

private def t756 : St :=
  .finish [⟨0, [3,1,2,4]⟩, ⟨0, [5,1,10,6]⟩, ⟨0, [8,7,6,9]⟩]

private def t757 : St :=
  .finish [⟨0, [3,1,2,4]⟩, ⟨0, [5,2,10,6]⟩, ⟨0, [8,7,6,9]⟩]

private def t758 : St :=
  .switch 1 2 3 (fun z => match z.val with | 4 => t755 | 5 => t756 | 10 => t757 | _ => .finish [])

private def t759 : St :=
  .switch 1 9 0 (fun z => match z.val with | 2 => t742 | 6 => t754 | 10 => t758 | _ => .finish [])

private def t760 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,9,10,4]⟩, ⟨0, [5,10,7,8]⟩]

private def t761 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,9,10,4]⟩, ⟨0, [5,2,7,8]⟩]

private def t762 : St :=
  .finish [⟨0, [1,9,2,5]⟩, ⟨0, [3,9,7,6]⟩, ⟨0, [4,10,7,8]⟩]

private def t763 : St :=
  .switch 2 10 4 (fun z => match z.val with | 5 => t760 | 7 => t761 | 9 => t762 | _ => .finish [])

private def t764 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,7,8]⟩, ⟨0, [4,9,10,5]⟩]

private def t765 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,9,4]⟩, ⟨0, [5,2,7,8]⟩]

private def t766 : St :=
  .finish [⟨0, [1,9,2,5]⟩, ⟨0, [3,10,7,6]⟩, ⟨0, [4,9,7,8]⟩]

private def t767 : St :=
  .switch 2 10 3 (fun z => match z.val with | 5 => t764 | 7 => t765 | 9 => t766 | _ => .finish [])

private def t768 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,7,8]⟩, ⟨0, [4,10,9,5]⟩]

private def t769 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,9,5]⟩, ⟨0, [4,2,7,8]⟩]

private def t770 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [3,10,7,6]⟩, ⟨0, [5,9,7,8]⟩]

private def t771 : St :=
  .switch 2 10 3 (fun z => match z.val with | 4 => t768 | 7 => t769 | 9 => t770 | _ => .finish [])

private def t772 : St :=
  .finish [⟨0, [1,9,10,3]⟩, ⟨0, [4,10,7,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t773 : St :=
  .finish [⟨0, [1,9,10,3]⟩, ⟨0, [4,2,7,6]⟩, ⟨0, [5,10,7,8]⟩]

private def t774 : St :=
  .finish [⟨0, [1,9,2,4]⟩, ⟨0, [3,10,7,6]⟩, ⟨0, [5,2,7,8]⟩]

private def t775 : St :=
  .switch 2 10 3 (fun z => match z.val with | 4 => t772 | 5 => t773 | 9 => t774 | _ => .finish [])

private def t776 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,2,5]⟩, ⟨0, [4,10,7,8]⟩]

private def t777 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,2,4]⟩, ⟨0, [5,10,7,8]⟩]

private def t778 : St :=
  .finish [⟨0, [1,9,7,6]⟩, ⟨0, [3,10,2,4]⟩, ⟨0, [5,2,7,8]⟩]

private def t779 : St :=
  .switch 2 10 3 (fun z => match z.val with | 4 => t776 | 5 => t777 | 7 => t778 | _ => .finish [])

private def t780 : St :=
  .switch 2 9 1 (fun z => match z.val with | 3 => t763 | 4 => t767 | 5 => t771 | 7 => t775 | 10 => t779 | _ => .finish [])

private def t781 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t782 : St :=
  .finish [⟨0, [2,9,7,8]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t783 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t784 : St :=
  .switch 7 10 6 (fun z => match z.val with | 8 => t781 | 9 => t782 | 11 => t783 | _ => .finish [])

private def t785 : St :=
  .finish [⟨0, [2,4,7,8]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t786 : St :=
  .finish [⟨0, [2,4,7,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t787 : St :=
  .finish [⟨0, [2,4,7,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t788 : St :=
  .switch 7 10 4 (fun z => match z.val with | 6 => t785 | 8 => t786 | 11 => t787 | _ => .finish [])

private def t789 : St :=
  .finish [⟨0, [2,4,7,8]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [6,11,10,9]⟩]

private def t790 : St :=
  .finish [⟨0, [2,4,7,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [8,11,10,9]⟩]

private def t791 : St :=
  .finish [⟨0, [2,4,7,6]⟩, ⟨0, [3,1,2,5]⟩, ⟨0, [8,7,10,9]⟩]

private def t792 : St :=
  .switch 7 11 4 (fun z => match z.val with | 6 => t789 | 8 => t790 | 10 => t791 | _ => .finish [])

private def t793 : St :=
  .switch 4 9 0 (fun z => match z.val with | 2 => t784 | 10 => t788 | 11 => t792 | _ => .finish [])

private def t794 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t795 : St :=
  .finish [⟨0, [2,9,7,8]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t796 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t797 : St :=
  .switch 7 10 6 (fun z => match z.val with | 8 => t794 | 9 => t795 | 11 => t796 | _ => .finish [])

private def t798 : St :=
  .finish [⟨0, [2,3,7,8]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t799 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t800 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t801 : St :=
  .switch 7 10 3 (fun z => match z.val with | 6 => t798 | 8 => t799 | 11 => t800 | _ => .finish [])

private def t802 : St :=
  .finish [⟨0, [2,3,7,8]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [6,11,10,9]⟩]

private def t803 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [8,11,10,9]⟩]

private def t804 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,1,2,5]⟩, ⟨0, [8,7,10,9]⟩]

private def t805 : St :=
  .switch 7 11 3 (fun z => match z.val with | 6 => t802 | 8 => t803 | 10 => t804 | _ => .finish [])

private def t806 : St :=
  .switch 3 9 0 (fun z => match z.val with | 2 => t797 | 10 => t801 | 11 => t805 | _ => .finish [])

private def t807 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t808 : St :=
  .finish [⟨0, [2,9,7,8]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t809 : St :=
  .finish [⟨0, [2,9,10,6]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t810 : St :=
  .switch 7 10 6 (fun z => match z.val with | 8 => t807 | 9 => t808 | 11 => t809 | _ => .finish [])

private def t811 : St :=
  .finish [⟨0, [2,3,7,8]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [6,10,11,9]⟩]

private def t812 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [8,10,11,9]⟩]

private def t813 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [8,7,11,9]⟩]

private def t814 : St :=
  .switch 7 10 3 (fun z => match z.val with | 6 => t811 | 8 => t812 | 11 => t813 | _ => .finish [])

private def t815 : St :=
  .finish [⟨0, [2,3,7,8]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [6,11,10,9]⟩]

private def t816 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [8,11,10,9]⟩]

private def t817 : St :=
  .finish [⟨0, [2,3,7,6]⟩, ⟨0, [4,2,1,5]⟩, ⟨0, [8,7,10,9]⟩]

private def t818 : St :=
  .switch 7 11 3 (fun z => match z.val with | 6 => t815 | 8 => t816 | 10 => t817 | _ => .finish [])

private def t819 : St :=
  .switch 3 9 0 (fun z => match z.val with | 2 => t810 | 10 => t814 | 11 => t818 | _ => .finish [])

private def t820 : St :=
  .switch 1 2 0 (fun z => match z.val with | 3 => t793 | 4 => t806 | 5 => t819 | _ => .finish [])

private def t821 : St :=
  .finish [⟨0, [3,2,5,4]⟩, ⟨0, [6,5,8,7]⟩, ⟨0, [9,8,2,10]⟩]

private def t822 : St :=
  .finish [⟨0, [3,2,5,4]⟩, ⟨0, [6,5,1,7]⟩, ⟨0, [9,8,2,10]⟩]

private def t823 : St :=
  .finish [⟨0, [3,2,5,4]⟩, ⟨0, [6,5,1,9]⟩, ⟨0, [7,8,2,10]⟩]

private def t824 : St :=
  .switch 1 8 2 (fun z => match z.val with | 5 => t821 | 7 => t822 | 9 => t823 | _ => .finish [])

private def t825 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [6,5,8,7]⟩, ⟨0, [9,8,2,10]⟩]

private def t826 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [6,5,3,7]⟩, ⟨0, [9,8,2,10]⟩]

private def t827 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [6,5,3,9]⟩, ⟨0, [7,8,2,10]⟩]

private def t828 : St :=
  .switch 3 8 2 (fun z => match z.val with | 5 => t825 | 7 => t826 | 9 => t827 | _ => .finish [])

private def t829 : St :=
  .finish [⟨0, [1,7,5,4]⟩, ⟨0, [3,7,8,9]⟩, ⟨0, [6,5,2,10]⟩]

private def t830 : St :=
  .finish [⟨0, [1,7,5,4]⟩, ⟨0, [3,2,5,6]⟩, ⟨0, [9,8,2,10]⟩]

private def t831 : St :=
  .finish [⟨0, [1,7,5,4]⟩, ⟨0, [3,2,5,6]⟩, ⟨0, [9,8,7,10]⟩]

private def t832 : St :=
  .switch 2 7 1 (fun z => match z.val with | 3 => t829 | 8 => t830 | 10 => t831 | _ => .finish [])

private def t833 : St :=
  .finish [⟨0, [1,9,5,4]⟩, ⟨0, [3,9,8,7]⟩, ⟨0, [6,5,2,10]⟩]

private def t834 : St :=
  .finish [⟨0, [1,9,5,4]⟩, ⟨0, [3,2,5,6]⟩, ⟨0, [7,8,2,10]⟩]

private def t835 : St :=
  .finish [⟨0, [1,9,5,4]⟩, ⟨0, [3,2,5,6]⟩, ⟨0, [7,8,9,10]⟩]

private def t836 : St :=
  .switch 2 9 1 (fun z => match z.val with | 3 => t833 | 8 => t834 | 10 => t835 | _ => .finish [])

private def t837 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t838 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [6,5,10,7]⟩]

private def t839 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [6,5,10,9]⟩]

private def t840 : St :=
  .switch 8 10 2 (fun z => match z.val with | 5 => t837 | 7 => t838 | 9 => t839 | _ => .finish [])

private def t841 : St :=
  .switch 0 5 2 (fun z => match z.val with | 1 => t824 | 3 => t828 | 7 => t832 | 9 => t836 | 10 => t840 | _ => .finish [])

private def t842 : St :=
  .finish [⟨0, [1,2,8,7]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,5,8,9]⟩]

private def t843 : St :=
  .finish [⟨0, [1,2,8,9]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,5,4,7]⟩]

private def t844 : St :=
  .finish [⟨0, [1,2,8,7]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,5,4,9]⟩]

private def t845 : St :=
  .switch 4 8 2 (fun z => match z.val with | 5 => t842 | 7 => t843 | 9 => t844 | _ => .finish [])

private def t846 : St :=
  .finish [⟨0, [1,2,8,7]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [4,5,8,9]⟩]

private def t847 : St :=
  .finish [⟨0, [1,2,8,9]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [4,5,6,7]⟩]

private def t848 : St :=
  .finish [⟨0, [1,2,8,7]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [4,5,6,9]⟩]

private def t849 : St :=
  .switch 6 8 2 (fun z => match z.val with | 5 => t846 | 7 => t847 | 9 => t848 | _ => .finish [])

private def t850 : St :=
  .finish [⟨0, [1,2,5,6]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [4,7,8,9]⟩]

private def t851 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,7,8,9]⟩]

private def t852 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,5,8,9]⟩]

private def t853 : St :=
  .switch 5 7 2 (fun z => match z.val with | 4 => t850 | 6 => t851 | 8 => t852 | _ => .finish [])

private def t854 : St :=
  .finish [⟨0, [1,2,5,6]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [4,9,8,7]⟩]

private def t855 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,9,8,7]⟩]

private def t856 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,10,11]⟩, ⟨0, [6,5,8,7]⟩]

private def t857 : St :=
  .switch 5 9 2 (fun z => match z.val with | 4 => t854 | 6 => t855 | 8 => t856 | _ => .finish [])

private def t858 : St :=
  .finish [⟨0, [1,2,5,6]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [4,10,11,7]⟩]

private def t859 : St :=
  .finish [⟨0, [1,2,5,6]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [4,10,11,9]⟩]

private def t860 : St :=
  .finish [⟨0, [1,2,5,6]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [4,10,8,9]⟩]

private def t861 : St :=
  .switch 8 11 2 (fun z => match z.val with | 7 => t858 | 9 => t859 | 10 => t860 | _ => .finish [])

private def t862 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [6,10,11,7]⟩]

private def t863 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [6,10,11,9]⟩]

private def t864 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [6,10,8,9]⟩]

private def t865 : St :=
  .switch 8 11 2 (fun z => match z.val with | 7 => t862 | 9 => t863 | 10 => t864 | _ => .finish [])

private def t866 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,9]⟩, ⟨0, [6,5,11,7]⟩]

private def t867 : St :=
  .finish [⟨0, [1,2,5,4]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [6,5,11,9]⟩]

private def t868 : St :=
  .switch 8 11 2 (fun z => match z.val with | 5 => t837 | 7 => t866 | 9 => t867 | _ => .finish [])

private def t869 : St :=
  .switch 5 10 2 (fun z => match z.val with | 4 => t861 | 6 => t865 | 11 => t868 | _ => .finish [])

private def t870 : St :=
  .switch 0 2 10 (fun z => match z.val with | 4 => t845 | 6 => t849 | 7 => t853 | 9 => t857 | 11 => t869 | _ => .finish [])

private def t871 : St :=
  .finish [⟨0, [1,10,3,2]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t872 : St :=
  .finish [⟨0, [1,10,3,2]⟩, ⟨0, [3,1,8,9]⟩, ⟨0, [6,5,4,7]⟩]

private def t873 : St :=
  .finish [⟨0, [1,10,3,2]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,4,9]⟩]

private def t874 : St :=
  .switch 4 8 1 (fun z => match z.val with | 5 => t871 | 7 => t872 | 9 => t873 | _ => .finish [])

private def t875 : St :=
  .finish [⟨0, [1,3,8,7]⟩, ⟨0, [2,1,10,3]⟩, ⟨0, [6,5,8,9]⟩]

private def t876 : St :=
  .finish [⟨0, [1,3,8,9]⟩, ⟨0, [2,1,10,3]⟩, ⟨0, [6,5,4,7]⟩]

private def t877 : St :=
  .finish [⟨0, [1,3,8,7]⟩, ⟨0, [2,1,10,3]⟩, ⟨0, [6,5,4,9]⟩]

private def t878 : St :=
  .switch 4 8 3 (fun z => match z.val with | 5 => t875 | 7 => t876 | 9 => t877 | _ => .finish [])

private def t879 : St :=
  .finish [⟨0, [1,10,3,2]⟩, ⟨0, [3,7,8,9]⟩, ⟨0, [6,5,2,7]⟩]

private def t880 : St :=
  .finish [⟨0, [1,10,3,2]⟩, ⟨0, [3,1,8,9]⟩, ⟨0, [6,5,2,7]⟩]

private def t881 : St :=
  .finish [⟨0, [1,3,10,7]⟩, ⟨0, [2,7,8,9]⟩, ⟨0, [3,2,5,6]⟩]

private def t882 : St :=
  .switch 1 7 2 (fun z => match z.val with | 3 => t879 | 8 => t880 | 10 => t881 | _ => .finish [])

private def t883 : St :=
  .switch 2 4 0 (fun z => match z.val with | 1 => t874 | 3 => t878 | 5 => t882 | _ => .finish [])

private def t884 : St :=
  .finish [⟨0, [1,4,5,6]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [4,7,8,9]⟩]

private def t885 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [4,1,8,7]⟩, ⟨0, [5,4,8,9]⟩]

private def t886 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [6,1,8,9]⟩]

private def t887 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t888 : St :=
  .switch 1 5 0 (fun z => match z.val with | 2 => t885 | 6 => t886 | 8 => t887 | _ => .finish [])

private def t889 : St :=
  .finish [⟨0, [1,7,8,9]⟩, ⟨0, [3,2,1,4]⟩, ⟨0, [6,5,4,10]⟩]

private def t890 : St :=
  .finish [⟨0, [1,4,5,6]⟩, ⟨0, [3,2,1,10]⟩, ⟨0, [4,7,8,9]⟩]

private def t891 : St :=
  .finish [⟨0, [1,4,5,6]⟩, ⟨0, [3,2,1,10]⟩, ⟨0, [4,10,8,9]⟩]

private def t892 : St :=
  .switch 7 10 0 (fun z => match z.val with | 1 => t889 | 4 => t890 | 8 => t891 | _ => .finish [])

private def t893 : St :=
  .finish [⟨0, [2,1,5,4]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t894 : St :=
  .finish [⟨0, [2,1,8,7]⟩, ⟨0, [3,2,5,4]⟩, ⟨0, [6,5,8,9]⟩]

private def t895 : St :=
  .finish [⟨0, [2,1,5,4]⟩, ⟨0, [3,2,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t896 : St :=
  .switch 1 2 0 (fun z => match z.val with | 3 => t893 | 5 => t894 | 8 => t895 | _ => .finish [])

private def t897 : St :=
  .finish [⟨0, [1,7,8,9]⟩, ⟨0, [3,2,5,6]⟩, ⟨1, [2,4,5,10]⟩]

private def t898 : St :=
  .finish [⟨0, [1,7,8,9]⟩, ⟨0, [3,2,4,5]⟩, ⟨1, [2,6,5,10]⟩]

private def t899 : St :=
  .finish [⟨0, [1,10,5,6]⟩, ⟨0, [3,2,4,5]⟩, ⟨1, [2,9,8,7]⟩]

private def t900 : St :=
  .switch 0 2 4 (fun z => match z.val with | 5 => t897 | 6 => t898 | 9 => t899 | _ => .finish [])

private def t901 : St :=
  .finish [⟨0, [1,10,5,6]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [4,7,8,9]⟩]

private def t902 : St :=
  .finish [⟨0, [1,10,5,4]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [6,7,8,9]⟩]

private def t903 : St :=
  .finish [⟨0, [1,10,5,4]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t904 : St :=
  .finish [⟨0, [1,4,5,6]⟩, ⟨0, [3,2,1,7]⟩, ⟨0, [9,8,7,10]⟩]

private def t905 : St :=
  .finish [⟨0, [1,7,8,9]⟩, ⟨0, [3,2,1,10]⟩, ⟨0, [6,5,10,7]⟩]

private def t906 : St :=
  .finish [⟨0, [1,7,8,9]⟩, ⟨0, [3,2,1,10]⟩, ⟨0, [6,5,4,7]⟩]

private def t907 : St :=
  .switch 4 10 0 (fun z => match z.val with | 1 => t904 | 5 => t905 | 7 => t906 | _ => .finish [])

private def t908 : St :=
  .switch 5 7 1 (fun z => match z.val with | 0 => t900 | 4 => t901 | 6 => t902 | 8 => t903 | 10 => t907 | _ => .finish [])

private def t909 : St :=
  .finish [⟨0, [1,11,10,7]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,1,8,9]⟩]

private def t910 : St :=
  .finish [⟨0, [1,11,10,9]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,1,8,7]⟩]

private def t911 : St :=
  .finish [⟨0, [1,11,8,7]⟩, ⟨0, [2,4,5,6]⟩, ⟨0, [3,1,8,9]⟩]

private def t912 : St :=
  .switch 8 10 1 (fun z => match z.val with | 7 => t909 | 9 => t910 | 11 => t911 | _ => .finish [])

private def t913 : St :=
  .finish [⟨0, [1,11,10,2]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t914 : St :=
  .finish [⟨0, [1,11,10,2]⟩, ⟨0, [3,1,8,9]⟩, ⟨0, [6,5,4,7]⟩]

private def t915 : St :=
  .finish [⟨0, [1,11,10,2]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,4,9]⟩]

private def t916 : St :=
  .switch 4 8 1 (fun z => match z.val with | 5 => t913 | 7 => t914 | 9 => t915 | _ => .finish [])

private def t917 : St :=
  .finish [⟨0, [1,10,11,2]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,8,9]⟩]

private def t918 : St :=
  .finish [⟨0, [1,10,11,2]⟩, ⟨0, [3,1,8,9]⟩, ⟨0, [6,5,4,7]⟩]

private def t919 : St :=
  .finish [⟨0, [1,10,11,2]⟩, ⟨0, [3,1,8,7]⟩, ⟨0, [6,5,4,9]⟩]

private def t920 : St :=
  .switch 4 8 1 (fun z => match z.val with | 5 => t917 | 7 => t918 | 9 => t919 | _ => .finish [])

private def t921 : St :=
  .switch 1 2 3 (fun z => match z.val with | 4 => t912 | 10 => t916 | 11 => t920 | _ => .finish [])

private def t922 : St :=
  .finish [⟨0, [1,11,10,7]⟩, ⟨0, [2,1,8,9]⟩, ⟨0, [3,4,5,6]⟩]

private def t923 : St :=
  .finish [⟨0, [1,11,10,9]⟩, ⟨0, [2,1,8,7]⟩, ⟨0, [3,4,5,6]⟩]

private def t924 : St :=
  .finish [⟨0, [1,11,8,7]⟩, ⟨0, [2,1,8,9]⟩, ⟨0, [3,4,5,6]⟩]

private def t925 : St :=
  .switch 8 10 1 (fun z => match z.val with | 7 => t922 | 9 => t923 | 11 => t924 | _ => .finish [])

private def t926 : St :=
  .finish [⟨0, [1,11,10,7]⟩, ⟨0, [2,1,8,9]⟩, ⟨0, [3,2,5,6]⟩]

private def t927 : St :=
  .finish [⟨0, [1,11,10,9]⟩, ⟨0, [2,1,8,7]⟩, ⟨0, [3,2,5,6]⟩]

private def t928 : St :=
  .finish [⟨0, [1,11,8,7]⟩, ⟨0, [2,1,8,9]⟩, ⟨0, [3,2,5,6]⟩]

private def t929 : St :=
  .switch 8 10 1 (fun z => match z.val with | 7 => t926 | 9 => t927 | 11 => t928 | _ => .finish [])

private def t930 : St :=
  .switch 2 4 0 (fun z => match z.val with | 1 => t921 | 3 => t925 | 5 => t929 | _ => .finish [])

private def t931 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,10,11,7]⟩, ⟨0, [9,11,12,10]⟩]

private def t932 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,10,8,9]⟩, ⟨0, [7,11,12,10]⟩]

private def t933 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,10,11,7]⟩, ⟨0, [9,8,12,10]⟩]

private def t934 : St :=
  .switch 8 11 7 (fun z => match z.val with | 9 => t931 | 10 => t932 | 12 => t933 | _ => .finish [])

private def t935 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,4,8,9]⟩, ⟨0, [7,11,12,10]⟩]

private def t936 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,11,12,10]⟩]

private def t937 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,8,12,10]⟩]

private def t938 : St :=
  .switch 8 11 4 (fun z => match z.val with | 7 => t935 | 9 => t936 | 12 => t937 | _ => .finish [])

private def t939 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,4,8,9]⟩, ⟨0, [7,12,11,10]⟩]

private def t940 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,12,11,10]⟩]

private def t941 : St :=
  .finish [⟨0, [3,2,5,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,8,11,10]⟩]

private def t942 : St :=
  .switch 8 12 4 (fun z => match z.val with | 7 => t939 | 9 => t940 | 11 => t941 | _ => .finish [])

private def t943 : St :=
  .switch 4 10 0 (fun z => match z.val with | 5 => t934 | 11 => t938 | 12 => t942 | _ => .finish [])

private def t944 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,10,11,7]⟩, ⟨0, [9,11,12,10]⟩]

private def t945 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,10,8,9]⟩, ⟨0, [7,11,12,10]⟩]

private def t946 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,10,11,7]⟩, ⟨0, [9,8,12,10]⟩]

private def t947 : St :=
  .switch 8 11 7 (fun z => match z.val with | 9 => t944 | 10 => t945 | 12 => t946 | _ => .finish [])

private def t948 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,5,8,9]⟩, ⟨0, [7,11,12,10]⟩]

private def t949 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,5,8,7]⟩, ⟨0, [9,11,12,10]⟩]

private def t950 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,5,8,7]⟩, ⟨0, [9,8,12,10]⟩]

private def t951 : St :=
  .switch 8 11 5 (fun z => match z.val with | 7 => t948 | 9 => t949 | 12 => t950 | _ => .finish [])

private def t952 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,5,8,9]⟩, ⟨0, [7,12,11,10]⟩]

private def t953 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,5,8,7]⟩, ⟨0, [9,12,11,10]⟩]

private def t954 : St :=
  .finish [⟨0, [3,2,1,4]⟩, ⟨0, [6,5,8,7]⟩, ⟨0, [9,8,11,10]⟩]

private def t955 : St :=
  .switch 8 12 5 (fun z => match z.val with | 7 => t952 | 9 => t953 | 11 => t954 | _ => .finish [])

private def t956 : St :=
  .switch 5 10 0 (fun z => match z.val with | 6 => t947 | 11 => t951 | 12 => t955 | _ => .finish [])

private def t957 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,10,11,7]⟩, ⟨0, [9,11,12,10]⟩]

private def t958 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,10,8,9]⟩, ⟨0, [7,11,12,10]⟩]

private def t959 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,10,11,7]⟩, ⟨0, [9,8,12,10]⟩]

private def t960 : St :=
  .switch 8 11 7 (fun z => match z.val with | 9 => t957 | 10 => t958 | 12 => t959 | _ => .finish [])

private def t961 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,4,8,9]⟩, ⟨0, [7,11,12,10]⟩]

private def t962 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,11,12,10]⟩]

private def t963 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,8,12,10]⟩]

private def t964 : St :=
  .switch 8 11 4 (fun z => match z.val with | 7 => t961 | 9 => t962 | 12 => t963 | _ => .finish [])

private def t965 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,4,8,9]⟩, ⟨0, [7,12,11,10]⟩]

private def t966 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,12,11,10]⟩]

private def t967 : St :=
  .finish [⟨0, [3,2,1,6]⟩, ⟨0, [5,4,8,7]⟩, ⟨0, [9,8,11,10]⟩]

private def t968 : St :=
  .switch 8 12 4 (fun z => match z.val with | 7 => t965 | 9 => t966 | 11 => t967 | _ => .finish [])

private def t969 : St :=
  .switch 4 10 0 (fun z => match z.val with | 5 => t960 | 11 => t964 | 12 => t968 | _ => .finish [])

private def t970 : St :=
  .switch 1 5 0 (fun z => match z.val with | 2 => t943 | 4 => t956 | 6 => t969 | _ => .finish [])

def leave0 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(0,8), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(4,5), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins0 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave0 = true :=
  ⟨t5, by decide⟩

def leave1 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,3), s(1,4), s(1,5), s(1,6), s(2,3), s(2,4), s(3,5), s(4,5)] : List (Sym2 (Fin 15)))

theorem wins1 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave1 = true :=
  ⟨t6, by decide⟩

def leave2 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,3), s(1,4), s(1,6), s(1,7), s(2,3), s(2,4), s(3,7), s(4,5)] : List (Sym2 (Fin 15)))

theorem wins2 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave2 = true :=
  ⟨t7, by decide⟩

def leave3 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,4), s(1,6), s(1,7), s(1,8), s(2,3), s(2,4), s(4,5), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins3 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave3 = true :=
  ⟨t11, by decide⟩

def leave4 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(3,5), s(3,6), s(4,5), s(5,6)] : List (Sym2 (Fin 15)))

theorem wins4 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave4 = true :=
  ⟨t12, by decide⟩

def leave5 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(3,5), s(3,7), s(4,5), s(5,7)] : List (Sym2 (Fin 15)))

theorem wins5 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave5 = true :=
  ⟨t13, by decide⟩

def leave6 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(3,7), s(3,8), s(4,5), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins6 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave6 = true :=
  ⟨t17, by decide⟩

def leave7 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(4,5), s(7,8), s(7,9), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins7 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave7 = true :=
  ⟨t30, by decide⟩

def leave8 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(6,8)] : List (Sym2 (Fin 15)))

theorem wins8 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave8 = true :=
  ⟨t34, by decide⟩

def leave9 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins9 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave9 = true :=
  ⟨t40, by decide⟩

def leave10 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4), s(4,5), s(4,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins10 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave10 = true :=
  ⟨t41, by decide⟩

def leave11 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,3), s(1,5), s(2,3), s(2,4), s(3,5), s(4,5), s(4,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins11 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave11 = true :=
  ⟨t42, by decide⟩

def leave12 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,3), s(1,6), s(2,3), s(2,4), s(3,6), s(4,5), s(4,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins12 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave12 = true :=
  ⟨t43, by decide⟩

def leave13 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,3), s(1,7), s(2,3), s(2,4), s(3,7), s(4,5), s(4,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins13 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave13 = true :=
  ⟨t44, by decide⟩

def leave14 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,3), s(1,8), s(2,3), s(2,4), s(3,8), s(4,5), s(4,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins14 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave14 = true :=
  ⟨t45, by decide⟩

def leave15 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,4), s(1,8), s(2,3), s(2,4), s(4,5), s(4,6), s(4,8), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins15 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave15 = true :=
  ⟨t46, by decide⟩

def leave16 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,5), s(1,6), s(2,3), s(2,4), s(4,5), s(4,6), s(5,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins16 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave16 = true :=
  ⟨t47, by decide⟩

def leave17 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,5), s(1,7), s(2,3), s(2,4), s(4,5), s(4,6), s(5,7), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins17 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave17 = true :=
  ⟨t48, by decide⟩

def leave18 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,5), s(1,8), s(2,3), s(2,4), s(4,5), s(4,6), s(5,8), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins18 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave18 = true :=
  ⟨t49, by decide⟩

def leave19 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,6), s(1,8), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(6,8)] : List (Sym2 (Fin 15)))

theorem wins19 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave19 = true :=
  ⟨t50, by decide⟩

def leave20 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,7), s(1,8), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins20 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave20 = true :=
  ⟨t51, by decide⟩

def leave21 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(1,8), s(1,9), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins21 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave21 = true :=
  ⟨t55, by decide⟩

def leave22 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(2,5), s(2,6), s(4,5), s(4,6), s(5,6), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins22 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave22 = true :=
  ⟨t56, by decide⟩

def leave23 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(2,5), s(2,7), s(4,5), s(4,6), s(5,7), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins23 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave23 = true :=
  ⟨t57, by decide⟩

def leave24 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(2,5), s(2,8), s(4,5), s(4,6), s(5,8), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins24 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave24 = true :=
  ⟨t58, by decide⟩

def leave25 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(2,6), s(2,8), s(4,5), s(4,6), s(6,7), s(6,8)] : List (Sym2 (Fin 15)))

theorem wins25 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave25 = true :=
  ⟨t59, by decide⟩

def leave26 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(2,7), s(2,8), s(4,5), s(4,6), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins26 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave26 = true :=
  ⟨t60, by decide⟩

def leave27 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(2,8), s(2,9), s(4,5), s(4,6), s(6,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins27 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave27 = true :=
  ⟨t64, by decide⟩

def leave28 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(4,8), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins28 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave28 = true :=
  ⟨t68, by decide⟩

def leave29 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,8), s(4,9), s(6,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins29 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave29 = true :=
  ⟨t72, by decide⟩

def leave30 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(5,6), s(5,8), s(6,7), s(6,8)] : List (Sym2 (Fin 15)))

theorem wins30 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave30 = true :=
  ⟨t76, by decide⟩

def leave31 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(5,7), s(5,8), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins31 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave31 = true :=
  ⟨t80, by decide⟩

def leave32 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(5,8), s(5,9), s(6,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins32 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave32 = true :=
  ⟨t87, by decide⟩

def leave33 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(6,8), s(6,9), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins33 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave33 = true :=
  ⟨t94, by decide⟩

def leave34 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(7,8), s(7,9), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins34 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave34 = true :=
  ⟨t101, by decide⟩

def leave35 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(8,9), s(8,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins35 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave35 = true :=
  ⟨t114, by decide⟩

def leave36 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(0,8), s(1,2), s(2,3), s(2,4), s(2,6), s(2,7), s(4,5), s(4,8)] : List (Sym2 (Fin 15)))

theorem wins36 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave36 = true :=
  ⟨t118, by decide⟩

def leave37 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(2,6), s(2,7), s(4,5), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins37 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave37 = true :=
  ⟨t127, by decide⟩

def leave38 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,3), s(1,8), s(2,3), s(2,4), s(2,6), s(2,7), s(3,8), s(4,5)] : List (Sym2 (Fin 15)))

theorem wins38 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave38 = true :=
  ⟨t128, by decide⟩

def leave39 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,4), s(1,8), s(2,3), s(2,4), s(2,6), s(2,7), s(4,5), s(4,8)] : List (Sym2 (Fin 15)))

theorem wins39 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave39 = true :=
  ⟨t132, by decide⟩

def leave40 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,8), s(1,9), s(2,3), s(2,4), s(2,6), s(2,7), s(4,5), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins40 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave40 = true :=
  ⟨t136, by decide⟩

def leave41 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,6), s(2,7), s(4,5), s(4,8), s(4,9), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins41 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave41 = true :=
  ⟨t149, by decide⟩

def leave42 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,6), s(2,7), s(4,5), s(8,9), s(8,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins42 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave42 = true :=
  ⟨t168, by decide⟩

def leave43 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins43 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave43 = true :=
  ⟨t180, by decide⟩

def leave44 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4), s(4,5), s(4,6), s(4,7)] : List (Sym2 (Fin 15)))

theorem wins44 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave44 = true :=
  ⟨t181, by decide⟩

def leave45 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,3), s(1,5), s(2,3), s(2,4), s(3,5), s(4,5), s(4,6), s(4,7)] : List (Sym2 (Fin 15)))

theorem wins45 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave45 = true :=
  ⟨t182, by decide⟩

def leave46 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,3), s(1,8), s(2,3), s(2,4), s(3,8), s(4,5), s(4,6), s(4,7)] : List (Sym2 (Fin 15)))

theorem wins46 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave46 = true :=
  ⟨t186, by decide⟩

def leave47 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,4), s(1,8), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(4,8)] : List (Sym2 (Fin 15)))

theorem wins47 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave47 = true :=
  ⟨t187, by decide⟩

def leave48 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,5), s(1,8), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(5,8)] : List (Sym2 (Fin 15)))

theorem wins48 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave48 = true :=
  ⟨t188, by decide⟩

def leave49 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,8), s(1,9), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins49 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave49 = true :=
  ⟨t195, by decide⟩

def leave50 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,5), s(2,8), s(4,5), s(4,6), s(4,7), s(5,8)] : List (Sym2 (Fin 15)))

theorem wins50 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave50 = true :=
  ⟨t196, by decide⟩

def leave51 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,8), s(2,9), s(4,5), s(4,6), s(4,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins51 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave51 = true :=
  ⟨t200, by decide⟩

def leave52 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(4,8), s(4,9), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins52 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave52 = true :=
  ⟨t207, by decide⟩

def leave53 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(5,6), s(5,7), s(6,7)] : List (Sym2 (Fin 15)))

theorem wins53 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave53 = true :=
  ⟨t211, by decide⟩

def leave54 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(5,6), s(5,8), s(6,8)] : List (Sym2 (Fin 15)))

theorem wins54 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave54 = true :=
  ⟨t215, by decide⟩

def leave55 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(5,8), s(5,9), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins55 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave55 = true :=
  ⟨t221, by decide⟩

def leave56 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,7), s(8,9), s(8,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins56 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave56 = true :=
  ⟨t241, by decide⟩

def leave57 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(4,5), s(5,6), s(5,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins57 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave57 = true :=
  ⟨t255, by decide⟩

def leave58 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,3), s(1,8), s(2,3), s(2,4), s(3,8), s(4,5), s(5,6), s(5,7)] : List (Sym2 (Fin 15)))

theorem wins58 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave58 = true :=
  ⟨t259, by decide⟩

def leave59 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(4,5), s(4,6), s(5,6), s(5,7)] : List (Sym2 (Fin 15)))

theorem wins59 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave59 = true :=
  ⟨t260, by decide⟩

def leave60 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,4), s(1,8), s(2,3), s(2,4), s(4,5), s(4,8), s(5,6), s(5,7)] : List (Sym2 (Fin 15)))

theorem wins60 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave60 = true :=
  ⟨t264, by decide⟩

def leave61 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,6), s(1,8), s(2,3), s(2,4), s(4,5), s(5,6), s(5,7), s(6,8)] : List (Sym2 (Fin 15)))

theorem wins61 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave61 = true :=
  ⟨t265, by decide⟩

def leave62 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(1,8), s(1,9), s(2,3), s(2,4), s(4,5), s(5,6), s(5,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins62 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave62 = true :=
  ⟨t269, by decide⟩

def leave63 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,5), s(2,8), s(4,5), s(5,6), s(5,7), s(5,8)] : List (Sym2 (Fin 15)))

theorem wins63 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave63 = true :=
  ⟨t270, by decide⟩

def leave64 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,8), s(2,9), s(4,5), s(5,6), s(5,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins64 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave64 = true :=
  ⟨t277, by decide⟩

def leave65 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(4,8), s(4,9), s(5,6), s(5,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins65 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave65 = true :=
  ⟨t290, by decide⟩

def leave66 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(4,5), s(5,6), s(5,7), s(8,9), s(8,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins66 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave66 = true :=
  ⟨t309, by decide⟩

def leave67 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(4,5), s(4,9), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins67 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave67 = true :=
  ⟨t316, by decide⟩

def leave68 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(4,5), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins68 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave68 = true :=
  ⟨t328, by decide⟩

def leave69 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(0,9), s(0,10), s(1,2), s(2,3), s(2,4), s(4,5), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins69 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave69 = true :=
  ⟨t339, by decide⟩

def leave70 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4), s(4,5), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins70 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave70 = true :=
  ⟨t343, by decide⟩

def leave71 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,5), s(2,3), s(2,4), s(3,5), s(4,5), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins71 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave71 = true :=
  ⟨t347, by decide⟩

def leave72 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,6), s(2,3), s(2,4), s(3,6), s(4,5), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins72 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave72 = true :=
  ⟨t348, by decide⟩

def leave73 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,7), s(2,3), s(2,4), s(3,7), s(4,5), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins73 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave73 = true :=
  ⟨t349, by decide⟩

def leave74 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,9), s(2,3), s(2,4), s(3,9), s(4,5), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins74 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave74 = true :=
  ⟨t353, by decide⟩

def leave75 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,4), s(1,6), s(2,3), s(2,4), s(4,5), s(4,6), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins75 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave75 = true :=
  ⟨t354, by decide⟩

def leave76 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,4), s(1,7), s(2,3), s(2,4), s(4,5), s(4,7), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins76 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave76 = true :=
  ⟨t355, by decide⟩

def leave77 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,4), s(1,9), s(2,3), s(2,4), s(4,5), s(4,9), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins77 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave77 = true :=
  ⟨t358, by decide⟩

def leave78 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,5), s(1,6), s(2,3), s(2,4), s(4,5), s(5,6), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins78 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave78 = true :=
  ⟨t359, by decide⟩

def leave79 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,5), s(1,7), s(2,3), s(2,4), s(4,5), s(5,7), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins79 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave79 = true :=
  ⟨t360, by decide⟩

def leave80 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,5), s(1,9), s(2,3), s(2,4), s(4,5), s(5,9), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins80 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave80 = true :=
  ⟨t364, by decide⟩

def leave81 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,6), s(1,9), s(2,3), s(2,4), s(4,5), s(6,7), s(6,9), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins81 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave81 = true :=
  ⟨t365, by decide⟩

def leave82 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,7), s(1,9), s(2,3), s(2,4), s(4,5), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins82 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave82 = true :=
  ⟨t366, by decide⟩

def leave83 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(1,9), s(1,10), s(2,3), s(2,4), s(4,5), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins83 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave83 = true :=
  ⟨t370, by decide⟩

def leave84 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(2,9), s(4,5), s(5,9), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins84 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave84 = true :=
  ⟨t374, by decide⟩

def leave85 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,6), s(2,9), s(4,5), s(6,7), s(6,9), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins85 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave85 = true :=
  ⟨t375, by decide⟩

def leave86 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,7), s(2,9), s(4,5), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins86 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave86 = true :=
  ⟨t376, by decide⟩

def leave87 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,9), s(2,10), s(4,5), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins87 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave87 = true :=
  ⟨t380, by decide⟩

def leave88 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(4,6), s(4,9), s(6,7), s(6,9), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins88 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave88 = true :=
  ⟨t384, by decide⟩

def leave89 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(4,7), s(4,9), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins89 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave89 = true :=
  ⟨t388, by decide⟩

def leave90 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(4,9), s(4,10), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins90 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave90 = true :=
  ⟨t401, by decide⟩

def leave91 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(5,6), s(5,9), s(6,7), s(6,9), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins91 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave91 = true :=
  ⟨t405, by decide⟩

def leave92 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(5,7), s(5,9), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins92 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave92 = true :=
  ⟨t409, by decide⟩

def leave93 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(5,9), s(5,10), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins93 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave93 = true :=
  ⟨t422, by decide⟩

def leave94 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(6,7), s(6,8), s(6,9), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins94 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave94 = true :=
  ⟨t426, by decide⟩

def leave95 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(6,7), s(6,9), s(6,10), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins95 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave95 = true :=
  ⟨t432, by decide⟩

def leave96 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(6,7), s(7,8), s(7,9), s(7,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins96 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave96 = true :=
  ⟨t438, by decide⟩

def leave97 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(4,5), s(6,7), s(7,8), s(9,10), s(9,11), s(10,11)] : List (Sym2 (Fin 15)))

theorem wins97 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave97 = true :=
  ⟨t450, by decide⟩

def leave98 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(2,6), s(2,7), s(2,8)] : List (Sym2 (Fin 15)))

theorem wins98 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave98 = true :=
  ⟨t471, by decide⟩

def leave99 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(2,5), s(2,6), s(2,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins99 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave99 = true :=
  ⟨t492, by decide⟩

def leave100 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(1,2), s(1,3), s(1,8), s(2,3), s(2,4), s(2,5), s(2,6), s(2,7), s(3,8)] : List (Sym2 (Fin 15)))

theorem wins100 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave100 = true :=
  ⟨t496, by decide⟩

def leave101 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(1,2), s(1,8), s(1,9), s(2,3), s(2,4), s(2,5), s(2,6), s(2,7), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins101 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave101 = true :=
  ⟨t519, by decide⟩

def leave102 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(1,2), s(2,3), s(2,4), s(2,5), s(2,6), s(2,7), s(8,9), s(8,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins102 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave102 = true :=
  ⟨t607, by decide⟩

def leave103 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(2,5), s(2,9), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins103 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave103 = true :=
  ⟨t628, by decide⟩

def leave104 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,7), s(0,8), s(0,9), s(1,2), s(2,3), s(2,4), s(2,5), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins104 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave104 = true :=
  ⟨t641, by decide⟩

def leave105 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(0,9), s(0,10), s(1,2), s(2,3), s(2,4), s(2,5), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins105 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave105 = true :=
  ⟨t662, by decide⟩

def leave106 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,7), s(2,3), s(2,4), s(2,5), s(3,7), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins106 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave106 = true :=
  ⟨t666, by decide⟩

def leave107 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(1,3), s(1,9), s(2,3), s(2,4), s(2,5), s(3,9), s(6,7), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins107 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave107 = true :=
  ⟨t670, by decide⟩

def leave108 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(1,6), s(1,9), s(2,3), s(2,4), s(2,5), s(6,7), s(6,9), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins108 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave108 = true :=
  ⟨t674, by decide⟩

def leave109 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(1,7), s(1,9), s(2,3), s(2,4), s(2,5), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins109 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave109 = true :=
  ⟨t681, by decide⟩

def leave110 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(1,9), s(1,10), s(2,3), s(2,4), s(2,5), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins110 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave110 = true :=
  ⟨t702, by decide⟩

def leave111 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(2,6), s(2,9), s(6,7), s(6,9), s(7,8)] : List (Sym2 (Fin 15)))

theorem wins111 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave111 = true :=
  ⟨t711, by decide⟩

def leave112 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(2,7), s(2,9), s(6,7), s(7,8), s(7,9)] : List (Sym2 (Fin 15)))

theorem wins112 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave112 = true :=
  ⟨t715, by decide⟩

def leave113 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(2,9), s(2,10), s(6,7), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins113 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave113 = true :=
  ⟨t725, by decide⟩

def leave114 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(6,7), s(6,8), s(6,9), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins114 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave114 = true :=
  ⟨t738, by decide⟩

def leave115 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(6,7), s(6,9), s(6,10), s(7,8), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins115 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave115 = true :=
  ⟨t759, by decide⟩

def leave116 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(6,7), s(7,8), s(7,9), s(7,10), s(9,10)] : List (Sym2 (Fin 15)))

theorem wins116 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave116 = true :=
  ⟨t780, by decide⟩

def leave117 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,5), s(0,6), s(0,8), s(1,2), s(2,3), s(2,4), s(2,5), s(6,7), s(7,8), s(9,10), s(9,11), s(10,11)] : List (Sym2 (Fin 15)))

theorem wins117 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave117 = true :=
  ⟨t820, by decide⟩

def leave118 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,2), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(0,10), s(1,2), s(2,3), s(2,10), s(4,5), s(5,6), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins118 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave118 = true :=
  ⟨t841, by decide⟩

def leave119 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(0,10), s(0,11), s(1,2), s(2,3), s(4,5), s(5,6), s(7,8), s(8,9), s(10,11)] : List (Sym2 (Fin 15)))

theorem wins119 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave119 = true :=
  ⟨t870, by decide⟩

def leave120 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,3), s(1,10), s(2,3), s(3,10), s(4,5), s(5,6), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins120 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave120 = true :=
  ⟨t883, by decide⟩

def leave121 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,4), s(1,7), s(2,3), s(4,5), s(4,7), s(5,6), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins121 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave121 = true :=
  ⟨t884, by decide⟩

def leave122 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,4), s(1,8), s(2,3), s(4,5), s(4,8), s(5,6), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins122 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave122 = true :=
  ⟨t888, by decide⟩

def leave123 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,4), s(1,10), s(2,3), s(4,5), s(4,10), s(5,6), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins123 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave123 = true :=
  ⟨t892, by decide⟩

def leave124 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,5), s(1,8), s(2,3), s(4,5), s(5,6), s(5,8), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins124 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave124 = true :=
  ⟨t896, by decide⟩

def leave125 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,5), s(1,10), s(2,3), s(4,5), s(5,6), s(5,10), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins125 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave125 = true :=
  ⟨t908, by decide⟩

def leave126 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(1,10), s(1,11), s(2,3), s(4,5), s(5,6), s(7,8), s(8,9), s(10,11)] : List (Sym2 (Fin 15)))

theorem wins126 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave126 = true :=
  ⟨t930, by decide⟩

def leave127 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(2,3), s(2,5), s(2,8), s(4,5), s(5,6), s(5,8), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins127 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave127 = true :=
  ⟨t837, by decide⟩

def leave128 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(2,3), s(2,5), s(2,10), s(4,5), s(5,6), s(5,10), s(7,8), s(8,9)] : List (Sym2 (Fin 15)))

theorem wins128 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave128 = true :=
  ⟨t840, by decide⟩

def leave129 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(2,3), s(2,10), s(2,11), s(4,5), s(5,6), s(7,8), s(8,9), s(10,11)] : List (Sym2 (Fin 15)))

theorem wins129 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave129 = true :=
  ⟨t869, by decide⟩

def leave130 : Multiset (Sym2 (Fin 15)) :=
  ([s(0,1), s(0,3), s(0,4), s(0,6), s(0,7), s(0,9), s(1,2), s(2,3), s(4,5), s(5,6), s(7,8), s(8,9), s(10,11), s(10,12), s(11,12)] : List (Sym2 (Fin 15)))

theorem wins130 : ∃ s : Strategy 15, s.check (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) leave130 = true :=
  ⟨t970, by decide⟩

end OMA.AlspachSwitch.ThreeFivesCertificates

/- # Representative leaves with checked strategies -/

namespace OMA.AlspachSwitch

open Multiset

open TwoFivesCertificates in
def twoFivesBook : List (Certified 15 (5 ::ₘ 5 ::ₘ 0)) :=
  [⟨leave0,wins0⟩, ⟨leave1,wins1⟩, ⟨leave2,wins2⟩, ⟨leave3,wins3⟩,
   ⟨leave4,wins4⟩, ⟨leave5,wins5⟩, ⟨leave6,wins6⟩, ⟨leave7,wins7⟩,
   ⟨leave8,wins8⟩, ⟨leave9,wins9⟩, ⟨leave10,wins10⟩, ⟨leave11,wins11⟩,
   ⟨leave12,wins12⟩]

open ThreeFivesCertificates in
def threeFivesBook : List (Certified 15 (5 ::ₘ 5 ::ₘ 5 ::ₘ 0)) :=
  [⟨leave0,wins0⟩, ⟨leave1,wins1⟩, ⟨leave2,wins2⟩, ⟨leave3,wins3⟩,
   ⟨leave4,wins4⟩, ⟨leave5,wins5⟩, ⟨leave6,wins6⟩, ⟨leave7,wins7⟩,
   ⟨leave8,wins8⟩, ⟨leave9,wins9⟩, ⟨leave10,wins10⟩, ⟨leave11,wins11⟩,
   ⟨leave12,wins12⟩, ⟨leave13,wins13⟩, ⟨leave14,wins14⟩, ⟨leave15,wins15⟩,
   ⟨leave16,wins16⟩, ⟨leave17,wins17⟩, ⟨leave18,wins18⟩, ⟨leave19,wins19⟩,
   ⟨leave20,wins20⟩, ⟨leave21,wins21⟩, ⟨leave22,wins22⟩, ⟨leave23,wins23⟩,
   ⟨leave24,wins24⟩, ⟨leave25,wins25⟩, ⟨leave26,wins26⟩, ⟨leave27,wins27⟩,
   ⟨leave28,wins28⟩, ⟨leave29,wins29⟩, ⟨leave30,wins30⟩, ⟨leave31,wins31⟩,
   ⟨leave32,wins32⟩, ⟨leave33,wins33⟩, ⟨leave34,wins34⟩, ⟨leave35,wins35⟩,
   ⟨leave36,wins36⟩, ⟨leave37,wins37⟩, ⟨leave38,wins38⟩, ⟨leave39,wins39⟩,
   ⟨leave40,wins40⟩, ⟨leave41,wins41⟩, ⟨leave42,wins42⟩, ⟨leave43,wins43⟩,
   ⟨leave44,wins44⟩, ⟨leave45,wins45⟩, ⟨leave46,wins46⟩, ⟨leave47,wins47⟩,
   ⟨leave48,wins48⟩, ⟨leave49,wins49⟩, ⟨leave50,wins50⟩, ⟨leave51,wins51⟩,
   ⟨leave52,wins52⟩, ⟨leave53,wins53⟩, ⟨leave54,wins54⟩, ⟨leave55,wins55⟩,
   ⟨leave56,wins56⟩, ⟨leave57,wins57⟩, ⟨leave58,wins58⟩, ⟨leave59,wins59⟩,
   ⟨leave60,wins60⟩, ⟨leave61,wins61⟩, ⟨leave62,wins62⟩, ⟨leave63,wins63⟩,
   ⟨leave64,wins64⟩, ⟨leave65,wins65⟩, ⟨leave66,wins66⟩, ⟨leave67,wins67⟩,
   ⟨leave68,wins68⟩, ⟨leave69,wins69⟩, ⟨leave70,wins70⟩, ⟨leave71,wins71⟩,
   ⟨leave72,wins72⟩, ⟨leave73,wins73⟩, ⟨leave74,wins74⟩, ⟨leave75,wins75⟩,
   ⟨leave76,wins76⟩, ⟨leave77,wins77⟩, ⟨leave78,wins78⟩, ⟨leave79,wins79⟩,
   ⟨leave80,wins80⟩, ⟨leave81,wins81⟩, ⟨leave82,wins82⟩, ⟨leave83,wins83⟩,
   ⟨leave84,wins84⟩, ⟨leave85,wins85⟩, ⟨leave86,wins86⟩, ⟨leave87,wins87⟩,
   ⟨leave88,wins88⟩, ⟨leave89,wins89⟩, ⟨leave90,wins90⟩, ⟨leave91,wins91⟩,
   ⟨leave92,wins92⟩, ⟨leave93,wins93⟩, ⟨leave94,wins94⟩, ⟨leave95,wins95⟩,
   ⟨leave96,wins96⟩, ⟨leave97,wins97⟩, ⟨leave98,wins98⟩, ⟨leave99,wins99⟩,
   ⟨leave100,wins100⟩, ⟨leave101,wins101⟩, ⟨leave102,wins102⟩, ⟨leave103,wins103⟩,
   ⟨leave104,wins104⟩, ⟨leave105,wins105⟩, ⟨leave106,wins106⟩, ⟨leave107,wins107⟩,
   ⟨leave108,wins108⟩, ⟨leave109,wins109⟩, ⟨leave110,wins110⟩, ⟨leave111,wins111⟩,
   ⟨leave112,wins112⟩, ⟨leave113,wins113⟩, ⟨leave114,wins114⟩, ⟨leave115,wins115⟩,
   ⟨leave116,wins116⟩, ⟨leave117,wins117⟩, ⟨leave118,wins118⟩, ⟨leave119,wins119⟩,
   ⟨leave120,wins120⟩, ⟨leave121,wins121⟩, ⟨leave122,wins122⟩, ⟨leave123,wins123⟩,
   ⟨leave124,wins124⟩, ⟨leave125,wins125⟩, ⟨leave126,wins126⟩, ⟨leave127,wins127⟩,
   ⟨leave128,wins128⟩, ⟨leave129,wins129⟩, ⟨leave130,wins130⟩]


def TwoFivesCoverage := covers twoFivesBook [4,3,3]
  [[true,true,false],[false,true,true],[true,true,true]]

def ThreeFivesCoverage := covers threeFivesBook [4,4,4,3]
  [[true,true,true,false],[true,true,true,true]]

theorem twoFivesFinite_of_coverage (h : TwoFivesCoverage) : TwoFivesFinite :=
  accepts_of_covers twoFivesBook h

theorem threeFivesFinite_of_coverage (h : ThreeFivesCoverage) : ThreeFivesFinite :=
  accepts_of_covers threeFivesBook h

end OMA.AlspachSwitch

/- # Coverage under identification of vertex labels -/

namespace OMA.AlspachSwitch.Coverage

open Multiset

abbrev V := Fin 15
abbrev Edges := Multiset (Sym2 V)
abbrev rename (E : Edges) (f : V → V) := E.map (Sym2.map f)

def Simple (E : Edges) := E.Nodup ∧ ∀ e ∈ E, ¬e.IsDiag

instance (E : Edges) : Decidable (Simple E) := by unfold Simple; infer_instance

theorem simple_preimage {E : Edges} (f : V → V) (ok : Simple (rename E f)) : Simple E :=
  ⟨ok.1.of_map _, fun _ he hd => ok.2 _ (Multiset.mem_map_of_mem _ he) hd.map⟩

def Represented {m} (B : List (Certified 15 m)) (E : Edges) :=
  ∃ c ∈ B, ∃ f : V ↪ V, E = rename c.val f

def Closed {m} (B : List (Certified 15 m)) (E : Edges) :=
  ∀ f : V → V, Simple (rename E f) → Represented B (rename E f)

def merge (i j x : V) := if x = j then i else x

def decode (w : ℕ) (x : V) : V := ⟨(w / 16 ^ x.val % 16) % 15, Nat.mod_lt _ (by decide)⟩

abbrev Child {m} (B : List (Certified 15 m)) := {E : Edges // Closed B E} × ℕ

def checkChild {m} {B : List (Certified 15 m)} (E : Edges) : Option (Child B) → Bool
  | none => false
  | some (child,w) => decide (E = rename child.val (decode w))

theorem rename_twice (E : Edges) (f g : V → V) :
    rename (rename E f) g = rename E (g ∘ f) := by
  simp only [rename, Multiset.map_map, Function.comp_def, Sym2.map_map]

def bounded (k : ℕ) (E : Edges) := ∀ e ∈ E, ∀ x : V, x ∈ e → x.val < k

instance (k : ℕ) (E : Edges) : Decidable (bounded k E) := by unfold bounded; infer_instance

theorem close_step {m} {B : List (Certified 15 m)} {E : Edges}
    (c : Certified 15 m) (hc : c ∈ B) (ec : c.val = E)
    (k : ℕ) (hk : k ≤ 15) (hb : bounded k E)
    (row : Fin k → Fin k → Option (Child B))
    (ok : ∀ i j : Fin k, i < j →
      let F := rename E (merge (i.castLE hk) (j.castLE hk))
      Simple F → checkChild F (row i j) = true) : Closed B E := by
  intro f simple
  let g (i : Fin k) := f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) g
      (Fin.castLE_injective hk) inj
    refine ⟨c,hc,σ.toEmbedding,?_⟩
    rw [ec]
    apply Multiset.map_congr rfl
    intro e he
    apply Sym2.map_congr
    intro v hv
    exact (hσ ⟨v.val,hb e he v hv⟩).symm
  · have pair : ∃ i j : Fin k, i < j ∧ g i = g j := by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩ := inj
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,h,eq.symm⟩
    obtain ⟨i,j,hij,h⟩ := pair
    let F := rename E (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename E f := by
      rw [rename_twice]
      congr 1
      funext x
      by_cases eq : x = j.castLE hk
      · subst x; simpa [merge,g] using h
      · simp [merge,eq]
    have hs : Simple (rename F f) := same.symm ▸ simple
    have hit := ok i j hij (simple_preimage f hs)
    cases hr : row i j with
    | none => simp [hr,checkChild] at hit
    | some p =>
      obtain ⟨child,w⟩ := p
      have he : F = rename child.val (decode w) := of_decide_eq_true (by simpa only [hr,checkChild] using hit)
      rw [he,rename_twice] at hs same
      exact same ▸ child.property _ hs

end OMA.AlspachSwitch.Coverage

/- # Checking vertex identifications with finite lists of ordered pairs -/

namespace OMA.AlspachSwitch.Coverage

abbrev Pairs := List (V × V)
def ed (p : V × V) : Sym2 V := s(p.1,p.2)
def graph (L : Pairs) : Edges := ↑(L.map ed)
def pairMap (f : V → V) (p : V × V) : V × V :=
  let x := f p.1
  let y := f p.2
  if x ≤ y then (x,y) else (y,x)

private theorem ed_pairMap (f : V → V) (p : V × V) : ed (pairMap f p) = (ed p).map f := by
  rcases p with ⟨a,b⟩
  simp only [pairMap,ed,Sym2.map_mk]
  split <;> first | rfl | exact Sym2.eq_swap

private theorem graph_map (f : V → V) (L : Pairs) :
    graph (L.map (pairMap f)) = rename (graph L) f := by
  simp only [graph,List.map_map,rename,Multiset.map_coe]
  simp [Function.comp_def,ed_pairMap]

def simpleTest (L : Pairs) := L.all (fun p => p.1 != p.2) && decide L.Nodup

private theorem simpleTest_of (L : Pairs) (h : Simple (graph L)) : simpleTest L = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,decide_eq_true (List.Nodup.of_map ed h.1)⟩
  intro p hp
  apply bne_iff_ne.mpr
  exact h.2 (ed p) (List.mem_map_of_mem hp)

abbrev RawChild {m} (B : List (Certified 15 m)) := {L : Pairs // Closed B (graph L)} × ℕ

def verifyRow {m} {B : List (Certified 15 m)} (L : Pairs) (k : ℕ)
    (row : ℕ → ℕ → Option (RawChild B)) : Bool :=
  (List.range k).all fun j => (List.range j).all fun i =>
    let Q := L.map (pairMap (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))
    !simpleTest Q || match row i j with
      | none => false
      | some (child,w) => Q.isPerm (child.val.map (pairMap (decode w)))

theorem raw_step {m} {B : List (Certified 15 m)} (c : Certified 15 m) (hc : c ∈ B)
    (L : Pairs) (ec : c.val = graph L)
    (k : ℕ) (hk : k ≤ 15) (bound : L.all (fun p => p.1.val < k && p.2.val < k) = true)
    (row : ℕ → ℕ → Option (RawChild B)) (ok : verifyRow L k row = true) : Closed B (graph L) := by
  let convert (p : RawChild B) : Child B := (⟨_,p.1.property⟩,p.2)
  apply close_step c hc ec k hk _ (fun i j => (row i.val j.val).map convert)
  · intro i j hij F hs
    have hj := List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt)
    have hit := List.all_eq_true.mp hj i.val (List.mem_range.mpr hij)
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk := Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    simp only [hcast] at hit
    let Q := L.map (pairMap (merge (i.castLE hk) (j.castLE hk)))
    have ge : graph Q = F := graph_map .. 
    have valid := simpleTest_of Q (ge.symm ▸ hs)
    change (!simpleTest Q || _) = true at hit
    simp only [valid,Bool.not_true,Bool.false_or] at hit
    cases hrow : row i.val j.val with
    | none => simp [hrow] at hit
    | some p =>
      obtain ⟨child,w⟩ := p
      simp only [hrow] at hit
      simp only [Option.map_some,convert,checkChild,decide_eq_true_eq]
      rw [← ge,← graph_map]
      exact Quot.sound ((List.isPerm_iff.mp hit).map _)
  · intro e he x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show e ∈ L.map ed from he)
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
    rcases Sym2.mem_iff.mp hx with h'|h' <;> subst x
    · exact of_decide_eq_true h.1
    · exact of_decide_eq_true h.2

end OMA.AlspachSwitch.Coverage

/- # Representing the initial cycles as images of three maximal leaves -/

namespace OMA.AlspachSwitch.Coverage

open Multiset

private theorem simple_words (ps : List (Word V)) (valid : ps.all Word.valid = true)
    (nd : (wordEdges ps).Nodup) : Simple (wordEdges ps) := by
  refine ⟨nd,?_⟩
  clear nd
  induction ps with
  | nil => simp [wordEdges]
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨C,_,eq⟩ := realize_polygon p.first p.rest (of_decide_eq_true hp).1 (of_decide_eq_true hp).2
    change ∀ e ∈ p.edges + wordEdges ps, ¬ e.IsDiag
    intro e he
    rcases Multiset.mem_add.mp he with h|h
    · rw [show p.edges = _ from eq.symm] at h
      induction e using Sym2.ind with
      | _ x y => exact (C.walk.adj_of_mem_edges h).ne
    · exact ih hs _ h

private theorem rotate_word (p : Word V) (z : V) (hz : z ∈ p.vertices) :
    ∃ l : List V, l.length = p.rest.length ∧ p.edges = route z l z := by
  obtain ⟨u,r⟩ := p
  rcases List.mem_cons.mp hz with rfl|h
  · exact ⟨r,rfl,rfl⟩
  · obtain ⟨L,R,rfl⟩ := List.append_of_mem h
    refine ⟨R ++ u :: L,by simp; omega,?_⟩
    change route u (L ++ z :: R) u = _
    rw [route_split,route_split,add_comm]

private theorem tri (p : Word V) (z : V) (hz : z ∈ p.vertices) (h : p.rest.length + 1 = 3) :
    ∃ a b, p.edges = route z [a,b] z := by
  obtain ⟨l,hl,e⟩ := rotate_word p z hz
  exact ⟨_,_,List.eq_getElem_of_length_eq_two l (by omega) ▸ e⟩

private theorem quad (p : Word V) (z : V) (hz : z ∈ p.vertices) (h : p.rest.length + 1 = 4) :
    ∃ a b c, p.edges = route z [a,b,c] z := by
  obtain ⟨l,hl,e⟩ := rotate_word p z hz
  exact ⟨_,_,_,List.eq_getElem_of_length_eq_three l (by omega) ▸ e⟩

private theorem by_image {m} {B : List (Certified 15 m)} {E F : Edges}
    (closed : Closed B E) (f : V → V) (ok : Simple F) (h : rename E f = F) :
    Represented B F := h ▸ closed f (h.symm ▸ ok)

theorem two_initial (hQT : Closed twoFivesBook TwoFivesCertificates.leave12)
    (hTT : Closed twoFivesBook TwoFivesCertificates.leave8) : TwoFivesCoverage := by
  intro ps z lens valid mark nd
  obtain ⟨p,_,rfl,hp,lens⟩ := List.map_eq_cons_iff.mp lens
  obtain ⟨q,_,rfl,hq,lens⟩ := List.map_eq_cons_iff.mp lens
  obtain ⟨r,rfl,hr⟩ := List.map_eq_singleton_iff.mp lens
  have simple := simple_words _ valid nd
  have hm : z ∈ q.vertices ∧ (z ∈ p.vertices ∨ z ∈ r.vertices) := by
    simp [marks] at mark
    tauto
  obtain ⟨d,e,eq⟩ := tri q z hm.1 hq
  rcases hm.2 with hit|hit
  · obtain ⟨a,b,c,ep⟩ := quad p z hit hp
    obtain ⟨x,y,er⟩ := tri r r.first (by simp [Word.vertices]) hr
    let f (i : V) := [z,a,b,c,d,e,r.first,x,y][i.val]?.getD z
    apply by_image hQT f simple
    have core : TwoFivesCertificates.leave12 =
        route (0:V) [1,2,3] 0 + (route 0 [4,5] 0 + route 6 [7,8] 6) := by decide
    rw [core]
    change _ = p.edges + (q.edges + (r.edges + 0))
    rw [ep,eq,er,add_zero]
    simp only [rename,Multiset.map_add,map_route]
    rfl
  · obtain ⟨g,h,er⟩ := tri r z hit hr
    obtain ⟨a,b,c,ep⟩ := quad p p.first (by simp [Word.vertices]) hp
    let f (i : V) := [z,d,e,g,h,p.first,a,b,c][i.val]?.getD z
    apply by_image hTT f simple
    have core : TwoFivesCertificates.leave8 =
        route (5:V) [6,7,8] 5 + (route 0 [1,2] 0 + route 0 [3,4] 0) := by decide
    rw [core]
    change _ = p.edges + (q.edges + (r.edges + 0))
    rw [ep,eq,er,add_zero]
    simp only [rename,Multiset.map_add,map_route]
    rfl

theorem three_initial (closed : Closed threeFivesBook ThreeFivesCertificates.leave130) :
    ThreeFivesCoverage := by
  intro ps z lens valid mark nd
  obtain ⟨p,_,rfl,hp,lens⟩ := List.map_eq_cons_iff.mp lens
  obtain ⟨q,_,rfl,hq,lens⟩ := List.map_eq_cons_iff.mp lens
  obtain ⟨r,_,rfl,hr,lens⟩ := List.map_eq_cons_iff.mp lens
  obtain ⟨s,rfl,hs⟩ := List.map_eq_singleton_iff.mp lens
  have hm : z ∈ p.vertices ∧ z ∈ q.vertices ∧ z ∈ r.vertices := by
    simp [marks] at mark
    tauto
  obtain ⟨a,b,c,ep⟩ := quad p z hm.1 hp
  obtain ⟨d,e,f,eq⟩ := quad q z hm.2.1 hq
  obtain ⟨g,h,i,er⟩ := quad r z hm.2.2 hr
  obtain ⟨x,y,es⟩ := tri s s.first (by simp [Word.vertices]) hs
  let φ (j : V) := [z,a,b,c,d,e,f,g,h,i,s.first,x,y][j.val]?.getD z
  apply by_image closed φ (simple_words _ valid nd)
  have core : ThreeFivesCertificates.leave130 =
      route (0:V) [1,2,3] 0 + (route 0 [4,5,6] 0 +
      (route 0 [7,8,9] 0 + route 10 [11,12] 10)) := by decide
  rw [core]
  change _ = p.edges + (q.edges + (r.edges + (s.edges + 0)))
  rw [ep,eq,er,es,add_zero]
  simp only [rename,Multiset.map_add,map_route]
  rfl

end OMA.AlspachSwitch.Coverage

/- # Vertex identifications of the two-pentagon leaves -/

namespace OMA.AlspachSwitch.Coverage.Two
open Multiset TwoFivesCertificates

private def edges2 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
private def table2 : List (ℕ × RawChild twoFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child2 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges2,raw_step (twoFivesBook[2]'(by decide)) (List.getElem_mem ..) edges2 rfl 5 (by decide) (by decide)
    (fun i j => table2.lookup (15*j+i)) (by decide +kernel)⟩

private def edges3 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(2,5),(3,4)]
private def table3 : List (ℕ × RawChild twoFivesBook) :=
  [(79,(child2,274960))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child3 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges3,raw_step (twoFivesBook[3]'(by decide)) (List.getElem_mem ..) edges3 rfl 6 (by decide) (by decide)
    (fun i j => table3.lookup (15*j+i)) (by decide +kernel)⟩

private def edges0 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,5),(1,6),(3,4)]
private def table0 : List (ℕ × RawChild twoFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child0 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges0,raw_step (twoFivesBook[0]'(by decide)) (List.getElem_mem ..) edges0 rfl 7 (by decide) (by decide)
    (fun i j => table0.lookup (15*j+i)) (by decide +kernel)⟩

private def edges4 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,6),(3,4),(3,5),(5,6)]
private def table4 : List (ℕ × RawChild twoFivesBook) :=
  [(77,(child3,6566416)),
    (94,(child3,5378880))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child4 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges4,raw_step (twoFivesBook[4]'(by decide)) (List.getElem_mem ..) edges4 rfl 7 (by decide) (by decide)
    (fun i j => table4.lookup (15*j+i)) (by decide +kernel)⟩

private def edges5 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(2,6),(3,4)]
private def table5 : List (ℕ × RawChild twoFivesBook) :=
  [(78,(child3,6566416)),
    (93,(child3,5517840)),
    (79,(child3,6504976)),
    (94,(child3,5456400))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child5 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges5,raw_step (twoFivesBook[5]'(by decide)) (List.getElem_mem ..) edges5 rfl 7 (by decide) (by decide)
    (fun i j => table5.lookup (15*j+i)) (by decide +kernel)⟩

private def edges6 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(3,4),(3,5),(3,6)]
private def table6 : List (ℕ × RawChild twoFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child6 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges6,raw_step (twoFivesBook[6]'(by decide)) (List.getElem_mem ..) edges6 rfl 7 (by decide) (by decide)
    (fun i j => table6.lookup (15*j+i)) (by decide +kernel)⟩

private def edges1 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(3,4),(5,6),(6,7)]
private def table1 : List (ℕ × RawChild twoFivesBook) :=
  [(91,(child0,86259472)),
    (92,(child0,91500832)),
    (93,(child0,88155952)),
    (94,(child0,87107392))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child1 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges1,raw_step (twoFivesBook[1]'(by decide)) (List.getElem_mem ..) edges1 rfl 8 (by decide) (by decide)
    (fun i j => table1.lookup (15*j+i)) (by decide +kernel)⟩

private def edges7 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,7),(3,4),(5,6),(6,7)]
private def table7 : List (ℕ × RawChild twoFivesBook) :=
  [(90,(child0,86259472)),
    (92,(child5,91501072)),
    (78,(child4,124006928)),
    (93,(child6,122958352)),
    (108,(child4,90452496)),
    (79,(child4,123945488)),
    (94,(child6,122896912)),
    (109,(child4,90391056))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child7 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges7,raw_step (twoFivesBook[7]'(by decide)) (List.getElem_mem ..) edges7 rfl 8 (by decide) (by decide)
    (fun i j => table7.lookup (15*j+i)) (by decide +kernel)⟩

private def edges9 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(2,4),(5,6),(5,7),(6,7)]
private def table9 : List (ℕ × RawChild twoFivesBook) :=
  [(75,(child0,55009568)),
    (90,(child0,55005472)),
    (105,(child0,54939936)),
    (76,(child5,54948353)),
    (91,(child5,54882817)),
    (106,(child5,54878721)),
    (77,(child0,55009538)),
    (92,(child0,55005442)),
    (107,(child0,54939906)),
    (78,(child5,68641283)),
    (93,(child5,68637187)),
    (108,(child5,68510211)),
    (79,(child5,51802628)),
    (94,(child5,51737092)),
    (109,(child5,51794436))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child9 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges9,raw_step (twoFivesBook[9]'(by decide)) (List.getElem_mem ..) edges9 rfl 8 (by decide) (by decide)
    (fun i j => table9.lookup (15*j+i)) (by decide +kernel)⟩

private def edges10 : Pairs := [(0,1),(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(2,3),(4,5),(6,7)]
private def table10 : List (ℕ × RawChild twoFivesBook) :=
  [(62,(child5,87454209)),
    (77,(child5,54948353)),
    (93,(child5,119821072)),
    (108,(child5,103043856)),
    (94,(child4,37029652)),
    (109,(child4,37029396)),
    (95,(child4,52892677)),
    (110,(child4,52827141))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child10 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges10,raw_step (twoFivesBook[10]'(by decide)) (List.getElem_mem ..) edges10 rfl 8 (by decide) (by decide)
    (fun i j => table10.lookup (15*j+i)) (by decide +kernel)⟩

private def edges11 : Pairs := [(0,1),(0,3),(0,4),(0,5),(1,2),(2,3),(2,6),(2,7),(4,5),(6,7)]
private def table11 : List (ℕ × RawChild twoFivesBook) :=
  [(90,(child0,57954592)),
    (105,(child0,104091936)),
    (62,(child0,87515394)),
    (77,(child0,55009538)),
    (94,(child6,51848452)),
    (109,(child6,51782916)),
    (95,(child6,51848197)),
    (110,(child6,51782661))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child11 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges11,raw_step (twoFivesBook[11]'(by decide)) (List.getElem_mem ..) edges11 rfl 8 (by decide) (by decide)
    (fun i j => table11.lookup (15*j+i)) (by decide +kernel)⟩

private def edges8 : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(5,6),(5,8),(6,7),(7,8)]
private def table8 : List (ℕ × RawChild twoFivesBook) :=
  [(75,(child1,1736716816)),
    (90,(child1,2018783760)),
    (105,(child1,2237936144)),
    (120,(child1,1985229328)),
    (76,(child7,1736716816)),
    (91,(child7,2018783760)),
    (106,(child7,1703162384)),
    (121,(child7,1985229328)),
    (77,(child7,2271490336)),
    (92,(child7,1484009760)),
    (107,(child7,1703162144)),
    (122,(child7,1450455328)),
    (78,(child7,1736516656)),
    (93,(child7,2018583600)),
    (108,(child7,1702962224)),
    (123,(child7,1450255408)),
    (79,(child7,2271290176)),
    (94,(child7,2018583360)),
    (109,(child7,1702961984)),
    (124,(child7,1450255168))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child8 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges8,raw_step (twoFivesBook[8]'(by decide)) (List.getElem_mem ..) edges8 rfl 9 (by decide) (by decide)
    (fun i j => table8.lookup (15*j+i)) (by decide +kernel)⟩

private def edges12 : Pairs := [(0,1),(0,3),(0,4),(0,5),(1,2),(2,3),(4,5),(6,7),(6,8),(7,8)]
private def table12 : List (ℕ × RawChild twoFivesBook) :=
  [(90,(child1,305420400)),
    (105,(child1,305562944)),
    (120,(child1,305419888)),
    (91,(child10,2018783760)),
    (106,(child10,2253664784)),
    (121,(child10,1985229328)),
    (62,(child9,2271433232)),
    (77,(child9,2271490576)),
    (92,(child11,2018783760)),
    (107,(child11,1750348304)),
    (122,(child11,1985229328)),
    (93,(child10,2018775600)),
    (108,(child10,1750340144)),
    (123,(child10,1733562928)),
    (94,(child7,840463620)),
    (109,(child7,840336644)),
    (124,(child7,840332548)),
    (95,(child7,840463365)),
    (110,(child7,840459269)),
    (125,(child7,840393733))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child12 : {L : Pairs // Closed twoFivesBook (graph L)} :=
  ⟨edges12,raw_step (twoFivesBook[12]'(by decide)) (List.getElem_mem ..) edges12 rfl 9 (by decide) (by decide)
    (fun i j => table12.lookup (15*j+i)) (by decide +kernel)⟩

theorem closed8 : Closed twoFivesBook leave8 := child8.property
theorem closed12 : Closed twoFivesBook leave12 := child12.property
end OMA.AlspachSwitch.Coverage.Two

/- # Vertex identifications of the three-pentagon leaves -/

namespace OMA.AlspachSwitch.Coverage.Three
open Multiset ThreeFivesCertificates

private def edges1 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,5),(4,5)]
private def table1 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child1 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges1,raw_step (threeFivesBook[1]'(by decide)) (List.getElem_mem ..) edges1 rfl 7 (by decide) (by decide)
    (fun i j => table1.lookup (15*j+i)) (by decide +kernel)⟩

private def edges4 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(3,5),(3,6),(4,5),(5,6)]
private def table4 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child4 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges4,raw_step (threeFivesBook[4]'(by decide)) (List.getElem_mem ..) edges4 rfl 7 (by decide) (by decide)
    (fun i j => table4.lookup (15*j+i)) (by decide +kernel)⟩

private def edges2 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(3,7),(4,5)]
private def table2 : List (ℕ × RawChild threeFivesBook) :=
  [(110,(child1,106181136))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child2 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges2,raw_step (threeFivesBook[2]'(by decide)) (List.getElem_mem ..) edges2 rfl 8 (by decide) (by decide)
    (fun i j => table2.lookup (15*j+i)) (by decide +kernel)⟩

private def edges5 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(3,5),(3,7),(4,5),(5,7)]
private def table5 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child1,106181136)),
    (111,(child4,106181136))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child5 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges5,raw_step (threeFivesBook[5]'(by decide)) (List.getElem_mem ..) edges5 rfl 8 (by decide) (by decide)
    (fun i j => table5.lookup (15*j+i)) (by decide +kernel)⟩

private def edges10 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(4,6),(6,7)]
private def table10 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child10 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges10,raw_step (threeFivesBook[10]'(by decide)) (List.getElem_mem ..) edges10 rfl 8 (by decide) (by decide)
    (fun i j => table10.lookup (15*j+i)) (by decide +kernel)⟩

private def edges11 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,5),(2,3),(2,4),(3,5),(4,5),(4,6),(6,7)]
private def table11 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child1,122958352)),
    (93,(child1,121786672))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child11 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges11,raw_step (threeFivesBook[11]'(by decide)) (List.getElem_mem ..) edges11 rfl 8 (by decide) (by decide)
    (fun i j => table11.lookup (15*j+i)) (by decide +kernel)⟩

private def edges12 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,6),(2,3),(2,4),(3,6),(4,5),(4,6),(6,7)]
private def table12 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child12 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges12,raw_step (threeFivesBook[12]'(by decide)) (List.getElem_mem ..) edges12 rfl 8 (by decide) (by decide)
    (fun i j => table12.lookup (15*j+i)) (by decide +kernel)⟩

private def edges13 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,7),(2,3),(2,4),(3,7),(4,5),(4,6),(6,7)]
private def table13 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child13 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges13,raw_step (threeFivesBook[13]'(by decide)) (List.getElem_mem ..) edges13 rfl 8 (by decide) (by decide)
    (fun i j => table13.lookup (15*j+i)) (by decide +kernel)⟩

private def edges16 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,5),(1,6),(2,3),(2,4),(4,5),(4,6),(5,6),(6,7)]
private def table16 : List (ℕ × RawChild threeFivesBook) :=
  [(93,(child1,121786672))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child16 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges16,raw_step (threeFivesBook[16]'(by decide)) (List.getElem_mem ..) edges16 rfl 8 (by decide) (by decide)
    (fun i j => table16.lookup (15*j+i)) (by decide +kernel)⟩

private def edges17 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,5),(1,7),(2,3),(2,4),(4,5),(4,6),(5,7),(6,7)]
private def table17 : List (ℕ × RawChild threeFivesBook) :=
  [(93,(child4,38090512))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child17 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges17,raw_step (threeFivesBook[17]'(by decide)) (List.getElem_mem ..) edges17 rfl 8 (by decide) (by decide)
    (fun i j => table17.lookup (15*j+i)) (by decide +kernel)⟩

private def edges22 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6),(6,7)]
private def table22 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child22 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges22,raw_step (threeFivesBook[22]'(by decide)) (List.getElem_mem ..) edges22 rfl 8 (by decide) (by decide)
    (fun i j => table22.lookup (15*j+i)) (by decide +kernel)⟩

private def edges23 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(2,5),(2,7),(4,5),(4,6),(5,7),(6,7)]
private def table23 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child1,56049952)),
    (93,(child1,21190432))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child23 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges23,raw_step (threeFivesBook[23]'(by decide)) (List.getElem_mem ..) edges23 rfl 8 (by decide) (by decide)
    (fun i j => table23.lookup (15*j+i)) (by decide +kernel)⟩

private def edges44 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(4,6),(4,7)]
private def table44 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child44 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges44,raw_step (threeFivesBook[44]'(by decide)) (List.getElem_mem ..) edges44 rfl 8 (by decide) (by decide)
    (fun i j => table44.lookup (15*j+i)) (by decide +kernel)⟩

private def edges45 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,5),(2,3),(2,4),(3,5),(4,5),(4,6),(4,7)]
private def table45 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child45 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges45,raw_step (threeFivesBook[45]'(by decide)) (List.getElem_mem ..) edges45 rfl 8 (by decide) (by decide)
    (fun i j => table45.lookup (15*j+i)) (by decide +kernel)⟩

private def edges53 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
private def table53 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child53 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges53,raw_step (threeFivesBook[53]'(by decide)) (List.getElem_mem ..) edges53 rfl 8 (by decide) (by decide)
    (fun i j => table53.lookup (15*j+i)) (by decide +kernel)⟩

private def edges59 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,4),(1,6),(2,3),(2,4),(4,5),(4,6),(5,6),(5,7)]
private def table59 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child59 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges59,raw_step (threeFivesBook[59]'(by decide)) (List.getElem_mem ..) edges59 rfl 8 (by decide) (by decide)
    (fun i j => table59.lookup (15*j+i)) (by decide +kernel)⟩

private def edges0 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,4),(1,6),(2,3),(2,4),(4,5),(7,8)]
private def table0 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child0 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges0,raw_step (threeFivesBook[0]'(by decide)) (List.getElem_mem ..) edges0 rfl 9 (by decide) (by decide)
    (fun i j => table0.lookup (15*j+i)) (by decide +kernel)⟩

private def edges3 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(4,5),(7,8)]
private def table3 : List (ℕ × RawChild threeFivesBook) :=
  [(108,(child2,2253664784)),
    (123,(child2,1985229328)),
    (110,(child2,2251445264)),
    (125,(child2,1983009808))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child3 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges3,raw_step (threeFivesBook[3]'(by decide)) (List.getElem_mem ..) edges3 rfl 9 (by decide) (by decide)
    (fun i j => table3.lookup (15*j+i)) (by decide +kernel)⟩

private def edges6 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(3,7),(3,8),(4,5),(7,8)]
private def table6 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child2,2253664784)),
    (121,(child2,1985229328)),
    (109,(child2,2237739584)),
    (124,(child2,1969304128)),
    (110,(child5,2253664784)),
    (125,(child5,1985229328)),
    (111,(child5,2234671424)),
    (126,(child5,1966235968))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child6 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges6,raw_step (threeFivesBook[6]'(by decide)) (List.getElem_mem ..) edges6 rfl 9 (by decide) (by decide)
    (fun i j => table6.lookup (15*j+i)) (by decide +kernel)⟩

private def edges8 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(2,3),(2,4),(4,5),(4,6),(6,7),(6,8)]
private def table8 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child8 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges8,raw_step (threeFivesBook[8]'(by decide)) (List.getElem_mem ..) edges8 rfl 9 (by decide) (by decide)
    (fun i j => table8.lookup (15*j+i)) (by decide +kernel)⟩

private def edges14 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,8),(2,3),(2,4),(3,8),(4,5),(4,6),(6,7)]
private def table14 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child2,2270442000)),
    (93,(child2,2270433840)),
    (124,(child10,1985229328)),
    (125,(child11,1985229328)),
    (126,(child12,1985229328)),
    (127,(child13,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child14 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges14,raw_step (threeFivesBook[14]'(by decide)) (List.getElem_mem ..) edges14 rfl 9 (by decide) (by decide)
    (fun i j => table14.lookup (15*j+i)) (by decide +kernel)⟩

private def edges15 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,4),(1,8),(2,3),(2,4),(4,5),(4,6),(4,8),(6,7)]
private def table15 : List (ℕ × RawChild threeFivesBook) :=
  [(93,(child2,2238911040)),
    (123,(child10,1985229328)),
    (127,(child2,1697804608))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child15 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges15,raw_step (threeFivesBook[15]'(by decide)) (List.getElem_mem ..) edges15 rfl 9 (by decide) (by decide)
    (fun i j => table15.lookup (15*j+i)) (by decide +kernel)⟩

private def edges18 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,5),(1,8),(2,3),(2,4),(4,5),(4,6),(5,8),(6,7)]
private def table18 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child2,2268222480)),
    (93,(child5,2270433840)),
    (123,(child11,1985229328)),
    (126,(child16,1985229328)),
    (127,(child17,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child18 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges18,raw_step (threeFivesBook[18]'(by decide)) (List.getElem_mem ..) edges18 rfl 9 (by decide) (by decide)
    (fun i j => table18.lookup (15*j+i)) (by decide +kernel)⟩

private def edges19 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,6),(1,8),(2,3),(2,4),(4,5),(4,6),(6,7),(6,8)]
private def table19 : List (ℕ × RawChild threeFivesBook) :=
  [(93,(child2,2270433840)),
    (123,(child12,1985229328)),
    (125,(child16,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child19 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges19,raw_step (threeFivesBook[19]'(by decide)) (List.getElem_mem ..) edges19 rfl 9 (by decide) (by decide)
    (fun i j => table19.lookup (15*j+i)) (by decide +kernel)⟩

private def edges20 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,7),(1,8),(2,3),(2,4),(4,5),(4,6),(6,7),(7,8)]
private def table20 : List (ℕ × RawChild threeFivesBook) :=
  [(93,(child5,2238911040)),
    (123,(child13,1985229328)),
    (124,(child2,1697804608)),
    (125,(child17,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child20 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges20,raw_step (threeFivesBook[20]'(by decide)) (List.getElem_mem ..) edges20 rfl 9 (by decide) (by decide)
    (fun i j => table20.lookup (15*j+i)) (by decide +kernel)⟩

private def edges24 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(2,5),(2,8),(4,5),(4,6),(5,8),(6,7)]
private def table24 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child2,2205242400)),
    (93,(child2,2171819040)),
    (126,(child22,1985229328)),
    (127,(child23,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child24 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges24,raw_step (threeFivesBook[24]'(by decide)) (List.getElem_mem ..) edges24 rfl 9 (by decide) (by decide)
    (fun i j => table24.lookup (15*j+i)) (by decide +kernel)⟩

private def edges25 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(2,6),(2,8),(4,5),(4,6),(6,7),(6,8)]
private def table25 : List (ℕ × RawChild threeFivesBook) :=
  [(125,(child22,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child25 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges25,raw_step (threeFivesBook[25]'(by decide)) (List.getElem_mem ..) edges25 rfl 9 (by decide) (by decide)
    (fun i j => table25.lookup (15*j+i)) (by decide +kernel)⟩

private def edges26 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(2,7),(2,8),(4,5),(4,6),(6,7),(7,8)]
private def table26 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child2,2203349280)),
    (93,(child2,2169795360)),
    (125,(child23,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child26 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges26,raw_step (threeFivesBook[26]'(by decide)) (List.getElem_mem ..) edges26 rfl 9 (by decide) (by decide)
    (fun i j => table26.lookup (15*j+i)) (by decide +kernel)⟩

private def edges28 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(4,8),(6,7),(7,8)]
private def table28 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child2,2234675520)),
    (121,(child2,1697804608)),
    (93,(child2,2232578880)),
    (123,(child2,1695707968))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child28 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges28,raw_step (threeFivesBook[28]'(by decide)) (List.getElem_mem ..) edges28 rfl 9 (by decide) (by decide)
    (fun i j => table28.lookup (15*j+i)) (by decide +kernel)⟩

private def edges30 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(5,6),(5,8),(6,7),(6,8)]
private def table30 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child2,2268222480)),
    (121,(child16,1985229328)),
    (122,(child22,1985229328)),
    (93,(child2,2266125360)),
    (123,(child16,1985155648))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child30 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges30,raw_step (threeFivesBook[30]'(by decide)) (List.getElem_mem ..) edges30 rfl 9 (by decide) (by decide)
    (fun i j => table30.lookup (15*j+i)) (by decide +kernel)⟩

private def edges31 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(5,7),(5,8),(6,7),(7,8)]
private def table31 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child5,2203349280)),
    (121,(child17,1985229328)),
    (122,(child23,1985229328)),
    (93,(child5,2171819040)),
    (123,(child17,1985221168))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child31 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges31,raw_step (threeFivesBook[31]'(by decide)) (List.getElem_mem ..) edges31 rfl 9 (by decide) (by decide)
    (fun i j => table31.lookup (15*j+i)) (by decide +kernel)⟩

private def edges36 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(2,3),(2,4),(2,6),(2,7),(4,5),(4,8)]
private def table36 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child36 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges36,raw_step (threeFivesBook[36]'(by decide)) (List.getElem_mem ..) edges36 rfl 9 (by decide) (by decide)
    (fun i j => table36.lookup (15*j+i)) (by decide +kernel)⟩

private def edges38 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,3),(2,4),(2,6),(2,7),(3,8),(4,5)]
private def table38 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child22,1412522608)),
    (125,(child22,1160863858)),
    (126,(child10,1416782608)),
    (127,(child10,1415722768))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child38 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges38,raw_step (threeFivesBook[38]'(by decide)) (List.getElem_mem ..) edges38 rfl 9 (by decide) (by decide)
    (fun i j => table38.lookup (15*j+i)) (by decide +kernel)⟩

private def edges39 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,4),(1,8),(2,3),(2,4),(2,6),(2,7),(4,5),(4,8)]
private def table39 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child22,1412522608)),
    (126,(child22,1415656048)),
    (127,(child22,1416716848))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child39 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges39,raw_step (threeFivesBook[39]'(by decide)) (List.getElem_mem ..) edges39 rfl 9 (by decide) (by decide)
    (fun i j => table39.lookup (15*j+i)) (by decide +kernel)⟩

private def edges46 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,3),(2,4),(3,8),(4,5),(4,6),(4,7)]
private def table46 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child44,1985229328)),
    (125,(child45,1985229328)),
    (126,(child45,1969500688)),
    (127,(child45,1696872208))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child46 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges46,raw_step (threeFivesBook[46]'(by decide)) (List.getElem_mem ..) edges46 rfl 9 (by decide) (by decide)
    (fun i j => table46.lookup (15*j+i)) (by decide +kernel)⟩

private def edges47 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,4),(1,8),(2,3),(2,4),(4,5),(4,6),(4,7),(4,8)]
private def table47 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child44,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child47 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges47,raw_step (threeFivesBook[47]'(by decide)) (List.getElem_mem ..) edges47 rfl 9 (by decide) (by decide)
    (fun i j => table47.lookup (15*j+i)) (by decide +kernel)⟩

private def edges48 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,5),(1,8),(2,3),(2,4),(4,5),(4,6),(4,7),(5,8)]
private def table48 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child45,1985229328)),
    (126,(child12,1949458768)),
    (127,(child12,1681019248))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child48 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges48,raw_step (threeFivesBook[48]'(by decide)) (List.getElem_mem ..) edges48 rfl 9 (by decide) (by decide)
    (fun i j => table48.lookup (15*j+i)) (by decide +kernel)⟩

private def edges50 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,5),(2,8),(4,5),(4,6),(4,7),(5,8)]
private def table50 : List (ℕ × RawChild threeFivesBook) :=
  [(126,(child22,1951805968)),
    (127,(child22,1683436048))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child50 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges50,raw_step (threeFivesBook[50]'(by decide)) (List.getElem_mem ..) edges50 rfl 9 (by decide) (by decide)
    (fun i j => table50.lookup (15*j+i)) (by decide +kernel)⟩

private def edges54 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(5,6),(5,8),(6,8)]
private def table54 : List (ℕ × RawChild threeFivesBook) :=
  [(121,(child12,1949458768)),
    (122,(child22,1951805968)),
    (123,(child12,1947358048)),
    (127,(child53,1985229328))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child54 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges54,raw_step (threeFivesBook[54]'(by decide)) (List.getElem_mem ..) edges54 rfl 9 (by decide) (by decide)
    (fun i j => table54.lookup (15*j+i)) (by decide +kernel)⟩

private def edges58 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,3),(2,4),(3,8),(4,5),(5,6),(5,7)]
private def table58 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child53,305423728)),
    (125,(child22,1110532213)),
    (126,(child13,611661328)),
    (127,(child13,610613008))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child58 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges58,raw_step (threeFivesBook[58]'(by decide)) (List.getElem_mem ..) edges58 rfl 9 (by decide) (by decide)
    (fun i j => table58.lookup (15*j+i)) (by decide +kernel)⟩

private def edges60 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,4),(1,8),(2,3),(2,4),(4,5),(4,8),(5,6),(5,7)]
private def table60 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child53,305423728)),
    (126,(child59,1985229328)),
    (127,(child59,1733571088))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child60 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges60,raw_step (threeFivesBook[60]'(by decide)) (List.getElem_mem ..) edges60 rfl 9 (by decide) (by decide)
    (fun i j => table60.lookup (15*j+i)) (by decide +kernel)⟩

private def edges61 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,6),(1,8),(2,3),(2,4),(4,5),(5,6),(5,7),(6,8)]
private def table61 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child13,611661328)),
    (124,(child59,1985229328)),
    (127,(child13,1412587888))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child61 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges61,raw_step (threeFivesBook[61]'(by decide)) (List.getElem_mem ..) edges61 rfl 9 (by decide) (by decide)
    (fun i j => table61.lookup (15*j+i)) (by decide +kernel)⟩

private def edges63 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,5),(2,8),(4,5),(5,6),(5,7),(5,8)]
private def table63 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child63 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges63,raw_step (threeFivesBook[63]'(by decide)) (List.getElem_mem ..) edges63 rfl 9 (by decide) (by decide)
    (fun i j => table63.lookup (15*j+i)) (by decide +kernel)⟩

private def edges70 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(6,7),(7,8)]
private def table70 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child22,1412587904)),
    (107,(child22,1412530784)),
    (108,(child22,1411474304)),
    (94,(child10,2270442000)),
    (109,(child44,1703162384)),
    (124,(child10,1733571088)),
    (110,(child53,305423744))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child70 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges70,raw_step (threeFivesBook[70]'(by decide)) (List.getElem_mem ..) edges70 rfl 9 (by decide) (by decide)
    (fun i j => table70.lookup (15*j+i)) (by decide +kernel)⟩

private def edges71 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,5),(2,3),(2,4),(3,5),(4,5),(6,7),(7,8)]
private def table71 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child23,607478144)),
    (107,(child22,1160872034)),
    (108,(child23,605381504)),
    (94,(child11,2270442000)),
    (109,(child45,1750348304)),
    (124,(child11,1733571088)),
    (110,(child22,1110532229))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child71 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges71,raw_step (threeFivesBook[71]'(by decide)) (List.getElem_mem ..) edges71 rfl 9 (by decide) (by decide)
    (fun i j => table71.lookup (15*j+i)) (by decide +kernel)⟩

private def edges72 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,6),(2,3),(2,4),(3,6),(4,5),(6,7),(7,8)]
private def table72 : List (ℕ × RawChild threeFivesBook) :=
  [(107,(child10,1417831184)),
    (94,(child10,2270442000)),
    (109,(child45,1482961424)),
    (124,(child13,1733571088)),
    (110,(child13,612709904))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child72 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges72,raw_step (threeFivesBook[72]'(by decide)) (List.getElem_mem ..) edges72 rfl 9 (by decide) (by decide)
    (fun i j => table72.lookup (15*j+i)) (by decide +kernel)⟩

private def edges73 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,7),(2,3),(2,4),(3,7),(4,5),(6,7),(7,8)]
private def table73 : List (ℕ × RawChild threeFivesBook) :=
  [(94,(child12,2270442000)),
    (109,(child44,1703162384)),
    (124,(child12,1733571088)),
    (110,(child22,1110532229))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child73 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges73,raw_step (threeFivesBook[73]'(by decide)) (List.getElem_mem ..) edges73 rfl 9 (by decide) (by decide)
    (fun i j => table73.lookup (15*j+i)) (by decide +kernel)⟩

private def edges75 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,4),(1,6),(2,3),(2,4),(4,5),(4,6),(6,7),(7,8)]
private def table75 : List (ℕ × RawChild threeFivesBook) :=
  [(107,(child22,1415676464)),
    (108,(child16,1410761504)),
    (124,(child2,1966235968)),
    (110,(child59,2253664784))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child75 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges75,raw_step (threeFivesBook[75]'(by decide)) (List.getElem_mem ..) edges75 rfl 9 (by decide) (by decide)
    (fun i j => table75.lookup (15*j+i)) (by decide +kernel)⟩

private def edges76 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,4),(1,7),(2,3),(2,4),(4,5),(4,7),(6,7),(7,8)]
private def table76 : List (ℕ × RawChild threeFivesBook) :=
  [(108,(child22,1411474304))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child76 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges76,raw_step (threeFivesBook[76]'(by decide)) (List.getElem_mem ..) edges76 rfl 9 (by decide) (by decide)
    (fun i j => table76.lookup (15*j+i)) (by decide +kernel)⟩

private def edges78 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,5),(1,6),(2,3),(2,4),(4,5),(5,6),(6,7),(7,8)]
private def table78 : List (ℕ × RawChild threeFivesBook) :=
  [(107,(child22,1164017714)),
    (108,(child17,1410499424)),
    (109,(child12,2217894224)),
    (124,(child17,1733571088))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child78 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges78,raw_step (threeFivesBook[78]'(by decide)) (List.getElem_mem ..) edges78 rfl 9 (by decide) (by decide)
    (fun i j => table78.lookup (15*j+i)) (by decide +kernel)⟩

private def edges79 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,5),(1,7),(2,3),(2,4),(4,5),(5,7),(6,7),(7,8)]
private def table79 : List (ℕ × RawChild threeFivesBook) :=
  [(108,(child23,605381504)),
    (94,(child16,2270442000)),
    (124,(child16,1733571088))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child79 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges79,raw_step (threeFivesBook[79]'(by decide)) (List.getElem_mem ..) edges79 rfl 9 (by decide) (by decide)
    (fun i j => table79.lookup (15*j+i)) (by decide +kernel)⟩

private def edges98 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8)]
private def table98 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child98 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges98,raw_step (threeFivesBook[98]'(by decide)) (List.getElem_mem ..) edges98 rfl 9 (by decide) (by decide)
    (fun i j => table98.lookup (15*j+i)) (by decide +kernel)⟩

private def edges100 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,8)]
private def table100 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child44,1985098768)),
    (125,(child44,1952593168)),
    (126,(child44,1951556368)),
    (127,(child44,1179793168))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child100 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges100,raw_step (threeFivesBook[100]'(by decide)) (List.getElem_mem ..) edges100 rfl 9 (by decide) (by decide)
    (fun i j => table100.lookup (15*j+i)) (by decide +kernel)⟩

private def edges106 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(1,3),(1,7),(2,3),(2,4),(2,5),(3,7),(6,7),(7,8)]
private def table106 : List (ℕ × RawChild threeFivesBook) :=
  [(92,(child22,2268156480)),
    (122,(child22,1731285568)),
    (109,(child22,1378976864)),
    (110,(child22,1110533504))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child106 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges106,raw_step (threeFivesBook[106]'(by decide)) (List.getElem_mem ..) edges106 rfl 9 (by decide) (by decide)
    (fun i j => table106.lookup (15*j+i)) (by decide +kernel)⟩

private def edges7 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(4,5),(7,8),(7,9),(8,9)]
private def table7 : List (ℕ × RawChild threeFivesBook) :=
  [(105,(child0,36881838608)),
    (120,(child0,40639934992)),
    (135,(child0,36344967696)),
    (106,(child3,36881838608)),
    (121,(child3,32586871312)),
    (136,(child3,36344967696)),
    (107,(child3,40858050848)),
    (122,(child3,32536551712)),
    (137,(child3,32268116256)),
    (108,(child6,36881838608)),
    (123,(child6,32586871312)),
    (138,(child6,36344967696)),
    (109,(child3,40889377088)),
    (124,(child3,40620941632)),
    (139,(child3,36325974336)),
    (110,(child6,36879619088)),
    (125,(child6,32584651792)),
    (140,(child6,36342748176)),
    (111,(child6,36831519008)),
    (126,(child6,32536551712)),
    (141,(child6,36294648096))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child7 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges7,raw_step (threeFivesBook[7]'(by decide)) (List.getElem_mem ..) edges7 rfl 10 (by decide) (by decide)
    (fun i j => table7.lookup (15*j+i)) (by decide +kernel)⟩

private def edges9 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(4,5),(4,6),(6,7),(8,9)]
private def table9 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child0,36898615824)),
    (93,(child0,36799992864)),
    (126,(child8,40639934992)),
    (141,(child8,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child9 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges9,raw_step (threeFivesBook[9]'(by decide)) (List.getElem_mem ..) edges9 rfl 10 (by decide) (by decide)
    (fun i j => table9.lookup (15*j+i)) (by decide +kernel)⟩

private def edges21 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,8),(1,9),(2,3),(2,4),(4,5),(4,6),(6,7),(8,9)]
private def table21 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child3,36898615824)),
    (93,(child6,36867084864)),
    (123,(child14,40639934992)),
    (138,(child14,36344967696)),
    (124,(child15,40639934992)),
    (139,(child15,36344967696)),
    (125,(child18,40639934992)),
    (140,(child18,36344967696)),
    (126,(child19,40639934992)),
    (141,(child19,36344967696)),
    (127,(child20,40639934992)),
    (142,(child20,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child21 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges21,raw_step (threeFivesBook[21]'(by decide)) (List.getElem_mem ..) edges21 rfl 10 (by decide) (by decide)
    (fun i j => table21.lookup (15*j+i)) (by decide +kernel)⟩

private def edges27 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(2,8),(2,9),(4,5),(4,6),(6,7),(8,9)]
private def table27 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child3,40858054944)),
    (93,(child3,40826524704)),
    (125,(child24,40639934992)),
    (140,(child24,36344967696)),
    (126,(child25,40639934992)),
    (141,(child25,36344967696)),
    (127,(child26,40639934992)),
    (142,(child26,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child27 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges27,raw_step (threeFivesBook[27]'(by decide)) (List.getElem_mem ..) edges27 rfl 10 (by decide) (by decide)
    (fun i j => table27.lookup (15*j+i)) (by decide +kernel)⟩

private def edges29 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,8),(4,9),(6,7),(8,9)]
private def table29 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child3,40889381184)),
    (121,(child15,40639934992)),
    (136,(child15,36344967696)),
    (93,(child3,40893616704)),
    (123,(child15,40639926832)),
    (138,(child15,36344959536)),
    (127,(child28,27805364752)),
    (142,(child28,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child29 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges29,raw_step (threeFivesBook[29]'(by decide)) (List.getElem_mem ..) edges29 rfl 10 (by decide) (by decide)
    (fun i j => table29.lookup (15*j+i)) (by decide +kernel)⟩

private def edges32 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(5,8),(5,9),(6,7),(8,9)]
private def table32 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child6,36896396304)),
    (121,(child18,40639934992)),
    (136,(child18,36344967696)),
    (122,(child24,40639934992)),
    (137,(child24,36344967696)),
    (93,(child6,36799992864)),
    (123,(child18,40639926832)),
    (138,(child18,36344959536)),
    (126,(child30,40639934992)),
    (141,(child30,36344967696)),
    (127,(child31,40639934992)),
    (142,(child31,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child32 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges32,raw_step (threeFivesBook[32]'(by decide)) (List.getElem_mem ..) edges32 rfl 10 (by decide) (by decide)
    (fun i j => table32.lookup (15*j+i)) (by decide +kernel)⟩

private def edges33 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(6,7),(6,8),(6,9),(8,9)]
private def table33 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child8,40639934992)),
    (135,(child8,36344967696)),
    (91,(child3,36898615824)),
    (121,(child19,40639934992)),
    (136,(child19,36344967696)),
    (122,(child25,40639934992)),
    (137,(child25,36344967696)),
    (93,(child3,36898607664)),
    (123,(child19,40639926832)),
    (138,(child19,36344959536)),
    (125,(child30,40639934992)),
    (140,(child30,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child33 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges33,raw_step (threeFivesBook[33]'(by decide)) (List.getElem_mem ..) edges33 rfl 10 (by decide) (by decide)
    (fun i j => table33.lookup (15*j+i)) (by decide +kernel)⟩

private def edges34 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(6,7),(7,8),(7,9),(8,9)]
private def table34 : List (ℕ × RawChild threeFivesBook) :=
  [(91,(child6,40858054944)),
    (121,(child20,40639934992)),
    (136,(child20,36344967696)),
    (122,(child26,40639934992)),
    (137,(child26,36344967696)),
    (93,(child6,40824501024)),
    (123,(child20,40639926832)),
    (138,(child20,36344959536)),
    (124,(child28,27805364752)),
    (139,(child28,36344967696)),
    (125,(child31,40639934992)),
    (140,(child31,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child34 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges34,raw_step (threeFivesBook[34]'(by decide)) (List.getElem_mem ..) edges34 rfl 10 (by decide) (by decide)
    (fun i j => table34.lookup (15*j+i)) (by decide +kernel)⟩

private def edges37 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(2,6),(2,7),(4,5),(8,9)]
private def table37 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child36,23464260112)),
    (139,(child36,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child37 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges37,raw_step (threeFivesBook[37]'(by decide)) (List.getElem_mem ..) edges37 rfl 10 (by decide) (by decide)
    (fun i j => table37.lookup (15*j+i)) (by decide +kernel)⟩

private def edges40 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,8),(1,9),(2,3),(2,4),(2,6),(2,7),(4,5),(8,9)]
private def table40 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child38,40639934992)),
    (138,(child38,36344967696)),
    (124,(child39,40639934992)),
    (139,(child39,36344967696)),
    (125,(child39,40638951442)),
    (140,(child39,36343984146)),
    (126,(child38,40589615632)),
    (141,(child38,36294648336)),
    (127,(child38,39566209552)),
    (142,(child38,35271242256))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child40 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges40,raw_step (threeFivesBook[40]'(by decide)) (List.getElem_mem ..) edges40 rfl 10 (by decide) (by decide)
    (fun i j => table40.lookup (15*j+i)) (by decide +kernel)⟩

private def edges41 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,6),(2,7),(4,5),(4,8),(4,9),(8,9)]
private def table41 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child36,23464260112)),
    (135,(child36,36344967696)),
    (121,(child39,40639934992)),
    (136,(child39,36344967696)),
    (123,(child39,39029338672)),
    (138,(child39,34734371376)),
    (126,(child39,38979007072)),
    (141,(child39,34684039776)),
    (127,(child39,39029322352)),
    (142,(child39,34734355056))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child41 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges41,raw_step (threeFivesBook[41]'(by decide)) (List.getElem_mem ..) edges41 rfl 10 (by decide) (by decide)
    (fun i j => table41.lookup (15*j+i)) (by decide +kernel)⟩

private def edges43 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(8,9)]
private def table43 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child36,15385912432)),
    (139,(child36,14630933616))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child43 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges43,raw_step (threeFivesBook[43]'(by decide)) (List.getElem_mem ..) edges43 rfl 10 (by decide) (by decide)
    (fun i j => table43.lookup (15*j+i)) (by decide +kernel)⟩

private def edges49 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,8),(1,9),(2,3),(2,4),(4,5),(4,6),(4,7),(8,9)]
private def table49 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child46,40639934992)),
    (138,(child46,36344967696)),
    (124,(child47,40639934992)),
    (139,(child47,36344967696)),
    (125,(child48,40639934992)),
    (140,(child48,36344967696)),
    (126,(child48,40624206352)),
    (141,(child48,36329239056)),
    (127,(child48,40356819472)),
    (142,(child48,36061852176))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child49 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges49,raw_step (threeFivesBook[49]'(by decide)) (List.getElem_mem ..) edges49 rfl 10 (by decide) (by decide)
    (fun i j => table49.lookup (15*j+i)) (by decide +kernel)⟩

private def edges51 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,8),(2,9),(4,5),(4,6),(4,7),(8,9)]
private def table51 : List (ℕ × RawChild threeFivesBook) :=
  [(125,(child50,40639934992)),
    (140,(child50,36344967696)),
    (126,(child50,40624206352)),
    (141,(child50,36329239056)),
    (127,(child50,40356819472)),
    (142,(child50,36061852176))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child51 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges51,raw_step (threeFivesBook[51]'(by decide)) (List.getElem_mem ..) edges51 rfl 10 (by decide) (by decide)
    (fun i j => table51.lookup (15*j+i)) (by decide +kernel)⟩

private def edges52 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(4,8),(4,9),(8,9)]
private def table52 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child36,15385912432)),
    (135,(child36,14630933616)),
    (121,(child47,40639934992)),
    (136,(child47,36344967696)),
    (123,(child47,40639926832)),
    (138,(child47,36344959536))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child52 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges52,raw_step (threeFivesBook[52]'(by decide)) (List.getElem_mem ..) edges52 rfl 10 (by decide) (by decide)
    (fun i j => table52.lookup (15*j+i)) (by decide +kernel)⟩

private def edges55 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(5,8),(5,9),(8,9)]
private def table55 : List (ℕ × RawChild threeFivesBook) :=
  [(121,(child48,40639934992)),
    (136,(child48,36344967696)),
    (122,(child50,40639934992)),
    (137,(child50,36344967696)),
    (123,(child48,40639926832)),
    (138,(child48,36344959536)),
    (126,(child54,40624206352)),
    (141,(child54,36344967696)),
    (127,(child54,40356819472)),
    (142,(child54,36061852176))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child55 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges55,raw_step (threeFivesBook[55]'(by decide)) (List.getElem_mem ..) edges55 rfl 10 (by decide) (by decide)
    (fun i j => table55.lookup (15*j+i)) (by decide +kernel)⟩

private def edges57 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(4,5),(5,6),(5,7),(8,9)]
private def table57 : List (ℕ × RawChild threeFivesBook) :=
  [(124,(child8,27742450192)),
    (139,(child8,27741401616))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child57 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges57,raw_step (threeFivesBook[57]'(by decide)) (List.getElem_mem ..) edges57 rfl 10 (by decide) (by decide)
    (fun i j => table57.lookup (15*j+i)) (by decide +kernel)⟩

private def edges62 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,8),(1,9),(2,3),(2,4),(4,5),(5,6),(5,7),(8,9)]
private def table62 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child58,40639934992)),
    (138,(child58,36344967696)),
    (124,(child60,40639934992)),
    (139,(child60,36344967696)),
    (125,(child25,14001725557)),
    (140,(child25,14000676981)),
    (126,(child61,40639934992)),
    (141,(child61,36344967696)),
    (127,(child61,40388276752)),
    (142,(child61,36093309456))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child62 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges62,raw_step (threeFivesBook[62]'(by decide)) (List.getElem_mem ..) edges62 rfl 10 (by decide) (by decide)
    (fun i j => table62.lookup (15*j+i)) (by decide +kernel)⟩

private def edges64 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,8),(2,9),(4,5),(5,6),(5,7),(8,9)]
private def table64 : List (ℕ × RawChild threeFivesBook) :=
  [(125,(child63,40639934992)),
    (140,(child63,36344967696)),
    (126,(child25,31232241682)),
    (141,(child25,31231193106)),
    (127,(child25,26937339922)),
    (142,(child25,26936291346))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child64 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges64,raw_step (threeFivesBook[64]'(by decide)) (List.getElem_mem ..) edges64 rfl 10 (by decide) (by decide)
    (fun i j => table64.lookup (15*j+i)) (by decide +kernel)⟩

private def edges65 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(4,8),(4,9),(5,6),(5,7),(8,9)]
private def table65 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child8,27742450192)),
    (135,(child8,27741401616)),
    (121,(child60,40639934992)),
    (136,(child60,36344967696)),
    (123,(child60,40639926832)),
    (138,(child60,36344959536)),
    (126,(child60,38975862112)),
    (141,(child60,34680894816)),
    (127,(child60,38975858032)),
    (142,(child60,34680890736))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child65 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges65,raw_step (threeFivesBook[65]'(by decide)) (List.getElem_mem ..) edges65 rfl 10 (by decide) (by decide)
    (fun i j => table65.lookup (15*j+i)) (by decide +kernel)⟩

private def edges67 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(1,2),(2,3),(2,4),(4,5),(4,9),(6,7),(7,8)]
private def table67 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child8,23961166208)),
    (107,(child36,22424085008)),
    (108,(child8,27968820368)),
    (109,(child36,14630933648)),
    (110,(child8,28010885648)),
    (142,(child8,13192431456))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child67 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges67,raw_step (threeFivesBook[67]'(by decide)) (List.getElem_mem ..) edges67 rfl 10 (by decide) (by decide)
    (fun i j => table67.lookup (15*j+i)) (by decide +kernel)⟩

private def edges68 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(4,5),(6,7),(7,8),(7,9)]
private def table68 : List (ℕ × RawChild threeFivesBook) :=
  [(94,(child8,13192431504)),
    (109,(child36,14630933648)),
    (124,(child8,13192423312)),
    (139,(child8,13192431456))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child68 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges68,raw_step (threeFivesBook[68]'(by decide)) (List.getElem_mem ..) edges68 rfl 10 (by decide) (by decide)
    (fun i j => table68.lookup (15*j+i)) (by decide +kernel)⟩

private def edges74 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,9),(2,3),(2,4),(3,9),(4,5),(6,7),(7,8)]
private def table74 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child24,40067293568)),
    (107,(child38,40405053968)),
    (108,(child24,40065196928)),
    (94,(child14,40925147664)),
    (109,(child46,40357868048)),
    (124,(child14,40388276752)),
    (139,(child70,36344967696)),
    (110,(child58,40908370448)),
    (140,(child71,36344967696)),
    (141,(child72,36344967696)),
    (142,(child73,36344967696)),
    (143,(child72,27788587536))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child74 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges74,raw_step (threeFivesBook[74]'(by decide)) (List.getElem_mem ..) edges74 rfl 10 (by decide) (by decide)
    (fun i j => table74.lookup (15*j+i)) (by decide +kernel)⟩

private def edges77 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,4),(1,9),(2,3),(2,4),(4,5),(4,9),(6,7),(7,8)]
private def table77 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child25,40067293568)),
    (107,(child39,39599759888)),
    (108,(child30,40065196928)),
    (138,(child70,36344967696)),
    (94,(child15,40925147664)),
    (109,(child47,40357868048)),
    (124,(child15,40388276752)),
    (110,(child60,40908370448)),
    (141,(child75,36344967696)),
    (142,(child76,36344967696)),
    (143,(child75,27788587536))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child77 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges77,raw_step (threeFivesBook[77]'(by decide)) (List.getElem_mem ..) edges77 rfl 10 (by decide) (by decide)
    (fun i j => table77.lookup (15*j+i)) (by decide +kernel)⟩

private def edges80 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,5),(1,9),(2,3),(2,4),(4,5),(5,9),(6,7),(7,8)]
private def table80 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child26,40067293568)),
    (107,(child39,39598776338)),
    (108,(child31,40065196928)),
    (138,(child71,36344967696)),
    (94,(child18,40925147664)),
    (109,(child48,40405053968)),
    (124,(child18,40388276752)),
    (110,(child25,14001725573)),
    (141,(child78,36344967696)),
    (142,(child79,36344967696)),
    (143,(child78,27788587536))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child80 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges80,raw_step (threeFivesBook[80]'(by decide)) (List.getElem_mem ..) edges80 rfl 10 (by decide) (by decide)
    (fun i j => table80.lookup (15*j+i)) (by decide +kernel)⟩

private def edges81 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,6),(1,9),(2,3),(2,4),(4,5),(6,7),(6,9),(7,8)]
private def table81 : List (ℕ × RawChild threeFivesBook) :=
  [(107,(child38,39599759888)),
    (108,(child18,40065205088)),
    (138,(child72,36344967696)),
    (94,(child15,40925147664)),
    (109,(child48,40137667088)),
    (124,(child20,40388276752)),
    (139,(child75,36344967696)),
    (110,(child61,40908370448)),
    (140,(child78,36344967696)),
    (143,(child14,31477367136))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child81 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges81,raw_step (threeFivesBook[81]'(by decide)) (List.getElem_mem ..) edges81 rfl 10 (by decide) (by decide)
    (fun i j => table81.lookup (15*j+i)) (by decide +kernel)⟩

private def edges82 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,7),(1,9),(2,3),(2,4),(4,5),(6,7),(7,8),(7,9)]
private def table82 : List (ℕ × RawChild threeFivesBook) :=
  [(108,(child24,40065196928)),
    (138,(child73,36344967696)),
    (94,(child19,40925147664)),
    (109,(child47,40357868048)),
    (124,(child19,40388276752)),
    (139,(child76,36344967696)),
    (110,(child25,14001725573)),
    (140,(child79,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child82 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges82,raw_step (threeFivesBook[82]'(by decide)) (List.getElem_mem ..) edges82 rfl 10 (by decide) (by decide)
    (fun i j => table82.lookup (15*j+i)) (by decide +kernel)⟩

private def edges84 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(2,9),(4,5),(5,9),(6,7),(7,8)]
private def table84 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child28,40067293568)),
    (107,(child36,39598776338)),
    (108,(child28,40065196928)),
    (94,(child24,40925147664)),
    (109,(child50,40405053968)),
    (124,(child24,40388276752)),
    (110,(child63,40908370448)),
    (141,(child24,19450442256)),
    (142,(child50,18930414096)),
    (143,(child24,18913702416))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child84 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges84,raw_step (threeFivesBook[84]'(by decide)) (List.getElem_mem ..) edges84 rfl 10 (by decide) (by decide)
    (fun i j => table84.lookup (15*j+i)) (by decide +kernel)⟩

private def edges85 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,6),(2,9),(4,5),(6,7),(6,9),(7,8)]
private def table85 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child15,40067301728)),
    (108,(child15,40065205088)),
    (109,(child50,40137667088)),
    (124,(child26,40388276752)),
    (110,(child25,35527208978)),
    (140,(child24,19450442256)),
    (143,(child38,30389076576))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child85 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges85,raw_step (threeFivesBook[85]'(by decide)) (List.getElem_mem ..) edges85 rfl 10 (by decide) (by decide)
    (fun i j => table85.lookup (15*j+i)) (by decide +kernel)⟩

private def edges86 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,7),(2,9),(4,5),(6,7),(7,8),(7,9)]
private def table86 : List (ℕ × RawChild threeFivesBook) :=
  [(94,(child25,40925147664)),
    (124,(child25,40388276752)),
    (110,(child63,40908370448)),
    (140,(child50,18930414096))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child86 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges86,raw_step (threeFivesBook[86]'(by decide)) (List.getElem_mem ..) edges86 rfl 10 (by decide) (by decide)
    (fun i j => table86.lookup (15*j+i)) (by decide +kernel)⟩

private def edges88 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(4,6),(4,9),(6,7),(6,9),(7,8)]
private def table88 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child19,40067301728)),
    (136,(child75,36344967696)),
    (107,(child39,39062876768)),
    (108,(child19,40065205088)),
    (138,(child75,36344959536)),
    (124,(child28,31831896592)),
    (110,(child60,38975866208)),
    (143,(child54,31547732496))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child88 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges88,raw_step (threeFivesBook[88]'(by decide)) (List.getElem_mem ..) edges88 rfl 10 (by decide) (by decide)
    (fun i j => table88.lookup (15*j+i)) (by decide +kernel)⟩

private def edges89 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(4,7),(4,9),(6,7),(7,8),(7,9)]
private def table89 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child8,13192431456)),
    (106,(child25,40067293568)),
    (136,(child76,36344967696)),
    (108,(child25,40065196928)),
    (138,(child76,36344959536))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child89 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges89,raw_step (threeFivesBook[89]'(by decide)) (List.getElem_mem ..) edges89 rfl 10 (by decide) (by decide)
    (fun i j => table89.lookup (15*j+i)) (by decide +kernel)⟩

private def edges91 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(5,6),(5,9),(6,7),(6,9),(7,8)]
private def table91 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child20,40067301728)),
    (136,(child78,36344967696)),
    (107,(child39,39061893218)),
    (137,(child24,19450442256)),
    (108,(child20,40065205088)),
    (138,(child78,36344959536)),
    (109,(child54,40892641808)),
    (124,(child31,40388276752)),
    (143,(child58,30385923456))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child91 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges91,raw_step (threeFivesBook[91]'(by decide)) (List.getElem_mem ..) edges91 rfl 10 (by decide) (by decide)
    (fun i j => table91.lookup (15*j+i)) (by decide +kernel)⟩

private def edges92 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(5,7),(5,9),(6,7),(7,8),(7,9)]
private def table92 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child26,40067293568)),
    (136,(child79,36344967696)),
    (107,(child36,39598776338)),
    (137,(child50,18930414096)),
    (108,(child26,40065196928)),
    (138,(child79,36344959536)),
    (94,(child30,40925147664)),
    (124,(child30,40388276752))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child92 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges92,raw_step (threeFivesBook[92]'(by decide)) (List.getElem_mem ..) edges92 rfl 10 (by decide) (by decide)
    (fun i j => table92.lookup (15*j+i)) (by decide +kernel)⟩

private def edges94 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(6,7),(6,8),(6,9),(7,8),(8,9)]
private def table94 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child14,40067301728)),
    (136,(child14,31477367136)),
    (107,(child38,38979011168)),
    (137,(child38,30389076576)),
    (108,(child14,40065196928)),
    (138,(child14,31475262336)),
    (94,(child28,32368767504)),
    (109,(child54,40137667088)),
    (124,(child28,31831896592)),
    (139,(child54,31547732496)),
    (110,(child58,38975858048)),
    (140,(child58,30385923456))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child94 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges94,raw_step (threeFivesBook[94]'(by decide)) (List.getElem_mem ..) edges94 rfl 10 (by decide) (by decide)
    (fun i j => table94.lookup (15*j+i)) (by decide +kernel)⟩

private def edges99 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(2,5),(2,6),(2,7),(8,9)]
private def table99 : List (ℕ × RawChild threeFivesBook) :=
  [(122,(child98,23511446032)),
    (137,(child98,36344967696))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child99 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges99,raw_step (threeFivesBook[99]'(by decide)) (List.getElem_mem ..) edges99 rfl 10 (by decide) (by decide)
    (fun i j => table99.lookup (15*j+i)) (by decide +kernel)⟩

private def edges101 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,7),(8,9)]
private def table101 : List (ℕ × RawChild threeFivesBook) :=
  [(123,(child100,40639934992)),
    (138,(child100,36344967696)),
    (124,(child100,40639873552)),
    (139,(child100,36344906256)),
    (125,(child100,40590660112)),
    (140,(child100,36295692816)),
    (126,(child100,40589615632)),
    (141,(child100,36294648336)),
    (127,(child100,39834579472)),
    (142,(child100,35539612176))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child101 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges101,raw_step (threeFivesBook[101]'(by decide)) (List.getElem_mem ..) edges101 rfl 10 (by decide) (by decide)
    (fun i j => table101.lookup (15*j+i)) (by decide +kernel)⟩

private def edges103 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(1,2),(2,3),(2,4),(2,5),(2,9),(6,7),(7,8)]
private def table103 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child36,26667487808)),
    (107,(child98,35539620368)),
    (108,(child36,26936054288)),
    (109,(child36,35255521808)),
    (110,(child36,27003269648)),
    (142,(child36,35524129296))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child103 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges103,raw_step (threeFivesBook[103]'(by decide)) (List.getElem_mem ..) edges103 rfl 10 (by decide) (by decide)
    (fun i j => table103.lookup (15*j+i)) (by decide +kernel)⟩

private def edges104 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),(2,5),(6,7),(7,8),(7,9)]
private def table104 : List (ℕ × RawChild threeFivesBook) :=
  [(92,(child36,35527275024)),
    (107,(child98,35539620368)),
    (122,(child36,26937340432)),
    (137,(child36,35524129296))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child104 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges104,raw_step (threeFivesBook[104]'(by decide)) (List.getElem_mem ..) edges104 rfl 10 (by decide) (by decide)
    (fun i j => table104.lookup (15*j+i)) (by decide +kernel)⟩

private def edges107 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(1,3),(1,9),(2,3),(2,4),(2,5),(3,9),(6,7),(7,8)]
private def table107 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child50,39815635328)),
    (92,(child38,39821193744)),
    (107,(child100,39821128208)),
    (122,(child38,39819096592)),
    (108,(child50,39813538688)),
    (109,(child54,40048428128)),
    (139,(child70,36344837136)),
    (110,(child54,39779984768)),
    (140,(child70,36343788816)),
    (141,(child73,22087677456)),
    (142,(child106,36344967696)),
    (143,(child73,22085580816))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child107 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges107,raw_step (threeFivesBook[107]'(by decide)) (List.getElem_mem ..) edges107 rfl 10 (by decide) (by decide)
    (fun i j => table107.lookup (15*j+i)) (by decide +kernel)⟩

private def edges108 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(1,6),(1,9),(2,3),(2,4),(2,5),(6,7),(6,9),(7,8)]
private def table108 : List (ℕ × RawChild threeFivesBook) :=
  [(107,(child100,39820943888)),
    (122,(child39,39820079122)),
    (108,(child48,39813546848)),
    (138,(child73,22087677456)),
    (109,(child48,39545111648)),
    (139,(child73,22070904336)),
    (110,(child48,39779992928)),
    (140,(child73,13497751056)),
    (143,(child46,31194251616))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child108 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges108,raw_step (threeFivesBook[108]'(by decide)) (List.getElem_mem ..) edges108 rfl 10 (by decide) (by decide)
    (fun i j => table108.lookup (15*j+i)) (by decide +kernel)⟩

private def edges109 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(1,7),(1,9),(2,3),(2,4),(2,5),(6,7),(7,8),(7,9)]
private def table109 : List (ℕ × RawChild threeFivesBook) :=
  [(92,(child39,39821193744)),
    (122,(child39,39819096592)),
    (108,(child50,39813538688)),
    (138,(child106,36344967696)),
    (109,(child50,39545111648)),
    (139,(child106,36344906256)),
    (110,(child50,39779984768)),
    (140,(child106,36342878736))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child109 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges109,raw_step (threeFivesBook[109]'(by decide)) (List.getElem_mem ..) edges109 rfl 10 (by decide) (by decide)
    (fun i j => table109.lookup (15*j+i)) (by decide +kernel)⟩

private def edges111 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(2,6),(2,9),(6,7),(6,9),(7,8)]
private def table111 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child47,39784186208)),
    (122,(child36,39820079122)),
    (108,(child47,38995657568)),
    (109,(child47,38978880608)),
    (110,(child47,38993560928)),
    (143,(child100,30389076576))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child111 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges111,raw_step (threeFivesBook[111]'(by decide)) (List.getElem_mem ..) edges111 rfl 10 (by decide) (by decide)
    (fun i j => table111.lookup (15*j+i)) (by decide +kernel)⟩

private def edges112 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(2,7),(2,9),(6,7),(7,8),(7,9)]
private def table112 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child36,35524129296))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child112 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges112,raw_step (threeFivesBook[112]'(by decide)) (List.getElem_mem ..) edges112 rfl 10 (by decide) (by decide)
    (fun i j => table112.lookup (15*j+i)) (by decide +kernel)⟩

private def edges114 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(6,7),(6,8),(6,9),(7,8),(8,9)]
private def table114 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child46,39784186208)),
    (136,(child46,31194251616)),
    (92,(child36,39820210194)),
    (107,(child100,38979011168)),
    (122,(child36,39820079122)),
    (137,(child100,30389076576)),
    (108,(child46,38995649408)),
    (138,(child46,30405714816)),
    (109,(child46,38978880608)),
    (139,(child46,30388946016)),
    (110,(child46,38993552768)),
    (140,(child46,30403618176))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child114 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges114,raw_step (threeFivesBook[114]'(by decide)) (List.getElem_mem ..) edges114 rfl 10 (by decide) (by decide)
    (fun i j => table114.lookup (15*j+i)) (by decide +kernel)⟩

private def edges121 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,4),(1,7),(2,3),(4,5),(4,7),(5,6),(7,8),(8,9)]
private def table121 : List (ℕ × RawChild threeFivesBook) :=
  [(77,(child73,26366986000)),
    (92,(child78,40924164624)),
    (122,(child73,39248557072)),
    (137,(child78,27186967056)),
    (78,(child78,40920834880)),
    (123,(child78,27180307312)),
    (125,(child73,27266269552)),
    (140,(child78,13446440256)),
    (126,(child78,13443110512))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child121 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges121,raw_step (threeFivesBook[121]'(by decide)) (List.getElem_mem ..) edges121 rfl 10 (by decide) (by decide)
    (fun i j => table121.lookup (15*j+i)) (by decide +kernel)⟩

private def edges122 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,4),(1,8),(2,3),(4,5),(4,8),(5,6),(7,8),(8,9)]
private def table122 : List (ℕ × RawChild threeFivesBook) :=
  [(77,(child106,40926134800)),
    (92,(child79,40924164624)),
    (107,(child75,27189064208)),
    (137,(child75,27186967056)),
    (78,(child79,40920834880)),
    (123,(child24,10285781872)),
    (110,(child75,13448537408)),
    (140,(child75,13446440256)),
    (126,(child24,22317995632))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child122 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges122,raw_step (threeFivesBook[122]'(by decide)) (List.getElem_mem ..) edges122 rfl 10 (by decide) (by decide)
    (fun i j => table122.lookup (15*j+i)) (by decide +kernel)⟩

private def edges124 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,5),(1,8),(2,3),(4,5),(5,6),(5,8),(7,8),(8,9)]
private def table124 : List (ℕ × RawChild threeFivesBook) :=
  [(62,(child76,40926261776)),
    (92,(child76,40924164624)),
    (107,(child76,27189064208)),
    (137,(child76,27186967056)),
    (78,(child50,10621576000)),
    (123,(child50,9765753712))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child124 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges124,raw_step (threeFivesBook[124]'(by decide)) (List.getElem_mem ..) edges124 rfl 10 (by decide) (by decide)
    (fun i j => table124.lookup (15*j+i)) (by decide +kernel)⟩

private def edges127 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(2,3),(2,5),(2,8),(4,5),(5,6),(5,8),(7,8),(8,9)]
private def table127 : List (ℕ × RawChild threeFivesBook) :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child127 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges127,raw_step (threeFivesBook[127]'(by decide)) (List.getElem_mem ..) edges127 rfl 10 (by decide) (by decide)
    (fun i j => table127.lookup (15*j+i)) (by decide +kernel)⟩

private def edges35 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(6,7),(8,9),(8,10),(9,10)]
private def table35 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child9,663410192912)),
    (135,(child9,723539735056)),
    (150,(child9,654820258320)),
    (91,(child7,724093383184)),
    (121,(child21,727834702352)),
    (136,(child21,723539735056)),
    (151,(child21,654820258320)),
    (122,(child27,663410192912)),
    (137,(child27,723539735056)),
    (152,(child27,654820258320)),
    (93,(child7,723994760224)),
    (123,(child21,727834694192)),
    (138,(child21,723539726896)),
    (153,(child21,654820250160)),
    (124,(child29,663410192912)),
    (139,(child29,723539735056)),
    (154,(child29,654820258320)),
    (125,(child32,727834702352)),
    (140,(child32,723539735056)),
    (155,(child32,654820258320)),
    (126,(child33,727834702352)),
    (141,(child33,723539735056)),
    (156,(child33,654820258320)),
    (127,(child34,663410192912)),
    (142,(child34,723539735056)),
    (157,(child34,654820258320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child35 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges35,raw_step (threeFivesBook[35]'(by decide)) (List.getElem_mem ..) edges35 rfl 11 (by decide) (by decide)
    (fun i j => table35.lookup (15*j+i)) (by decide +kernel)⟩

private def edges42 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,6),(2,7),(4,5),(8,9),(8,10),(9,10)]
private def table42 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child37,663410192912)),
    (135,(child37,723539735056)),
    (150,(child37,654820258320)),
    (121,(child40,727834702352)),
    (136,(child40,723539735056)),
    (151,(child40,654820258320)),
    (122,(child37,663409209362)),
    (137,(child37,723538751506)),
    (152,(child37,654819274770)),
    (123,(child40,726224106032)),
    (138,(child40,721929138736)),
    (153,(child40,653209662000)),
    (124,(child41,663410192912)),
    (139,(child41,723539735056)),
    (154,(child41,654820258320)),
    (125,(child41,663409209362)),
    (140,(child41,594689732626)),
    (155,(child41,590394765330)),
    (126,(child40,726173774432)),
    (141,(child40,721878807136)),
    (156,(child40,653159330400)),
    (127,(child40,726224089712)),
    (142,(child40,593080103536)),
    (157,(child40,588785136240))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child42 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges42,raw_step (threeFivesBook[42]'(by decide)) (List.getElem_mem ..) edges42 rfl 11 (by decide) (by decide)
    (fun i j => table42.lookup (15*j+i)) (by decide +kernel)⟩

private def edges56 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(4,6),(4,7),(8,9),(8,10),(9,10)]
private def table56 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child43,663410192912)),
    (135,(child43,723539735056)),
    (150,(child43,654820258320)),
    (121,(child49,727834702352)),
    (136,(child49,723539735056)),
    (151,(child49,654820258320)),
    (122,(child51,663410192912)),
    (137,(child51,723539735056)),
    (152,(child51,654820258320)),
    (123,(child49,727834694192)),
    (138,(child49,723539726896)),
    (153,(child49,654820250160)),
    (124,(child52,663410192912)),
    (139,(child52,723539735056)),
    (154,(child52,654820258320)),
    (125,(child55,727834702352)),
    (140,(child55,723539735056)),
    (155,(child55,654820258320)),
    (126,(child55,727818973712)),
    (141,(child55,723524006416)),
    (156,(child55,654804529680)),
    (127,(child55,727551586832)),
    (142,(child55,594407600656)),
    (157,(child55,590112633360))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child56 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges56,raw_step (threeFivesBook[56]'(by decide)) (List.getElem_mem ..) edges56 rfl 11 (by decide) (by decide)
    (fun i j => table56.lookup (15*j+i)) (by decide +kernel)⟩

private def edges66 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(4,5),(5,6),(5,7),(8,9),(8,10),(9,10)]
private def table66 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child57,663410192912)),
    (135,(child57,723539735056)),
    (150,(child57,654820258320)),
    (121,(child62,727834702352)),
    (136,(child62,723539735056)),
    (151,(child62,654820258320)),
    (122,(child64,663410192912)),
    (137,(child64,723539735056)),
    (152,(child64,654820258320)),
    (123,(child62,727834694192)),
    (138,(child62,723539726896)),
    (153,(child62,654820250160)),
    (124,(child65,663410192912)),
    (139,(child65,723539735056)),
    (154,(child65,654820258320)),
    (125,(child64,661746115952)),
    (140,(child64,593026639216)),
    (155,(child64,588731671920)),
    (126,(child62,726170629472)),
    (141,(child62,721875662176)),
    (156,(child62,653156185440)),
    (127,(child62,726170625392)),
    (142,(child62,593026639216)),
    (157,(child62,588731671920))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child66 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges66,raw_step (threeFivesBook[66]'(by decide)) (List.getElem_mem ..) edges66 rfl 11 (by decide) (by decide)
    (fun i j => table66.lookup (15*j+i)) (by decide +kernel)⟩

private def edges69 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(0,9),(0,10),(1,2),(2,3),(2,4),(4,5),(6,7),(7,8),(9,10)]
private def table69 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child9,662837551488)),
    (107,(child37,662370017808)),
    (108,(child9,662835454848)),
    (94,(child9,663695405584)),
    (109,(child43,663128125968)),
    (124,(child9,663158534672)),
    (139,(child67,105062225056)),
    (154,(child67,654820258320)),
    (110,(child57,663678628368)),
    (142,(child68,723539735056)),
    (157,(child68,654820258320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child69 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges69,raw_step (threeFivesBook[69]'(by decide)) (List.getElem_mem ..) edges69 rfl 11 (by decide) (by decide)
    (fun i j => table69.lookup (15*j+i)) (by decide +kernel)⟩

private def edges83 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,9),(1,10),(2,3),(2,4),(4,5),(6,7),(7,8),(9,10)]
private def table83 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child27,662837551488)),
    (107,(child40,726794527248)),
    (108,(child32,727259964288)),
    (138,(child74,723539735056)),
    (153,(child74,654820258320)),
    (94,(child21,728119915024)),
    (109,(child49,727552635408)),
    (124,(child21,727583044112)),
    (139,(child77,723539735056)),
    (154,(child77,654820258320)),
    (110,(child62,728103137808)),
    (140,(child80,723539735056)),
    (155,(child80,654820258320)),
    (141,(child81,723539735056)),
    (156,(child81,654820258320)),
    (142,(child82,723539735056)),
    (157,(child82,654820258320)),
    (143,(child81,714983354896)),
    (158,(child81,646263878160))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child83 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges83,raw_step (threeFivesBook[83]'(by decide)) (List.getElem_mem ..) edges83 rfl 11 (by decide) (by decide)
    (fun i j => table83.lookup (15*j+i)) (by decide +kernel)⟩

private def edges87 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,9),(2,10),(4,5),(6,7),(7,8),(9,10)]
private def table87 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child29,662837551488)),
    (107,(child37,662369034258)),
    (108,(child29,662835454848)),
    (94,(child27,663695405584)),
    (109,(child51,663128125968)),
    (124,(child27,663158534672)),
    (110,(child64,663678628368)),
    (140,(child84,723539735056)),
    (155,(child84,654820258320)),
    (141,(child85,723539735056)),
    (156,(child85,654820258320)),
    (142,(child86,723539735056)),
    (157,(child86,654820258320)),
    (143,(child85,714983354896)),
    (158,(child85,646263878160))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child87 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges87,raw_step (threeFivesBook[87]'(by decide)) (List.getElem_mem ..) edges87 rfl 11 (by decide) (by decide)
    (fun i j => table87.lookup (15*j+i)) (by decide +kernel)⟩

private def edges90 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(4,9),(4,10),(6,7),(7,8),(9,10)]
private def table90 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child67,105062225056)),
    (150,(child67,654820258320)),
    (106,(child33,662837551488)),
    (136,(child77,723539735056)),
    (151,(child77,654820258320)),
    (107,(child41,726794527248)),
    (108,(child33,662835454848)),
    (138,(child77,723539726896)),
    (153,(child77,654820250160)),
    (94,(child29,728119915024)),
    (109,(child52,727552635408)),
    (124,(child29,727583044112)),
    (110,(child65,728103137808)),
    (141,(child88,723539735056)),
    (156,(child88,654820258320)),
    (142,(child89,723539735056)),
    (157,(child89,654820258320)),
    (143,(child88,714983354896)),
    (158,(child88,646263878160))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child90 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges90,raw_step (threeFivesBook[90]'(by decide)) (List.getElem_mem ..) edges90 rfl 11 (by decide) (by decide)
    (fun i j => table90.lookup (15*j+i)) (by decide +kernel)⟩

private def edges93 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(5,9),(5,10),(6,7),(7,8),(9,10)]
private def table93 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child34,662837551488)),
    (136,(child80,723539735056)),
    (151,(child80,654820258320)),
    (107,(child41,662369034258)),
    (137,(child84,723539735056)),
    (152,(child84,654820258320)),
    (108,(child34,662835454848)),
    (138,(child80,723539726896)),
    (153,(child80,654820250160)),
    (94,(child32,728119915024)),
    (109,(child55,727599821328)),
    (124,(child32,727583044112)),
    (110,(child64,661746115968)),
    (141,(child91,723539735056)),
    (156,(child91,654820258320)),
    (142,(child92,723539735056)),
    (157,(child92,654820258320)),
    (143,(child91,714983354896)),
    (158,(child91,646263878160))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child93 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges93,raw_step (threeFivesBook[93]'(by decide)) (List.getElem_mem ..) edges93 rfl 11 (by decide) (by decide)
    (fun i j => table93.lookup (15*j+i)) (by decide +kernel)⟩

private def edges95 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(6,7),(6,9),(6,10),(7,8),(9,10)]
private def table95 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child21,727262069088)),
    (136,(child81,723539735056)),
    (151,(child81,654820258320)),
    (107,(child40,726257644128)),
    (137,(child85,723539735056)),
    (152,(child85,654820258320)),
    (108,(child21,727259972448)),
    (138,(child81,723539726896)),
    (153,(child81,654820250160)),
    (94,(child29,663695405584)),
    (109,(child55,727332434448)),
    (124,(child34,663158534672)),
    (139,(child88,723539735056)),
    (154,(child88,654820258320)),
    (110,(child62,726170633568)),
    (140,(child91,723539735056)),
    (155,(child91,654820258320)),
    (143,(child94,518186611216)),
    (158,(child94,654820258320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child95 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges95,raw_step (threeFivesBook[95]'(by decide)) (List.getElem_mem ..) edges95 rfl 11 (by decide) (by decide)
    (fun i j => table95.lookup (15*j+i)) (by decide +kernel)⟩

private def edges96 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(6,7),(7,8),(7,9),(7,10),(9,10)]
private def table96 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child68,723539735056)),
    (150,(child68,654820258320)),
    (106,(child27,662837551488)),
    (136,(child82,723539735056)),
    (151,(child82,654820258320)),
    (107,(child37,662369034258)),
    (137,(child86,723539735056)),
    (152,(child86,654820258320)),
    (108,(child27,662835454848)),
    (138,(child82,723539726896)),
    (153,(child82,654820250160)),
    (94,(child33,728119915024)),
    (109,(child52,663128125968)),
    (124,(child33,727583044112)),
    (139,(child89,723539735056)),
    (154,(child89,654820258320)),
    (110,(child64,661746115968)),
    (140,(child92,723539735056)),
    (155,(child92,654820258320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child96 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges96,raw_step (threeFivesBook[96]'(by decide)) (List.getElem_mem ..) edges96 rfl 11 (by decide) (by decide)
    (fun i j => table96.lookup (15*j+i)) (by decide +kernel)⟩

private def edges102 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(2,3),(2,4),(2,5),(2,6),(2,7),(8,9),(8,10),(9,10)]
private def table102 : List (ℕ × RawChild threeFivesBook) :=
  [(120,(child99,663410192912)),
    (135,(child99,723539735056)),
    (150,(child99,654820258320)),
    (121,(child101,727834702352)),
    (136,(child101,723539735056)),
    (151,(child101,654820258320)),
    (122,(child99,663410192402)),
    (137,(child99,723539734546)),
    (152,(child99,654820257810)),
    (123,(child101,726224290352)),
    (138,(child101,721929323056)),
    (153,(child101,653209846320)),
    (124,(child101,726224286272)),
    (139,(child101,593080300096)),
    (154,(child101,588785332800)),
    (125,(child101,726175007312)),
    (140,(child101,721880040016)),
    (155,(child101,653160563280)),
    (126,(child101,726173958752)),
    (141,(child101,721878991456)),
    (156,(child101,653159514720)),
    (127,(child101,726224089712)),
    (142,(child101,593080103536)),
    (157,(child101,588785136240))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child102 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges102,raw_step (threeFivesBook[102]'(by decide)) (List.getElem_mem ..) edges102 rfl 11 (by decide) (by decide)
    (fun i j => table102.lookup (15*j+i)) (by decide +kernel)⟩

private def edges105 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(0,10),(1,2),(2,3),(2,4),(2,5),(6,7),(7,8),(9,10)]
private def table105 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child43,662554435968)),
    (92,(child37,662591451664)),
    (107,(child99,662591201808)),
    (122,(child37,662589354512)),
    (137,(child103,242503426576)),
    (152,(child103,654820258320)),
    (108,(child43,661765907328)),
    (109,(child43,661749138528)),
    (110,(child43,661763810688)),
    (142,(child104,723539735056)),
    (157,(child104,654820258320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child105 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges105,raw_step (threeFivesBook[105]'(by decide)) (List.getElem_mem ..) edges105 rfl 11 (by decide) (by decide)
    (fun i j => table105.lookup (15*j+i)) (by decide +kernel)⟩

private def edges110 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(1,9),(1,10),(2,3),(2,4),(2,5),(6,7),(7,8),(9,10)]
private def table110 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child51,662554435968)),
    (92,(child40,727015961104)),
    (107,(child101,727015711248)),
    (122,(child40,727013863952)),
    (108,(child55,727008306048)),
    (138,(child107,723539735056)),
    (153,(child107,654820258320)),
    (109,(child55,726739879008)),
    (139,(child107,723539673616)),
    (154,(child107,654820196880)),
    (110,(child55,726974752128)),
    (140,(child107,723537646096)),
    (155,(child107,654818169360)),
    (141,(child108,723539735056)),
    (156,(child108,654820258320)),
    (142,(child109,723539735056)),
    (157,(child109,654820258320)),
    (143,(child108,714983354896)),
    (158,(child108,646263878160))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child110 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges110,raw_step (threeFivesBook[110]'(by decide)) (List.getElem_mem ..) edges110 rfl 11 (by decide) (by decide)
    (fun i j => table110.lookup (15*j+i)) (by decide +kernel)⟩

private def edges113 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(2,9),(2,10),(6,7),(7,8),(9,10)]
private def table113 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child103,242503426576)),
    (150,(child103,654820258320)),
    (106,(child52,662554435968)),
    (92,(child37,662590468114)),
    (107,(child99,662591201298)),
    (122,(child37,662590337042)),
    (108,(child52,661765907328)),
    (109,(child52,661749138528)),
    (110,(child52,661763810688)),
    (141,(child111,723539735056)),
    (156,(child111,654820258320)),
    (142,(child112,723539735056)),
    (157,(child112,654820258320)),
    (143,(child111,714983354896)),
    (158,(child111,646263878160))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child113 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges113,raw_step (threeFivesBook[113]'(by decide)) (List.getElem_mem ..) edges113 rfl 11 (by decide) (by decide)
    (fun i j => table113.lookup (15*j+i)) (by decide +kernel)⟩

private def edges115 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(6,7),(6,9),(6,10),(7,8),(9,10)]
private def table115 : List (ℕ × RawChild threeFivesBook) :=
  [(106,(child49,726978953568)),
    (136,(child108,723539735056)),
    (151,(child108,654820258320)),
    (92,(child37,662590468114)),
    (107,(child101,726210458208)),
    (122,(child41,662590337042)),
    (137,(child111,723539735056)),
    (152,(child111,654820258320)),
    (108,(child49,726190424928)),
    (138,(child108,723539542576)),
    (153,(child108,654820065840)),
    (109,(child49,726173647968)),
    (139,(child108,723539538496)),
    (154,(child108,654820061760)),
    (110,(child49,726188328288)),
    (140,(child108,723537445456)),
    (155,(child108,654817968720)),
    (143,(child114,518186611216)),
    (158,(child114,654820258320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child115 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges115,raw_step (threeFivesBook[115]'(by decide)) (List.getElem_mem ..) edges115 rfl 11 (by decide) (by decide)
    (fun i j => table115.lookup (15*j+i)) (by decide +kernel)⟩

private def edges116 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(6,7),(7,8),(7,9),(7,10),(9,10)]
private def table116 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child104,723539735056)),
    (150,(child104,654820258320)),
    (106,(child51,662554435968)),
    (136,(child109,723539735056)),
    (151,(child109,654820258320)),
    (92,(child41,662591451664)),
    (107,(child99,662591201298)),
    (122,(child41,662589354512)),
    (137,(child112,723539735056)),
    (152,(child112,654820258320)),
    (108,(child51,661765907328)),
    (138,(child109,723539542576)),
    (153,(child109,654820065840)),
    (109,(child51,661749138528)),
    (139,(child109,723539538496)),
    (154,(child109,654820061760)),
    (110,(child51,661763810688)),
    (140,(child109,723537445456)),
    (155,(child109,654817968720))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child116 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges116,raw_step (threeFivesBook[116]'(by decide)) (List.getElem_mem ..) edges116 rfl 11 (by decide) (by decide)
    (fun i j => table116.lookup (15*j+i)) (by decide +kernel)⟩

private def edges118 : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(0,9),(0,10),(1,2),(2,3),(2,10),(4,5),(5,6),(7,8),(8,9)]
private def table118 : List (ℕ × RawChild threeFivesBook) :=
  [(76,(child67,728117698880)),
    (121,(child67,714377171312)),
    (77,(child103,247084655120)),
    (122,(child103,233347457552)),
    (78,(child67,315804066320)),
    (123,(child67,508225102352)),
    (124,(child68,82315678832)),
    (110,(child68,82319009088)),
    (125,(child104,82315613552)),
    (140,(child68,82316911936)),
    (155,(child67,315804168720)),
    (126,(child68,82313582192)),
    (158,(child67,508225401360))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child118 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges118,raw_step (threeFivesBook[118]'(by decide)) (List.getElem_mem ..) edges118 rfl 11 (by decide) (by decide)
    (fun i j => table118.lookup (15*j+i)) (by decide +kernel)⟩

private def edges120 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,3),(1,10),(2,3),(3,10),(4,5),(5,6),(7,8),(8,9)]
private def table120 : List (ℕ × RawChild threeFivesBook) :=
  [(76,(child84,728117698880)),
    (121,(child84,714377171312)),
    (62,(child74,728121029136)),
    (77,(child107,728120963600)),
    (92,(child74,728118931984)),
    (107,(child74,714383831568)),
    (122,(child107,714383766032)),
    (137,(child74,714381734416)),
    (78,(child84,728115602240)),
    (123,(child84,714375074672)),
    (124,(child94,700639974512)),
    (154,(child74,178365215760)),
    (110,(child94,700643304768)),
    (125,(child114,700639909232)),
    (140,(child94,700641207616)),
    (155,(child107,178365150480)),
    (126,(child94,700637877872)),
    (156,(child74,178363119120)),
    (157,(child74,164628018960)),
    (158,(child107,164627953680)),
    (159,(child74,164625922320))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child120 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges120,raw_step (threeFivesBook[120]'(by decide)) (List.getElem_mem ..) edges120 rfl 11 (by decide) (by decide)
    (fun i j => table120.lookup (15*j+i)) (by decide +kernel)⟩

private def edges123 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,4),(1,10),(2,3),(4,5),(4,10),(5,6),(7,8),(8,9)]
private def table123 : List (ℕ × RawChild threeFivesBook) :=
  [(121,(child85,714377171312)),
    (77,(child107,728120902160)),
    (92,(child80,728118931984)),
    (107,(child81,714383831568)),
    (122,(child108,714383766032)),
    (137,(child81,714381734416)),
    (78,(child80,728115602240)),
    (123,(child91,714375074672)),
    (153,(child74,178365215760)),
    (124,(child85,700639974512)),
    (110,(child81,700643304768)),
    (125,(child108,700640105792)),
    (140,(child81,700641207616)),
    (126,(child91,700637877872)),
    (156,(child74,384520315200)),
    (157,(child121,654820258320)),
    (158,(child122,654820258320)),
    (159,(child121,434991870480))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child123 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges123,raw_step (threeFivesBook[123]'(by decide)) (List.getElem_mem ..) edges123 rfl 11 (by decide) (by decide)
    (fun i j => table123.lookup (15*j+i)) (by decide +kernel)⟩

private def edges125 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,5),(1,10),(2,3),(4,5),(5,6),(5,10),(7,8),(8,9)]
private def table125 : List (ℕ × RawChild threeFivesBook) :=
  [(121,(child86,714377171312)),
    (62,(child77,728121029136)),
    (92,(child77,728118931984)),
    (107,(child82,714383831568)),
    (122,(child109,714383766032)),
    (137,(child82,714381734416)),
    (78,(child84,728115602240)),
    (123,(child92,714375074672)),
    (153,(child107,178365150480)),
    (124,(child88,700639974512)),
    (110,(child85,700643304768)),
    (125,(child111,700639909232)),
    (140,(child85,700641207616)),
    (126,(child88,700637877872)),
    (157,(child122,435025293840)),
    (158,(child124,654820258320)),
    (159,(child122,434991870480))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child125 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges125,raw_step (threeFivesBook[125]'(by decide)) (List.getElem_mem ..) edges125 rfl 11 (by decide) (by decide)
    (fun i j => table125.lookup (15*j+i)) (by decide +kernel)⟩

private def edges128 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(2,3),(2,5),(2,10),(4,5),(5,6),(5,10),(7,8),(8,9)]
private def table128 : List (ℕ × RawChild threeFivesBook) :=
  [(150,(child67,315804168720)),
    (121,(child89,714377171312)),
    (107,(child86,714383831568)),
    (122,(child112,714383766032)),
    (137,(child86,714381734416)),
    (123,(child89,714375074672)),
    (124,(child89,700639974512)),
    (110,(child86,700643304768)),
    (125,(child112,700639909232)),
    (140,(child86,700641207616)),
    (126,(child89,700637877872)),
    (157,(child124,434917972080)),
    (158,(child127,654820258320)),
    (159,(child124,434917963920))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child128 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges128,raw_step (threeFivesBook[128]'(by decide)) (List.getElem_mem ..) edges128 rfl 11 (by decide) (by decide)
    (fun i j => table128.lookup (15*j+i)) (by decide +kernel)⟩

private def edges97 : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(4,5),(6,7),(7,8),(9,10),(9,11),(10,11)]
private def table97 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child69,12818167640592)),
    (150,(child69,12749448163856)),
    (165,(child69,11649936536080)),
    (106,(child35,11662248796544)),
    (136,(child83,12818167640592)),
    (151,(child83,10687863861776)),
    (166,(child83,11649936536080)),
    (107,(child42,11661781262864)),
    (137,(child87,12818167640592)),
    (152,(child87,12749448163856)),
    (167,(child87,11649936536080)),
    (108,(child35,11662246699904)),
    (138,(child83,12818167632432)),
    (153,(child83,12749448155696)),
    (168,(child83,11649936527920)),
    (94,(child35,11663106650640)),
    (109,(child56,11662539371024)),
    (124,(child35,11662569779728)),
    (139,(child90,11787375489552)),
    (154,(child90,10687863861776)),
    (169,(child90,10619144385040)),
    (110,(child66,11663089873424)),
    (140,(child93,12818167640592)),
    (155,(child93,10687863861776)),
    (170,(child93,11649936536080)),
    (141,(child95,12818167640592)),
    (156,(child95,10687863861776)),
    (171,(child95,11649936536080)),
    (142,(child96,12818167640592)),
    (157,(child96,12749448163856)),
    (172,(child96,11649936536080)),
    (143,(child95,12809611260432)),
    (158,(child95,12740891783696)),
    (173,(child95,11641380155920))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child97 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges97,raw_step (threeFivesBook[97]'(by decide)) (List.getElem_mem ..) edges97 rfl 12 (by decide) (by decide)
    (fun i j => table97.lookup (15*j+i)) (by decide +kernel)⟩

private def edges117 : Pairs := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(2,3),(2,4),(2,5),(6,7),(7,8),(9,10),(9,11),(10,11)]
private def table117 : List (ℕ × RawChild threeFivesBook) :=
  [(135,(child105,12818167640592)),
    (150,(child105,12749448163856)),
    (165,(child105,11649936536080)),
    (106,(child56,11661965681024)),
    (136,(child110,12818167640592)),
    (151,(child110,10687863861776)),
    (166,(child110,11649936536080)),
    (92,(child42,11662002696720)),
    (107,(child102,11662002446864)),
    (122,(child42,11662000599568)),
    (137,(child113,12818167640592)),
    (152,(child113,12749448163856)),
    (167,(child113,11649936536080)),
    (108,(child56,11661177152384)),
    (138,(child110,12818167448112)),
    (153,(child110,12749447971376)),
    (168,(child110,11649936343600)),
    (109,(child56,11661160383584)),
    (139,(child110,12818167444032)),
    (154,(child110,12749447967296)),
    (169,(child110,11649936339520)),
    (110,(child56,11661175055744)),
    (140,(child110,12818165350992)),
    (155,(child110,10687861572176)),
    (170,(child110,11649934246480)),
    (141,(child115,12818167640592)),
    (156,(child115,10687863861776)),
    (171,(child115,11649936536080)),
    (142,(child116,12818167640592)),
    (157,(child116,12749448163856)),
    (172,(child116,11649936536080)),
    (143,(child115,12809611260432)),
    (158,(child115,12740891783696)),
    (173,(child115,11641380155920))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child117 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges117,raw_step (threeFivesBook[117]'(by decide)) (List.getElem_mem ..) edges117 rfl 12 (by decide) (by decide)
    (fun i j => table117.lookup (15*j+i)) (by decide +kernel)⟩

private def edges119 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(0,10),(0,11),(1,2),(2,3),(4,5),(5,6),(7,8),(8,9),(10,11)]
private def table119 : List (ℕ × RawChild threeFivesBook) :=
  [(76,(child69,12822745604416)),
    (121,(child69,12809005076848)),
    (62,(child69,12822748934672)),
    (77,(child105,12822748869136)),
    (92,(child69,12822746837520)),
    (107,(child69,12809011737104)),
    (122,(child105,12809011671568)),
    (137,(child69,12809009639952)),
    (152,(child118,3953355174416)),
    (167,(child118,11649936536080)),
    (78,(child69,12822743507776)),
    (123,(child69,12809002980208)),
    (124,(child69,12795267880048)),
    (110,(child69,12795271210304)),
    (125,(child105,12795267814768)),
    (140,(child69,12795269113152)),
    (155,(child118,12749394502976)),
    (170,(child118,11649882875200)),
    (126,(child69,12795265783408)),
    (158,(child118,10330522630256)),
    (173,(child118,11430034249840))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child119 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges119,raw_step (threeFivesBook[119]'(by decide)) (List.getElem_mem ..) edges119 rfl 12 (by decide) (by decide)
    (fun i j => table119.lookup (15*j+i)) (by decide +kernel)⟩

private def edges126 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(1,10),(1,11),(2,3),(4,5),(5,6),(7,8),(8,9),(10,11)]
private def table126 : List (ℕ × RawChild threeFivesBook) :=
  [(76,(child87,12822745604416)),
    (121,(child87,12809005076848)),
    (62,(child83,12822748934672)),
    (77,(child110,12822748869136)),
    (92,(child83,12822746837520)),
    (107,(child83,12809011737104)),
    (122,(child110,12809011671568)),
    (137,(child83,12809009639952)),
    (78,(child93,12822743507776)),
    (123,(child93,12809002980208)),
    (153,(child120,12749448163856)),
    (168,(child120,11649936536080)),
    (124,(child95,12795267880048)),
    (154,(child123,12749448163856)),
    (169,(child123,11649936536080)),
    (110,(child95,12795271210304)),
    (125,(child115,12795267814768)),
    (140,(child95,12795269113152)),
    (155,(child125,12749448163856)),
    (170,(child125,11649936536080)),
    (126,(child95,12795265783408)),
    (156,(child123,12749414740496)),
    (171,(child123,11649903112720)),
    (157,(child123,12529653199376)),
    (172,(child123,11430141571600)),
    (158,(child125,12529653199376)),
    (173,(child125,11430141571600)),
    (159,(child123,12529619776016)),
    (174,(child123,11430108148240))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child126 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges126,raw_step (threeFivesBook[126]'(by decide)) (List.getElem_mem ..) edges126 rfl 12 (by decide) (by decide)
    (fun i j => table126.lookup (15*j+i)) (by decide +kernel)⟩

private def edges129 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(2,3),(2,10),(2,11),(4,5),(5,6),(7,8),(8,9),(10,11)]
private def table129 : List (ℕ × RawChild threeFivesBook) :=
  [(150,(child118,3953355174416)),
    (165,(child118,11649936536080)),
    (76,(child90,11791953453376)),
    (121,(child90,11778212925808)),
    (62,(child87,12822748934672)),
    (77,(child113,12822748869136)),
    (92,(child87,12822746837520)),
    (107,(child87,12809011737104)),
    (122,(child113,12809011671568)),
    (137,(child87,12809009639952)),
    (78,(child90,11791951356736)),
    (123,(child90,11778210829168)),
    (124,(child96,12795267880048)),
    (154,(child125,12749394502976)),
    (169,(child125,11649882875200)),
    (110,(child96,12795271210304)),
    (125,(child116,12795267814768)),
    (140,(child96,12795269113152)),
    (155,(child128,12749448163856)),
    (170,(child128,11649936536080)),
    (126,(child96,12795265783408)),
    (156,(child125,12749394494816)),
    (171,(child125,11649882867040)),
    (157,(child125,12529545877616)),
    (172,(child125,11430034249840)),
    (158,(child128,12529653199376)),
    (173,(child128,11430141571600)),
    (159,(child125,12529545869456)),
    (174,(child125,11430034241680))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child129 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges129,raw_step (threeFivesBook[129]'(by decide)) (List.getElem_mem ..) edges129 rfl 12 (by decide) (by decide)
    (fun i j => table129.lookup (15*j+i)) (by decide +kernel)⟩

private def edges130 : Pairs := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,9),(1,2),(2,3),(4,5),(5,6),(7,8),(8,9),(10,11),(10,12),(11,12)]
private def table130 : List (ℕ × RawChild threeFivesBook) :=
  [(150,(child119,223855680696848)),
    (165,(child119,222756169069072)),
    (180,(child119,205163983024656)),
    (76,(child97,223928978137408)),
    (121,(child97,223915237609840)),
    (151,(child126,207363006280208)),
    (166,(child126,189770820235792)),
    (181,(child126,205163983024656)),
    (62,(child97,223928981467664)),
    (77,(child117,223928981402128)),
    (92,(child97,223928979370512)),
    (107,(child97,223915244270096)),
    (122,(child117,223915244204560)),
    (137,(child97,223915242172944)),
    (152,(child129,223855680696848)),
    (167,(child129,222756169069072)),
    (182,(child129,205163983024656)),
    (78,(child97,223928976040768)),
    (123,(child97,223915235513200)),
    (153,(child126,223855680688688)),
    (168,(child126,222756169060912)),
    (183,(child126,205163983016496)),
    (124,(child97,223901500413040)),
    (154,(child126,207362952619328)),
    (169,(child126,222756115408192)),
    (184,(child126,205163929363776)),
    (110,(child97,223901503743296)),
    (125,(child117,223901500347760)),
    (140,(child97,223901501646144)),
    (155,(child129,223855627035968)),
    (170,(child129,222756115408192)),
    (185,(child129,205163929363776)),
    (126,(child97,223901498316400)),
    (156,(child126,207362952611168)),
    (171,(child126,189770766566752)),
    (186,(child126,205163929355616)),
    (157,(child126,223635778410608)),
    (172,(child126,222536266782832)),
    (187,(child126,204944080738416)),
    (158,(child129,223635778410608)),
    (173,(child129,222536266782832)),
    (188,(child129,204944080738416)),
    (159,(child126,207143103985808)),
    (174,(child126,222536266774672)),
    (189,(child126,204944080730256))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def child130 : {L : Pairs // Closed threeFivesBook (graph L)} :=
  ⟨edges130,raw_step (threeFivesBook[130]'(by decide)) (List.getElem_mem ..) edges130 rfl 13 (by decide) (by decide)
    (fun i j => table130.lookup (15*j+i)) (by decide +kernel)⟩

theorem closed130 : Closed threeFivesBook leave130 := child130.property
end OMA.AlspachSwitch.Coverage.Three

/- # Equalising two cycle lengths or shifting a shared vertex -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

/-- The smaller cycle uses 2,0,3 and the larger uses 4,0,1,5.
The remaining two paths may have arbitrary length and may intersect. -/
private abbrev shiftCore : Multiset (Sym2 (Fin 6)) :=
  route 2 [0] 3 + route 4 [0,1] 5

theorem shift_or_equalise {n : ℕ} (f : Fin 6 ↪ Fin n) (A B : List (Fin n))
    (ndA : (f 2 :: f 0 :: f 3 :: A).Nodup) (fresh : f 1 ∉ A)
    (ndB : (f 4 :: f 0 :: f 1 :: f 5 :: B).Nodup)
    (P : Family (Fin n))
    (full : covered P + (shiftCore.map (Sym2.map f) +
      (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (A.length+4) ::ₘ (B.length+3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((route (2 : Fin 6) [1] 3 + route 4 [0,1] 5).map (Sym2.map f) +
        (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n)) := by
  have ha : f 0 ∉ A := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndA).2).1 (by simp [h])
  have hb : f 0 ∉ B := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndB).2).1 (by simp [h])
  have hb' : f 1 ∉ B := fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp ndB).2).2).1 (by simp [h])
  have ext (i : Fin 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₁ (f.injective e),fun e => h₂ (f.injective e)⟩
  obtain ⟨a₀,a₁⟩ := route_avoids_poles A (ext 3 (by decide) (by decide))
    (ext 2 (by decide) (by decide)) (fun t ht => ⟨fun e => ha (e ▸ ht),fun e => fresh (e ▸ ht)⟩)
  obtain ⟨b₀,b₁⟩ := route_avoids_poles B (ext 5 (by decide) (by decide))
    (ext 4 (by decide) (by decide)) (fun t ht => ⟨fun e => hb (e ▸ ht),fun e => hb' (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,lQ,hQ⟩ := embedded_switch f 0 1 2 (by decide) shiftCore (by decide) _
    (fun t => by rw [incidence_add,a₀,b₀,zero_add])
    (fun S => by rw [Multiset.map_add,a₁,b₁]) P full
  have partners : ∀ i : Fin 6, i ≠ 2 → incidence 0 1 i shiftCore = 1 → i=3 ∨ i=4 ∨ i=5 := by decide
  rcases partners z hz hi with h|h
  · subst z
    right
    exact ⟨Q,lQ,(show shiftCore.map (pairSwitch 0 1 2 3) = route 2 [1] 3 + route 4 [0,1] 5 by decide) ▸ hQ⟩
  · left
    obtain ⟨s,hs,he⟩ : ∃ s : Fin 6, (s=0 ∨ s=1) ∧ shiftCore.map (pairSwitch 0 1 2 z) =
        route 2 [1,0] 3 + route 4 [s] 5 := by
      rcases h with rfl|rfl
      · exact ⟨1,Or.inr rfl,by decide⟩
      · exact ⟨0,Or.inl rfl,by decide⟩
    have n₁ : (f 2 :: f 1 :: f 0 :: f 3 :: A).Nodup := by
      simp_all [List.nodup_cons]
    have n₂ : (f 4 :: f s :: f 5 :: B).Nodup := by
      rcases hs with rfl|rfl <;> simp_all [List.nodup_cons]
    obtain ⟨C,hC,eC⟩ := realize_polygon (f 2) (f 1 :: f 0 :: f 3 :: A) n₁ (by simp)
    obtain ⟨D,hD,eD⟩ := realize_polygon (f 4) (f s :: f 5 :: B) n₂ (by simp)
    refine ⟨C ::ₘ D ::ₘ Q,?_,?_⟩
    · rw [he,Multiset.map_add,map_route,map_route] at hQ
      simp only [covered,cons_bind] at hQ ⊢
      rw [eC,eD,show route (f 2) (f 1 :: f 0 :: f 3 :: A) (f 2) =
        route (f 2) [f 1,f 0] (f 3) + route (f 3) A (f 2) from route_split (f 2) (f 3) (f 2) [f 1,f 0] A,
        show route (f 4) (f s :: f 5 :: B) (f 4) =
        route (f 4) [f s] (f 5) + route (f 5) B (f 4) from route_split (f 4) (f 5) (f 4) [f s] B]
      simp only [List.map_cons,List.map_nil] at hQ
      convert hQ using 1
      ac_rfl
    · simp [hC,hD,lQ]

end OMA.AlspachSwitch

/- # Joining a triangle to an arbitrary cycle, or relocating the triangle -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

private def joinCore (p q : Fin 6) := route p [2,3] p + route 5 [q] 4

/-- The second cycle runs from 4 to 5 along an arbitrary path. Its remaining
vertex is q. The triangle meets it at most at 0. Every partner except 3
produces a single cycle. Partner 3 moves the triangle from pole 0 to pole 1. -/
theorem join_or_relocate {n} (f : Fin 6 ↪ Fin n) (q : Fin 6) (hq : q=0 ∨ q=1)
    (T : List (Fin n)) (nd : T.Nodup) (fresh : ∀ i, f i ∉ T) (P : Family (Fin n))
    (full : covered P + ((joinCore 0 q).map (Sym2.map f) + route (f 4) T (f 5)) = allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (T.length+6) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((joinCore 1 q).map (Sym2.map f) + route (f 4) T (f 5)) = allEdges (Fin n)) := by
  have outside (i : Fin 6) (h₀ : i ≠ 0) (h₁ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₀ (f.injective e),fun e => h₁ (f.injective e)⟩
  obtain ⟨clear,fixed⟩ := route_avoids_poles T (outside 4 (by decide) (by decide))
    (outside 5 (by decide) (by decide)) (fun t ht => ⟨fun e => fresh 0 (e ▸ ht),fun e => fresh 1 (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,lQ,hQ⟩ := embedded_switch f 0 1 2 (by decide) (joinCore 0 q)
    (by rcases hq with rfl|rfl <;> decide) _ clear fixed P full
  by_cases same : z=3
  · right
    have e : (joinCore 0 q).map (pairSwitch 0 1 2 z) = joinCore 1 q := by
      subst z; rcases hq with rfl|rfl <;> decide
    exact ⟨Q,lQ,e ▸ hQ⟩
  · left
    have possibilities : ∀ q z : Fin 6, (q=0 ∨ q=1) → z ≠ 2 → z ≠ 3 →
        incidence 0 1 z (joinCore 0 q) = 1 →
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 [0,3,2,1] 4 ∨
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 [1,2,3,0] 4 := by decide
    obtain ⟨A,ha,hs,he⟩ : ∃ A : List (Fin 6), (5 :: (A ++ [4])).Nodup ∧ A.length = 4 ∧
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 A 4 := by
      rcases possibilities q z hq hz same hi with h|h
      · exact ⟨[0,3,2,1],by decide,rfl,h⟩
      · exact ⟨[1,2,3,0],by decide,rfl,h⟩
    have hn : ((5 :: (A ++ [4])).map f ++ T).Nodup :=
      List.nodup_append.mpr ⟨(List.nodup_map_iff f.injective).mpr ha,nd,
        fun x hx _ ht eq => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          exact fresh i (eq ▸ ht)⟩
    obtain ⟨C,hC,eC⟩ := realize_polygon (f 5) (A.map f ++ f 4 :: T) (by simpa using hn) (by simp [hs]; omega)
    refine ⟨C ::ₘ Q,?_,?_⟩
    · rw [he,map_route] at hQ
      simp only [covered,cons_bind] at hQ ⊢
      rw [eC,route_split]
      exact (add_comm ..).trans hQ
    · simp [hC,lQ,hs]; omega

end OMA.AlspachSwitch

/- # Reducing the joining problem to a triangle that meets the other cycle -/

namespace OMA.AlspachTransfer

open AlspachConjecture SimpleGraph Multiset OMA.AlspachSwitch

theorem arrange_join {n} (P : Multiset (KCycle n)) (T A : KCycle n)
    (hd : Decomposes (T ::ₘ A ::ₘ P)) (ht : T.length = 3) :
    Realizes n ((3+A.length) ::ₘ lengths P) ∨
    ∃ T' Q, Decomposes (T' ::ₘ A ::ₘ Q) ∧ T'.length = 3 ∧ lengths Q = lengths P ∧
      ∃ z, z ∈ T'.walk.support ∧ z ∈ A.walk.support := by
  by_cases meeting : ∃ z, z ∈ T.walk.support ∧ z ∈ A.walk.support
  · exact Or.inr ⟨T,P,hd,ht,rfl,meeting⟩
  let u := T.base
  let y := A.base
  obtain ⟨D,ndT,_,lt',et,vt⟩ := read_polygon T u T.walk.start_mem_support
  obtain ⟨p,q,rfl⟩ : ∃ p q, D=[p,q] := ⟨_,_,List.eq_getElem_of_length_eq_two D (by omega)⟩
  obtain ⟨S,ndA,sz,len,ed,va⟩ := read_polygon A y A.walk.start_mem_support
  obtain ⟨i,W,rfl⟩ := List.exists_cons_of_ne_nil (show S ≠ [] by rintro rfl; simp at sz)
  obtain ⟨j,L,hL⟩ := List.exists_cons_of_ne_nil (show W.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have ew : W = L.reverse ++ [j] := by simpa using congrArg List.reverse hL
  subst W
  let R := L.reverse
  have no (k : Fin n) (hk : k ∈ [u,p,q]) (hA : k ∈ y :: (i :: (R ++ [j]))) : False :=
    meeting ⟨k,(vt k).mp hk,(va k).mp hA⟩
  have names : [u,y,p,q,i,j].Nodup := by
    simp [List.nodup_cons] at ndT ndA ⊢
    simp [R] at no
    grind
  let f : Fin 6 ↪ Fin n := ⟨[u,y,p,q,i,j].get,names.injective_get⟩
  have rt : R.Nodup := by simp [List.nodup_cons,List.nodup_append,R] at ndA ⊢; tauto
  have free : ∀ k, f k ∉ R := by
    have nt (k : Fin n) (hk : k ∈ [u,p,q]) : k ∉ R := fun h => no _ hk (by simp [h])
    have nA : ∀ k ∈ [y,i,j], k ∉ R := by
      simp [List.nodup_cons,List.nodup_append,R] at ndA ⊢
      grind
    intro k
    have fk : f k ∈ [u,y,p,q,i,j] := List.get_mem [u,y,p,q,i,j] k
    simp at fk
    grind
  have ea : (A.edges : Multiset _) = route j [y] i + route i R j := by
    rw [ed]
    change route y (i :: (R ++ [j])) y = _
    simp only [route,route_split i j y R [],← singleton_add]
    ac_rfl
  have full := (decomposes_iff_covered _).mp hd
  have input : covered P + ((route (0 : Fin 6) [2,3] 0 + route 5 [1] 4).map (Sym2.map f) +
      route (f 4) R (f 5)) = allEdges (Fin n) := by
    rw [Multiset.map_add,map_route,map_route]
    simp only [covered,cons_bind] at full ⊢
    rw [et,ea] at full
    change _ + ((route u [p,q] u + route j [y] i) + route i R j) = _
    convert full using 1
    ac_rfl
  have la : A.length = R.length + 3 := by simp [R] at len ⊢; omega
  obtain h|⟨Q,lQ,moved⟩ := join_or_relocate f 1 (Or.inr rfl) R rt free P input
  · obtain ⟨C,e,l⟩ := h
    exact Or.inl ⟨C,(decomposes_iff_covered _).mpr e,by simpa [la,lengths,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using l⟩
  · obtain ⟨T',lT,eT⟩ := realize_polygon y [p,q] (show [y,p,q].Nodup by
      simp [List.nodup_cons] at names ⊢; grind) (by simp)
    refine Or.inr ⟨T',Q,(decomposes_iff_covered _).mpr ?_,by simpa using lT,lQ,y,?_,A.walk.start_mem_support⟩
    · change covered Q + ((route (1:Fin 6) [2,3] 1 + route 5 [1] 4).map (Sym2.map f) + route i R j) = _ at moved
      rw [Multiset.map_add,map_route,map_route] at moved
      simp only [covered,cons_bind] at moved ⊢
      rw [eT,ea]
      change _ + ((route y [p,q] y + route j [y] i) + route i R j) = _ at moved
      convert moved using 1
      ac_rfl
    · apply T'.walk.fst_mem_support_of_mem_edges (u := p)
      change s(y,p) ∈ (T'.edges : Multiset (Sym2 (Fin n)))
      simp [eT,route]

/-- For the joining field one may assume in advance that the triangle meets
the cycle to which it is to be joined. The witness of length b is retained
in the multiset of lengths under the preliminary switch. -/
theorem join_of_meeting {n}
    (meet : ∀ (Q : Multiset (KCycle n)) (T A : KCycle n) (b : ℕ),
      Decomposes (T ::ₘ A ::ₘ Q) → T.length = 3 → 3+A.length ≤ b → b < n →
      3+A.length+b ≤ n+1 → b ∈ lengths Q →
      (∃ z, z ∈ T.walk.support ∧ z ∈ A.walk.support) →
      Realizes n ((3+A.length) ::ₘ lengths Q)) (r : Multiset ℕ) (a b : ℕ)
    (hab : 3+a ≤ b) (hn : b < n) (room : 3+a+b ≤ n+1)
    (src : Realizes n (3 ::ₘ a ::ₘ b ::ₘ r)) : Realizes n ((3+a) ::ₘ b ::ₘ r) := by
  classical
  obtain ⟨C,hd,lc⟩ := src
  obtain ⟨T,hT,lt',rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lc
  obtain ⟨A,hA,la,tail⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase T) _ _).mpr rest
  let P := (C.erase T).erase A
  have lp : lengths P = b ::ₘ r := tail
  have dec : Decomposes (T ::ₘ A ::ₘ P) := by
    simpa only [P,cons_erase hA,cons_erase hT] using hd
  obtain yes|⟨T',Q,d,lT,lQ,v⟩ := arrange_join P T A dec lt'
  · simpa [lp,la] using yes
  · have row : lengths Q = b ::ₘ r := lQ.trans lp
    obtain h := meet Q T' A b d lT (by simpa [la] using hab) hn
      (by simpa [la] using room) (row ▸ mem_cons_self ..) v
    simpa [row,la] using h

end OMA.AlspachTransfer

/- # What remains after checking the representative switching strategies -/

namespace OMA.AlspachTransfer

open OMA.AlspachSwitch

theorem h2_of_coverage_and_long (long : ∀ n, Odd n → 15 ≤ n → LongTransfers n)
    (two : TwoFivesCoverage) (three : ThreeFivesCoverage) :
    OMA.AlspachTransfer.OddTarget :=
  h2_of_long_and_finite long (twoFivesFinite_of_coverage two) (threeFivesFinite_of_coverage three)

theorem twoFivesCoverage : TwoFivesCoverage :=
  Coverage.two_initial Coverage.Two.closed12 Coverage.Two.closed8

theorem threeFivesCoverage : ThreeFivesCoverage :=
  Coverage.three_initial Coverage.Three.closed130

theorem h2_of_long (long : ∀ n, Odd n → 15 ≤ n → LongTransfers n) :
    OMA.AlspachTransfer.OddTarget :=
  h2_of_coverage_and_long long twoFivesCoverage threeFivesCoverage

end OMA.AlspachTransfer


namespace OMA.AlspachSwitch

open Multiset SimpleGraph

/-- Slide a common vertex of the two polygons one position along the second
polygon, or equalise immediately. Only the new vertex must be private.
The neighbors from the two words need not be distinct from each other. -/
theorem adjacent_slide {n : ℕ} (p u q b v w : Fin n) (A B : List (Fin n))
    (ndA : (p :: u :: q :: A).Nodup) (ndB : (b :: u :: v :: w :: B).Nodup)
    (fresh : v ∉ p :: u :: q :: A) (P : Family (Fin n))
    (full : covered P + (route p (u :: q :: A) p + route b (u :: v :: w :: B) b) =
      allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧ C.map SimpleGraph.Cycle.length =
      (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + (route p (v :: q :: A) p + route b (u :: v :: w :: B) b) = allEdges (Fin n)) := by
  have ndB' : (b :: u :: w :: B).Nodup := by simp_all [List.nodup_cons]
  have direct (xs : List (Fin n)) (nd : (p :: xs).Nodup) (sz : xs.length = A.length + 3)
      (edges : route p xs p + route b (u :: w :: B) b =
        route p (u :: q :: A) p + route b (u :: v :: w :: B) b) :
      ∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧ C.map SimpleGraph.Cycle.length =
        (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map SimpleGraph.Cycle.length := by
    obtain ⟨C,lc,ec⟩ := realize_polygon p xs nd (by omega)
    obtain ⟨D,ld,ed⟩ := realize_polygon b (u :: w :: B) ndB' (by simp)
    refine ⟨C ::ₘ D ::ₘ P,?_,by simp [lc,ld,sz]⟩
    simp only [covered,cons_bind]
    rw [ec,ed]
    convert full using 1
    rw [←edges]
    ac_rfl
  by_cases wp : w = p
  · subst w
    left
    apply direct (v :: u :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [route,← singleton_add]
    rw [show s(p,v) = s(v,p) from Sym2.eq_swap,show s(v,u) = s(u,v) from Sym2.eq_swap,
      show s(p,u) = s(u,p) from Sym2.eq_swap]
    ac_rfl
  by_cases wq : w = q
  · subst w
    left
    apply direct (u :: v :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [route,← singleton_add]
    ac_rfl
  have separate (t) (ht : t = p ∨ t = q) : b ≠ t := by
    intro eq
    have bound := nodup_iff_count_le_one.mp (completeGraph (Fin n)).edgeFinset.nodup s(b,u)
    change (allEdges _).count s(b,u) ≤ 1 at bound
    rw [←full,count_add,count_add] at bound
    have h₁ : s(b,u) ∈ route p (u :: q :: A) p := by
      rcases ht with rfl|rfl <;> simp [eq,route,Sym2.eq_swap]
    have h₂ : s(b,u) ∈ route b (u :: v :: w :: B) b := by simp [route]
    have := count_pos.mpr h₁
    have := count_pos.mpr h₂
    omega
  have labels : [u,v,p,q,b,w].Nodup := by
    have := separate p (Or.inl rfl)
    have := separate q (Or.inr rfl)
    simp [List.nodup_cons] at *; grind
  let f : Fin 6 ↪ Fin n := ⟨[u,v,p,q,b,w].get,labels.injective_get⟩
  have form (t) : route p (t :: q :: A) p = route p [t] q + route q A p :=
    route_split p q p [t] A
  have formB : route b (u :: v :: w :: B) b = route b [u,v] w + route w B b :=
    route_split b w b [u,v] B
  rw [form,formB] at full
  have input : covered P + ((route (2 : Fin 6) [0] 3 + route 4 [0,1] 5).map (Sym2.map f) +
      (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n) := by
    rw [Multiset.map_add,map_route,map_route]
    change covered P + ((route p [u] q + route b [u,v] w) + (route q A p + route w B b)) = _
    convert full using 1; ac_rfl
  obtain done|⟨Q,lQ,hQ⟩ := shift_or_equalise f A B ndA (by simpa [f] using
    (show v ∉ A from fun h => fresh (by simp [h]))) ndB P input
  · exact Or.inl done
  · refine Or.inr ⟨Q,lQ,?_⟩
    rw [Multiset.map_add,map_route,map_route] at hQ
    change covered Q + ((route p [v] q + route b [u,v] w) + (route q A p + route w B b)) = _ at hQ
    rw [form,formB]
    convert hQ using 1; ac_rfl

end OMA.AlspachSwitch


namespace OMA.AlspachSwitch

open Multiset

/-- A multiset records one bin index for each private vertex of the longer
polygon. An adjacent slide moves a single occurrence to the neighboring bin. -/
theorem redistribute_subdivisions {s : ℕ} (R : Multiset (Fin s) → Prop)
    (step : ∀ (i j : Fin s) X, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ X) → R (j ::ₘ X))
    (X Y : Multiset (Fin s)) (sz : X.card = Y.card) (init : R X) : R Y := by
  have forward (i j : Fin s) (Z) (ij : i.val ≤ j.val) :
      R (i ::ₘ Z) ↔ R (j ::ₘ Z) := by
    obtain ⟨k,hk⟩ := j
    induction k with
    | zero =>
      have eq : i = ⟨0,hk⟩ := Fin.ext (by simpa using ij)
      rw [eq]
    | succ k ih =>
      by_cases e : i = ⟨k+1,hk⟩
      · rw [e]
      · have ne : i.val ≠ k+1 := fun h => e (Fin.ext h)
        have lk : k < s := by omega
        have lt : i.val ≤ k := by change i.val ≤ k+1 at ij; omega
        exact (ih lk lt).trans ⟨step ⟨k,lk⟩ _ _ (.inl rfl),step _ ⟨k,lk⟩ _ (.inr rfl)⟩
  have move (i j : Fin s) (Z) : R (i ::ₘ Z) → R (j ::ₘ Z) := by
    rcases le_total i.val j.val with h|h
    · exact (forward i j Z h).mp
    · exact (forward j i Z h).mpr
  have transport (U W K : Multiset (Fin s)) (len : U.card = W.card) :
      R (U + K) → R (W + K) := by
    induction U using Multiset.induction_on generalizing W K with
    | empty =>
      have eq : W = 0 := card_eq_zero.mp (by simpa using len.symm)
      simp [eq]
    | cons i U ih =>
      obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (show 0 < W.card by simp at len; omega)
      obtain ⟨W,rfl⟩ := exists_cons_of_mem hj
      intro h
      have h' := move i j (U + K) (by simpa using h)
      have next := ih W (j ::ₘ K) (by simpa using len) (by simpa using h')
      simpa using next
  exact add_zero Y ▸ transport X Y 0 sz (by simpa using init)

/-- For a mixed second decomposition, let `base` count the shorter target
cycle's edges before adding the blue subdivisions. Assign just enough
subdivisions to a selected blue arc, and all others to an unselected arc.
A switch which finishes early also proves the goal. -/
theorem equalise_mixed_interpolation {s : ℕ} (G : Prop) (R : Multiset (Fin s) → Prop)
    (sel : Finset (Fin s)) (yes no : Fin s) (hy : yes ∈ sel) (hn : no ∉ sel)
    (X : Multiset (Fin s)) (base target : ℕ)
    (lo : base ≤ target) (hi : target ≤ base + X.card) (start : R X)
    (slide : ∀ (i j : Fin s) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (readout : ∀ Z, R Z → base + (Z.filter (· ∈ sel)).card = target → G) : G := by
  classical
  by_contra h
  let nt := target - base
  let Y := replicate nt yes + replicate (X.card - nt) no
  have le : nt ≤ X.card := by dsimp [nt]; omega
  have sz : X.card = Y.card := by simp [Y]; omega
  apply h
  apply readout Y (redistribute_subdivisions R
    (fun i j Z adj hz => (slide i j Z adj hz).resolve_left h) X Y sz start)
  have inside (k : ℕ) : ((replicate k yes).filter (· ∈ sel)).card = k := by
    induction k with
    | zero => simp
    | succ k ih => simp [replicate_succ,hy,ih]
  have outside (k : ℕ) : ((replicate k no).filter (· ∈ sel)).card = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [replicate_succ,hn,ih]
  simp [Y,inside,outside,nt]
  omega

end OMA.AlspachSwitch


/- # A determinant identity for the parity of complementary trees

Delete one row from the signed vertex-edge incidence matrix. Stack this
matrix above a copy in which an entry for one end of an edge is weighted
by the variable of its opposite end. The resulting square matrix is singular.
Vertex `none` indexes the deleted row. Edges have separate labels, allowing
parallel edges after suppressing the private paths of a pair of cycles. -/

namespace OMA.AlspachSwitch

open Matrix

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R] [IsDomain R]

private def entry (i : V) (x : Option V) : R := if some i = x then 1 else 0

omit [IsDomain R] in
private theorem sum_entry (f : V → R) (x : Option V) :
    ∑ i, f i * entry i x = x.elim 0 f := by
  cases x with
  | none => simp [entry]
  | some x => simp [entry,mul_ite]

/-- The upper rows are signed incidences; the lower rows carry the opposite
endpoint weight. The columns index labeled edges, including parallel edges. -/
def treePairMatrix (w : Option V → R) (x y : V ⊕ V → Option V) :
    Matrix (V ⊕ V) (V ⊕ V) R :=
  fun row e => match row with
    | .inl i => entry i (x e) - entry i (y e)
    | .inr i => entry i (x e) * w (y e) - entry i (y e) * w (x e)

theorem treePair_det_zero (w : Option V → R) (x y : V ⊕ V → Option V)
    (nonconstant : ∃ i, w (some i) ≠ w none) : (treePairMatrix w x y).det = 0 := by
  classical
  let a (i : V) := w none * (w none - w (some i))
  let b (i : V) := w (some i) - w none
  let coeff : V ⊕ V → R := Sum.elim a b
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨coeff,?_,?_⟩
  · obtain ⟨i,hi⟩ := nonconstant
    intro eq
    exact hi (sub_eq_zero.mp (congrFun eq (Sum.inr i)))
  · funext e
    change ∑ i, coeff i * treePairMatrix w x y i e = 0
    rw [Fintype.sum_sum_type]
    change (∑ i, a i * (entry i (x e) - entry i (y e))) +
      (∑ i, b i * (entry i (x e) * w (y e) - entry i (y e) * w (x e))) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,sum_entry]
    cases hx : x e <;> cases hy : y e <;> simp [a,b] <;> ring

/-- Transposed incidence blocks. A chosen edge uses the lower block, and
every other edge uses the upper block. -/
def splitIncidence (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    Matrix (V ⊕ V) (V ⊕ V) R := fun e row =>
  match row with
  | .inl i => if e ∈ S then 0 else entry i (x e) - entry i (y e)
  | .inr i => if e ∈ S then entry i (x e) - entry i (y e) else 0

omit [Fintype V] [IsDomain R] in
theorem map_splitIncidence {K : Type*} [CommRing K] (f : R →+* K)
    (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    (splitIncidence x y S : Matrix _ _ R).map f = splitIncidence x y S := by
  ext e row
  cases row with
  | inl i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,splitIncidence,entry,h,l,r]
  | inr i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,splitIncidence,entry,h,l,r]

omit [IsDomain R] in
/-- A potential in the kernel is constant along every edge, separately in
each color. The two potentials are zero at the root. -/
theorem splitIncidence_mulVec (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V))
    (f : V ⊕ V → R) (e : V ⊕ V) :
    (splitIncidence x y S).mulVec f e = if e ∈ S then
      (x e).elim 0 (f ∘ Sum.inr) - (y e).elim 0 (f ∘ Sum.inr) else
      (x e).elim 0 (f ∘ Sum.inl) - (y e).elim 0 (f ∘ Sum.inl) := by
  change (∑ i, splitIncidence x y S e i * f i) = _
  rw [Fintype.sum_sum_type]
  by_cases h : e ∈ S <;>
    simp [splitIncidence,h,mul_comm,Function.comp_def] <;>
    simp only [mul_sub,Finset.sum_sub_distrib,sum_entry]

/-- Signed generating identity for complementary incidence bases, weighted
by the endpoints of every edge in the second class. -/
theorem treePair_generating_sum (w : Option V → R) (x y : V ⊕ V → Option V)
    (nonconstant : ∃ i, w (some i) ≠ w none) :
    ∑ S : Finset (V ⊕ V), (∏ e ∈ S, (w (x e) * w (y e))) *
      (splitIncidence x y S : Matrix _ _ R).det = 0 := by
  classical
  let light : Matrix (V ⊕ V) (V ⊕ V) R := splitIncidence x y ∅
  let heavy : Matrix (V ⊕ V) (V ⊕ V) R := fun e i =>
    (w (x e) * w (y e)) * splitIncidence x y Finset.univ e i
  let scale : V ⊕ V → R := Sum.elim (fun _ => 1) (fun i => w (some i))
  have factor : (heavy + light).transpose = Matrix.diagonal scale * treePairMatrix w x y := by
    ext row e
    rw [Matrix.diagonal_mul]
    cases row with
    | inl i =>
      change heavy e (.inl i) + light e (.inl i) = 1 * (entry i (x e) - entry i (y e))
      simp [heavy,light,splitIncidence]
    | inr i =>
      change heavy e (.inr i) + light e (.inr i) = w (some i) *
        (entry i (x e) * w (y e) - entry i (y e) * w (x e))
      simp only [heavy,light,splitIncidence,Finset.mem_univ,Finset.notMem_empty,
        ite_true,ite_false,add_zero]
      unfold entry
      split_ifs <;> grind
  have z : (heavy + light).det = 0 := by
    rw [←Matrix.det_transpose,factor,Matrix.det_mul,treePair_det_zero _ _ _ nonconstant,mul_zero]
  have expand := (Matrix.detRowAlternating (n := V ⊕ V) (R := R)).toMultilinearMap.map_add_univ heavy light
  change (heavy + light).det = ∑ S : Finset (V ⊕ V), Matrix.det (S.piecewise heavy light) at expand
  rw [←z,expand]
  apply Finset.sum_congr rfl
  intro S _
  let g (e : V ⊕ V) := if e ∈ S then w (x e) * w (y e) else 1
  have eq : S.piecewise heavy light =
      Matrix.diagonal g * (splitIncidence x y S : Matrix _ _ R) := by
    ext e row
    rw [Matrix.diagonal_mul]
    by_cases h : e ∈ S <;> cases row <;>
      simp [Finset.piecewise,heavy,light,g,splitIncidence,h]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [g,Finset.prod_ite_mem]

end OMA.AlspachSwitch


/- # A second partition with the same vertex degrees

A partition into two rooted incidence bases cannot be unique for its degree
sequence. The coefficients of the weighted determinant enforce this statement
over the integers, so an existence proof needs no sign convention for trees. -/

namespace OMA.AlspachSwitch

open Matrix MvPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def endpointDegrees (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) : Option V →₀ ℕ :=
  ∑ e ∈ S, (Finsupp.single (x e) 1 + Finsupp.single (y e) 1)

theorem endpointDegrees_sum (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    ∑ v, endpointDegrees x y S v = 2 * S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp [endpointDegrees]
  | insert e S he ih =>
    simp only [endpointDegrees,Finset.sum_insert he,Finsupp.add_apply,
      Finset.sum_add_distrib,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.card_insert_of_notMem he] at *
    omega

omit [Fintype V] in
private theorem monomial_form (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) (a : ℤ) :
    (∏ e ∈ S, (X (x e) * X (y e) : MvPolynomial (Option V) ℤ)) * C a =
      monomial (endpointDegrees x y S) a := by
  induction S using Finset.induction with
  | empty => simp [endpointDegrees]
  | insert e S he ih =>
    rw [Finset.prod_insert he,mul_assoc,ih]
    simp [X,monomial_mul,endpointDegrees,Finset.sum_insert he]

/-- Two different partitions with the same degree sequence and nonsingular
incidence matrices. Edges may be parallel; their labels are retained. -/
theorem exists_second_incidence_partition [Nonempty V] (x y : V ⊕ V → Option V)
    (S : Finset (V ⊕ V)) (good : (splitIncidence x y S : Matrix _ _ ℤ).det ≠ 0) :
    ∃ T : Finset (V ⊕ V), T ≠ S ∧ endpointDegrees x y T = endpointDegrees x y S ∧
      (splitIncidence x y T : Matrix _ _ ℤ).det ≠ 0 := by
  classical
  let P := MvPolynomial (Option V) ℤ
  have z := treePair_generating_sum (X : Option V → P) x y
    (show ∃ i : V, (X (some i) : P) ≠ X none from
      ⟨Classical.arbitrary V,by exact X_injective.ne (by simp)⟩)
  have eq (T : Finset (V ⊕ V)) :
      (splitIncidence x y T : Matrix _ _ P).det = C (splitIncidence x y T : Matrix _ _ ℤ).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (map_splitIncidence C x y T).symm
  simp only [eq,monomial_form] at z
  let d := endpointDegrees x y S
  have co := congrArg (coeff d) z
  simp only [coeff_sum,coeff_zero,coeff_monomial] at co
  by_contra! unique
  apply good
  have single : (∑ T : Finset (V ⊕ V), if endpointDegrees x y T = d then
      (splitIncidence x y T : Matrix _ _ ℤ).det else 0) =
      (splitIncidence x y S : Matrix _ _ ℤ).det := by
    rw [Finset.sum_eq_single S]
    · simp [d]
    · intro T _ ne
      split_ifs with h
      · exact unique T ne h
      · rfl
    · simp
  simpa [←single,eq_comm] using co

/-- Undirected reachability using only the specified labeled edges. -/
def edgeConnected (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) : Prop :=
  ∀ v, Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b) none v

omit [Fintype V] [DecidableEq V] in
private theorem edgeConnected_iff (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    edgeConnected x y S ↔ ∀ f : V → ℤ,
      (∀ e ∈ S, (x e).elim 0 f = (y e).elim 0 f) → ∀ i, f i = 0 := by
  classical
  constructor
  · intro reach f equal i
    have lift (u v) (h : Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b) u v) :
        u.elim 0 f = v.elim 0 f := by
      induction h with
      | rel _ _ h => obtain ⟨e,he,rfl,rfl⟩ := h; exact equal e he
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (lift _ _ (reach (some i))).symm
  · intro potentials
    let rel := Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b)
    let f (v : V) : ℤ := if rel none (some v) then 0 else 1
    have eval (t : Option V) : t.elim 0 f = if rel none t then 0 else 1 := by
      cases t with
      | none => simp [rel,Relation.EqvGen.refl]
      | some => rfl
    have eq (e) (h : e ∈ S) : rel none (x e) ↔ rel none (y e) := by
      have edge : rel (x e) (y e) := .rel _ _ ⟨e,h,rfl,rfl⟩
      exact ⟨fun a => .trans _ _ _ a edge,fun a => .trans _ _ _ a (.symm _ _ edge)⟩
    have zero := potentials f (fun e h => by rw [eval,eval,eq e h])
    intro v
    cases v with
    | none => exact .refl _
    | some v =>
      by_contra h
      have := zero v
      simp [f,show ¬rel none (some v) from h] at this

theorem splitIncidence_regular_iff (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    (splitIncidence x y S : Matrix _ _ ℤ).det ≠ 0 ↔
      edgeConnected x y S ∧ edgeConnected x y Sᶜ := by
  classical
  rw [edgeConnected_iff,edgeConnected_iff,ne_eq,←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro regular
    constructor
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Sum.elim (fun _ => 0) f
      apply regular
      refine ⟨g,fun z => nz (congrFun z (Sum.inr i)),?_⟩
      funext e
      rw [splitIncidence_mulVec]
      by_cases he : e ∈ S
      · exact (if_pos he).trans (sub_eq_zero.mpr (h e he))
      · rw [if_neg he]; cases x e <;> cases y e <;> simp [g]
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Sum.elim f (fun _ => 0)
      apply regular
      refine ⟨g,fun z => nz (congrFun z (Sum.inl i)),?_⟩
      funext e
      rw [splitIncidence_mulVec]
      by_cases he : e ∈ S
      · rw [if_pos he]; cases x e <;> cases y e <;> simp [g]
      · exact (if_neg he).trans (sub_eq_zero.mpr (h e (by simpa using he)))
  · rintro ⟨blue,red⟩ ⟨g,ne,eq⟩
    apply ne
    have per (e) := (splitIncidence_mulVec x y S g e).symm.trans (congrFun eq e)
    funext i
    cases i with
    | inr i => exact blue (g ∘ Sum.inr) (fun e h => sub_eq_zero.mp ((if_pos h).symm.trans (per e))) i
    | inl i => exact red (g ∘ Sum.inl) (fun e h =>
        sub_eq_zero.mp ((if_neg (Finset.mem_compl.mp h)).symm.trans (per e))) i

/-- Berman's exchange for two complementary spanning trees, expressed using
labeled edges so that it applies to the suppressed multigraph. -/
theorem complementary_tree_exchange [Nonempty V] (x y : V ⊕ V → Option V)
    (S : Finset (V ⊕ V)) (blue : edgeConnected x y S) (red : edgeConnected x y Sᶜ) :
    ∃ T : Finset (V ⊕ V), T ≠ S ∧ endpointDegrees x y T = endpointDegrees x y S ∧
      edgeConnected x y T ∧ edgeConnected x y Tᶜ := by
  obtain ⟨T,ne,degrees,ok⟩ := exists_second_incidence_partition x y S
    ((splitIncidence_regular_iff x y S).mpr ⟨blue,red⟩)
  exact ⟨T,ne,degrees,(splitIncidence_regular_iff x y T).mp ok⟩

/-- Cut the closing edge of each of two Hamilton polygons. The two
remaining spanning paths always have a different connected edge partition
with identical endpoint degrees. Restoring the two fixed closing edges
therefore gives two connected 2-regular spanning edge sets again. -/
theorem exchange_two_orders {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) :
    let left : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let right : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let blue := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∃ T : Finset (Fin s ⊕ Fin s), T ≠ blue ∧
      endpointDegrees left right T = endpointDegrees left right blue ∧
      edgeConnected left right T ∧ edgeConnected left right Tᶜ ∧
      (∃ i : Fin s, Sum.inr i ∉ T) ∧ (∃ j : Fin s, Sum.inl j ∈ T) := by
  intro left right blue
  suffices both : edgeConnected left right blue ∧ edgeConnected left right blueᶜ by
    obtain ⟨T,ne,d,connected,complement⟩ := complementary_tree_exchange left right blue both.1 both.2
    have card : T.card = blue.card := by
      have h := endpointDegrees_sum left right T
      rw [d,endpointDegrees_sum] at h
      omega
    refine ⟨T,ne,d,connected,complement,?_,?_⟩
    · by_contra! all
      apply ne
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ card.le
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      exact all i
    · by_contra! none
      apply ne
      apply Finset.eq_of_subset_of_card_le _ card.ge
      rintro (i|i) hi
      · exact False.elim (none i hi)
      · simp [blue]
  constructor
  all_goals rw [edgeConnected_iff]; intro f he i
  · have along (j : Fin s) : (B j.castSucc).elim 0 f = (B j.succ).elim 0 f :=
      he (.inr j) (by simp [blue])
    have all (j : Fin (s+1)) : (B 0).elim 0 f = (B j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (along j)
    simpa using (all (B.symm (some i))).symm.trans (all (B.symm none))
  · have along (j : Fin s) : (A j.castSucc).elim 0 f = (A j.succ).elim 0 f :=
      he (.inl j) (by simp [blue])
    have all (j : Fin (s+1)) : (A 0).elim 0 f = (A j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (along j)
    simpa using (all (A.symm (some i))).symm.trans (all (A.symm none))

end OMA.AlspachSwitch


namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex occurrences counted at both ends of every edge of the leave. -/
def leaveEnds (E : Multiset (Sym2 V)) : Multiset V := E.bind Sym2.toMultiset

omit [Fintype V] [DecidableEq V] in
private theorem ends_cons (a b : V) (E : Multiset (Sym2 V)) :
    leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
  rw [leaveEnds, cons_bind]
  change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
  simp [leaveEnds]

omit [Fintype V] [DecidableEq V] in
private theorem ends_card (E : Multiset (Sym2 V)) : (leaveEnds E).card = 2 * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b => rw [ends_cons]; simp; omega

omit [Fintype V] in
private theorem end_count (E : Multiset (Sym2 V)) (v : V) :
    0 < (leaveEnds E).count v ↔ ∃ w, s(v,w) ∈ E := by
  rw [count_pos, leaveEnds, mem_bind]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp hv)
    exact ⟨w,he⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩

/-- Move two incidences from a vertex to an isolated vertex.  The identity
of endpoint multisets specifies the exact degree change at every vertex. -/
theorem spread_to_isolate (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (u v : V)
    (hu : 0 < (leaveEnds E).count u) (hv : (leaveEnds E).count v = 0) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F = allEdges V ∧ F.card = E.card ∧
      u ::ₘ u ::ₘ leaveEnds F = v ::ₘ v ::ₘ leaveEnds E := by
  classical
  have ne : u ≠ v := by rintro rfl; omega
  have sub : E ≤ allEdges V := full ▸ Multiset.le_add_left _ _
  have nd : E.Nodup := nodup_iff_count_le_one.mpr (fun e =>
    (le_iff_count.mp sub e).trans (nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e))
  have no (t : V) : s(v,t) ∉ E := fun h => by
    have := (end_count E v).2 ⟨t,h⟩
    omega
  have ext (w : V) (hw : s(u,w) ∈ E) : Outside u v w := by
    constructor
    · rintro rfl
      have hl := mem_of_le sub hw
      exact ((mem_edgeFinset.mp hl) : _ ≠ _) rfl
    · rintro rfl
      exact no u (Sym2.eq_swap ▸ hw)
  obtain ⟨w,hw⟩ := (end_count E u).mp hu
  have hits (t : V) (h : s(u,t) ∈ E) : incidence u v t E = 1 := by
    simp [incidence, ext t h, count_eq_zero.mpr (no t), nodup_iff_count_eq_one.mp nd _ h]
  obtain ⟨z,zw,hz,Q,lQ,eqQ⟩ := switch_leave ne P E full w (hits w hw)
  have uz : s(u,z) ∈ E := by
    by_contra h
    simp [incidence, count_eq_zero.mpr h, count_eq_zero.mpr (no z)] at hz
  obtain ⟨D,hD⟩ := exists_cons_of_mem hw
  have diff : s(u,z) ≠ s(u,w) := by simp [zw, (ext w hw).1.symm]
  obtain ⟨R,hR⟩ := exists_cons_of_mem ((mem_cons.mp (hD ▸ uz)).resolve_left diff)
  rw [hR] at hD
  let f := edgeSwap u v ({w,z} : Set V)
  have fixed : R.map f = R := by
    convert Multiset.map_congr (f := f) (g := id) (s := R) rfl ?_ using 1
    · simp
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : s(a,b) ∈ E := hD ▸ (by simp [he])
      have nonv (a b : V) (h : s(a,b) ∈ E) : a ≠ v := by
        rintro rfl
        exact no b h
      have keep (x : V) (hx : s(u,x) ∈ R) : f s(u,x) = s(u,x) := by
        apply (edgeSwap_rule ..).keep _ _ (Or.inl rfl) (ext x (hD ▸ (by simp [hx])))
        have nd' := hD ▸ nd
        simp only [nodup_cons] at nd'
        rintro (rfl|rfl) <;> simp_all
      by_cases aU : a = u
      · subst a; exact keep b he
      by_cases bU : b = u
      · subst b
        rw [Sym2.eq_swap] at he ⊢
        exact keep a he
      exact (edgeSwap_rule ..).fixed _ _ (.inl ⟨⟨aU,nonv a b hab⟩,
        bU,nonv b a (Sym2.eq_swap ▸ hab)⟩)
  have move (x : V) (h : s(u,x) ∈ E) (sel : x ∈ ({w,z} : Set V)) :
      f s(u,x) = s(v,x) := by
    simpa [f] using (edgeSwap_rule u v ({w,z} : Set V)).flip u x (Or.inl rfl) (ext x h) sel
  refine ⟨Q,E.map f,lQ,eqQ,by simp,?_⟩
  rw [hD,map_cons,map_cons,move w hw (by simp),move z uz (by simp),fixed]
  simp only [ends_cons]
  simp only [← singleton_add]
  ac_rfl

/-- Spread a leave over at least `E.card - k` vertices. Each step adds
exactly one vertex to its support and preserves every degree parity. -/
theorem spread_leave (k : ℕ) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (room : E.card ≤ Fintype.card V + k) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F = allEdges V ∧ F.card = E.card ∧
      F.card ≤ (leaveEnds F).toFinset.card + k ∧
      (leaveEnds F).toFinset.card ≤ max (leaveEnds E).toFinset.card (E.card - k) ∧
      ∀ x, (leaveEnds F).count x % 2 = (leaveEnds E).count x % 2 := by
  classical
  by_cases done : E.card ≤ (leaveEnds E).toFinset.card + k
  · exact ⟨P,E,rfl,full,rfl,done,le_max_left ..,fun _ => rfl⟩
  have lg : ∃ u, 2 < (leaveEnds E).count u := by
    by_contra! h
    have q := Finset.sum_le_sum (s := (leaveEnds E).toFinset) (fun x _ => h x)
    rw [toFinset_sum_count_eq,ends_card] at q
    simp at q
    omega
  obtain ⟨u,hu⟩ := lg
  have missing : ∃ v, v ∉ (leaveEnds E).toFinset := by
    by_contra! h
    have eq := Finset.eq_univ_of_forall h
    rw [eq,Finset.card_univ] at done
    omega
  obtain ⟨v,hv⟩ := missing
  have zero : (leaveEnds E).count v = 0 := count_eq_zero.mpr (by simpa using hv)
  obtain ⟨Q,F,lQ,hQ,sz,e⟩ := spread_to_isolate P E full u v (by omega) zero
  have counts (x : V) := congrArg (Multiset.count x) e
  have incl : (leaveEnds E).toFinset ⊂ (leaveEnds F).toFinset := by
    apply Finset.ssubset_iff_of_subset ?_ |>.mpr
    · refine ⟨v,?_,hv⟩
      have ne : v ≠ u := by rintro rfl; omega
      have h := counts v
      simp [ne] at h
      exact mem_toFinset.mpr (count_pos.mp (by omega))
    · intro x hx
      have pos := count_pos.mpr (mem_toFinset.mp hx)
      have h := counts x
      apply mem_toFinset.mpr ∘ count_pos.mp
      by_cases a : x = u
      · subst x
        simp [(show u ≠ v by rintro rfl; omega)] at h
        omega
      · by_cases b : x = v
        · exact False.elim ((show (leaveEnds E).count x = 0 from b ▸ zero).not_gt pos)
        · simp [a,b] at h
          omega
  have subset : (leaveEnds F).toFinset ⊆ insert v (leaveEnds E).toFinset := by
    intro x hx
    by_cases eq : x = v
    · simp [eq]
    · apply Finset.mem_insert_of_mem
      have pos := count_pos.mpr (mem_toFinset.mp hx)
      have h := counts x
      simp only [count_cons,if_neg eq] at h
      exact mem_toFinset.mpr (count_pos.mp (by omega))
  have cap := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem hv] at cap
  obtain ⟨Q',F',lQ',hQ',sz',sup,upper,par⟩ := spread_leave k Q F hQ (by omega)
  refine ⟨Q',F',lQ'.trans lQ,hQ',sz'.trans sz,sup,by omega,?_⟩
  intro x
  rw [par]
  have h := counts x
  simp only [count_cons] at h
  split_ifs at h <;> omega
termination_by Fintype.card V - (leaveEnds E).toFinset.card
decreasing_by
  have := Finset.card_lt_card incl
  have := Finset.card_le_univ (leaveEnds F).toFinset
  omega

omit [Fintype V] in
/-- In an even leave of this support size there is at most one vertex above
degree two, and its degree must be four. -/
theorem spread_degree_bound (F : Multiset (Sym2 V))
    (size : F.card ≤ (leaveEnds F).toFinset.card + 1)
    (ev : ∀ x, (leaveEnds F).count x % 2 = 0) :
    (∀ x, (leaveEnds F).count x ≤ 4) ∧
    ∀ x y, 2 < (leaveEnds F).count x → 2 < (leaveEnds F).count y → x = y := by
  classical
  let S := (leaveEnds F).toFinset
  let d := fun x => (leaveEnds F).count x
  have low (x) (hx : x ∈ S) : 2 ≤ d x := by
    have hp := count_pos.mpr (mem_toFinset.mp hx)
    have := ev x
    dsimp [d]; omega
  have bound (T : Finset V) (sub : T ⊆ S) :
      (∑ x ∈ T, d x) + 2 * (S.card - T.card) ≤ 2 * F.card := by
    have h := Finset.sum_le_sum (s := S \ T)
      (fun x hx => low x (Finset.mem_sdiff.mp hx).1)
    have sum := Finset.sum_sdiff sub (f := d)
    have total : ∑ x ∈ S, d x = 2 * F.card := (toFinset_sum_count_eq _).trans (ends_card F)
    rw [total] at sum
    simp [Finset.card_sdiff_of_subset sub] at h
    omega
  change F.card ≤ S.card + 1 at size
  constructor
  · intro x
    by_cases hx : x ∈ S
    · have h := bound {x} (by simpa using hx)
      simp [d] at h; omega
    · have h : (leaveEnds F).count x = 0 := count_eq_zero.mpr (by simpa [S] using hx)
      omega
  · intro x y hx hy
    by_contra ne
    have mx : x ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
    have my : y ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
    have sub : ({x,y} : Finset V) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro mx my
    have h := bound {x,y} sub
    simp [ne,d] at h
    have := ev x
    have := ev y
    omega

omit [Fintype V] [DecidableEq V] in
private theorem route_ends (x y : V) (L : List V) :
    leaveEnds (route x L y) = x ::ₘ y ::ₘ ((L : Multiset V) + L) := by
  induction L generalizing x with
  | nil => simp [route,leaveEnds]; rfl
  | cons z L ih =>
    rw [route,ends_cons,ih]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl

omit [Fintype V] in
private theorem cycle_degrees (C : Cycle (completeGraph V)) :
    (C.edges : Multiset (Sym2 V)).card = C.length ∧
    ∀ x, (leaveEnds C.edges).count x = if x ∈ C.walk.support then 2 else 0 := by
  classical
  obtain ⟨L,nd,_,len,e,hits⟩ := read_polygon C C.base C.walk.start_mem_support
  have ends : leaveEnds C.edges = ((C.base :: L : List V) : Multiset V) +
      ((C.base :: L : List V) : Multiset V) := by
    rw [e,route_ends]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl
  constructor
  · change C.walk.edges.length = C.walk.length
    exact C.walk.length_edges
  · intro x
    rw [ends,count_add]
    simp only [←hits x]
    by_cases hx : x ∈ C.base :: L
    · have h := nodup_iff_count_eq_one.mp (show (((C.base :: L : List V) : Multiset V)).Nodup from nd) x hx
      simp [hx,h]
    · simp [hx]

/-- The triangle and the two longer cycles in the joining problem may be
repacked to a leave with exactly one vertex of degree four. -/
theorem spread_meeting_three (T A B : Cycle (completeGraph V)) (P : Family V)
    (full : covered (T ::ₘ A ::ₘ B ::ₘ P) = allEdges V)
    (room : T.length + A.length + B.length ≤ Fintype.card V + 1)
    (v : V) (vt : v ∈ T.walk.support) (va : v ∈ A.walk.support) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F = allEdges V ∧ F.card = T.length + A.length + B.length ∧
      ∃ z, (leaveEnds F).count z = 4 ∧
        ∀ x, x ≠ z → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2 := by
  classical
  let E : Multiset (Sym2 V) := (T.edges : Multiset (Sym2 V)) + (A.edges : Multiset (Sym2 V)) + (B.edges : Multiset (Sym2 V))
  have size : E.card = T.length + A.length + B.length := by
    simp only [E,card_add,(cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1]
  have deg (x) : (leaveEnds E).count x =
      (if x ∈ T.walk.support then 2 else 0) + (if x ∈ A.walk.support then 2 else 0) +
        (if x ∈ B.walk.support then 2 else 0) := by
    simp only [E,leaveEnds,add_bind,count_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ((cycle_degrees T).2 x)
      ((cycle_degrees A).2 x)) ((cycle_degrees B).2 x)
  have high : 4 ≤ (leaveEnds E).count v := by rw [deg]; simp [vt,va]
  have ev (x) : (leaveEnds E).count x % 2 = 0 := by rw [deg]; split_ifs <;> decide
  let S := (leaveEnds E).toFinset
  have vm : v ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
  have excess : S.card < E.card := by
    have le := Finset.sum_le_sum (s := S.erase v) (g := fun x => (leaveEnds E).count x)
      (f := fun _ => 2) (fun x hx => by
        have hp := count_pos.mpr (mem_toFinset.mp (Finset.mem_of_mem_erase hx))
        have := ev x
        omega)
    have sum := Finset.sum_erase_add (s := S) (fun x => (leaveEnds E).count x) vm
    have total : ∑ x ∈ S, (leaveEnds E).count x = 2 * E.card :=
      (toFinset_sum_count_eq _).trans (ends_card E)
    rw [total] at sum
    simp [Finset.card_erase_of_mem vm] at le
    omega
  have pack : covered P + E = allEdges V := by
    simp only [covered,cons_bind] at full
    exact (show covered P + E = _ by unfold covered E; ac_rfl).trans full
  obtain ⟨Q,F,lQ,hQ,sz,low,upper,par⟩ := spread_leave 1 P E pack (by omega)
  have evenF (x) := (par x).trans (ev x)
  obtain ⟨bound,unique⟩ := spread_degree_bound F low evenF
  have big : ∃ z, 2 < (leaveEnds F).count z := by
    by_contra! h
    have small := Finset.sum_le_sum (s := (leaveEnds F).toFinset) (fun x _ => h x)
    rw [toFinset_sum_count_eq,ends_card] at small
    simp at small
    change (leaveEnds F).toFinset.card ≤ max S.card (E.card - 1) at upper
    omega
  obtain ⟨z,hz⟩ := big
  refine ⟨Q,F,lQ,hQ,sz.trans size,z,?_,?_⟩
  · have := bound z; have := evenF z; omega
  · intro x ne
    have h : ¬ 2 < (leaveEnds F).count x := fun h => ne (unique x z h hz)
    have := evenF x
    omega

end OMA.AlspachSwitch


/- # Reducing the three-cycle join to a leave with one degree-four vertex -/

namespace OMA.AlspachTransfer

open AlspachConjecture SimpleGraph Multiset OMA.AlspachSwitch

/-- From the original three prescribed lengths, either the join has already
succeeded, or the other lengths pack with a leave having a single degree-four
vertex and all remaining degrees zero or two. -/
theorem join_or_spread {n a b : ℕ} (r : Multiset ℕ)
    (room : 3 + a + b ≤ n + 1) (src : Realizes n (3 ::ₘ a ::ₘ b ::ₘ r)) :
    Realizes n ((3+a) ::ₘ b ::ₘ r) ∨
    ∃ (Q : Family (Fin n)) (F : Multiset (Sym2 (Fin n))), lengths Q = r ∧
      covered Q + F = allEdges (Fin n) ∧ F.card = 3+a+b ∧
      ∃ z, (leaveEnds F).count z = 4 ∧ ∀ x, x ≠ z →
        (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2 := by
  classical
  obtain ⟨C,hd,len⟩ := src
  obtain ⟨T,tmem,ht,tl⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr len
  obtain ⟨A,amem,ha,al⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase T) _ _).mpr tl
  let P := (C.erase T).erase A
  have lp : lengths P = b ::ₘ r := al
  have dec : Decomposes (T ::ₘ A ::ₘ P) := by simpa only [P,cons_erase amem,cons_erase tmem] using hd
  obtain done|⟨T',Q,d,t3,lQ,v,vt,va⟩ := arrange_join P T A dec ht
  · exact Or.inl (by simpa [ha,lp] using done)
  · right
    obtain ⟨B,mem,hb,rest⟩ := (map_eq_cons SimpleGraph.Cycle.length Q _ _).mpr (lQ.trans lp)
    have full : covered (T' ::ₘ A ::ₘ B ::ₘ Q.erase B) = allEdges (Fin n) := by
      simpa only [cons_erase mem] using (decomposes_iff_covered _).mp d
    obtain ⟨Q',F,lQ',f,sz,h⟩ := spread_meeting_three T' A B _ full
      (by simpa [t3,ha,hb] using room) v vt va
    exact ⟨Q',F,lQ'.trans rest,f,by simpa [t3,ha,hb] using sz,h⟩

end OMA.AlspachTransfer


/- # Reading a connected collection of degree-two vertices as a packing cycle -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

theorem read_connected_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : G.IsCycles) (v : V)
    (active : (G.neighborSet v).Nonempty) (reachable : ∀ a b, G.Adj a b → G.Reachable v a) :
    ∃ C : Cycle (completeGraph V), C.length = G.edgeFinset.card ∧
      (C.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
  classical
  let K := G.connectedComponentMk v
  obtain ⟨p,hp,verts⟩ := deg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K) (v := v) rfl active
  have mem (e : Sym2 V) : e ∈ p.edges ↔ e ∈ G.edgeFinset := by
    constructor
    · exact fun h => mem_edgeFinset.mpr (p.edges_subset_edgeSet h)
    · intro h
      induction e using Sym2.ind with
      | h a b =>
        have adj := mem_edgeFinset.mp h
        have va : a ∈ p.toSubgraph.verts := by
          rw [verts]
          exact ConnectedComponent.sound (reachable a b adj).symm
        have := (hp.adj_toSubgraph_iff_of_isCycles deg va b).mpr adj
        exact p.mem_edges_toSubgraph.mp this
  have edges : (p.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ p.edges
    · exact (nodup_iff_count_eq_one.mp (show (p.edges : Multiset (Sym2 V)).Nodup from hp.isTrail.edges_nodup) _ h).trans
        (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ ((mem e).mp h)).symm
    · exact (count_eq_zero.mpr h).trans (count_eq_zero.mpr (fun h' => h ((mem e).mpr h'))).symm
  have sub (e) (he : e ∈ p.edges) : e ∈ (completeGraph V).edgeSet := by
    induction e using Sym2.ind with
    | h a b => exact (show G.Adj a b from p.edges_subset_edgeSet he).ne
  let q := p.transfer (completeGraph V) sub
  have hc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    have orig := Walk.isCycle_iff_isPath_tail_and_le_length.mp hp
    refine ⟨?_,by simpa [q] using orig.2⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by simp [q]; have := hp.three_le_length; omega))]
    simpa [q] using hp.support_nodup
  refine ⟨⟨v,q,hc⟩,?_,?_⟩
  · have sz := congrArg Multiset.card edges
    change q.length = _
    simpa [q] using sz
  · change (q.edges : Multiset (Sym2 V)) = _
    simpa [q] using edges

private theorem count_incident_sum {V : Type*} [DecidableEq V] [Fintype V]
    (E : Multiset (Sym2 V)) (simple : ∀ z, s(z,z) ∉ E) (x : V) :
    (∑ y, E.count s(x,y)) = (leaveEnds E).count x := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact simple a (by simp)
      have tail (z : V) : s(z,z) ∉ E := fun h => simple z (by simp [h])
      have ends : leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
        rw [leaveEnds,cons_bind]
        change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
        simp [leaveEnds]
      simp only [count_cons,Finset.sum_add_distrib,ih tail,ends]
      by_cases xa : x = a
      · subst x
        have eq (y : V) : s(a,y) = s(a,b) ↔ y = b := by simp [ne]
        simp [eq,ne]
      by_cases xb : x = b
      · subst x
        have eq (y : V) : s(b,y) = s(a,b) ↔ y = a := by simp [xa]
        simp [eq,xa]
      · have eq (y : V) : s(x,y) ≠ s(a,b) := by simp [xa,xb]
        simp [eq,xa,xb]

/-- A nonempty simple leave is a single cycle if its active vertices have
degree two and all its edges are in the same connected component. -/
theorem read_cycle_edges {V : Type*} [DecidableEq V] [Fintype V]
    (E : Multiset (Sym2 V)) (nd : E.Nodup) (simple : ∀ z, s(z,z) ∉ E)
    (degrees : ∀ x ∈ leaveEnds E, (leaveEnds E).count x = 2)
    (v w : V) (start : s(v,w) ∈ E)
    (connected : ∀ x y, s(x,y) ∈ E → Relation.ReflTransGen (fun a b => s(a,b) ∈ E) v x) :
    ∃ C : Cycle (completeGraph V), C.length = E.card ∧ (C.edges : Multiset _) = E := by
  classical
  let G : SimpleGraph V := {
    Adj := fun a b => s(a,b) ∈ E
    symm := ⟨fun a b h => Sym2.eq_swap ▸ h⟩
    loopless := ⟨simple⟩ }
  have mem (e : Sym2 V) : e ∈ G.edgeFinset ↔ e ∈ E := by
    induction e using Sym2.ind with
    | h a b => exact mem_edgeFinset
  have edges : G.edgeFinset.val = E := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ E
    · exact (nodup_iff_count_eq_one.mp G.edgeFinset.nodup e ((mem e).mpr h)).trans
        (nodup_iff_count_eq_one.mp nd e h).symm
    · exact (count_eq_zero.mpr (fun he => h ((mem e).mp he))).trans (count_eq_zero.mpr h).symm
  have deg : G.IsCycles := by
    intro x active
    obtain ⟨a,ha⟩ := active
    have hx : x ∈ leaveEnds E := mem_bind.mpr
      ⟨s(x,a),ha,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    have neighbors : G.neighborFinset x = Finset.univ.filter (fun y => s(x,y) ∈ E) := by
      ext y; simp only [mem_neighborFinset,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    have count (y : V) : E.count s(x,y) = if s(x,y) ∈ E then 1 else 0 := by
      split_ifs with h
      · exact nodup_iff_count_eq_one.mp nd _ h
      · exact count_eq_zero.mpr h
    have eq := count_incident_sum E simple x
    simp_rw [count] at eq
    rw [←Finset.card_filter,←neighbors,degrees x hx] at eq
    rw [Set.ncard_eq_toFinset_card,←eq]
    congr 1
    ext y; simp
  have reach (x y : V) (h : G.Adj x y) : G.Reachable v x := by
    have rt := connected x y h
    clear h
    induction rt with
    | refl => exact .rfl
    | tail _ last ih => exact ih.trans (show G.Adj _ _ from last).reachable
  obtain ⟨C,l,e⟩ := read_connected_cycle G deg v ⟨w,start⟩ reach
  exact ⟨C,l.trans (congrArg Multiset.card edges),e.trans edges⟩

end OMA.AlspachSwitch



/- # Reading a connected labeled cycle after subdividing its edges -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V D : Type*} [DecidableEq V] [DecidableEq D]

def arcEdges (S : Finset D) (a b : D → V) (L : D → List V) :=
  ∑ e ∈ S, route (a e) (L e) (b e)

def arcEnds (S : Finset D) (a b : D → V) : Multiset V :=
  ∑ e ∈ S, ({a e,b e} : Multiset V)

def arcInterior (S : Finset D) (L : D → List V) : Multiset V :=
  ∑ e ∈ S, (L e : Multiset V)

omit [DecidableEq V] [DecidableEq D] in
private theorem route_vertex_sum (a b : V) (L : List V) :
    leaveEnds (route a L b) = a ::ₘ b ::ₘ ((L : Multiset V) + L) := by
  induction L generalizing a with
  | nil => simp [route,leaveEnds]; rfl
  | cons t L ih =>
    change leaveEnds (s(a,t) ::ₘ route t L b) = _
    rw [leaveEnds,cons_bind]
    change ({a,t} : Multiset V) + leaveEnds (route t L b) = _
    rw [ih,show ({a,t} : Multiset V) = {a} + {t} from (singleton_add ..).symm]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl

omit [DecidableEq V] in
private theorem arc_vertex_sum (S : Finset D) (a b : D → V) (L : D → List V) :
    leaveEnds (arcEdges S a b L) = arcEnds S a b + arcInterior S L + arcInterior S L := by
  induction S using Finset.induction with
  | empty => simp [arcEdges,arcEnds,arcInterior,leaveEnds]
  | insert t S ht ih =>
    simp only [arcEdges,arcEnds,arcInterior,Finset.sum_insert ht] at ih ⊢
    rw [show ∀ E F : Multiset (Sym2 V), leaveEnds (E+F) = leaveEnds E + leaveEnds F
      from fun E F => add_bind E F Sym2.toMultiset,route_vertex_sum,ih]
    rw [show ({a t,b t} : Multiset V) = {a t} + {b t} from (singleton_add ..).symm]
    simp only [←singleton_add]; ac_rfl

omit [DecidableEq V] [DecidableEq D] in
private theorem path_through (E : Multiset (Sym2 V)) (a b : V) (L : List V)
    (sub : ∀ e ∈ route a L b, e ∈ E) :
    ∀ t ∈ a :: (L ++ [b]), Relation.ReflTransGen (fun i j => s(i,j) ∈ E) a t := by
  induction L generalizing a with
  | nil =>
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · exact .refl
    · exact .single (sub _ (by simp [route]))
  | cons w L ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact .refl
    · exact (.single (sub _ (by simp [route])) : Relation.ReflTransGen _ a w).trans
        (ih w (fun e he => sub e (by simp [route,he])) t h)

omit [DecidableEq V] [DecidableEq D] in
private theorem vertex_on_route (a b t u : V) (L : List V) (h : s(t,u) ∈ route a L b) :
    t ∈ a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => simp [route] at h ⊢; grind
  | cons w L ih =>
    rcases Multiset.mem_cons.mp h with eq|tail
    · simp at eq ⊢; grind
    · exact List.mem_cons_of_mem _ (ih w tail)

omit [DecidableEq V] in
private theorem arc_card (S : Finset D) (a b : D → V) (L : D → List V) :
    (arcEdges S a b L).card = ∑ e ∈ S, ((L e).length+1) := by
  have size (x y : V) (K : List V) : (route x K y).card = K.length + 1 := by
    induction K generalizing x with
    | nil => simp [route]
    | cons v K ih => simp [route,ih]
  change (arcEdges S a b L).card = _
  induction S using Finset.induction with
  | empty => simp [arcEdges]
  | insert i S hi ih =>
    unfold arcEdges at ih ⊢
    rw [Finset.sum_insert hi,card_add,size,ih,Finset.sum_insert hi]

/-- A connected 2-regular skeleton with disjoint private interiors yields a
packing cycle whenever its expanded edges are simple and loopless. -/
theorem realize_subdivided_cycle [Fintype V] (S : Finset D) (a b : D → V) (L : D → List V)
    (nd : (arcEdges S a b L).Nodup) (loopless : ∀ z, s(z,z) ∉ arcEdges S a b L)
    (deg : ∀ z ∈ arcEnds S a b, (arcEnds S a b).count z = 2)
    (privateND : (arcInterior S L).Nodup) (disj : Disjoint (arcEnds S a b) (arcInterior S L))
    (e₀ : D) (inS : e₀ ∈ S)
    (conn : ∀ e ∈ S, Relation.EqvGen (fun u v => ∃ i ∈ S, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Cycle (completeGraph V), (C.edges : Multiset _) = arcEdges S a b L ∧
      C.length = ∑ e ∈ S, ((L e).length+1) := by
  classical
  let E := arcEdges S a b L
  let rt := Relation.ReflTransGen (fun i j => s(i,j) ∈ E)
  have sub (i) (hi : i ∈ S) (k) (hk : k ∈ route (a i) (L i) (b i)) : k ∈ E :=
    Multiset.mem_of_le (Finset.single_le_sum (f := fun i => route (a i) (L i) (b i))
      (fun _ _ => zero_le _) hi) hk
  have symm (u v : V) (h : rt u v) : rt v u := by
    induction h with
    | refl => exact .refl
    | tail prev last ih => exact (.single (Sym2.eq_swap ▸ last) : rt _ _).trans ih
  have lift (u v : V) (h : Relation.EqvGen (fun u v => ∃ i ∈ S, a i = u ∧ b i = v) u v) :
      rt u v := by
    induction h with
    | rel _ _ h =>
      obtain ⟨i,hi,rfl,rfl⟩ := h
      exact path_through E _ _ _ (sub i hi) _ (by simp)
    | refl => exact .refl
    | symm _ _ _ ih => exact symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have within (x y : V) (h : s(x,y) ∈ E) : rt (a e₀) x := by
    have member (S' : Finset D) (m : s(x,y) ∈ arcEdges S' a b L) :
        ∃ i ∈ S', s(x,y) ∈ route (a i) (L i) (b i) := by
      induction S' using Finset.induction with
      | empty => simp [arcEdges] at m
      | insert i S' hi ih =>
        simp only [arcEdges,Finset.sum_insert hi,mem_add] at m
        rcases m with h|h
        · exact ⟨i,Finset.mem_insert_self ..,h⟩
        · obtain ⟨j,hj,jh⟩ := ih h
          exact ⟨j,Finset.mem_insert_of_mem hj,jh⟩
    obtain ⟨i,hi,h⟩ := member S h
    exact (lift _ _ (conn i hi)).trans
      (path_through _ _ _ _ (sub i hi) _ (vertex_on_route _ _ _ _ _ h))
  have degrees (t : V) (h : t ∈ leaveEnds E) : (leaveEnds E).count t = 2 := by
    change t ∈ leaveEnds (arcEdges S a b L) at h
    rw [arc_vertex_sum] at h
    change (leaveEnds (arcEdges S a b L)).count t = _
    rw [arc_vertex_sum,count_add,count_add]
    by_cases he : t ∈ arcEnds S a b
    · have np : t ∉ arcInterior S L := Multiset.disjoint_left.mp disj he
      simp [deg _ he,count_eq_zero.mpr np]
    · have mem : t ∈ arcInterior S L := by simpa [he] using h
      simp [count_eq_zero.mpr he,nodup_iff_count_eq_one.mp privateND _ mem]
  have first : ∃ w, s(a e₀,w) ∈ E := by
    cases h : L e₀ with
    | nil => exact ⟨b e₀,sub _ inS _ (by simp [h,route])⟩
    | cons t ts => exact ⟨t,sub _ inS _ (by simp [h,route])⟩
  obtain ⟨w,hw⟩ := first
  obtain ⟨C,l,e⟩ := read_cycle_edges E nd loopless degrees _ _ hw within
  refine ⟨C,e,l.trans ?_⟩
  exact arc_card S a b L

/-- Realize both colors simultaneously. Each color traverses every common
vertex twice in its endpoint multiset. The same packing supplies simplicity,
and the private vertices only need to be checked once for the whole diagram. -/
theorem reassemble_two_colors [Fintype V] (S T : Finset D) (sub : T ⊆ S)
    (a b : D → V) (L : D → List V) (J : Multiset V) (ndJ : J.Nodup)
    (total : arcEnds S a b = (J+J)+(J+J)) (blue : arcEnds T a b = J+J)
    (ndL : (arcInterior S L).Nodup) (priv : Disjoint J (arcInterior S L))
    (P : Family V) (full : covered P + arcEdges S a b L = allEdges V)
    (connected : ∀ U ∈ [T,S \ T], ∃ e₀ ∈ U, ∀ e ∈ U,
      Relation.EqvGen (fun u v => ∃ i ∈ U, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
      (∑ e ∈ T, ((L e).length+1)) ::ₘ (∑ e ∈ S \ T, ((L e).length+1)) ::ₘ
        P.map SimpleGraph.Cycle.length := by
  classical
  have opposite : arcEnds (S \ T) a b = J+J := by
    apply add_right_cancel (b := arcEnds T a b)
    change (∑ i ∈ S \ T, ({a i,b i} : Multiset V)) + _ = _
    rw [show arcEnds T a b = ∑ i ∈ T, ({a i,b i} : Multiset V) by rfl,Finset.sum_sdiff sub]
    exact total.trans (congrArg ((J+J)+·) blue.symm)
  have realize (U : Finset D) (mem : U ∈ [T,S \ T]) (le : U ⊆ S)
      (count : arcEnds U a b = J+J) :
      ∃ C : Cycle (completeGraph V), (C.edges : Multiset _) = arcEdges U a b L ∧
        C.length = ∑ i ∈ U, ((L i).length+1) := by
    have es : arcEdges U a b L ≤ allEdges V := by
      rw [←full]
      exact (Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => zero_le _)).trans
        (Multiset.le_add_left ..)
    have ls : arcInterior U L ≤ arcInterior S L :=
      Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => zero_le _)
    have nod {α} [DecidableEq α] {A B : Multiset α} (ab : A ≤ B) (h : B.Nodup) : A.Nodup :=
      nodup_iff_count_le_one.mpr (fun e => (le_iff_count.mp ab e).trans (nodup_iff_count_le_one.mp h e))
    obtain ⟨e,he,hconn⟩ := connected U mem
    apply realize_subdivided_cycle U a b L (nod es (completeGraph V).edgeFinset.nodup) _ _
      (nod ls ndL) _ e he hconn
    · intro z h; exact (show z ≠ z from mem_edgeFinset.mp (mem_of_le es h)) rfl
    · intro z hz
      rw [count] at hz ⊢
      have h := nodup_iff_count_eq_one.mp ndJ z ((mem_add.mp hz).elim id id)
      simp [h]
    · apply Multiset.disjoint_left.mpr
      intro z hz other
      rw [count] at hz
      exact Multiset.disjoint_left.mp priv ((mem_add.mp hz).elim id id) (mem_of_le ls other)
  obtain ⟨A,eA,lA⟩ := realize T (by simp) sub blue
  obtain ⟨B,eB,lB⟩ := realize (S \ T) (by simp) Finset.sdiff_subset opposite
  refine ⟨A ::ₘ B ::ₘ P,?_,by simp [lA,lB]⟩
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB]
  rw [show arcEdges S a b L = arcEdges (S \ T) a b L + arcEdges T a b L from
    (Finset.sum_sdiff sub).symm] at full
  convert full using 1
  ac_rfl

end OMA.AlspachSwitch

/- # Sliding a shared vertex in an actual decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

private theorem split_ends {V : Type*} (L : List V) (h : 2 ≤ L.length) :
    ∃ q M p, L = q :: (M ++ [p]) := by
  obtain ⟨q,W,rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by rintro rfl; simp at h)
  obtain ⟨p,M,e⟩ := List.exists_cons_of_ne_nil (show W.reverse ≠ [] by simp; rintro rfl; simp at h)
  exact ⟨q,M.reverse,p,by simpa using congrArg (fun w => q :: w.reverse) e⟩

private theorem rotate_word {V} (u p : V) (L : List V) :
    route u (L ++ [p]) u = route p (u :: L) p := by
  rw [route_split u p u L [],route,route,←singleton_add,add_comm]

private theorem touches {V} (x y u v : V) (L : List V) (he : s(u,v) ∈ route x L y) :
    u ∈ x :: (L ++ [y]) := by
  induction L generalizing x with
  | nil => simp [route] at he ⊢; grind
  | cons t L ih =>
    rcases Multiset.mem_cons.mp he with h|h
    · simp at h ⊢; grind
    · exact List.mem_cons_of_mem _ (ih _ h)

private theorem orient_at {n} (C : Cycle (completeGraph (Fin n))) (u v : Fin n)
    (he : s(u,v) ∈ C.edges) :
    ∃ q M, (u :: v :: (M ++ [q])).Nodup ∧
      (C.edges : Multiset (Sym2 (Fin n))) = route u (v :: (M ++ [q])) u ∧
      C.length = M.length + 3 := by
  obtain ⟨L,nd,sz,len,edges,_⟩ := read_polygon C u (C.walk.fst_mem_support_of_mem_edges he)
  obtain ⟨i,M,j,rfl⟩ := split_ends L sz
  have mem : s(u,v) ∈ route u (i :: (M ++ [j])) u := edges ▸ he
  rw [route,route_split i j u M []] at mem
  have ne : u ≠ i ∧ u ≠ j ∧ u ∉ M := by simp [List.nodup_cons] at nd; grind
  have choose : v = i ∨ v = j := by
    rcases Multiset.mem_cons.mp mem with eq|h
    · simp at eq; grind
    · rcases mem_add.mp h with h|h
      · have := touches _ _ _ _ _ h
        simp_all
      · simp [route] at h; grind
  rcases choose with rfl|rfl
  · exact ⟨j,M,nd,edges,by simp at len; omega⟩
  · refine ⟨i,M.reverse,?_,?_,by simp at len ⊢; omega⟩
    · simp [List.nodup_cons,List.nodup_append] at nd ⊢; grind
    · rw [edges]
      simpa [List.reverse_cons,List.append_assoc] using (route_reverse u u (i :: (M ++ [v]))).symm
      
/-- If `uv` is an edge of the larger cycle, `u` is shared, and `v` is
private, either the requested unit transfer succeeds or the smaller cycle's
edges are relabeled by swapping `u` and `v`. The larger cycle stays fixed. -/
theorem cycle_adjacent_slide {n} (P : Family (Fin n)) (A B : Cycle (completeGraph (Fin n)))
    (full : covered (A ::ₘ B ::ₘ P) = allEdges (Fin n)) (u v : Fin n)
    (hu : u ∈ A.walk.support) (hv : v ∉ A.walk.support)
    (edge : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (A.length+1) ::ₘ (B.length-1) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((A.edges : Multiset (Sym2 (Fin n))).map (Sym2.map (Equiv.swap u v)) +
        (B.edges : Multiset (Sym2 (Fin n)))) = allEdges (Fin n)) := by
  obtain ⟨L,nd,sz,len,edges,hits⟩ := read_polygon A u hu
  obtain ⟨q,M,p,rfl⟩ := split_ends L sz
  obtain ⟨b,W,nb,eb,lenB⟩ := orient_at B u v edge
  obtain ⟨w,N,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at lenB; omega)
  have ea : (A.edges : Multiset _) = route p (u :: q :: M) p := by
    rw [edges]; exact rotate_word u p (q :: M)
  have eb' : (B.edges : Multiset _) = route b (u :: v :: w :: N) b := by
    rw [eb]; exact rotate_word u b (v :: w :: N)
  have nda : (p :: u :: q :: M).Nodup := (List.perm_append_singleton p (u :: q :: M)).nodup_iff.mp nd
  have ndb : (b :: u :: v :: w :: N).Nodup := (List.perm_append_singleton b (u :: v :: w :: N)).nodup_iff.mp nb
  have fresh : v ∉ p :: u :: q :: M := by
    have h := mt (hits v).1 hv
    simp at h ⊢; grind
  have row : covered P + (route p (u :: q :: M) p + route b (u :: v :: w :: N) b) = allEdges (Fin n) := by
    simp only [covered,cons_bind] at full
    rw [ea,eb'] at full
    unfold covered
    convert full using 1
    ac_rfl
  obtain ⟨C,l,c⟩|⟨Q,lQ,hQ⟩ := adjacent_slide p u q b v w M N nda ndb fresh P row
  · left
    refine ⟨C,l,?_⟩
    have la : A.length+1 = M.length+4 := by simp at len; omega
    have lb' : B.length-1 = N.length+3 := by simp at lenB; omega
    simpa [la,lb'] using c
  · right
    refine ⟨Q,lQ,?_⟩
    have fix (t : Fin n) (h : t ∈ p :: q :: M) : Equiv.swap u v t = t := by
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [List.nodup_cons] at nda fresh h <;> grind
    have mapM : M.map (Equiv.swap u v) = M := by
      conv_rhs => rw [←List.map_id M]
      exact List.map_congr_left (fun t h => fix t (by simp [h]))
    rw [ea,eb',map_route]
    simpa [fix p (by simp),fix q (by simp),mapM] using hQ

end OMA.AlspachSwitch


/- # Reaching the equalised lengths on two cyclic orders

Indices below the last index represent the path edges. The last index
represents the closing edge, which stays in its original color. -/

namespace OMA.AlspachSwitch

open Multiset

def selectedBins {s : ℕ} (T : Finset (Fin s ⊕ Fin s)) (side : Fin s → Fin s ⊕ Fin s) :
    Finset (Fin (s+1)) := (Finset.univ.filter (fun i => side i ∈ T)).image Fin.castSucc

/-- For arbitrary cyclic orders and private-vertex counts, take the second
partition and interpolate to the target. The only geometric premises are the
adjacent packing switch and the ability to read the colored, subdivided cycles. -/
theorem equalise_on_skeleton {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) (red blue : Multiset (Fin (s+1)))
    (gap : red.card+2 ≤ blue.card) (G : Prop) (R : Multiset (Fin (s+1)) → Prop)
    (start : R blue)
    (slide : ∀ (i j : Fin (s+1)) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (readout :
      let l : Fin s ⊕ Fin s → Option (Fin s) :=
        Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
      let r : Fin s ⊕ Fin s → Option (Fin s) :=
        Sum.elim (fun i => A i.succ) (fun i => B i.succ)
      let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
      ∀ T : Finset (Fin s ⊕ Fin s), endpointDegrees l r T = endpointDegrees l r initial →
        edgeConnected l r T → edgeConnected l r Tᶜ → ∀ Z, R Z →
        (red.filter (· ∈ selectedBins T Sum.inl)).card +
          (Z.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 → G) : G := by
  classical
  obtain ⟨T,_,deg,c₁,c₂,⟨j,off⟩,_⟩ := exchange_two_orders A B
  have missing : j.castSucc ∉ insert (Fin.last s) (selectedBins T Sum.inr) := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · have eq := congrArg Fin.val e
      have := j.isLt
      simp at eq
      omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have e : i = j := Fin.ext (congrArg (fun z : Fin (s+1) => z.val) eq)
      exact off (e ▸ (Finset.mem_filter.mp hi).2)
  have bound : (red.filter (· ∈ selectedBins T Sum.inl)).card ≤ red.card :=
    Multiset.card_le_card (Multiset.filter_le ..)
  exact equalise_mixed_interpolation G R _ (Fin.last s) j.castSucc (Finset.mem_insert_self ..)
    missing blue _ (red.card+1) (by omega) (by omega) start slide (readout T deg c₁ c₂)

/-- For every pair of cyclic orders, there is a second partition and a
placement of the same number of blue subdivisions giving the exact target.
Both colors are connected and retain their original degrees. -/
theorem balanced_subdivision_exists {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) (red blue : Multiset (Fin (s+1)))
    (gap : red.card+2 ≤ blue.card) :
    let l : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let r : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∃ (T : Finset (Fin s ⊕ Fin s)) (Z : Multiset (Fin (s+1))),
      Z.card = blue.card ∧ endpointDegrees l r T = endpointDegrees l r initial ∧
      edgeConnected l r T ∧ edgeConnected l r Tᶜ ∧
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
        (Z.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 := by
  apply equalise_on_skeleton A B red blue gap _ (fun Z => Z.card = blue.card) rfl
  · intro i j Z _ h
    exact Or.inr (by simpa using h)
  · intro l r initial T d c₁ c₂ Z h k
    exact ⟨T,Z,h,d,c₁,c₂,k⟩

end OMA.AlspachSwitch


/- # Transporting the second partition's vertex degrees to subdivided paths -/

namespace OMA.AlspachSwitch

open Multiset

private theorem arcEnds_count {D V : Type*} [DecidableEq D] [DecidableEq V]
    (S : Finset D) (x y : D → V) (v : V) :
    (arcEnds S x y).count v =
      ∑ e ∈ S, ((if v = x e then 1 else 0) + (if v = y e then 1 else 0)) := by
  induction S using Finset.induction with
  | empty => simp [arcEnds]
  | insert e S he ih =>
    unfold arcEnds at ih ⊢
    rw [Finset.sum_insert he,Finset.sum_insert he,count_add,ih]
    congr 1
    change count v (x e ::ₘ {y e}) = _
    simp [count_cons,count_singleton,add_comm]

theorem arcEnds_exchange {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x y : V ⊕ V → Option V) (label : Option V → W) (S T : Finset (V ⊕ V))
    (equal : endpointDegrees x y S = endpointDegrees x y T) :
    arcEnds S (label ∘ x) (label ∘ y) = arcEnds T (label ∘ x) (label ∘ y) := by
  classical
  have before : arcEnds S x y = arcEnds T x y := by
    ext v
    have eval (U : Finset (V ⊕ V)) : endpointDegrees x y U v = (arcEnds U x y).count v := by
      rw [arcEnds_count]
      induction U using Finset.induction with
      | empty => simp [endpointDegrees]
      | insert e U he ih =>
        unfold endpointDegrees at ih ⊢
        rw [Finset.sum_insert he,Finset.sum_insert he,Finsupp.add_apply,ih,Finsupp.add_apply]
        simp only [Finsupp.single_apply,eq_comm]
    exact (eval S).symm.trans ((congrArg (fun f : Option V →₀ ℕ => f v) equal).trans (eval T))
  have mapped (U : Finset (V ⊕ V)) : (arcEnds U x y).map label =
      arcEnds U (label ∘ x) (label ∘ y) := by
    induction U using Finset.induction with
    | empty => simp [arcEnds]
    | insert e U he ih =>
      unfold arcEnds at ih ⊢
      simp only [Finset.sum_insert he,map_add,ih]
      rfl
  rw [←mapped,←mapped,before]

end OMA.AlspachSwitch


/- # Cutting a cycle into arcs between marked vertices -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset OMA.AlspachTransfer

variable {V : Type*}

def blockWord (B : List (V × List V)) := B.flatMap (fun p => p.1 :: p.2)

private theorem split_blocks [DecidableEq V] (J : Finset V) (xs : List V) :
    ∃ (L : List V) (B : List (V × List V)), xs = L ++ blockWord B ∧
      (∀ x ∈ L, x ∉ J) ∧ ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨L,B,rfl,priv,rest⟩ := ih
    by_cases hx : x ∈ J
    · exact ⟨[],(x,L)::B,rfl,by simp,by simpa using And.intro (And.intro hx priv) rest⟩
    · exact ⟨x::L,B,rfl,by simpa using And.intro hx priv,rest⟩

private theorem block_heads {B : List (V × List V)} (nd : (blockWord B).Nodup) :
    (B.map Prod.fst).Nodup := by
  induction B with
  | nil => simp
  | cons p B ih =>
    simp only [blockWord,List.flatMap_cons,List.cons_append,List.nodup_cons,
      List.nodup_append,List.mem_append,not_or] at nd
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists]
    refine ⟨?_,ih nd.2.2.1⟩
    rintro t ⟨ht,eq⟩
    exact nd.1.2 (List.mem_flatMap.mpr ⟨t,ht,by simp [eq]⟩)

private theorem block_private_sublist (B : List (V × List V)) :
    (B.flatMap Prod.snd).Sublist (blockWord B) := by
  induction B with
  | nil => exact .slnil
  | cons p B ih =>
    exact List.Sublist.cons _ (ih.append_left p.2)

private theorem block_size (B : List (V × List V)) :
    (blockWord B).length = B.length + (B.map (fun p => p.2.length)).sum := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    simp only [blockWord,List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,
      List.sum_cons] at *
    omega

private theorem block_head_mem [DecidableEq V] (J : Finset V) (B : List (V × List V))
    (valid : ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J) (x : V) :
    x ∈ B.map Prod.fst ↔ x ∈ blockWord B ∧ x ∈ J := by
  simp only [List.mem_map,blockWord,List.mem_flatMap,List.mem_cons]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,h,Or.inl rfl⟩,(valid p h).1⟩
  · rintro ⟨⟨p,h,eq|mem⟩,hx⟩
    · exact ⟨p,h,eq.symm⟩
    · exact False.elim ((valid p h).2 _ mem hx)

private theorem vertex_support {n} (C : KCycle n) (x : Fin n) :
    x ∈ vertices C ↔ x ∈ C.walk.support := by
  simp only [vertices,List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← C.walk.cons_tail_support,List.mem_cons] at h
    rcases h with rfl|h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h

structure CycleBlocks {n : ℕ} (C : KCycle n) (J : Finset (Fin n)) where
  first : Fin n
  interior : List (Fin n)
  rest : List (Fin n × List (Fin n))
  first_mem : first ∈ J
  valid : ∀ p ∈ (first,interior) :: rest, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J
  simple : (first :: (interior ++ blockWord rest)).Nodup
  support_eq : ∀ x, x ∈ first :: (interior ++ blockWord rest) ↔ x ∈ vertices C
  edges_eq : (C.edges : Multiset _) = route first (interior ++ blockWord rest) first
  length_eq : C.length = (interior ++ blockWord rest).length + 1

theorem extract_cycle_blocks {n} (C : KCycle n) {J : Finset (Fin n)} (sub : J ⊆ vertices C)
    {x} (hx : x ∈ J) : ∃ D : CycleBlocks C J, D.first = x := by
  obtain ⟨xs,nd,_,len,edges,hits⟩ := read_polygon C x ((vertex_support C x).mp (sub hx))
  obtain ⟨L,B,rfl,priv,valid⟩ := split_blocks J xs
  exact ⟨⟨x,L,B,hx,by simpa using And.intro (And.intro hx priv) valid,nd,
    fun v => (hits v).trans (vertex_support C v).symm,edges,len⟩,rfl⟩

private theorem route_block_sum (p : V × List V) (B : List (V × List V)) (z : V) :
    route p.1 (p.2 ++ blockWord B) z = ∑ i : Fin (p::B).length,
      route ((p::B).get i).1 ((p::B).get i).2 (((p::B)[i.val+1]?).elim z Prod.fst) := by
  induction B generalizing p with
  | nil => simp [blockWord]
  | cons q B ih =>
    conv_rhs => change ∑ i : Fin ((q :: B).length+1), _
    rw [Fin.sum_univ_succ]
    change route p.1 (p.2 ++ q.1 :: (q.2 ++ blockWord B)) z = _
    rw [route_split,ih q]
    rfl

namespace CycleBlocks

variable {n} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)

def blocks := (D.first,D.interior) :: D.rest

def privateWord := D.blocks.flatMap Prod.snd

theorem private_nodup : D.privateWord.Nodup :=
  D.simple.sublist (block_private_sublist D.blocks)

theorem private_vertex (x) (hx : x ∈ D.privateWord) : x ∈ vertices C ∧ x ∉ J := by
  obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp hx
  exact ⟨(D.support_eq x).mp ((block_private_sublist D.blocks).subset hx),
    (D.valid p hp).2 x hx'⟩

theorem edges_by_block : (C.edges : Multiset _) = ∑ i : Fin D.blocks.length,
    route (D.blocks.get i).1 (D.blocks.get i).2
      ((D.blocks[i.val+1]?).elim D.first Prod.fst) :=
  D.edges_eq.trans (route_block_sum (D.first,D.interior) D.rest D.first)

theorem heads_eq (sub : J ⊆ vertices C) : (D.blocks.map Prod.fst).toFinset = J := by
  ext x
  rw [List.mem_toFinset,block_head_mem J D.blocks D.valid]
  change (x ∈ D.first :: (D.interior ++ blockWord D.rest) ∧ _) ↔ _
  rw [D.support_eq]
  exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem block_count (sub : J ⊆ vertices C) : D.blocks.length = J.card := by
  have sz := congrArg Finset.card (D.heads_eq sub)
  simpa only [List.toFinset_card_of_nodup (block_heads (B := D.blocks) D.simple),List.length_map] using sz

def bins : Multiset (Fin D.blocks.length) :=
  Finset.univ.val.bind (fun i => replicate (D.blocks.get i).2.length i)

theorem length_bins : C.length = D.blocks.length + D.bins.card := by
  have size := block_size D.blocks
  have eval : D.bins.card = (D.blocks.map (fun p => p.2.length)).sum := by
    simp only [bins,card_bind,Function.comp_def,card_replicate]
    change ∑ i : Fin D.blocks.length, (D.blocks.get i).2.length = _
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [eval,←size]
  simpa [blocks,blockWord] using D.length_eq

noncomputable def order (sub : J ⊆ vertices C) : Fin D.blocks.length ≃ J := by
  let f : Fin D.blocks.length → J := fun i =>
    ⟨(D.blocks.get i).1,(D.valid _ (D.blocks.get_mem i)).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have nd := (block_heads (B := D.blocks) D.simple).injective_get
    have eq := congrArg Subtype.val h
    have H := nd (a₁ := i.cast ((List.length_map Prod.fst).symm)) (a₂ := j.cast ((List.length_map Prod.fst).symm))
    have eq' := H (by simpa [List.get_eq_getElem] using (show (D.blocks.get i).1 = (D.blocks.get j).1 from eq))
    exact Fin.ext (congrArg (fun t : Fin (D.blocks.map Prod.fst).length => t.val) eq')
  · intro x
    obtain ⟨x,h⟩ := x
    rw [← D.heads_eq sub,List.mem_toFinset,List.mem_map] at h
    obtain ⟨p,h,e⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,Subtype.ext e⟩

end CycleBlocks

theorem both_private_nodup {n} {A B : KCycle n}
    (D : CycleBlocks A (vertices A ∩ vertices B))
    (E : CycleBlocks B (vertices A ∩ vertices B)) :
    (D.privateWord ++ E.privateWord).Nodup := by
  rw [List.nodup_append]
  refine ⟨D.private_nodup,E.private_nodup,?_⟩
  rintro x hx y hy rfl
  have h := D.private_vertex x hx
  exact h.2 (Finset.mem_inter.mpr ⟨h.1,(E.private_vertex x hy).1⟩)

/-- The two orders use the same labels for the shared vertices. Each bin occurs
once for each private vertex between its head and the next shared vertex. -/
theorem extract_two_orders {n} (A B : KCycle n)
    (hit : 2 ≤ (vertices A ∩ vertices B).card) (gap : A.length + 2 ≤ B.length) :
    let J := vertices A ∩ vertices B
    ∃ (s : ℕ) (_ : Nonempty (Fin s)) (D : CycleBlocks A J) (E : CycleBlocks B J)
      (d : D.blocks.length = s+1) (e : E.blocks.length = s+1)
      (label : Option (Fin s) ≃ J)
      (ao bo : Fin (s+1) ≃ Option (Fin s)),
      (∀ i, (label (ao (Fin.cast d i))).val = (D.blocks.get i).1) ∧
      (∀ i, (label (bo (Fin.cast e i))).val = (E.blocks.get i).1) ∧
      (D.bins.map (Fin.cast d)).card + 2 ≤ (E.bins.map (Fin.cast e)).card := by
  classical
  let J := vertices A ∩ vertices B
  change 2 ≤ J.card at hit
  let s := J.card - 1
  have size : J.card = s+1 := by dsimp [s]; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨D,_⟩ := extract_cycle_blocks A (J := J) Finset.inter_subset_left hx
  obtain ⟨E,_⟩ := extract_cycle_blocks B (J := J) Finset.inter_subset_right hx
  have d := (D.block_count Finset.inter_subset_left).trans size
  have e := (E.block_count Finset.inter_subset_right).trans size
  let tag : J ≃ Option (Fin s) := (Fintype.equivFinOfCardEq (by simpa using size)).trans (finSuccEquiv s)
  let ao := ((finCongr d.symm).trans (D.order Finset.inter_subset_left)).trans tag
  let bo := ((finCongr e.symm).trans (E.order Finset.inter_subset_right)).trans tag
  refine ⟨s,⟨⟨0,by omega⟩⟩,D,E,d,e,tag.symm,ao,bo,?_,?_,?_⟩
  · intro i; simp [ao,CycleBlocks.order]
  · intro i; simp [bo,CycleBlocks.order]
  · simp only [card_map]
    have := D.length_bins
    have := E.length_bins
    omega

end OMA.AlspachSwitch


/- # Keeping a labeled smaller cycle after an adjacent slide -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer

def relabelCycle {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) : KCycle n :=
  let f := (Iso.completeGraph e).toHom
  ⟨e C.base, C.walk.map f, C.isCycle.map (f := f) e.injective⟩

theorem relabelCycle_edges {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).edges = C.edges.map (Sym2.map e) := by
  apply Walk.edges_map

theorem relabelCycle_support {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).walk.support = C.walk.support.map e := by
  apply Walk.support_map

theorem relabelCycle_length {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).length = C.length := by
  apply Walk.length_map

theorem slide_decomposition {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (u v : Fin n)
    (hu : u ∈ A.walk.support) (hv : v ∉ A.walk.support)
    (edge : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
    ∃ Q : Family (Fin n), lengths Q = lengths P ∧
      Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q) := by
  obtain ⟨C,full,h⟩ | ⟨Q,h,full⟩ := cycle_adjacent_slide P A B
    ((decomposes_iff_covered _).mp hd) u v hu hv edge lb
  · exact Or.inl ⟨C,(decomposes_iff_covered _).mpr full,h⟩
  · refine Or.inr ⟨Q,h,(decomposes_iff_covered _).mpr ?_⟩
    rw [←full]
    simp only [covered,cons_bind,relabelCycle_edges,← Multiset.map_coe]
    ac_rfl

end OMA.AlspachSwitch


/- # Recovering marked cycles from their words after moving a boundary -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph OMA.AlspachTransfer

variable {V : Type*}

private theorem block_perm (S : List (V × List V)) :
    (blockWord S).Perm (S.map Prod.fst ++ S.flatMap Prod.snd) := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [blockWord,List.flatMap_cons,List.cons_append,List.map_cons] at ih ⊢
    apply List.Perm.cons
    exact (ih.append_left p.2).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)

theorem reblock_cycle {n} {C : KCycle n} {J J' : Finset (Fin n)} (D : CycleBlocks C J)
    (S : List (Fin n × List (Fin n))) (word : blockWord S = blockWord D.blocks)
    (heads : (S.map Prod.fst).toFinset = J') :
    ∃ E : CycleBlocks C J', E.blocks = S := by
  have simple : (blockWord S).Nodup := word ▸ D.simple
  have both := List.nodup_append.mp ((block_perm S).nodup_iff.mp simple)
  have valid (p) (hp : p ∈ S) : p.1 ∈ J' ∧ ∀ x ∈ p.2, x ∉ J' := by
    constructor
    · rw [←heads]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro x hx h
      rw [←heads,List.mem_toFinset] at h
      exact both.2.2 x h x (List.mem_flatMap.mpr ⟨p,hp,hx⟩) rfl
  cases S with
  | nil => change [] = D.first :: _ at word; cases word
  | cons p S =>
    have eq : p.1 :: (p.2 ++ blockWord S) = D.first :: (D.interior ++ blockWord D.rest) := word
    obtain ⟨first,tail⟩ := List.cons.inj eq
    refine ⟨⟨p.1,p.2,S,(valid _ (List.mem_cons_self ..)).1,valid,simple,?_,?_,?_⟩,?_⟩
    · intro x; rw [eq]; exact D.support_eq x
    · rw [first,tail]; exact D.edges_eq
    · rw [tail]; exact D.length_eq
    · cases p; rfl

def relabelBlock {V W : Type*} (f : V → W) (p : V × List V) := (f p.1,p.2.map f)

private theorem blockWord_relabel {V W : Type*} (f : V → W) (S : List (V × List V)) :
    blockWord (S.map (relabelBlock f)) = (blockWord S).map f := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [blockWord,List.map_cons,List.flatMap_cons,List.map_append,List.map_cons,
      List.cons_append,relabelBlock] at ih ⊢
    rw [ih]

theorem relabel_cycle_blocks {n} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)
    (e : Equiv.Perm (Fin n)) :
    ∃ E : CycleBlocks (relabelCycle e C) (J.map e.toEmbedding),
      E.blocks = D.blocks.map (relabelBlock e) := by
  let R := D.rest.map (relabelBlock e)
  have tail : D.interior.map e ++ blockWord R = (D.interior ++ blockWord D.rest).map e := by
    rw [List.map_append,←blockWord_relabel]
  have verts (x : Fin n) :
      x ∈ vertices (relabelCycle e C) ↔ e.symm x ∈ vertices C := by
    change x ∈ (relabelCycle e C).walk.support.tail.toFinset ↔ _
    rw [relabelCycle_support,←List.map_tail]
    simp only [vertices,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  have valid (p) (hp : p ∈ D.blocks.map (relabelBlock e)) :
      p.1 ∈ J.map e.toEmbedding ∧ ∀ x ∈ p.2, x ∉ J.map e.toEmbedding := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := D.valid q hq
    refine ⟨Finset.mem_map.mpr ⟨_,h.1,rfl⟩,?_⟩
    intro x hx hJ
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hJ
    exact (h.2 y hy) (e.injective he ▸ hw)
  refine ⟨⟨e D.first,D.interior.map e,R,Finset.mem_map.mpr ⟨_,D.first_mem,rfl⟩,valid,?_,?_,?_,?_⟩,rfl⟩
  · rw [tail]; exact D.simple.map e.injective
  · intro x; rw [tail,verts,←D.support_eq]
    change x ∈ (D.first :: (D.interior ++ blockWord D.rest)).map e ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
  · rw [relabelCycle_edges,←Multiset.map_coe,D.edges_eq,map_route,tail]
  · rw [relabelCycle_length,tail,List.length_map,D.length_eq]

end OMA.AlspachSwitch


/- # Tracking private vertices by the position of their arc -/

namespace OMA.AlspachSwitch
open Multiset
variable {V : Type*}

def numberedBins : ℕ → List (V × List V) → Multiset ℕ
  | _, [] => 0
  | k, p :: S => replicate p.2.length k + numberedBins (k+1) S

theorem numbered_append (k : ℕ) (X Y : List (V × List V)) :
    numberedBins k (X ++ Y) = numberedBins k X + numberedBins (k+X.length) Y := by
  induction X generalizing k with
  | nil => simp [numberedBins]
  | cons p X ih => simp [numberedBins,ih,add_assoc,add_comm 1]

theorem numbered_move (k : ℕ) (X Y : List (V × List V)) (p u v : V) (L M : List V) :
    let old := X ++ (p,L) :: (u,v::M) :: Y
    let new := X ++ (p,L++[u]) :: (v,M) :: Y
    (k+X.length) ::ₘ numberedBins k old = (k+X.length+1) ::ₘ numberedBins k new := by
  intro old new
  simp [old,new,numbered_append,numberedBins,replicate_succ,←singleton_add,
    add_comm,add_assoc,add_left_comm]

theorem numbered_count (k : ℕ) (S : List (V × List V)) (i : ℕ) (hi : i < S.length) :
    (numberedBins k S).count (k+i) = S[i].2.length := by
  have below (j m : ℕ) (h : j < m) (R : List (V × List V)) :
      (numberedBins m R).count j = 0 := by
    induction R generalizing m with
    | nil => simp [numberedBins]
    | cons p R ih => simp [numberedBins,count_replicate,show m ≠ j by omega,ih (m+1) (by omega)]
  induction S generalizing k i with
  | nil => simp at hi
  | cons p S ih =>
    cases i with
    | zero => simp [numberedBins,below k (k+1) (by omega)]
    | succ i =>
      have lt : i < S.length := by simpa using hi
      have ne : k ≠ k+1+i := by omega
      simpa [numberedBins,count_replicate,ne,show k+(i+1) = k+1+i by omega] using
        (show (numberedBins (k+1) S).count (k+1+i) = S[i].2.length from ih (k+1) i lt)

theorem numbered_relabel {W : Type*} (f : V → W) (k : ℕ) (S : List (V × List V)) :
    numberedBins k (S.map (fun p => (f p.1,p.2.map f))) = numberedBins k S := by
  induction S generalizing k with
  | nil => rfl
  | cons p S ih => simp [numberedBins,ih]

end OMA.AlspachSwitch


/- # Sliding the boundary between consecutive private-vertex lists -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset OMA.AlspachTransfer AlspachConjecture

variable {V : Type*}

private theorem head_in_word {v : V} {S : List (V × List V)} (h : v ∈ S.map Prod.fst) :
    v ∈ blockWord S := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩

private theorem cut_labels {S : List (V × List V)} {X Y : List (V × List V)}
    {p u v : V} {L M : List V} (old : S = X ++ (p,L) :: (u,v::M) :: Y)
    (nd : (blockWord S).Nodup) [DecidableEq V] :
    ((X ++ (p,L++[u]) :: (v,M) :: Y).map Prod.fst) =
      (S.map Prod.fst).map (Equiv.swap u v) := by
  subst S
  simp only [blockWord,List.flatMap_append,List.flatMap_cons,List.cons_append,
    List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at nd
  have fixX (x) (hx : x ∈ X.map Prod.fst) : Equiv.swap u v x = x := by
    have h := head_in_word hx
    change x ∈ X.flatMap _ at h
    apply Equiv.swap_apply_of_ne_of_ne <;> grind
  have fixY (x) (hx : x ∈ Y.map Prod.fst) : Equiv.swap u v x = x := by
    have h := head_in_word hx
    change x ∈ Y.flatMap _ at h
    apply Equiv.swap_apply_of_ne_of_ne <;> grind
  have same {xs : List V} (h : ∀ x ∈ xs, Equiv.swap u v x = x) :
      xs.map (Equiv.swap u v) = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left h
  have hp : Equiv.swap u v p = p := by apply Equiv.swap_apply_of_ne_of_ne <;> grind
  simp only [List.map_append,List.map_cons,Equiv.swap_apply_left,
    same fixX,same fixY,hp]

private theorem adjacent_in_blocks {V : Type*} (x y z : V) (X Y : List V) :
    s(x,y) ∈ route z (X ++ x :: y :: Y) z := by
  rw [route_split z x z X (y::Y)]
  simp [route]

/-- Both lists of blocks describe the same large cycle. The changed boundary
is its edge from u to v. In the second outcome the packing contains the
smaller cycle relabeled by precisely the permutation of the shared heads. -/
theorem slide_at_cut {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (lb : 4 ≤ B.length)
    {J : Finset (Fin n)} (D : CycleBlocks B J)
    (X Y : List (Fin n × List (Fin n))) (p u v : Fin n) (L M : List (Fin n))
    (row : D.blocks = X ++ (p,L) :: (u,v::M) :: Y)
    (shared : u ∈ A.walk.support) (privateV : v ∉ A.walk.support) :
    let newBlocks := X ++ (p,L++[u]) :: (v,M) :: Y
    blockWord newBlocks = blockWord D.blocks ∧
    newBlocks.map Prod.fst = (D.blocks.map Prod.fst).map (Equiv.swap u v) ∧
    (Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Family (Fin n), lengths Q = lengths P ∧
        Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro newBlocks
  refine ⟨?_,cut_labels row D.simple,?_⟩
  · simp [newBlocks,row,blockWord,List.append_assoc]
  apply slide_decomposition P A B hd u v shared privateV _ lb
  have eqw := congrArg blockWord row
  let pre := blockWord X ++ p :: L
  let post := M ++ blockWord Y
  have split : D.first :: (D.interior ++ blockWord D.rest) = pre ++ u :: v :: post := by
    simpa [pre,post,CycleBlocks.blocks,blockWord,List.append_assoc] using eqw
  obtain ⟨q,W,eq⟩ := List.exists_cons_of_ne_nil (show pre ≠ [] by simp [pre])
  rw [eq] at split
  have tail := (List.cons.inj split).2
  change s(u,v) ∈ (B.edges : Multiset (Sym2 (Fin n)))
  rw [D.edges_eq,tail]
  exact adjacent_in_blocks u v D.first W post

/-- The inverse boundary move moves the last interior vertex of the left
block into the shared position and places its former head in the right block. -/
theorem slide_before_cut {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (lb : 4 ≤ B.length)
    {J : Finset (Fin n)} (D : CycleBlocks B J)
    (X Y : List (Fin n × List (Fin n))) (p u v : Fin n) (L M : List (Fin n))
    (row : D.blocks = X ++ (p,L++[v]) :: (u,M) :: Y)
    (shared : u ∈ A.walk.support) (privateV : v ∉ A.walk.support) :
    let newBlocks := X ++ (p,L) :: (v,u::M) :: Y
    blockWord newBlocks = blockWord D.blocks ∧
    newBlocks.map Prod.fst = (D.blocks.map Prod.fst).map (Equiv.swap u v) ∧
    (Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Family (Fin n), lengths Q = lengths P ∧
        Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro newBlocks
  have sameWord : blockWord newBlocks = blockWord D.blocks := by
    simp [newBlocks,row,blockWord,List.append_assoc]
  refine ⟨sameWord,?_,?_⟩
  · have eq := cut_labels (S := newBlocks) (X := X) (Y := Y) (p := p) (u := v) (v := u)
      (L := L) (M := M) rfl (sameWord ▸ D.simple)
    rw [←row,Equiv.swap_comm v u] at eq
    rw [eq,List.map_map]
    simp
  apply slide_decomposition P A B hd u v shared privateV _ lb
  let pre := blockWord X ++ p :: L
  let post := M ++ blockWord Y
  have split : D.first :: (D.interior ++ blockWord D.rest) = pre ++ v :: u :: post := by
    simpa [newBlocks,pre,post,CycleBlocks.blocks,blockWord,List.append_assoc] using sameWord.symm
  obtain ⟨q,W,eq⟩ := List.exists_cons_of_ne_nil (show pre ≠ [] by simp [pre])
  rw [eq] at split
  change s(u,v) ∈ (B.edges : Multiset (Sym2 (Fin n)))
  rw [D.edges_eq,(List.cons.inj split).2,Sym2.eq_swap]
  exact adjacent_in_blocks v u D.first W post

end OMA.AlspachSwitch


/- # The packing invariant for redistribution on consecutive arcs -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer

structure Placement {n : ℕ} (H K : List (Fin n)) (a b : ℕ) (r red blue : Multiset ℕ) where
  small : KCycle n
  large : KCycle n
  packing : Family (Fin n)
  full : Decomposes (small ::ₘ large ::ₘ packing)
  lenSmall : small.length = a
  lenLarge : large.length = b
  lenPacking : lengths packing = r
  D : CycleBlocks small (vertices small ∩ vertices large)
  E : CycleBlocks large (vertices small ∩ vertices large)
  labels : Equiv.Perm (Fin n)
  smallHeads : D.blocks.map Prod.fst = H.map labels
  largeHeads : E.blocks.map Prod.fst = K.map labels
  smallBins : numberedBins 0 D.blocks = red
  largeBins : numberedBins 0 E.blocks = blue

private theorem support_set {n} (A : KCycle n) (v : Fin n) :
    v ∈ vertices A ↔ v ∈ A.walk.support := by
  simp only [vertices,List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← A.walk.cons_tail_support,List.mem_cons] at h
    rcases h with rfl|h
    · rw [← A.walk.support_tail_of_not_nil A.isCycle.not_nil]
      exact A.walk.tail.end_mem_support
    · exact h

private theorem transport_blocks {n} {A : KCycle n} {J J' : Finset (Fin n)}
    (h : J = J') (D : CycleBlocks A J) : (h ▸ D : CycleBlocks A J').blocks = D.blocks := by
  subst J'; rfl

private theorem swapped_inter {n} (A B : KCycle n) (u v : Fin n)
    (ub : u ∈ vertices B) (vb : v ∈ vertices B) :
    (vertices A ∩ vertices B).map (Equiv.swap u v).toEmbedding =
      vertices (relabelCycle (Equiv.swap u v) A) ∩ vertices B := by
  let e := Equiv.swap u v
  have stable (x) : e x ∈ vertices B ↔ x ∈ vertices B := by
    by_cases h : x = u
    · subst x; simp [e,ub,vb]
    by_cases h' : x = v
    · subst x; simp [e,ub,vb]
    simp [e,Equiv.swap_apply_of_ne_of_ne h h']
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Equiv.coe_toEmbedding]
  rw [support_set (relabelCycle _ A),relabelCycle_support,List.mem_map]
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨x,(support_set A x).mp ha,rfl⟩,(stable x).mpr hb⟩
  · rintro ⟨⟨x,ha,rfl⟩,hb⟩
    exact ⟨x,⟨(support_set A x).mpr ha,(stable x).mp hb⟩,rfl⟩

namespace Placement

variable {n a b} {H K : List (Fin n)} {r red blue : Multiset ℕ}
variable (W : Placement H K a b r red blue)

private theorem refresh (u v : Fin n) (S : List (Fin n × List (Fin n)))
    (ub : u ∈ vertices W.large) (vb : v ∈ vertices W.large)
    (word : blockWord S = blockWord W.E.blocks)
    (heads : S.map Prod.fst = (W.E.blocks.map Prod.fst).map (Equiv.swap u v))
    (Q : Family (Fin n)) (len : lengths Q = lengths W.packing)
    (hd : Decomposes (relabelCycle (Equiv.swap u v) W.small ::ₘ W.large ::ₘ Q)) :
    Nonempty (Placement H K a b r red (numberedBins 0 S)) := by
  let e := Equiv.swap u v
  let J := vertices W.small ∩ vertices W.large
  have eqJ := swapped_inter W.small W.large u v ub vb
  have headSet : (S.map Prod.fst).toFinset = J.map e.toEmbedding := by
    have old : (W.E.blocks.map Prod.fst).toFinset = J := W.E.heads_eq Finset.inter_subset_right
    rw [heads,←old]
    ext x
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.coe_toEmbedding]
    rfl
  obtain ⟨D,d⟩ := relabel_cycle_blocks W.D e
  obtain ⟨E,hE⟩ := reblock_cycle W.E S word headSet
  change J.map e.toEmbedding = _ at eqJ
  refine ⟨⟨_,_,Q,hd,(relabelCycle_length e _).trans W.lenSmall,W.lenLarge,len.trans W.lenPacking,
    eqJ ▸ D,eqJ ▸ E,W.labels.trans e,?_,?_,?_,by rw [transport_blocks,hE]⟩⟩
  · rw [transport_blocks,d,List.map_map]
    change W.D.blocks.map (e ∘ Prod.fst) = _
    rw [←List.map_map,W.smallHeads,List.map_map]
    rfl
  · rw [transport_blocks,hE,heads,W.largeHeads,List.map_map]; rfl
  · rw [transport_blocks,d]; exact (numbered_relabel e 0 W.D.blocks).trans W.smallBins

private theorem marked (q : Fin n × List (Fin n)) (mem : q ∈ W.E.blocks) :
    (q.1 ∈ W.small.walk.support ∧ q.1 ∈ vertices W.large) ∧
      ∀ v ∈ q.2, v ∉ W.small.walk.support ∧ v ∈ vertices W.large := by
  have h := W.E.valid q mem
  have m := Finset.mem_inter.mp h.1
  refine ⟨⟨(support_set ..).mp m.1,m.2⟩,?_⟩
  intro v hv
  have vb := (W.E.support_eq v).mp (show v ∈ blockWord W.E.blocks from
    List.mem_flatMap.mpr ⟨q,mem,by simp [hv]⟩)
  exact ⟨fun ha => (h.2 v hv) (Finset.mem_inter.mpr ⟨(support_set ..).mpr ha,vb⟩),vb⟩

private theorem two_at {α : Type*} (S : List α) (i : ℕ) (hi : i+1 < S.length) :
    ∃ X p q Y, S = X ++ p :: q :: Y ∧ X.length = i := by
  refine ⟨S.take i,S[i],S[i+1],S.drop (i+2),?_,by simp; omega⟩
  calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
       _ = _ := by rw [List.drop_eq_getElem_cons (show i < S.length by omega), List.drop_eq_getElem_cons hi]

theorem slide {i j : ℕ} {Z : Multiset ℕ} (W : Placement H K a b r red (i ::ₘ Z))
    (adj : i+1=j ∨ j+1=i) (hi : i < K.length) (hj : j < K.length) (lb : 4 ≤ b) :
    Realizes n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (Placement H K a b r red (j ::ₘ Z)) := by
  have lenB := W.lenLarge
  have size : W.E.blocks.length = K.length := by simpa using congrArg List.length W.largeHeads
  have cnt := numbered_count 0 W.E.blocks i (by omega)
  simp only [zero_add,W.largeBins,count_cons_self] at cnt
  have pos : 0 < W.E.blocks[i].2.length := by omega
  have finish (u v) (ub : u ∈ vertices W.large) (vb : v ∈ vertices W.large)
      (S : List (Fin n × List (Fin n))) (word : blockWord S = blockWord W.E.blocks)
      (heads : S.map Prod.fst = (W.E.blocks.map Prod.fst).map (Equiv.swap u v))
      (shift : i ::ₘ numberedBins 0 S = j ::ₘ numberedBins 0 W.E.blocks)
      (outcome : Realizes n ((W.small.length+1) ::ₘ (W.large.length-1) ::ₘ lengths W.packing) ∨
        ∃ Q, lengths Q = lengths W.packing ∧
          Decomposes (relabelCycle (Equiv.swap u v) W.small ::ₘ W.large ::ₘ Q)) :
      Realizes n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (Placement H K a b r red (j ::ₘ Z)) := by
    rcases outcome with done|⟨Q,len,hd⟩
    · exact Or.inl (by simpa [W.lenSmall,W.lenLarge,W.lenPacking] using done)
    rw [W.largeBins,cons_swap j i,cons_inj_right] at shift
    rw [←shift]
    exact Or.inr (W.refresh u v S ub vb word heads Q len hd)
  rcases adj with rfl|rfl
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,row,sx⟩ := two_at W.E.blocks i (by omega)
    have lpos : 0 < L.length := by
      simpa [row,←sx,List.getElem_append_right] using pos
    obtain ⟨v,L',eq⟩ := List.exists_cons_of_ne_nil (show L.reverse ≠ [] by simp; rintro rfl; simp at lpos)
    have leq : L = L'.reverse ++ [v] := by simpa using congrArg List.reverse eq
    subst L
    have hu := (W.marked (u,M) (by simp [row])).1
    have hv := (W.marked (p,L'.reverse ++ [v]) (by simp [row])).2 v (by simp)
    obtain ⟨word,heads,out⟩ := slide_before_cut W.packing W.small W.large W.full
      (by omega) W.E X Y p u v L'.reverse M row hu.1 hv.1
    apply finish u v hu.2 hv.2 _ word heads _ out
    simpa [zero_add,sx,row] using numbered_move 0 X Y p v u L'.reverse M
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,row,sx⟩ := two_at W.E.blocks j (by omega)
    have mpos : 0 < M.length := by simpa [row,←sx,List.getElem_append_right] using pos
    obtain ⟨v,M,rfl⟩ := List.exists_cons_of_ne_nil (show M ≠ [] by rintro rfl; simp at mpos)
    have hu := (W.marked (u,v::M) (by simp [row])).1
    have hv := (W.marked (u,v::M) (by simp [row])).2 v (by simp)
    obtain ⟨word,heads,out⟩ := slide_at_cut W.packing W.small W.large W.full
      (by omega) W.E X Y p u v L M row hu.1 hv.1
    apply finish u v hu.2 hv.2 _ word heads _ out
    simpa [zero_add,sx,row] using (numbered_move 0 X Y p u v L M).symm

end Placement
end OMA.AlspachSwitch


/- # Restoring each closing arc after exchanging the two spanning paths -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {s : ℕ}

def withClosing {D : Type*} [DecidableEq D] (T : Finset D) (side : Bool) : Finset (D ⊕ Bool) :=
  insert (.inr side) (T.map Function.Embedding.inl)

private theorem oppositeClosing {D : Type*} [Fintype D] [DecidableEq D] (T : Finset D) :
    Finset.univ \ withClosing T true = withClosing Tᶜ false := by
  ext i; cases i with
  | inl e => simp [withClosing]
  | inr b => cases b <;> simp [withClosing]

private theorem closingEnds {D V : Type*} [DecidableEq D] [DecidableEq V]
    (T : Finset D) (b : Bool) (l r : D ⊕ Bool → V) :
    arcEnds (withClosing T b) l r =
      {l (.inr b),r (.inr b)} + arcEnds T (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  simp [arcEnds,withClosing,Finset.sum_map]

private theorem closingConnected {V : Type*} [DecidableEq V]
    (x y : Fin s ⊕ Fin s → Option (Fin s)) (f : Option (Fin s) → V)
    (cl cr : Bool → Option (Fin s)) (T : Finset (Fin s ⊕ Fin s)) (b : Bool)
    (h : edgeConnected x y T) :
    let l := f ∘ Sum.elim x cl
    let r := f ∘ Sum.elim y cr
    ∃ e₀ ∈ withClosing T b, ∀ e ∈ withClosing T b,
      Relation.EqvGen (fun u v => ∃ i ∈ withClosing T b, l i = u ∧ r i = v) (l e₀) (l e) := by
  intro l r
  let rel := fun u v => ∃ i ∈ withClosing T b, l i = u ∧ r i = v
  have lift (a d) (path : Relation.EqvGen (fun u v => ∃ i ∈ T, x i = u ∧ y i = v) a d) :
      Relation.EqvGen rel (f a) (f d) := by
    induction path with
    | rel u v step =>
      obtain ⟨i,mem,rfl,rfl⟩ := step
      exact .rel _ _ ⟨.inl i,by simp [withClosing,mem],rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  refine ⟨.inr b,Finset.mem_insert_self ..,fun e _ => ?_⟩
  exact .trans _ _ _ (.symm _ _ (lift _ _ (h (cl b)))) (lift _ _ (h (Sum.elim x cl e)))

/-- The two exchanged paths can be read out in the actual packing after adding
their original closing arcs. The original blue endpoints, and the total of
both colors, determine the degree constraints for the exchanged colors. -/
theorem read_exchanged_paths {V : Type*} [Fintype V] [DecidableEq V]
    (x y : Fin s ⊕ Fin s → Option (Fin s)) (f : Option (Fin s) → V)
    (cl cr : Bool → Option (Fin s)) (T initial : Finset (Fin s ⊕ Fin s))
    (degree : endpointDegrees x y T = endpointDegrees x y initial)
    (conn : edgeConnected x y T) (other : edgeConnected x y Tᶜ)
    (L : (Fin s ⊕ Fin s) ⊕ Bool → List V) (J : Multiset V) (ndJ : J.Nodup)
    (P : Family V) :
    let l := f ∘ Sum.elim x cl
    let r := f ∘ Sum.elim y cr
    let U := withClosing T true
    arcEnds Finset.univ l r = (J+J)+(J+J) →
    arcEnds (withClosing initial true) l r = J+J →
    (arcInterior Finset.univ L).Nodup → Disjoint J (arcInterior Finset.univ L) →
    covered P + arcEdges Finset.univ l r L = allEdges V →
    ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
      (∑ e ∈ U, ((L e).length+1)) ::ₘ (∑ e ∈ withClosing Tᶜ false, ((L e).length+1)) ::ₘ
        P.map SimpleGraph.Cycle.length := by
  intro l r U total blue ndL priv full
  have newBlue : arcEnds U l r = J+J := by
    rw [←blue,closingEnds,closingEnds]
    exact congrArg (_ + ·) (arcEnds_exchange x y f T initial degree)
  have opp : Finset.univ \ U = withClosing Tᶜ false := oppositeClosing T
  rw [←opp]
  apply reassemble_two_colors Finset.univ U (Finset.subset_univ _) l r L J ndJ
    total newBlue ndL priv P full
  intro W h
  simp [opp] at h
  rcases h with rfl|rfl
  · exact closingConnected x y f cl cr T true conn
  · exact closingConnected x y f cl cr Tᶜ false other

end OMA.AlspachSwitch


/- # Length and degree formulas for two cyclic orders -/

namespace OMA.AlspachSwitch
open Multiset SimpleGraph

variable {s : ℕ}

abbrev ArcKey (s : ℕ) := (Fin s ⊕ Fin s) ⊕ Bool

def arcField {α : Type*} (A B : Fin (s+1) → α) : ArcKey s → α
  | .inl (.inl i) => A i.castSucc
  | .inl (.inr i) => B i.castSucc
  | .inr false => A (Fin.last s)
  | .inr true => B (Fin.last s)

theorem sum_arcField {α : Type*} [AddCommMonoid α] (A B : Fin (s+1) → α) :
    (∑ e, arcField A B e) = (∑ i, A i) + ∑ i, B i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
    Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc B]
  simp only [arcField]
  ac_rfl

private theorem sum_chosen (T : Finset (Fin s ⊕ Fin s)) (R B : Fin (s+1) → ℕ) :
    ∑ e ∈ withClosing T true, arcField R B e =
      (∑ i ∈ selectedBins T Sum.inl, R i) +
        ∑ i ∈ insert (Fin.last s) (selectedBins T Sum.inr), B i := by
  classical
  have missing : Fin.last s ∉ selectedBins T Sum.inr := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i e
  rw [Finset.sum_insert missing]
  have separate : (Sum.inr true : ArcKey s) ∉ T.map Function.Embedding.inl := by simp
  simp only [selectedBins,Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h),
    withClosing,Finset.sum_insert separate,Finset.sum_map,Function.Embedding.inl_apply,
    Finset.sum_filter]
  have split : (∑ e ∈ T, arcField R B (.inl e)) =
      (∑ i : Fin s, if Sum.inl i ∈ T then R i.castSucc else 0) +
       ∑ i : Fin s, if Sum.inr i ∈ T then B i.castSucc else 0 := by
    classical
    rw [←Finset.sum_filter,←Finset.sum_filter]
    have eq : T = (Finset.univ.filter (fun e : Fin s ⊕ Fin s => e ∈ T)) := by ext; simp
    conv_lhs => rw [eq,Finset.sum_filter,Fintype.sum_sum_type]
    simp [Finset.sum_filter,arcField]
  rw [split]
  change B _ + _ = _
  omega

theorem selected_private_count (T : Finset (Fin s ⊕ Fin s))
    (red blue : Multiset (Fin (s+1))) :
    ∑ e ∈ withClosing T true, arcField (fun i => red.count i) (fun i => blue.count i) e =
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
      (blue.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card := by
  rw [sum_chosen]
  have count (U : Finset (Fin (s+1))) (Z : Multiset (Fin (s+1))) :
      ∑ i ∈ U, Z.count i = (Z.filter (· ∈ U)).card := by
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons v Z ih =>
      by_cases h : v ∈ U <;> simp [count_cons,Finset.sum_add_distrib,ih,h]
  rw [count,count]

end OMA.AlspachSwitch


/- # Realizing the exchanged partition of two indexed cyclic orders -/

namespace OMA.AlspachSwitch
open SimpleGraph Multiset

variable {s : ℕ} {V : Type*} [DecidableEq V] [Fintype V]

private theorem field_map {α β : Type*} (f : α → β) (A B : Fin (s+1) → α) (e : ArcKey s) :
    f (arcField A B e) = arcField (f ∘ A) (f ∘ B) e := by
  rcases e with (i|i)|b
  · rfl
  · rfl
  · cases b <;> rfl

private theorem path_sum {α : Type*} [AddCommMonoid α] (B : Fin (s+1) → α) (A : Fin (s+1) → α) :
    ∑ e ∈ withClosing (Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))) true,
      arcField A B e = ∑ i, B i := by
  let T := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
  have sep : (Sum.inr true : ArcKey s) ∉ T.map Function.Embedding.inl := by simp
  change ∑ e ∈ withClosing T true, _ = _
  rw [withClosing,Finset.sum_insert sep,Finset.sum_map,Fin.sum_univ_castSucc B]
  unfold T
  rw [Finset.sum_map]
  simp [arcField,add_comm]

theorem realize_orders (A B : Fin (s+1) ≃ Option (Fin s)) (f : Option (Fin s) → V)
    (red blue : Multiset (Fin (s+1))) (R S : Fin (s+1) → List V)
    (sizeR : ∀ i, (R i).length = red.count i) (sizeS : ∀ i, (S i).length = blue.count i)
    (J : Multiset V) (ndJ : J.Nodup)
    (dA : (∑ i, ({f (A i),f (A (finRotate _ i))} : Multiset V)) = J+J)
    (dB : (∑ i, ({f (B i),f (B (finRotate _ i))} : Multiset V)) = J+J)
    (intND : ((∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V)).Nodup)
    (priv : Disjoint J ((∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V)))
    (P : Family V)
    (full : covered P + ((∑ i, route (f (A i)) (R i) (f (A (finRotate _ i)))) +
      ∑ i, route (f (B i)) (S i) (f (B (finRotate _ i)))) = allEdges V) :
    let x : Fin s ⊕ Fin s → Option (Fin s) := Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let y : Fin s ⊕ Fin s → Option (Fin s) := Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∀ T, endpointDegrees x y T = endpointDegrees x y initial →
      edgeConnected x y T → edgeConnected x y Tᶜ →
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
        (blue.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 →
      ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
        ((s+1)+red.card+1) ::ₘ ((s+1)+blue.card-1) ::ₘ P.map SimpleGraph.Cycle.length := by
  intro x y initial T degree conn other counts
  let cl := fun b : Bool => if b then B (Fin.last s) else A (Fin.last s)
  let cr := fun b : Bool => if b then B 0 else A 0
  let l := f ∘ Sum.elim x cl
  let r := f ∘ Sum.elim y cr
  let L := arcField R S
  let endsA := fun i => ({f (A i),f (A (finRotate _ i))} : Multiset V)
  let endsB := fun i => ({f (B i),f (B (finRotate _ i))} : Multiset V)
  have calcFields {α} (g : V → List V → V → α) (i : ArcKey s) :
      g (l i) (L i) (r i) = arcField (fun i => g (f (A i)) (R i) (f (A (finRotate _ i))))
        (fun i => g (f (B i)) (S i) (f (B (finRotate _ i)))) i := by
    rcases i with (i|i)|b
    · change _ = g _ _ (f (A (finRotate _ i.castSucc)))
      rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · change _ = g _ _ (f (B (finRotate _ i.castSucc)))
      rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · cases b <;> simp [l,r,x,y,cl,cr,L,arcField]
  have ends (i) : ({l i,r i} : Multiset V) = arcField endsA endsB i :=
    calcFields (fun a _ b => ({a,b} : Multiset V)) i
  have allEnds : arcEnds Finset.univ l r = (J+J)+(J+J) := by
    simp only [arcEnds,ends,sum_arcField,dA,dB,endsA,endsB]
  have original : arcEnds (withClosing initial true) l r = J+J := by
    simp only [arcEnds,ends,initial,path_sum]; exact dB
  have ints : arcInterior Finset.univ L = (∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V) := by
    simp only [arcInterior,L,field_map (fun q : List V => (q : Multiset V)),sum_arcField,Function.comp_def]
  have packed : covered P + arcEdges Finset.univ l r L = allEdges V := by
    simp only [arcEdges,calcFields route,sum_arcField]; exact full
  obtain ⟨C,hC,hLen⟩ := read_exchanged_paths x y f cl cr T initial degree conn other
    L J ndJ P allEnds original (ints ▸ intND) (ints ▸ priv) packed
  have ucard : (withClosing T true).card = s+1 := by
    have h := endpointDegrees_sum x y T
    rw [degree,endpointDegrees_sum] at h
    simp [initial] at h
    simp [withClosing,h]
  have size (i) : (L i).length = arcField (fun i => red.count i) (fun i => blue.count i) i := by
    rcases i with (i|i)|b
    · exact sizeR _
    · exact sizeS _
    · cases b
      · exact sizeR _
      · exact sizeS _
  have sumCount (Z : Multiset (Fin (s+1))) : (∑ i, Z.count i) = Z.card :=
    Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i)
  have first : (∑ e ∈ withClosing T true, ((L e).length+1)) = (s+1)+red.card+1 := by
    simp only [Finset.sum_add_distrib,size,selected_private_count,counts,Finset.sum_const,
      nsmul_eq_mul,mul_one,ucard,Nat.cast_id]
    omega
  have all : (∑ e, ((L e).length+1)) = (s+1+red.card)+(s+1+blue.card) := by
    simp only [Finset.sum_add_distrib,size,sum_arcField,Finset.sum_const,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,
      sumCount,ArcKey,Nat.cast_id]
    omega
  have opp : Finset.univ \ withClosing T true = withClosing Tᶜ false := by
    ext i; rcases i with i|b
    · simp [withClosing]
    · cases b <;> simp [withClosing]
  have tot := Finset.sum_sdiff (s₁ := withClosing T true) (s₂ := Finset.univ)
    (f := fun e => (L e).length+1) (Finset.subset_univ _)
  rw [opp,first,all] at tot
  refine ⟨C,hC,?_⟩
  rw [hLen,first,show (∑ e ∈ withClosing Tᶜ false, ((L e).length+1)) = (s+1)+blue.card-1 by omega]

end OMA.AlspachSwitch


/- # Indexed edges and private vertices of a marked cycle -/

namespace OMA.AlspachSwitch.CycleBlocks

open SimpleGraph Multiset OMA.AlspachTransfer

variable {n s : ℕ} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)

def row (h : D.blocks.length = s+1) (i : Fin (s+1)) : Fin n × List (Fin n) :=
  D.blocks.get (Fin.cast h.symm i)

theorem row_ofFn (h : D.blocks.length = s+1) : List.ofFn (D.row h) = D.blocks := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_ofFn]; rfl

theorem row_edges (h : D.blocks.length = s+1) :
    (C.edges : Multiset _) = ∑ i, route (D.row h i).1 (D.row h i).2
      (D.row h (finRotate (s+1) i)).1 := by
  rw [D.edges_by_block,← (finCongr h.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    have none : D.blocks[s+1]? = none := List.getElem?_eq_none (by omega)
    change (D.blocks[s+1]?).elim D.first Prod.fst = _
    rw [none]
    rfl
  | cast i =>
    rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change (D.blocks[i.val+1]?).elim D.first Prod.fst = _
    rw [List.getElem?_eq_getElem (by have := i.isLt; omega)]
    rfl

theorem row_private (h : D.blocks.length = s+1) :
    ∑ i : Fin (s+1), ((D.row h i).2 : Multiset (Fin n)) = (D.privateWord : Multiset (Fin n)) := by
  let inner := fun p : Fin n × List (Fin n) => (p.2 : Multiset (Fin n))
  have flat (S : List (Fin n × List (Fin n))) :
      (S.map inner).sum = (S.flatMap Prod.snd : Multiset (Fin n)) := by
    induction S with
    | nil => rfl
    | cons p S ih => simp [inner] at ih ⊢; rw [ih]; rfl
  calc _ = ((List.ofFn (D.row h)).map inner).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
       _ = _ := by rw [D.row_ofFn h,flat]; rfl

private theorem numbered_sum {V : Type*} (S : List (V × List V)) (k : ℕ) :
    numberedBins k S = ∑ i : Fin S.length, replicate (S.get i).2.length (k+i.val) := by
  induction S generalizing k with
  | nil => simp [numberedBins]
  | cons p S ih =>
    change _ = ∑ i : Fin (S.length+1), _
    rw [Fin.sum_univ_succ]
    simp only [numberedBins,ih,Fin.val_zero,add_zero,List.get_eq_getElem,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega

theorem numbered_from_bins (h : D.blocks.length = s+1) :
    numberedBins 0 D.blocks = (D.bins.map (Fin.cast h)).map Fin.val := by
  rw [numbered_sum,Multiset.map_map]
  simp only [bins,Multiset.map_bind,Multiset.map_replicate,zero_add,Function.comp_apply,Fin.val_cast]
  rfl

theorem row_degrees (h : D.blocks.length = s+1) (sub : J ⊆ vertices C) :
    (∑ i, ({(D.row h i).1,(D.row h (finRotate _ i)).1} : Multiset (Fin n))) = J.val+J.val := by
  let F := (finCongr h.symm).trans (D.order sub)
  have first : (∑ i, ({(D.row h i).1} : Multiset (Fin n))) = J.val := by
    change ∑ i, ({(F i).val} : Multiset (Fin n)) = J.val
    rw [F.sum_comp (fun j : J => ({j.val} : Multiset (Fin n))),Finset.sum_coe_sort]
    induction J using Finset.induction with
    | empty => simp
    | insert v J hv ih => simp [hv]
  have pair (i) : ({(D.row h i).1,(D.row h (finRotate _ i)).1} : Multiset (Fin n)) =
      {(D.row h i).1} + {(D.row h (finRotate _ i)).1} := (singleton_add ..).symm
  simp only [pair,Finset.sum_add_distrib,Equiv.sum_comp (finRotate (s+1)) (fun i => ({(D.row h i).1} : Multiset _)),first]

theorem row_lengths (h : D.blocks.length = s+1)
    (Z : Multiset (Fin (s+1))) (eq : numberedBins 0 D.blocks = Z.map Fin.val) (i : Fin (s+1)) :
    (D.row h i).2.length = Z.count i := by
  have c := numbered_count 0 D.blocks i.val (by have := i.isLt; omega)
  rw [eq,zero_add,count_map_eq_count' Fin.val Z Fin.val_injective] at c
  exact c.symm

end OMA.AlspachSwitch.CycleBlocks


/- # A unit length transfer for two cycles with arbitrary overlap -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture OMA.AlspachTransfer

private theorem mapped_head {n s : ℕ} {U V : KCycle n} {I J : Finset (Fin n)}
    (D : CycleBlocks U I) (E : CycleBlocks V J) (d : D.blocks.length = s+1)
    (e : E.blocks.length = s+1) (f : Equiv.Perm (Fin n))
    (h : E.blocks.map Prod.fst = (D.blocks.map Prod.fst).map f) (i : Fin (s+1)) :
    (E.row e i).1 = f (D.row d i).1 := by
  have eq := congrArg (fun l : List (Fin n) => l[i.val]?) h
  simpa [CycleBlocks.row,List.get_eq_getElem,
    List.getElem?_eq_getElem (show i.val < D.blocks.length by omega),
    List.getElem?_eq_getElem (show i.val < E.blocks.length by omega)] using eq

theorem equalise_cycles {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (gap : A.length+2 ≤ B.length)
    (hit : 2 ≤ (vertices A ∩ vertices B).card) :
    Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) := by
  classical
  obtain ⟨s,inst,D,E,d,e,label,ao,bo,da,eb,gap'⟩ := extract_two_orders A B hit gap
  let red := D.bins.map (Fin.cast d)
  let blue := E.bins.map (Fin.cast e)
  let H := D.blocks.map Prod.fst
  let K := E.blocks.map Prod.fst
  let R := fun Z : Multiset (Fin (s+1)) => Nonempty
    (Placement H K A.length B.length (lengths P) (red.map Fin.val) (Z.map Fin.val))
  have start : R blue := ⟨⟨A,B,P,hd,rfl,rfl,rfl,D,E,Equiv.refl _,by simp [H],by simp [K],
    D.numbered_from_bins d,E.numbered_from_bins e⟩⟩
  apply equalise_on_skeleton ao bo red blue gap' _ R start
  · intro i j Z adj hW
    obtain ⟨W⟩ : Nonempty (Placement H K A.length B.length (lengths P) (red.map Fin.val)
        (i.val ::ₘ Z.map Fin.val)) := by simpa [R] using hW
    have bound : 4 ≤ B.length := by have := A.isCycle.three_le_length; change 3 ≤ A.length at this; omega
    simpa [R] using W.slide adj (by simpa only [K,List.length_map,e] using i.isLt)
      (by simpa only [K,List.length_map,e] using j.isLt) bound
  · intro x y initial T degree conn other Z ⟨W⟩ target
    let J := vertices W.small ∩ vertices W.large
    have d' : W.D.blocks.length = s+1 := by simpa [H,d] using congrArg List.length W.smallHeads
    have e' : W.E.blocks.length = s+1 := by simpa [K,e] using congrArg List.length W.largeHeads
    let f := fun i => W.labels (label i).val
    have ah (i) : f (ao i) = (W.D.row d' i).1 := by
      rw [mapped_head D W.D d d' W.labels W.smallHeads]
      exact congrArg W.labels (by simpa [CycleBlocks.row] using da (Fin.cast d.symm i))
    have bh (i) : f (bo i) = (W.E.row e' i).1 := by
      rw [mapped_head E W.E e e' W.labels W.largeHeads]
      exact congrArg W.labels (by simpa [CycleBlocks.row] using eb (Fin.cast e.symm i))
    let rs := fun i => (W.D.row d' i).2
    let bs := fun i => (W.E.row e' i).2
    have ints : (∑ i, (rs i : Multiset (Fin n))) + ∑ i, (bs i : Multiset (Fin n)) =
        ((W.D.privateWord ++ W.E.privateWord : List _) : Multiset _) := by
      rw [W.D.row_private d',W.E.row_private e']; rfl
    have priv : Disjoint J.val ((∑ i, (rs i : Multiset (Fin n))) + ∑ i, (bs i : Multiset (Fin n))) := by
      rw [ints]
      apply Multiset.disjoint_left.mpr
      intro z hz mem
      rcases List.mem_append.mp (show z ∈ W.D.privateWord ++ W.E.privateWord from mem) with h|h
      · exact (W.D.private_vertex z h).2 hz
      · exact (W.E.private_vertex z h).2 hz
    have packed := (decomposes_iff_covered _).mp W.full
    obtain ⟨C,full,len⟩ := realize_orders ao bo f red Z rs bs
      (W.D.row_lengths d' red W.smallBins) (W.E.row_lengths e' Z W.largeBins)
      J.val J.nodup (by simpa only [ah] using W.D.row_degrees d' Finset.inter_subset_left)
      (by simpa only [bh] using W.E.row_degrees e' Finset.inter_subset_right)
      (ints ▸ both_private_nodup W.D W.E) priv W.packing (by
        simp only [ah,bh,rs,bs,←W.D.row_edges d',←W.E.row_edges e']
        simp only [covered,cons_bind] at packed ⊢; convert packed using 1; ac_rfl)
      T degree conn other target
    have a : A.length = (s+1)+red.card := by simpa [red,d] using D.length_bins
    have b : B.length = (s+1)+Z.card := by
      have count := congrArg Multiset.card W.largeBins
      have sum := W.E.length_bins
      have bl := W.lenLarge
      rw [W.E.numbered_from_bins e'] at count
      simp only [card_map] at count
      omega
    refine ⟨C,(decomposes_iff_covered _).mpr full,?_⟩
    rw [a,b,←W.lenPacking]; exact len

end OMA.AlspachSwitch


namespace OMA.AlspachTransfer
open SimpleGraph Multiset AlspachConjecture

theorem h2_of_join_only (join : ∀ n, Odd n → 15 ≤ n → ∀ r a b, 3 ≤ a → 3+a ≤ b →
    b < n → 3+a+b ≤ n+1 → Realizes n (3 ::ₘ a ::ₘ b ::ₘ r) →
    Realizes n ((3+a) ::ₘ b ::ₘ r)) : OMA.AlspachTransfer.OddTarget := by
  apply h2_of_long
  intro n ho hn
  exact ⟨OMA.AlspachSwitch.equalise_cycles,join n ho hn⟩

end OMA.AlspachTransfer

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H2_R1.H2 :=
  OMA.AlspachTransfer.h2_of_join_only
