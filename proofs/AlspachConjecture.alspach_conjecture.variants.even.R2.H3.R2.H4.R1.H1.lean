import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Ancestor lists with at most one Hamilton cycle. -/

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

def AlspachHolds (n : ℕ) : Prop :=
  ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = edgeBudget n → Realizes n a

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

def middleSum (n : ℕ) (a : Multiset ℕ) :=
  (a.filter (fun x => 6 ≤ x ∧ x < n)).sum

theorem sum_by_length {n : ℕ} (hn : 6 ≤ n) (a : Multiset ℕ)
    (hb : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a.sum = 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + middleSum n a + n*a.count n := by
  induction a using Multiset.induction_on with
  | empty => simp [middleSum]
  | cons x a ih =>
    have h := hb x (by simp)
    have hsum := ih (fun y hy => hb y (by simp [hy]))
    simp only [Multiset.sum_cons, middleSum, Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one,
      Nat.add_zero] <;> omega

theorem middleSum_le {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    {d : ℕ} (hd : ∀ x ∈ a, 6 ≤ x → x < n → x ≤ d) : middleSum n a ≤ d := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hm : x ∈ s := by simp [hx]
    obtain ⟨hm, hl, hu⟩ := Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu

end BHP
end

/- Thresholds -/
section
namespace BHP

private theorem tangent (n t : ℕ) : 2*t*n ≤ n*n + t*t := by
  have h : 2*(t:ℤ)*n ≤ (n:ℤ)*n + (t:ℤ)*t := by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h

private theorem odd_budget {n : ℕ} (h : Odd n) :
    2 * edgeBudget n + n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_pos (show Odd (2*k+1) from ⟨k, rfl⟩), Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k) = ((2*k+1)*k)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  ring

private theorem even_budget {n : ℕ} (hn : 1 ≤ n) (h : Even n) :
    2 * edgeBudget n + 2*n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_neg (show ¬ Odd (k+k) by grind), Nat.choose_two_right]
  rw [show (k+k)*(k+k-1) = (k*(k+k-1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have h1 : 1 ≤ k+k-1 := by omega
  have h2 : k ≤ k*(k+k-1) := by simpa using Nat.mul_le_mul_left k h1
  have h3 : k*(k+k-1) + k = k*(k+k) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have h4 : (k+k)*(k+k) = 2*(k*(k+k)) := by ring
  omega

private theorem middle_bounds {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5) := by
  refine ⟨middleSum_le ha (by intros; omega), ?_, ?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.five_gap h x
    omega

theorem zero_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-1)/2 ≤ a.count 3 ∨ (n+1)/2 ≤ a.count 4 ∨ (n-1)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have he := odd_budget ho
  have hk := (middle_bounds ha).1
  have ht := tangent n 15
  obtain ⟨k, hk'⟩ := ho
  omega

theorem zero_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-2)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ n-2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, _, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  obtain ⟨k, hk'⟩ := he
  omega

def Smallish (n fours fives : ℕ) : Prop :=
  (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ)) ∧
    3 ≤ fives ∧ (n = 24 → 2 ≤ fours)

theorem one_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3 ∨ (n-3)/2 ≤ a.count 4 ∨ (3*n-11)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := odd_budget ho
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 15
  have ht' := tangent n 21
  obtain ⟨k, hk'⟩ := ho
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 19
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

theorem one_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ 2*n-9 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  have ht' := tangent n 24
  have ht'' := tangent n 28
  obtain ⟨k, hk'⟩ := he
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 26 ∧ (n = 24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

end BHP
end

/- Predecessors -/
section
namespace BHP

theorem predecessor_budgets {n : ℕ} (hn : 3 ≤ n) :
    (Odd n →
      edgeBudget n = edgeBudget (n-1) + 3*((n-1)/2) ∧
      edgeBudget n = edgeBudget (n-2) + (2*n-3)) ∧
    (Even n →
      edgeBudget n = edgeBudget (n-1) + (n-2)/2 ∧
      edgeBudget n = edgeBudget (n-2) + 2*(n-2)) := by
  have h1 := Nat.choose_succ_succ (n-1) 1
  have h2 := Nat.choose_succ_succ (n-2) 1
  rw [show (n-1).succ = n by omega] at h1
  rw [show (n-2).succ = n-1 by omega] at h2
  simp only [show Nat.succ 1 = 2 by rfl, Nat.choose_one_right] at h1 h2
  have hl : (n-1) ≤ n.choose 2 := by omega
  have hx : (n-2) ≤ (n-1).choose 2 := by omega
  have h3 := Nat.choose_succ_succ (n-3) 1
  rw [show (n-3).succ = n-2 by omega] at h3
  simp only [show Nat.succ 1 = 2 by rfl, Nat.choose_one_right] at h3
  constructor
  · intro ho
    obtain ⟨k, hk⟩ := ho
    simp only [edgeBudget, if_pos (show Odd n from ⟨k, hk⟩),
      if_neg (show ¬ Odd (n-1) by rintro ⟨j,hj⟩; omega),
      if_pos (show Odd (n-2) from ⟨k-1, by omega⟩)]
    omega
  · intro he
    obtain ⟨k,hk⟩ := he
    simp only [edgeBudget, if_neg (show ¬ Odd n by rintro ⟨j,hj⟩; omega),
      if_pos (show Odd (n-1) from ⟨k-1, by omega⟩),
      if_neg (show ¬ Odd (n-2) by rintro ⟨j,hj⟩; omega)]
    omega

theorem split_copies {a : Multiset ℕ} {c t : ℕ} (h : t ≤ a.count c) :
    ∃ b, a = b + Multiset.replicate t c := by
  exact ⟨_, (tsub_add_cancel_of_le (Multiset.le_count_iff_replicate_le.mp h)).symm⟩

theorem prepare_predecessor {n p c t : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hcount : t ≤ a.count c) (hold : AlspachHolds p)
    (hu : ∀ x ∈ a, x ≤ p) (extra : Multiset ℕ)
    (hx : ∀ x ∈ extra, 3 ≤ x ∧ x ≤ p)
    (hs : edgeBudget n + extra.sum = edgeBudget p + t*c) :
    ∃ b, a = b + Multiset.replicate t c ∧ Realizes p (b + extra) := by
  obtain ⟨b, hb⟩ := split_copies hcount
  refine ⟨b, hb, hold _ ?_ ?_⟩
  · intro x h
    rcases Multiset.mem_add.mp h with h | h
    · have hm : x ∈ a := hb ▸ Multiset.mem_add.mpr (.inl h)
      exact ⟨(ha.bounds x hm).1, hu x hm⟩
    · exact hx x h
  · have h := ha.total
    rw [hb, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h
    rw [Multiset.sum_add]
    omega

theorem zero_bounds {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (∀ x ∈ a, x ≤ n-1) ∧
    (0 < a.count 4 → ∀ x ∈ a, x ≤ n-3) ∧
    (0 < a.count 5 → ∀ x ∈ a, x ≤ n-5) := by
  have h (x) (hx : x ∈ a) : x < n := by
    have := (ha.bounds x hx).2
    have := Multiset.count_pos.mpr hx
    by_contra! hn
    obtain rfl : x = n := by omega
    omega
  refine ⟨fun x hx => by have := h x hx; omega, ?_, ?_⟩
  · intro hc x hx
    have := ha.four_gap hc x
    have := h x hx
    have := Multiset.count_pos.mpr hx
    omega
  · intro hc x hx
    have := ha.five_gap hc x
    have := h x hx
    have := Multiset.count_pos.mpr hx
    omega

theorem odd_predecessor_3 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-1)/2) ≤ a.count 3) (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + Multiset.replicate ((n-1)/2) 3 ∧ Realizes (n-1) (b) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).1 hp).1
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := bu x hx; omega)
    0 (by simp) (by simp only [Multiset.sum_zero, Nat.add_zero]; omega)
  simpa using h

theorem odd_predecessor_4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n+1)/2) ≤ a.count 4) (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + Multiset.replicate ((n+1)/2) 4 ∧ Realizes (n-2) (b + ({5} : Multiset ℕ)) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).1 hp).2
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := b4 (by omega) x hx; omega)
    ({5} : Multiset ℕ) (by simp; omega) (by simp only [Multiset.sum_singleton]; omega)
  simpa using h

theorem odd_predecessor_5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-1)/2) ≤ a.count 5) (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + Multiset.replicate ((n-1)/2) 5 ∧ Realizes (n-1) (b + ({n-1} : Multiset ℕ)) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).1 hp).1
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := bu x hx; omega)
    ({n-1} : Multiset ℕ) (by simp; omega) (by simp only [Multiset.sum_singleton]; omega)
  simpa using h

theorem even_predecessor_3 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-2)/2) ≤ a.count 3) (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + Multiset.replicate ((n-2)/2) 3 ∧ Realizes (n-1) (b + ({n-2} : Multiset ℕ)) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).2 hp).1
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := bu x hx; omega)
    ({n-2} : Multiset ℕ) (by simp; omega) (by simp only [Multiset.sum_singleton]; omega)
  simpa using h

theorem even_predecessor_4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-2)/2) ≤ a.count 4) (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + Multiset.replicate ((n-2)/2) 4 ∧ Realizes (n-2) (b) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).2 hp).2
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := b4 (by omega) x hx; omega)
    0 (by simp) (by simp only [Multiset.sum_zero, Nat.add_zero]; omega)
  simpa using h

theorem even_predecessor_5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : (n-2) ≤ a.count 5) (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + Multiset.replicate (n-2) 5 ∧ Realizes (n-2) (b + (Multiset.replicate 3 (n-2))) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).2 hp).2
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := b5 (by omega) x hx; omega)
    (Multiset.replicate 3 (n-2)) (by intros x hx; have := Multiset.eq_of_mem_replicate hx; omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
  simpa using h

end BHP
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem coverage_add (C D : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (C+D) e = coverage C e + coverage D e := by
  classical simp [coverage]

theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Multiset (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet, d.map f = e then 1 else 0) := by
  classical
  rw [coverage, Multiset.filter_map, Multiset.card_map]
  split_ifs with he
  · obtain ⟨d, hd, rfl⟩ := he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges, liftCycle, Walk.edges_map, Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ liftCycle f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact he ⟨d, c.walk.edges_subset_edgeSet hd, rfl⟩

open Classical in
noncomputable def indexedFamily {ι : Type*} [Fintype ι] (f : ι → Cycle G) :
    Multiset (Cycle G) := Finset.univ.val.map f

open Classical in
theorem coverage_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) (e : Sym2 V) :
    coverage (indexedFamily f) e = (Finset.univ.filter (fun i => e ∈ (f i).edges)).card := by
  simp [coverage, indexedFamily, Multiset.filter_map, Finset.card]

theorem lengths_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) {k : ℕ}
    (h : ∀ i, (f i).length = k) :
    lengths (indexedFamily f) = Multiset.replicate (Fintype.card ι) k := by
  classical
  simp [lengths, indexedFamily, Multiset.map_map, h]

open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y, G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Multiset ℕ} {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = a := by
  classical
  let f : G →g H := ⟨r, fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective), ?_, (lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc, if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y), (hr _ _).mpr ?_, ?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x), r (r.symm y)) = _
      simp

end BHP
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

def pairMatching {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts := Set.univ
  Adj x y := (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2
  adj_sub := by intro x y h he; subst y; exact h.2 rfl
  edge_vert := by simp
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem pairMatching_perfect {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1, !(q x).2), ?_, ?_⟩
  · change (q x).1 = _ ∧ (q x).2 ≠ _
    simp
  · intro y hy
    change (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h : (q x).2 <;> cases h' : (q y).2 <;> simp_all)

theorem matching_coordinates {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q, I.Adj (e p) (e q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  let mate (u : Fin n) := (Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u) := (Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u := hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u := I.adj_sub (hm u)
  let R := {u : Fin n // u < mate u}
  let label : R × Bool → Fin n := fun (u,b) => if b then mate u else u
  have inject : Function.Injective label := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    have hu := u.property
    have hv := v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h, hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h, hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject : Function.Surjective label := by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩, false), rfl⟩
    · exact ⟨(⟨mate u, by rwa [hi]⟩, true), hi u⟩
  let e := Equiv.ofBijective label ⟨inject,surject⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j ∧ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b) := by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h' := hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha := @inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha), by
      have := congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl, h⟩
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    rw [hb, ← other]
    exact hm _

end BHP
end

/- OddTriangles -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private abbrev Old (k : ℕ) := Fin k × Bool
private abbrev New (k : ℕ) := Option (Old k)

private def oldHom {m k : ℕ} (q : Fin m ≃ Old k) :
    (completeGraph (Fin m) \ (pairMatching q).spanningCoe) →g completeGraph (New k) where
  toFun x := some (q x)
  map_rel' := by
    intro x y h
    change some (q x) ≠ some (q y)
    exact fun hh => h.1 (q.injective (Option.some.inj hh))

private def fanVertex {k : ℕ} (i : Fin k) : Fin 3 → New k :=
  ![none, some (i,false), some (i,true)]

private theorem fanVertex_inj {k : ℕ} (i : Fin k) : Function.Injective (fanVertex i) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [fanVertex]

private def fanHom {k : ℕ} (i : Fin k) : completeGraph (Fin 3) →g completeGraph (New k) where
  toFun := fanVertex i
  map_rel' h := (fanVertex_inj i).ne h

private def fanCycle {k : ℕ} (i : Fin k) : Cycle (completeGraph (New k)) :=
  liftCycle (fanHom i) (fanVertex_inj i) triangle

private theorem fan_edges {k : ℕ} (i : Fin k) : (fanCycle i).edges =
    [s(none,some (i,false)), s(some (i,false),some (i,true)), s(some (i,true),none)] := rfl

private theorem oldImage {m k : ℕ} (q : Fin m ≃ Old k) (x y : New k) :
    (∃ d ∈ (completeGraph (Fin m) \ (pairMatching q).spanningCoe).edgeSet,
      d.map (oldHom q) = s(x,y)) ↔
    ∃ p r : Old k, x = some p ∧ y = some r ∧ p.1 ≠ r.1 := by
  constructor
  · rintro ⟨d, hd, hm⟩
    induction d using Sym2.ind with
    | h u v =>
      change u ≠ v ∧ ¬ ((q u).1 = (q v).1 ∧ (q u).2 ≠ (q v).2) at hd
      change s(some (q u), some (q v)) = s(x,y) at hm
      have hne : (q u).1 ≠ (q v).1 := by
        intro h
        exact hd.2 ⟨h, fun h' => hd.1 (q.injective (Prod.ext h h'))⟩
      rcases Sym2.eq_iff.mp hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨_,_,rfl,rfl,hne⟩
      · exact ⟨_,_,rfl,rfl,hne.symm⟩
  · rintro ⟨p,r,rfl,rfl,hpr⟩
    refine ⟨s(q.symm p, q.symm r), ?_, ?_⟩
    · change q.symm p ≠ q.symm r ∧
        ¬ ((q (q.symm p)).1 = (q (q.symm r)).1 ∧ _)
      simpa using And.intro (show p ≠ r from fun h => hpr (congrArg Prod.fst h))
        (show ¬ (p.1 = r.1 ∧ p.2 ≠ r.2) from fun h => hpr h.1)
    · change s(some (q (q.symm p)), some (q (q.symm r))) = _
      simp

private theorem triangle_extension {m k : ℕ} (q : Fin m ≃ Old k)
    {C : Multiset (Cycle (completeGraph (Fin m) \ (pairMatching q).spanningCoe))}
    (hC : open Classical in IsCycleDecomposition _ C) :
    ∃ D : Multiset (Cycle (completeGraph (New k))), IsCycleDecomposition _ D ∧
      lengths D = lengths C + Multiset.replicate k 3 := by
  classical
  let f := oldHom q
  have hf : Function.Injective f := fun _ _ h => q.injective (Option.some.inj h)
  refine ⟨C.map (liftCycle f hf) + indexedFamily fanCycle, ?_, ?_⟩
  · apply (decomposition_iff_coverage _).mpr
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      have huv : u ≠ v := mem_edgeFinset.mp he
      change coverage (C.map (liftCycle f hf) + indexedFamily fanCycle) s(u,v) = 1
      rw [coverage_add, coverage_lift f hf hC, coverage_indexed]
      simp only [f, oldImage, fan_edges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
      cases u with
      | none =>
        cases v with
        | none => exact (huv rfl).elim
        | some v =>
          obtain ⟨j,b⟩ := v
          cases b <;> simp [Finset.filter_eq]
      | some u =>
        obtain ⟨i,b⟩ := u
        cases v with
        | none => cases b <;> simp [Finset.filter_eq]
        | some v =>
          obtain ⟨j,c⟩ := v
          by_cases hij : i = j
          · subst j
            cases b <;> cases c <;> simp_all [Finset.filter_eq]
          · cases b <;> cases c <;> simp_all [Ne.symm hij]
  · rw [show lengths (C.map (liftCycle f hf) + indexedFamily (@fanCycle k)) =
        lengths (C.map (liftCycle f hf)) + lengths (indexedFamily (@fanCycle k))
        from Multiset.map_add .., lengths_lift, lengths_indexed _ (k := 3) (fun _ => rfl)]
    simp

theorem odd_triangle_extension {n : ℕ} (ho : Odd n) (b : Multiset ℕ)
    (hb : Realizes (n-1) b) : Realizes n (b + Multiset.replicate ((n-1)/2) 3) := by
  classical
  obtain ⟨k, hk⟩ := ho
  have hm : Even (n-1) := ⟨k, by omega⟩
  let q : Fin (n-1) ≃ Old k := Fintype.equivOfCardEq (by simp [Old]; omega)
  obtain ⟨C,hC,hlen⟩ := hb.2 hm (pairMatching q) (pairMatching_perfect q)
  obtain ⟨D,hD,hlenD⟩ := triangle_extension q hC
  let r : New k ≃ Fin n := Fintype.equivOfCardEq (by simp [New, Old]; omega)
  let f : completeGraph (New k) →g completeGraph (Fin n) :=
    ⟨r, fun h => r.injective.ne h⟩
  refine ⟨fun _ => ⟨D.map (liftCycle f r.injective), ?_, ?_⟩, ?_⟩
  · apply (decomposition_iff_coverage _).mpr
    intro e he
    rw [coverage_lift f r.injective hD, if_pos]
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := mem_edgeFinset.mp he
      refine ⟨s(r.symm x,r.symm y), r.symm.injective.ne hxy, ?_⟩
      change s(r (r.symm x), r (r.symm y)) = _
      simp
  · rw [lengths_lift, hlenD, hlen, show (n-1)/2 = k by omega]
  · rintro ⟨j,hj⟩
    omega

end BHP
end

/- EvenSquares -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def parts (ι : Type*) : SimpleGraph (ι × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def oldPart {k : ℕ} : parts (Fin k) →g parts (Option (Fin k)) where
  toFun p := (some p.1,p.2)
  map_rel' h := fun he => h (Option.some.inj he)

private theorem oldPart_inj {k : ℕ} : Function.Injective (@oldPart k) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  change (some i,b) = (some j,c) at h
  simpa using h

private def square : Cycle (cycleGraph 4) where
  base := 0
  walk := Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
    (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
      (Walk.cons (by decide : (cycleGraph 4).Adj 2 3)
        (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) Walk.nil)))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

private def squareVertex {k : ℕ} (i : Fin k) : Fin 4 → Option (Fin k) × Bool :=
  ![(none,false),(some i,false),(none,true),(some i,true)]

private theorem squareVertex_inj {k : ℕ} (i : Fin k) : Function.Injective (squareVertex i) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [squareVertex]

private def squareHom {k : ℕ} (i : Fin k) : cycleGraph 4 →g parts (Option (Fin k)) where
  toFun := squareVertex i
  map_rel' := by
    intro x y h
    have alt : ∀ x y : Fin 4, (cycleGraph 4).Adj x y → x.val%2 ≠ y.val%2 := by decide
    have hh := alt x y h
    fin_cases x <;> fin_cases y <;> simp_all [squareVertex,parts]

private def crossSquare {k : ℕ} (i : Fin k) : Cycle (parts (Option (Fin k))) :=
  liftCycle (squareHom i) (squareVertex_inj i) square

private theorem square_edges {k : ℕ} (i : Fin k) : (crossSquare i).edges =
    [s((none,false),(some i,false)), s((some i,false),(none,true)),
     s((none,true),(some i,true)), s((some i,true),(none,false))] := rfl

private theorem part_image {k : ℕ} (u v : Option (Fin k) × Bool) :
    (∃ d ∈ (parts (Fin k)).edgeSet, d.map oldPart = s(u,v)) ↔
    ∃ i j : Fin k, u.1 = some i ∧ v.1 = some j ∧ i ≠ j := by
  obtain ⟨u,b⟩ := u
  obtain ⟨v,c⟩ := v
  constructor
  · rintro ⟨d, hd,hm⟩
    induction d using Sym2.ind with
    | h p q =>
      change s((some p.1,p.2),(some q.1,q.2)) = s((u,b),(v,c)) at hm
      change p.1 ≠ q.1 at hd
      simp only [Sym2.eq_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ | ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
      · exact ⟨_,_,rfl,rfl,hd⟩
      · exact ⟨_,_,rfl,rfl,hd.symm⟩
  · rintro ⟨i,j,hu,hv,hij⟩
    exact ⟨s((i,b),(j,c)),hij,by cases hu; cases hv; rfl⟩

private theorem add_pair {k : ℕ} {C : Multiset (Cycle (parts (Fin k)))}
    (hc : open Classical in IsCycleDecomposition _ C) :
    ∃ D : Multiset (Cycle (parts (Option (Fin k)))),
      (open Classical in IsCycleDecomposition _ D) ∧
      lengths D = lengths C + Multiset.replicate k 4 := by
  classical
  refine ⟨C.map (liftCycle oldPart oldPart_inj) + indexedFamily crossSquare, ?_, ?_⟩
  · apply (decomposition_iff_coverage _).mpr
    intro e
    induction e using Sym2.ind with
    | h p q =>
      rintro he
      have hpq : p.1 ≠ q.1 := mem_edgeFinset.mp he
      change coverage (C.map (liftCycle oldPart oldPart_inj) + indexedFamily crossSquare) s(p,q) = 1
      rw [coverage_add, coverage_lift oldPart oldPart_inj hc, coverage_indexed]
      simp only [part_image, square_edges, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      rcases p with ⟨_ | i,b⟩ <;> rcases q with ⟨_ | j,c⟩ <;>
        cases b <;> cases c <;> simp_all [Finset.filter_eq]
  · rw [show lengths (C.map (liftCycle oldPart oldPart_inj) + indexedFamily (@crossSquare k)) =
        lengths (C.map (liftCycle oldPart oldPart_inj)) + lengths (indexedFamily (@crossSquare k))
        from Multiset.map_add .., lengths_lift, lengths_indexed _ (k := 4) (fun _ => rfl)]
    simp

theorem even_square_extension {n : ℕ} (hn : 2 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-2) b) : Realizes n (b + Multiset.replicate ((n-2)/2) 4) := by
  classical
  obtain ⟨t,ht⟩ := he
  let k := (n-2)/2
  have hk : k*2 = n-2 := by dsimp [k]; omega
  let q : Fin (n-2) ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp [hk])
  obtain ⟨C,hC,hl⟩ := hb.2 ⟨k,by omega⟩ (pairMatching q) (pairMatching_perfect q)
  have ha (x y : Fin (n-2)) :
      (completeGraph (Fin (n-2)) \ (pairMatching q).spanningCoe).Adj x y ↔
      (parts (Fin k)).Adj (q x) (q y) := by
    change (x ≠ y ∧ ¬ ((q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2)) ↔ (q x).1 ≠ (q y).1
    constructor
    · rintro ⟨hd,hm⟩ h
      exact hm ⟨h,fun h' => hd (q.injective (Prod.ext h h'))⟩
    · exact fun h => ⟨fun eq => h (eq ▸ rfl),fun hp => h hp.1⟩
  obtain ⟨C',hc',hl'⟩ := transport_decomposition q ha hC hl
  obtain ⟨D,hd,hld⟩ := add_pair hc'
  refine ⟨?_, fun _ I hI => ?_⟩
  · rintro ⟨j,hj⟩
    omega
  · obtain ⟨r,hr⟩ := matching_coordinates I hI
    let s : Option (Fin k) ≃ Fin (n/2) := Fintype.equivOfCardEq (by simp; omega)
    let g := (s.prodCongr (Equiv.refl Bool)).trans r
    refine transport_decomposition g ?_ hd (hld.trans (by rw [hl']))
    rintro ⟨u,b⟩ ⟨v,c⟩
    change u ≠ v ↔ (g (u,b) ≠ g (v,c) ∧ ¬ I.Adj (r (s u,b)) (r (s v,c)))
    rw [hr, g.injective.ne_iff]
    simp only [s.injective.eq_iff]
    grind

end BHP
end

/- CycleRemoval -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V}

theorem extract_cycle {C : Multiset (Cycle G)} {a : Multiset ℕ} {k : ℕ}
    (hl : lengths C = a + {k}) :
    ∃ (c : Cycle G) (D : Multiset (Cycle G)), C = c ::ₘ D ∧ c.length = k ∧ lengths D = a := by
  have hm : k ∈ lengths C := by simp [hl]
  obtain ⟨c,hc,hk⟩ := Multiset.mem_map.mp hm
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem hc
  refine ⟨c,D,rfl,hk,add_left_cancel (a := ({k} : Multiset ℕ)) ?_⟩
  simpa only [lengths, Multiset.map_cons, hk, Multiset.singleton_add, add_comm a] using hl

open Classical in
theorem coverage_after_removal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : Cycle G} {D : Multiset (Cycle G)} (hc : IsCycleDecomposition G (c ::ₘ D))
    {e : Sym2 V} (he : e ∈ G.edgeSet) : coverage D e = if e ∈ c.edges then 0 else 1 := by
  classical
  have h := (decomposition_iff_coverage _).mp hc e (mem_edgeFinset.mpr he)
  by_cases hmem : e ∈ c.edges <;> simp only [coverage, Multiset.filter_cons, hmem, if_true, if_false, Multiset.card_add,
    Multiset.card_singleton, Multiset.card_zero] at h ⊢ <;> omega

def cyclicVertex (c : Cycle G) {m : ℕ} (hm : c.length = m) : Fin m ↪ V where
  toFun i := c.walk.getVert i
  inj' := by
    intro i j h
    apply Fin.ext
    have hl : c.walk.length = m := hm
    apply c.isCycle.getVert_injOn' _ _ h <;> simp only [Set.mem_ofPred_eq] <;> omega

private theorem cyclic_succ (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m)
    (i : Fin m) :
    cyclicVertex c hm (i + 1) = c.walk.getVert (i.val+1) := by
  change c.walk.getVert ((i + 1 : Fin m).val) = _
  have hl : c.walk.length = m := hm
  have h3 := c.isCycle.three_le_length
  have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  rw [Fin.val_add, hone]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = m := by omega
    rw [hi, Nat.mod_self, ← hl, Walk.getVert_zero, Walk.getVert_length]

theorem cyclic_edges (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ i : Fin m, s(cyclicVertex c hm i, cyclicVertex c hm (i+1)) = e := by
  induction e using Sym2.ind with
  | h u v =>
    change s(u,v) ∈ c.walk.edges ↔ _
    rw [Walk.mk_mem_edges_iff_exists]
    have hl : c.walk.length = m := hm
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,hl ▸ hj⟩,by rwa [cyclic_succ]⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hl ▸ i.isLt,by rwa [cyclic_succ] at hi⟩

theorem hamilton_orientation [Fintype V] (c : Cycle G) (hm : c.length = Fintype.card V) :
    ∃ σ : Equiv.Perm V, (∀ u, σ (σ u) ≠ u) ∧
      ∀ e, e ∈ c.edges ↔ ∃ u, s(u,σ u) = e := by
  classical
  let m := Fintype.card V
  have h3 : 3 ≤ m := by change 3 ≤ Fintype.card V; rw [← hm]; exact c.isCycle.three_le_length
  let : NeZero m := ⟨by omega⟩
  let f := cyclicVertex c (m := m) hm
  let q : Fin m ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,Fintype.card_fin m⟩)
  let σ := (q.symm.trans (finRotate m)).trans q
  have hs (i : Fin m) : σ (q i) = q (i+1) := by simp [σ,finRotate_apply]
  refine ⟨σ,?_,?_⟩
  · intro u
    obtain ⟨i,rfl⟩ := q.surjective u
    rw [hs,hs]
    intro he
    have hn : (1+1 : Fin m) = 0 := by
      have := q.injective he
      rwa [add_assoc, add_eq_left] at this
    have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
    have ht := congrArg Fin.val hn
    rw [Fin.val_add,hone,Nat.mod_eq_of_lt (show 1+1 < m by omega)] at ht
    exact (by decide : (2 : ℕ) ≠ 0) ht
  · intro e
    rw [cyclic_edges c hm]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨q i,by rwa [hs]⟩
    · rintro ⟨u,hu⟩
      obtain ⟨i,rfl⟩ := q.surjective u
      exact ⟨i,by rwa [hs] at hu⟩

end BHP
end

/- FiveCycleTrick -/
section
namespace BHP.FiveCycle
open SimpleGraph AlspachConjecture
variable {ι : Type*}
private abbrev V (ι : Type*) := ι × Bool
private abbrev W (ι : Type*) := Option (V ι)

def cone (σ : Equiv.Perm (V ι)) : SimpleGraph (W ι) where
  Adj p q := match p,q with
    | none, none => False
    | none, some _ | some _, none => True
    | some u, some v => u ≠ v ∧ (u.1 = v.1 ∨ σ u = v ∨ σ v = u)
  symm := ⟨by rintro (_|p) (_|q) h <;> first | trivial | exact ⟨h.1.symm, by grind⟩⟩
  loopless := ⟨by rintro (_|p) h; exact h; exact h.1 rfl⟩

private def vertices (σ : Equiv.Perm (V ι)) (i : ι) : Fin 5 → W ι :=
  ![none,some (σ (i,false)),some (i,false),some (i,true),some (σ (i,true))]

private theorem vertices_injective (σ : Equiv.Perm (V ι))
    (hd : ∀ u, (σ u).1 ≠ u.1) (i : ι) : Function.Injective (vertices σ i) := by
  have h0 := hd (i,false)
  have h1 := hd (i,true)
  have hdif : σ (i,false) ≠ σ (i,true) := σ.injective.ne (by simp)
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [vertices] <;> grind

private def pentagon (σ : Equiv.Perm (V ι)) (hd : ∀ u, (σ u).1 ≠ u.1) (i : ι) :
    Cycle (cone σ) := by
  let f := vertices σ i
  let G := (cone σ).comap f
  have hinj := vertices_injective σ hd i
  have diff (p : V ι) : σ p ≠ p := fun h => hd p (congrArg Prod.fst h)
  let c : Cycle G := {
    base := 0
    walk := Walk.cons (u := (0 : Fin 5)) (v := (1 : Fin 5)) (G := G) (by trivial : G.Adj 0 1)
      (Walk.cons (u := (1 : Fin 5)) (v := (2 : Fin 5)) (G := G) (⟨diff _, Or.inr (.inr rfl)⟩ : G.Adj 1 2)
        (Walk.cons (u := (2 : Fin 5)) (v := (3 : Fin 5)) (G := G) (⟨by simp, Or.inl rfl⟩ : G.Adj 2 3)
          (Walk.cons (u := (3 : Fin 5)) (v := (4 : Fin 5)) (G := G) (⟨(diff _).symm, Or.inr (.inl rfl)⟩ : G.Adj 3 4)
            (Walk.cons (u := (4 : Fin 5)) (v := (0 : Fin 5)) (G := G) (by trivial : G.Adj 4 0) Walk.nil))))
    isCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      refine ⟨?_,?_,?_⟩
      · change ([s(0,1),s(1,2),s(2,3),s(3,4),s(4,0)] : List (Sym2 (Fin 5))).Nodup
        decide
      · intro he
        cases he
      · change ([1,2,3,4,0] : List (Fin 5)).Nodup
        decide }
  exact liftCycle (⟨f, fun h => h⟩ : G →g cone σ) hinj c

private theorem edges_pentagon (σ : Equiv.Perm (V ι)) (hd : ∀ u, (σ u).1 ≠ u.1) (i : ι) :
    (pentagon σ hd i).edges =
      [s(none,some (σ (i,false))),s(some (σ (i,false)),some (i,false)),
       s(some (i,false),some (i,true)),s(some (i,true),some (σ (i,true))),
       s(some (σ (i,true)),none)] := rfl

private inductive Owned (σ : Equiv.Perm (V ι)) (i : ι) : Sym2 (W ι) → Prop where
  | spoke (b : Bool) : Owned σ i s(none,some (σ (i,b)))
  | arc (b : Bool) : Owned σ i s(some (i,b),some (σ (i,b)))
  | matching : Owned σ i s(some (i,false),some (i,true))

private theorem mem_iff_owned (σ : Equiv.Perm (V ι)) (hd : ∀ u, (σ u).1 ≠ u.1)
    (i : ι) (e : Sym2 (W ι)) : e ∈ (pentagon σ hd i).edges ↔ Owned σ i e := by
  rw [edges_pentagon]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact .spoke false
    · rw [Sym2.eq_swap]; exact .arc false
    · exact .matching
    · exact .arc true
    · rw [Sym2.eq_swap]; exact .spoke true
  · intro h
    cases h with
    | spoke b => cases b <;> simp
    | arc b => cases b <;> simp
    | matching => simp

private theorem unique_owner (σ : Equiv.Perm (V ι)) (_hd : ∀ u, (σ u).1 ≠ u.1)
    (h2 : ∀ u, σ (σ u) ≠ u) {i j : ι} {e : Sym2 (W ι)}
    (hi : Owned σ i e) (hj : Owned σ j e) : i = j := by
  generalize heq : e = e' at hj
  cases hi <;> cases hj <;> simp only [Sym2.eq_iff, Option.some.injEq, reduceCtorEq,
    and_false, false_and, or_false, Prod.mk.injEq] at heq <;>
    grind [σ.injective]

private theorem has_owner (σ : Equiv.Perm (V ι)) {e : Sym2 (W ι)} (he : e ∈ (cone σ).edgeSet) :
    ∃ i, Owned σ i e := by
  induction e using Sym2.ind with
  | h p q =>
    cases p with
    | none =>
      cases q with
      | none => exact he.elim
      | some q =>
        obtain ⟨⟨i,b⟩,rfl⟩ := σ.surjective q
        exact ⟨i,.spoke b⟩
    | some p =>
      cases q with
      | none =>
        obtain ⟨⟨i,b⟩,rfl⟩ := σ.surjective p
        rw [Sym2.eq_swap]
        exact ⟨i,.spoke b⟩
      | some q =>
        change p ≠ q ∧ (p.1 = q.1 ∨ σ p = q ∨ σ q = p) at he
        obtain ⟨hne,h|rfl|h⟩ := he
        · obtain ⟨i,b⟩ := p
          obtain ⟨j,c⟩ := q
          change i = j at h
          subst j
          cases b <;> cases c <;> first | contradiction | exact ⟨i,.matching⟩ |
            rw [Sym2.eq_swap]; exact ⟨i,.matching⟩
        · exact ⟨p.1,.arc p.2⟩
        · subst p
          rw [Sym2.eq_swap]
          exact ⟨q.1,.arc q.2⟩

open Classical in
theorem five_cycle_trick_of_orientation [Fintype ι] (σ : Equiv.Perm (V ι))
    (hd : ∀ u, (σ u).1 ≠ u.1) (h2 : ∀ u, σ (σ u) ≠ u) :
    ∃ C : Multiset (Cycle (cone σ)), IsCycleDecomposition _ C ∧
      lengths C = Multiset.replicate (Fintype.card ι) 5 := by
  classical
  refine ⟨indexedFamily (pentagon σ hd), ?_, lengths_indexed _ (fun _ => rfl)⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_indexed, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iff_owned]
  obtain ⟨i,hi⟩ := has_owner σ (mem_edgeFinset.mp he)
  exact ⟨i,hi,fun j hj => unique_owner σ hd h2 hj hi⟩

end BHP.FiveCycle
end

/- ConeExtension -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Option V)}

private def someHom (G : SimpleGraph V) : G →g completeGraph (Option V) where
  toFun := some
  map_rel' h := fun he => h.ne (Option.some.inj he)

private def topHom (H : SimpleGraph (Option V)) : H →g completeGraph (Option V) where
  toFun := id
  map_rel' h := h.ne

private theorem topImage (e : Sym2 (Option V)) :
    (∃ d ∈ H.edgeSet, d.map (topHom H) = e) ↔ e ∈ H.edgeSet := by
  change (∃ d ∈ H.edgeSet, d.map id = e) ↔ _
  simp

private theorem someImage (x y : Option V) :
    (∃ d ∈ G.edgeSet, d.map (someHom G) = s(x,y)) ↔
      ∃ p q, x = some p ∧ y = some q ∧ G.Adj p q := by
  constructor
  · rintro ⟨d,hd,he⟩
    induction d using Sym2.ind with
    | h u v =>
      change s(some u,some v) = s(x,y) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,_,rfl,rfl,hd⟩
      · exact ⟨_,_,rfl,rfl,G.adj_symm hd⟩
  · rintro ⟨u,v,rfl,rfl,huv⟩
    exact ⟨s(u,v),huv,rfl⟩

open Classical in
theorem replace_at_apex [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableRel H.Adj] {c : Cycle G} {D : Multiset (Cycle G)}
    (hD : IsCycleDecomposition G (c ::ₘ D))
    {B : Multiset (Cycle H)} (hB : IsCycleDecomposition H B)
    (spokes : ∀ p, H.Adj none (some p))
    (old : ∀ p q, H.Adj (some p) (some q) ↔
      (p ≠ q ∧ ¬ G.Adj p q) ∨ s(p,q) ∈ c.edges) :
    ∃ E : Multiset (Cycle (completeGraph (Option V))),
      IsCycleDecomposition _ E ∧ lengths E = lengths D + lengths B := by
  classical
  let f := someHom G
  let g := topHom H
  have hf : Function.Injective f := Option.some_injective V
  have hg : Function.Injective g := Function.injective_id
  refine ⟨D.map (liftCycle f hf) + B.map (liftCycle g hg), ?_, ?_⟩
  · apply (decomposition_iff_coverage _).mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hxy : x ≠ y := mem_edgeFinset.mp he
      rw [coverage_add,coverage_lift g hg hB]
      have total := coverage_lift f hf hD s(x,y)
      rw [Multiset.map_cons, coverage_cons] at total
      simp only [f,someImage] at total
      simp only [g,topImage]
      change _ + (if H.Adj x y then 1 else 0) = 1
      have e_mem : s(x,y) ∈ (liftCycle f hf c).edges ↔
          ∃ p q, x = some p ∧ y = some q ∧ s(p,q) ∈ c.edges := by
        change _ ∈ (c.walk.map f).edges ↔ _
        rw [Walk.edges_map, List.mem_map]
        constructor
        · rintro ⟨d,hd,heq⟩
          induction d using Sym2.ind with
          | h p q =>
            change s(some p,some q) = s(x,y) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact ⟨_,_,rfl,rfl,hd⟩
            · exact ⟨_,_,rfl,rfl,Sym2.eq_swap ▸ hd⟩
        · rintro ⟨p,q,rfl,rfl,hd⟩
          exact ⟨s(p,q),hd,rfl⟩
      simp only [f] at e_mem
      simp only [e_mem] at total
      cases x with
      | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some q => simpa [spokes] using total
      | some p =>
        cases y with
        | none => simpa [H.adj_symm (spokes p)] using total
        | some q =>
          have hne : p ≠ q := fun h => hxy (congrArg some h)
          by_cases hadj : G.Adj p q <;> by_cases hcy : s(p,q) ∈ c.edges <;>
            simp [old,hadj,hcy,hne] at total ⊢ <;> omega
  · exact (Multiset.map_add ..).trans (congrArg₂ (· + ·) (lengths_lift f hf D) (lengths_lift g hg B))

end BHP
end

/- OddPentagons -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def outsidePairs (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem odd_pentagon_extension {n : ℕ} (ho : Odd n) (b : Multiset ℕ)
    (hb : Realizes (n-1) (b + {n-1})) : Realizes n (b + Multiset.replicate ((n-1)/2) 5) := by
  classical
  obtain ⟨k,hk⟩ := ho
  let U := Fin k × Bool
  have hU : Fintype.card U = n-1 := by simp [U]; omega
  let q : Fin (n-1) ≃ U := Fintype.equivOfCardEq (by simp [hU])
  obtain ⟨C,hC,hl⟩ := hb.2 ⟨k,by omega⟩ (pairMatching q) (pairMatching_perfect q)
  have ha (x y : Fin (n-1)) :
      (completeGraph (Fin (n-1)) \ (pairMatching q).spanningCoe).Adj x y ↔
      (outsidePairs k).Adj (q x) (q y) := by
    change (x ≠ y ∧ ¬ ((q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2)) ↔ (q x).1 ≠ (q y).1
    constructor
    · rintro ⟨hd,hm⟩ h
      exact hm ⟨h,fun h' => hd (q.injective (Prod.ext h h'))⟩
    · exact fun h => ⟨fun eq => h (eq ▸ rfl),fun hp => h hp.1⟩
  obtain ⟨C',hC',hl'⟩ := transport_decomposition q ha hC hl
  obtain ⟨c,D,rfl,hcl,hD⟩ := extract_cycle hl'
  obtain ⟨σ,h2,hσ⟩ := hamilton_orientation c (hcl.trans hU.symm)
  have hd (p : U) : (σ p).1 ≠ p.1 := by
    have hm := (hσ s(p,σ p)).mpr ⟨p,rfl⟩
    have h : (outsidePairs k).Adj p (σ p) := c.walk.edges_subset_edgeSet hm
    exact h.symm
  obtain ⟨B,hB,hlB⟩ := FiveCycle.five_cycle_trick_of_orientation σ hd h2
  have hold (p r : U) : (FiveCycle.cone σ).Adj (some p) (some r) ↔
      (p ≠ r ∧ ¬ (outsidePairs k).Adj p r) ∨ s(p,r) ∈ c.edges := by
    rw [hσ]
    change (p ≠ r ∧ (p.1 = r.1 ∨ σ p = r ∨ σ r = p)) ↔
      (p ≠ r ∧ ¬ p.1 ≠ r.1) ∨ ∃ u, s(u,σ u) = s(p,r)
    simp only [Sym2.eq_iff, not_not]
    grind
  obtain ⟨E,hE,hlE⟩ := replace_at_apex hC' (change_decomposition_instances hB) (fun _ => trivial) hold
  let r : Option U ≃ Fin n := Fintype.equivOfCardEq (by simp [hU]; omega)
  refine ⟨fun _ => transport_decomposition r ?_ hE ?_, ?_⟩
  · intro x y
    exact r.injective.ne_iff.symm
  · simp only [hlE,hD,hlB,Fintype.card_fin,show (n-1)/2 = k by omega]
  · rintro ⟨j,hj⟩
    omega

end BHP
end

/- Certificates -/
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def walkTo (base : V) : (u : V) → List V → Option (G.Walk u base)
  | u, [] => if h : G.Adj u base then some (.cons h .nil) else none
  | u, v :: vs => if h : G.Adj u v then (walkTo base v vs).map (.cons h) else none

def readCycle : List V → Option (Cycle G)
  | [] => none
  | u :: vs => do
    let w ← walkTo G u u vs
    if h : w.edges.Nodup ∧ 0 < w.length ∧ w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq => by simp [eq] at h,h.2.2⟩⟩
    else none

def family (rows : List (List V)) : Multiset (Cycle G) := ↑(rows.filterMap (readCycle G))

def Covers (C : Multiset (Cycle G)) : Prop :=
  ∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1

instance [Fintype V] (C : Multiset (Cycle G)) : Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1))

theorem decompose [Fintype V] {C : Multiset (Cycle G)} (hc : Covers G C) :
    IsCycleDecomposition G C := by
  intro e
  induction e using Sym2.ind with
  | h x y => exact fun he => hc x y (mem_edgeFinset.mp he)

end BHP.Certificate
end

/- Packing -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

theorem transfer_family (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, coverage D e = coverage C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer .. 
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem edge_of_positive_coverage {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem realize_packing [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < coverage C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := transfer_family C hs
  refine ⟨D,(decomposition_iff_coverage _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

end BHP
end

/- JoinPatch -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem extend_labels {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] (f : A ↪ V)
    (h : Fintype.card A + Fintype.card B = Fintype.card V) :
    ∃ q : A ⊕ B ≃ V, ∀ a, q (.inl a) = f a := by
  classical
  let r := Equiv.ofInjective f f.injective
  let s := Equiv.Set.sumCompl (Set.range f)
  have hc := Fintype.card_congr s
  have hr := Fintype.card_congr r
  rw [Fintype.card_sum] at hc
  let t : B ≃ ((Set.range f)ᶜ : Set V) := Fintype.equivOfCardEq (by omega)
  exact ⟨(r.sumCongr t).trans s,fun _ => rfl⟩

theorem image_edge_iff {A V : Type*} {G : SimpleGraph A} {H : SimpleGraph V}
    (f : G →g H) (x y : V) :
    (∃ e ∈ G.edgeSet, e.map f = s(x,y)) ↔ ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v := by
  constructor
  · rintro ⟨e,he,hf⟩
    induction e using Sym2.ind with
    | h u v =>
      change s(f u,f v) = s(x,y) at hf
      rcases Sym2.eq_iff.mp hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,v,rfl,rfl,he⟩
      · exact ⟨v,u,rfl,rfl,G.adj_symm he⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    exact ⟨s(u,v),h,rfl⟩

def withoutCycle {V : Type*} {G : SimpleGraph V} (c : Cycle G) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x,y) ∉ c.edges
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1,Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

open Classical in
theorem remove_cycle_decomposition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : Cycle G} {D : Multiset (Cycle G)}
    (hc : IsCycleDecomposition G (c ::ₘ D)) :
    ∃ E : Multiset (Cycle (withoutCycle c)), IsCycleDecomposition _ E ∧ lengths E = lengths D := by
  classical
  apply realize_packing D
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_edgeSet]
    have had : (withoutCycle c).Adj x y ↔ G.Adj x y ∧ s(x,y) ∉ c.edges := Iff.rfl
    simp only [had]
    by_cases ha : G.Adj x y
    · have h := coverage_after_removal hc (show s(x,y) ∈ G.edgeSet from ha)
      by_cases hcy : s(x,y) ∈ c.edges <;> simp_all
    · have hz : coverage D s(x,y) = 0 := by
        by_contra! h
        exact ha (edge_of_positive_coverage (C := D) (e := s(x,y)) (by omega))
      simp [hz,ha]

end BHP
end

/- SquarePatch -/
section
namespace BHP.SquarePatch
open SimpleGraph AlspachConjecture

abbrev Core := Fin 5 ⊕ Bool

def coreRel : Core → Core → Prop
  | .inl i, .inl j => ∃ a : Fin 5, s(a,a+1) = s(i,j)
  | .inr b, .inr c => b ≠ c
  | _, _ => True

instance : DecidableRel coreRel := by
  rintro (_|_) (_|_) <;> unfold coreRel <;> infer_instance

def core : SimpleGraph Core where
  Adj := coreRel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel core.Adj := inferInstanceAs (DecidableRel coreRel)

private def rows : List (List Core) :=
  [[.inr true,.inr false,.inl 1,.inl 0],[.inr false,.inl 3,.inl 4,.inl 0],
   [.inr true,.inl 3,.inl 2,.inl 1],[.inr false,.inl 2,.inr true,.inl 4]]

theorem core_decomposition : ∃ C : Multiset (Cycle core), IsCycleDecomposition core C ∧
    lengths C = Multiset.replicate 4 4 :=
  ⟨Certificate.family core rows, Certificate.decompose core (by decide), by decide⟩

abbrev W (k : ℕ) := (Fin 5 ⊕ Fin k × Bool) ⊕ Bool

def coreMap {k : ℕ} : Core → W k
  | .inl i => .inl (.inl i)
  | .inr b => .inr b

private theorem coreMap_injective {k : ℕ} : Function.Injective (@coreMap k) := by
  rintro (i|b) (j|c) h <;> simp_all [coreMap]

def coreHom {k : ℕ} : core →g completeGraph (W k) :=
  ⟨coreMap,fun h => coreMap_injective.ne h.ne⟩

theorem core_inj {k : ℕ} : Function.Injective (@coreHom k) := coreMap_injective

def squareMap {k : ℕ} (i : Fin k) : Fin 4 → W k :=
  ![.inr false,.inl (.inr (i,false)),.inr true,.inl (.inr (i,true))]

private theorem square_inj {k : ℕ} (i : Fin k) : Function.Injective (squareMap i) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [squareMap]

private def hom {k : ℕ} (i : Fin k) : completeGraph (Fin 4) →g completeGraph (W k) :=
  ⟨squareMap i, fun h => (square_inj i).ne h⟩

private def square : Cycle (completeGraph (Fin 4)) where
  base := 0
  walk := Walk.cons (by decide : (completeGraph (Fin 4)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 2 3)
        (Walk.cons (by decide : (completeGraph (Fin 4)).Adj 3 0) Walk.nil)))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

def outerSquare {k : ℕ} (i : Fin k) : Cycle (completeGraph (W k)) :=
  liftCycle (hom i) (square_inj i) square

theorem outer_edges {k : ℕ} (i : Fin k) : (outerSquare i).edges =
    [s(.inr false,.inl (.inr (i,false))),s(.inl (.inr (i,false)),.inr true),
     s(.inr true,.inl (.inr (i,true))),s(.inl (.inr (i,true)),.inr false)] := rfl

end BHP.SquarePatch
end

/- OddSquares -/
section
namespace BHP
open SimpleGraph AlspachConjecture SquarePatch

private def old_inl {k : ℕ} (G : SimpleGraph (Fin 5 ⊕ Fin k × Bool)) :
    G →g completeGraph (W k) := ⟨Sum.inl,fun h => Sum.inl_injective.ne h.ne⟩

set_option maxHeartbeats 1200000 in
private theorem assemble_squares {k : ℕ} {G : SimpleGraph (Fin 5 ⊕ Fin k × Bool)}
    [DecidableRel G.Adj] {D : Multiset (Cycle G)} (hD : IsCycleDecomposition G D)
    (ha : ∀ p q, G.Adj p q ↔ p ≠ q ∧
      ¬ ∃ i : Fin 5, s(Sum.inl i, Sum.inl (i+1)) = s(p,q)) :
    ∃ C : Multiset (Cycle (completeGraph (W k))), IsCycleDecomposition _ C ∧
      lengths C = lengths D + Multiset.replicate (4+k) 4 := by
  classical
  obtain ⟨B,hB,hL⟩ := core_decomposition
  let f := old_inl G
  have hf : Function.Injective f := Sum.inl_injective
  refine ⟨D.map (liftCycle f hf) + B.map (liftCycle coreHom core_inj) +
    indexedFamily outerSquare, ?_, ?_⟩
  · apply (decomposition_iff_coverage _).mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hne : x ≠ y := mem_edgeFinset.mp he
      rw [coverage_add,coverage_add,coverage_lift f hf hD,coverage_lift coreHom core_inj hB,
        coverage_indexed]
      simp only [image_edge_iff,ha,outer_edges,List.mem_cons,List.not_mem_nil,or_false]
      have hbase (p) : f p = Sum.inl p := rfl
      have hcore (p) : (@coreHom k) p = coreMap p := rfl
      simp only [hbase,hcore]
      clear hD hB he hL ha hbase hcore
      rcases x with (i|⟨i,(_|_)⟩)|(_|_) <;> rcases y with (j|⟨j,(_|_)⟩)|(_|_)
      all_goals simp [coreMap,core,coreRel,Sum.exists,Finset.filter_eq] at *
      all_goals first | assumption | split_ifs <;> grind
  · have addL (P Q : Multiset (Cycle (completeGraph (W k)))) :
          lengths (P+Q) = lengths P + lengths Q := Multiset.map_add ..
    rw [addL,addL,lengths_lift,lengths_lift,hL,lengths_indexed _ (k := 4) (fun _ => rfl),
      Fintype.card_fin, Multiset.replicate_add, add_assoc]

theorem odd_square_extension {n : ℕ} (hn : 15 ≤ n) (ho : Odd n) (b : Multiset ℕ)
    (hb : Realizes (n-2) (b + {5})) : Realizes n (b + Multiset.replicate ((n+1)/2) 4) := by
  classical
  obtain ⟨j,hj⟩ := ho
  obtain ⟨C,hC,hl⟩ := hb.1 ⟨j-1,by omega⟩
  obtain ⟨c,D,rfl,h5,hD⟩ := extract_cycle hl
  obtain ⟨E,hE,hLE⟩ := remove_cycle_decomposition hC
  let k := (n-7)/2
  obtain ⟨q,hq⟩ := extend_labels (B := Fin k × Bool) (cyclicVertex c h5)
    (by simp [k]; omega)
  let G := (withoutCycle c).comap q
  have hadj (u v : Fin (n-2)) : (withoutCycle c).Adj u v ↔ G.Adj (q.symm u) (q.symm v) := by
    change _ ↔ (withoutCycle c).Adj (q (q.symm u)) (q (q.symm v))
    simp
  obtain ⟨D',hd',hl'⟩ := transport_decomposition q.symm hadj hE (hLE.trans hD)
  have ha (u v) : G.Adj u v ↔ u ≠ v ∧
      ¬ ∃ i : Fin 5, s(Sum.inl i, Sum.inl (i+1)) = s(u,v) := by
    change (q u ≠ q v ∧ s(q u,q v) ∉ c.edges) ↔ _
    rw [q.injective.ne_iff,cyclic_edges c h5]
    apply and_congr_right
    intro _
    apply not_congr
    apply exists_congr
    intro i
    rw [← hq, ← hq]
    exact (Sym2.map.injective q.injective).eq_iff (a := s(Sum.inl i,Sum.inl (i+1))) (b := s(u,v))
  obtain ⟨B,hB,hL⟩ := assemble_squares hd' ha
  let r : W k ≃ Fin n := Fintype.equivOfCardEq (by simp [W,k]; omega)
  refine ⟨fun _ => transport_decomposition r (fun _ _ => r.injective.ne_iff.symm) hB ?_, ?_⟩
  · rw [hL,hl',show 4+k = (n+1)/2 by dsimp [k]; omega]
  · rintro ⟨t,ht⟩
    omega

end BHP
end

/- AlternatingPairs -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def pairIndex (k : ℕ) : Fin k × Bool ≃ Fin (2*k) where
  toFun p := ⟨2*p.1.val+p.2.toNat,by rcases p with ⟨i,b⟩; cases b <;> simp; omega⟩
  invFun x := (⟨x.val/2,by omega⟩, decide (x.val%2 = 1))
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> simp; omega
    · cases b <;> simp
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val%2 = 1 <;> simp [h] <;> omega

def pairEdge {ι V : Type*} (f : ι × Bool → V) (i : ι) : Sym2 V := s(f (i,false), f (i,true))

private theorem pair_succ {k : ℕ} [NeZero (2*k)] (i : Fin k) :
    pairIndex k (i,false) + 1 = pairIndex k (i,true) := by
  apply Fin.ext
  have hpos := i.isLt
  have ho : (1 : Fin (2*k)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*k by omega)
  rw [Fin.val_add,ho]
  change (2*i.val+0+1) % (2*k) = 2*i.val+1
  rw [Nat.mod_eq_of_lt (by omega)]

theorem alternating_pairs {V : Type*} {G : SimpleGraph V} (c : Cycle G) {k : ℕ}
    (hl : c.length = 2*k) :
    ∃ f g : Fin k × Bool ↪ V, Set.range f = Set.range g ∧
      (∀ e, e ∈ c.edges ↔ (∃ i, pairEdge f i = e) ∨ (∃ i, pairEdge g i = e)) ∧
      (∀ i j, pairEdge f i ≠ pairEdge g j) := by
  classical
  have hlen : c.walk.length = 2*k := hl
  have hc := c.isCycle.three_le_length
  let : NeZero (2*k) := ⟨by omega⟩
  let v := cyclicVertex c hl
  let a := pairIndex k
  let b := a.trans (finRotate (2*k))
  let f := a.toEmbedding.trans v
  let g := b.toEmbedding.trans v
  have h0 (i : Fin k) : a (i,false)+1 = a (i,true) := pair_succ i
  have hg (i : Fin k) (z : Bool) : g (i,z) = v (a (i,z)+1) := by
    change v ((finRotate (2*k)) _) = _
    rw [finRotate_apply]
  refine ⟨f,g,?_,?_,?_⟩
  · change Set.range (v ∘ a) = Set.range (v ∘ b)
    rw [Set.range_comp,Set.range_comp,a.surjective.range_eq,b.surjective.range_eq]
  · intro e
    rw [cyclic_edges c hl]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨⟨j,z⟩,rfl⟩ := a.surjective i
      cases z
      · exact Or.inl ⟨j,by rw [h0] at hi; exact hi⟩
      · apply Or.inr
        refine ⟨j,?_⟩
        rwa [pairEdge,hg,hg,h0]
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨a (i,false),by rw [h0]; rfl⟩
      · exact ⟨a (i,true),by rw [pairEdge,hg,hg,h0]⟩
  · intro i j h
    rw [pairEdge,pairEdge,hg,hg,h0,Sym2.eq_iff] at h
    change (v (a (i,false)) = v (a (j,true)) ∧ _) ∨
      (v (a (i,false)) = v (a (j,true)+1) ∧ v (a (i,true)) = v (a (j,true))) at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · have hz := a.injective (v.injective h)
      exact Bool.false_ne_true (congrArg Prod.snd hz)
    · obtain rfl : i = j := congrArg Prod.fst (a.injective (v.injective h'))
      have hz := v.injective h
      rw [← h0] at hz
      have he : (1+1 : Fin (2*k)) = 0 := by
        rw [add_assoc,eq_comm,add_eq_left] at hz
        exact hz
      have ho : (1 : Fin (2*k)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*k by omega)
      have ht := congrArg Fin.val he
      rw [Fin.val_add,ho,Nat.mod_eq_of_lt (show 1+1 < 2*k by omega)] at ht
      exact (by decide : (2 : ℕ) ≠ 0) ht

end BHP
end

/- MatchingFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def matchingCone (ι : Type*) : SimpleGraph (Option (ι × Bool)) where
  Adj u v := match u,v with
    | none,none => False
    | some p,some q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _,_ => True
  symm := ⟨by rintro (_|p) (_|q) h <;> first | trivial | exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by rintro (_|p) h; exact h; exact h.2 rfl⟩

private def triangleAt {ι : Type*} (i : ι) : Cycle (matchingCone ι) where
  base := none
  walk := Walk.cons (G := matchingCone ι) (v := some (i,false)) trivial
    (Walk.cons (G := matchingCone ι) (v := some (i,true)) ⟨rfl,Bool.false_ne_true⟩
      (Walk.cons (G := matchingCone ι) (v := none) trivial Walk.nil))
  isCycle := by
    rw [Walk.isCycle_def,Walk.isTrail_def]
    refine ⟨?_,(fun h => by cases h),?_⟩
    · change ([s(none,some (i,false)),s(some (i,false),some (i,true)),
        s(some (i,true),none)] : List (Sym2 (Option (ι × Bool)))).Nodup
      simp
    · change [some (i,false),some (i,true),none].Nodup
      simp

private theorem triangleAt_edges {ι : Type*} (i : ι) : (triangleAt i).edges =
    [s(none,some (i,false)),s(some (i,false),some (i,true)),s(some (i,true),none)] := rfl

open Classical in
private theorem matchingCone_decompose (ι : Type*) [Fintype ι] :
    IsCycleDecomposition (matchingCone ι) (indexedFamily triangleAt) := by
  classical
  apply (decomposition_iff_coverage _).mpr
  intro e
  induction e using Sym2.ind with
  | h p q =>
    intro he
    have hh : (matchingCone ι).Adj p q := mem_edgeFinset.mp he
    rw [coverage_indexed]
    cases p with
    | none =>
      cases q with
      | none => exact hh.elim
      | some q =>
        obtain ⟨j,b⟩ := q
        cases b <;> simp [triangleAt_edges,Finset.filter_eq]
    | some p =>
      obtain ⟨i,b⟩ := p
      cases q with
      | none => cases b <;> simp [triangleAt_edges,Finset.filter_eq]
      | some q =>
        obtain ⟨j,c⟩ := q
        change i = j ∧ b ≠ c at hh
        obtain ⟨rfl,hbc⟩ := hh
        cases b <;> cases c <;> simp_all [triangleAt_edges,Finset.filter_eq]

def fanRegion {ι V : Type*} (f : ι × Bool → V) : Option V → Option V → Prop
  | none, none => False
  | none, some x | some x, none => x ∈ Set.range f
  | some x,some y => ∃ i, pairEdge f i = s(x,y)

open Classical in
theorem matching_fan {ι V : Type*} [Fintype ι] (f : ι × Bool ↪ V) :
    ∃ T : Multiset (Cycle (completeGraph (Option V))),
      lengths T = Multiset.replicate (Fintype.card ι) 3 ∧
        ∀ x y, coverage T s(x,y) = if fanRegion f x y then 1 else 0 := by
  classical
  let g : matchingCone ι →g completeGraph (Option V) :=
    ⟨Option.map f, fun h => (Option.map_injective f.injective).ne h.ne⟩
  have hg : Function.Injective g := Option.map_injective f.injective
  refine ⟨(indexedFamily triangleAt).map (liftCycle g hg), ?_, ?_⟩
  · exact (lengths_lift ..).trans (lengths_indexed _ (fun _ => rfl))
  · intro x y
    rw [coverage_lift g hg (matchingCone_decompose ι)]
    simp only [image_edge_iff]
    congr 1
    apply propext
    change (∃ u v : Option (ι × Bool), u.map f = x ∧ v.map f = y ∧ (matchingCone ι).Adj u v) ↔ _
    cases x with
    | none =>
      cases y with
      | none => simp [matchingCone,fanRegion]
      | some y => simp [Option.exists,matchingCone,fanRegion,Set.mem_range]
    | some x =>
      cases y with
      | none => simp [Option.exists,matchingCone,fanRegion,Set.mem_range]
      | some y =>
        simp only [Option.exists,Option.map,reduceCtorEq,false_and,and_false,exists_false,
          false_or,Option.some.injEq,fanRegion]
        constructor
        · rintro ⟨⟨i,b⟩,⟨j,c⟩,rfl,rfl,h⟩
          change i = j ∧ b ≠ c at h
          obtain ⟨rfl,h⟩ := h
          cases b <;> cases c <;> first | contradiction | exact ⟨_,rfl⟩ | exact ⟨_,Sym2.eq_swap⟩
        · rintro ⟨i,h⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,rfl,rfl,⟨rfl,Bool.false_ne_true⟩⟩
          · exact ⟨_,_,rfl,rfl,⟨rfl,Ne.symm Bool.false_ne_true⟩⟩

end BHP
end

/- EvenTriangles -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def extraPair (ι : Type*) : Option ((ι × Bool) ⊕ Unit) ≃ Option ι × Bool where
  toFun
    | none => (none,false)
    | some (.inr _) => (none,true)
    | some (.inl (i,b)) => (some i,b)
  invFun
    | (none,false) => none
    | (none,true) => some (.inr ())
    | (some i,b) => some (.inl (i,b))
  left_inv := by rintro (_| (⟨_,_⟩|⟨⟩)) <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_)⟩ <;> rfl

private def apart {V T : Type*} (p : V → T) : SimpleGraph V where
  Adj x y := p x ≠ p y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem even_triangle_extension {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-1) (b + {n-2})) : Realizes n (b + Multiset.replicate ((n-2)/2) 3) := by
  classical
  obtain ⟨t,ht⟩ := he
  obtain ⟨C,hC,hl⟩ := hb.1 ⟨t-1,by omega⟩
  obtain ⟨c,D,rfl,hcl,hD⟩ := extract_cycle hl
  obtain ⟨E,hE,hLE⟩ := remove_cycle_decomposition hC
  let k := (n-2)/2
  have hlen : c.length = 2*k := by dsimp [k]; omega
  obtain ⟨f,g,hr,hcy,hdis⟩ := alternating_pairs c hlen
  obtain ⟨q,hq⟩ := extend_labels (B := Unit) f (by simp [k]; omega)
  let enc := (Equiv.optionCongr q.symm).trans (extraPair (Fin k))
  let tag (x) := (enc x).1
  have tagN : tag none = none := rfl
  have tagL (i : Fin k) (v) : tag (some (q (.inl (i,v)))) = some i := by
    change ((extraPair _) (some (q.symm (q (.inl (i,v)))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have tagR : tag (some (q (.inr ()))) = none := by
    change ((extraPair _) (some (q.symm (q (.inr ()))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have hRange (x) : x ∈ Set.range g ↔ tag (some x) ≠ none := by
    rw [← hr]
    obtain ⟨(⟨i,v⟩|⟨⟩),rfl⟩ := q.surjective x
    · simp [tagL,Set.mem_range,← hq]
    · simp [tagR,Set.mem_range,← hq]
  have hPair (x y) (hne : x ≠ y) :
      (∃ i, pairEdge f i = s(x,y)) ↔ tag (some x) = tag (some y) := by
    obtain ⟨(⟨i,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective x <;>
      obtain ⟨(⟨j,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective y <;>
      simp [pairEdge,← hq,tagL,tagR] at hne ⊢ <;> grind
  let old : withoutCycle c →g completeGraph (Option (Fin (n-1))) :=
    ⟨some,fun h => fun h' => h.1 (Option.some.inj h')⟩
  have hi : Function.Injective old := Option.some_injective _
  obtain ⟨T,hT,hTc⟩ := matching_fan g
  let P := E.map (liftCycle old hi) + T
  have hp (x y) : coverage P s(x,y) = if tag x ≠ tag y then 1 else 0 := by
    rw [show coverage P s(x,y) = _ from coverage_add ..,coverage_lift old hi hE,hTc]
    simp only [image_edge_iff]
    have app (x) : old x = some x := rfl
    have adj (x y) : (withoutCycle c).Adj x y ↔ x ≠ y ∧ s(x,y) ∉ c.edges := Iff.rfl
    simp only [app,adj,hcy]
    cases x with
    | none =>
      cases y with
      | none => simp [fanRegion]
      | some y => simp [fanRegion,hRange,tagN,ne_comm]
    | some x =>
      cases y with
      | none => simp [fanRegion,hRange,tagN]
      | some y =>
        by_cases hne : x = y
        · subst y
          have hh : ¬ ∃ i, pairEdge g i = s(x,x) := by
            rintro ⟨i,hh⟩
            rcases Sym2.eq_iff.mp hh with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
              exact Bool.false_ne_true (congrArg Prod.snd (g.injective (h.trans h'.symm)))
          simp [fanRegion,hh]
        · by_cases hm : ∃ i, pairEdge f i = s(x,y)
          · obtain ⟨i,heq⟩ := hm
            have hg : ¬ ∃ j, pairEdge g j = s(x,y) := by
              rintro ⟨j,hj⟩
              exact hdis i j (heq.trans hj.symm)
            have ht' := (hPair x y hne).mp ⟨i,heq⟩
            have hfPair : ∃ j, pairEdge f j = s(x,y) := ⟨i,heq⟩
            simp [fanRegion,hg,ht',hfPair]
          · have ht' := mt (hPair x y hne).mpr hm
            by_cases hg : ∃ j, pairEdge g j = s(x,y) <;> simp [fanRegion,hg,hm,ht',hne]
  obtain ⟨B,hB,hLB⟩ := realize_packing (H := apart tag) P (by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa only [mem_edgeSet,apart] using hp x y)
  have plen : lengths P = b + Multiset.replicate k 3 :=
    (Multiset.map_add ..).trans (congrArg₂ (· + ·) ((lengths_lift ..).trans (hLE.trans hD))
      (by change lengths T = Multiset.replicate k 3; simpa using hT))
  refine ⟨?_,fun _ I hI => ?_⟩
  · rintro ⟨j,hj⟩
    omega
  · obtain ⟨r,hr'⟩ := matching_coordinates I hI
    let s : Option (Fin k) ≃ Fin (n/2) := Fintype.equivOfCardEq (by simp [k]; omega)
    let z := enc.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
    refine transport_decomposition z ?_ hB (hLB.trans plen)
    intro u v
    change (enc u).1 ≠ (enc v).1 ↔ z u ≠ z v ∧ ¬ I.Adj (r (s (enc u).1,(enc u).2))
      (r (s (enc v).1,(enc v).2))
    rw [hr',z.injective.ne_iff,s.injective.eq_iff]
    constructor
    · exact fun h => ⟨fun e => h (e ▸ rfl),fun hh => h hh.1⟩
    · rintro ⟨h,hh⟩ heq
      exact hh ⟨heq,fun hv => h (enc.injective (Prod.ext heq hv))⟩

end BHP
end

/- PentagonPieces -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}

private def pieceMap {k : ℕ} (f : Fin k × Bool ≃ V) (b : Bool) :
    Option (Fin k × Bool) → V ⊕ Bool
  | none => .inr b
  | some p => .inl (f p)

private theorem pieceMap_inj {k : ℕ} (f : Fin k × Bool ≃ V) (b : Bool) :
    Function.Injective (pieceMap f b) := by
  rintro (_|p) (_|q) h <;> simp_all [pieceMap]

def pentagonRegion {k : ℕ} (f : Fin k × Bool → V) (b : Bool) (c : Cycle G) :
    V ⊕ Bool → V ⊕ Bool → Prop
  | .inl u, .inl v => s(u,v) ∈ c.edges ∨ ∃ i, pairEdge f i = s(u,v)
  | .inl _, .inr t | .inr t, .inl _ => t = b
  | .inr _, .inr _ => False

open Classical in
theorem pentagon_piece [Fintype V] {k : ℕ} (b : Bool) (c : Cycle G)
    (hc : c.length = Fintype.card V) (f : Fin k × Bool ≃ V)
    (hdis : ∀ i, pairEdge f i ∉ c.edges) :
    ∃ P : Multiset (Cycle (completeGraph (V ⊕ Bool))), lengths P = Multiset.replicate k 5 ∧
      ∀ x y, coverage P s(x,y) = if pentagonRegion f b c x y then 1 else 0 := by
  classical
  obtain ⟨σ,h2,hσ⟩ := hamilton_orientation c hc
  let τ := (f.trans σ).trans f.symm
  have ht (x) : f (τ x) = σ (f x) := by simp [τ]
  have h2' (x) : τ (τ x) ≠ x := by
    intro heq
    have h := congrArg f heq
    rw [ht,ht] at h
    exact h2 _ h
  have hd (x) : (τ x).1 ≠ x.1 := by
    intro heq
    have hn : τ x ≠ x := fun h => h2' x (by rw [h,h])
    obtain ⟨i,v⟩ := x
    have hb : (τ (i,v)).2 ≠ v := fun h => hn (Prod.ext heq h)
    have ha := (hσ s(f (i,v),σ (f (i,v)))).mpr ⟨_,rfl⟩
    rw [← ht] at ha
    have hτ : τ (i,v) = (i,!v) := Prod.ext heq (by cases h : (τ (i,v)).2 <;> cases v <;> simp_all)
    rw [hτ] at ha
    cases v
    · exact hdis i ha
    · apply hdis i
      change s(f (i,false), f (i,true)) ∈ c.edges
      rwa [Sym2.eq_swap]
  obtain ⟨B,hB,hl⟩ := FiveCycle.five_cycle_trick_of_orientation τ hd h2'
  let g : FiveCycle.cone τ →g completeGraph (V ⊕ Bool) :=
    ⟨pieceMap f b,fun h => (pieceMap_inj f b).ne h.ne⟩
  have hg : Function.Injective g := pieceMap_inj f b
  refine ⟨B.map (liftCycle g hg), (lengths_lift ..).trans (by simpa using hl), ?_⟩
  intro x y
  rw [coverage_lift g hg (change_decomposition_instances hB)]
  simp only [image_edge_iff]
  apply if_congr _ rfl rfl
  have arc (p r : Fin k × Bool) : s(f p,f r) ∈ c.edges ↔ τ p = r ∨ τ r = p := by
    rw [hσ]
    constructor
    · rintro ⟨u,he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,hh⟩|⟨rfl,hh⟩
      · exact Or.inl (f.injective ((ht _).trans hh))
      · exact Or.inr (f.injective ((ht _).trans hh))
    · rintro (h|h)
      · exact ⟨f p,by rw [← ht,h]⟩
      · exact ⟨f r,by rw [← ht,h,Sym2.eq_swap]⟩
  have mat (p r : Fin k × Bool) :
      (∃ i, pairEdge f i = s(f p,f r)) ↔ p.1 = r.1 ∧ p.2 ≠ r.2 := by
    obtain ⟨i,(_|_)⟩ := p <;> obtain ⟨j,(_|_)⟩ := r <;> simp [pairEdge,eq_comm]
  change (∃ u v, pieceMap f b u = x ∧ pieceMap f b v = y ∧ (FiveCycle.cone τ).Adj u v) ↔ _
  cases x with
  | inr d =>
    cases y with
    | inr t => simp [Option.exists, pieceMap, FiveCycle.cone, pentagonRegion]
    | inl u =>
      obtain ⟨p,rfl⟩ := f.surjective u
      simp [Option.exists, pieceMap, FiveCycle.cone, pentagonRegion, eq_comm]
  | inl u =>
    obtain ⟨p,rfl⟩ := f.surjective u
    cases y with
    | inr t => simp [Option.exists, pieceMap, FiveCycle.cone, pentagonRegion, eq_comm]
    | inl v =>
      obtain ⟨r,rfl⟩ := f.surjective v
      simp only [Option.exists, pieceMap, reduceCtorEq, false_and, and_false,
        false_or, exists_false, Sum.inl.injEq, f.injective.eq_iff,
        FiveCycle.cone,pentagonRegion,arc,mat]
      have hp := h2' p
      have hr := h2' r
      grind

end BHP
end

/- LeftPacking -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V A : Type*} {G : SimpleGraph V}

def leftHom (G : SimpleGraph V) (A : Type*) : G →g completeGraph (V ⊕ A) :=
  ⟨Sum.inl,fun h => Sum.inl_injective.ne h.ne⟩

def leftFamily (A : Type*) (D : Multiset (Cycle G)) : Multiset (Cycle (completeGraph (V ⊕ A))) :=
  D.map (liftCycle (leftHom G A) Sum.inl_injective)

noncomputable def leftCount (D : Multiset (Cycle G)) : V ⊕ A → V ⊕ A → ℕ
  | .inl u,.inl v => coverage D s(u,v)
  | _,_ => 0

theorem left_coverage (D : Multiset (Cycle G)) (x y : V ⊕ A) :
    coverage (leftFamily A D) s(x,y) = leftCount D x y := by
  classical
  have mem (c : Cycle G) : s(x,y) ∈ (liftCycle (leftHom G A) Sum.inl_injective c).edges ↔
      ∃ u v : V, Sum.inl u = x ∧ Sum.inl v = y ∧ s(u,v) ∈ c.edges := by
    change _ ∈ (c.walk.map _).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    constructor
    · rintro ⟨d,hd,he⟩
      induction d using Sym2.ind with
      | h p q =>
        change s(Sum.inl p,Sum.inl q) = s(x,y) at he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨_,_,rfl,rfl,hd⟩
        · exact ⟨_,_,rfl,rfl,Sym2.eq_swap ▸ hd⟩
    · rintro ⟨p,q,rfl,rfl,hd⟩
      exact ⟨s(p,q),hd,rfl⟩
  induction D using Multiset.induction_on with
  | empty => cases x <;> cases y <;> simp [leftFamily,leftCount,coverage]
  | cons c D ih =>
    rw [leftFamily,Multiset.map_cons,coverage_cons]
    change _ + coverage (leftFamily A D) _ = _
    rw [ih]
    have elim (u v : V) : (∃ p q, p = u ∧ q = v ∧ s(p,q) ∈ c.edges) ↔ s(u,v) ∈ c.edges := by
      constructor
      · rintro ⟨_,_,rfl,rfl,h⟩
        exact h
      · exact fun h => ⟨u,v,rfl,rfl,h⟩
    cases x <;> cases y <;>
      simp only [leftCount,coverage_cons,mem,Sum.inl.injEq,reduceCtorEq,false_and,
        and_false,exists_false,elim,if_false,Nat.zero_add]

open Classical in
theorem decomposition_coverage [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C) (e : Sym2 V) :
    coverage C e = if e ∈ G.edgeSet then 1 else 0 := by
  classical
  split_ifs with h
  · exact (decomposition_iff_coverage _).mp hc e (mem_edgeFinset.mpr h)
  · by_contra! hh
    exact h (edge_of_positive_coverage (C := C) (e := e) (by omega))

end BHP
end

/- EvenPentagons -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def twoApices {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ Bool) where
  Adj x y := match x,y with
    | .inl u,.inl v => G.Adj u v
    | .inr _,.inr _ => False
    | _,_ => True
  symm := ⟨by rintro (_|_) (_|_) h <;> first | trivial | exact G.adj_symm h⟩
  loopless := ⟨by rintro (_|_) h; exact h.ne rfl; exact h⟩

open Classical in
private theorem double_pentagon {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : Fintype.card V = 2*k)
    {c₁ c₂ c₃ : Cycle G} {D : Multiset (Cycle G)}
    (hc : IsCycleDecomposition G (c₁ ::ₘ c₂ ::ₘ c₃ ::ₘ D))
    (h₁ : c₁.length = Fintype.card V) (h₂ : c₂.length = Fintype.card V)
    (h₃ : c₃.length = Fintype.card V) :
    ∃ B : Multiset (Cycle (twoApices G)), IsCycleDecomposition _ B ∧
      lengths B = lengths D + Multiset.replicate (2*k) 5 := by
  classical
  obtain ⟨f,g,_,hcy,hdis⟩ := alternating_pairs c₃ (h₃.trans hk)
  have bij (p : Fin k × Bool ↪ V) : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨p.injective,by simp [hk,Nat.mul_comm]⟩
  let F := Equiv.ofBijective f (bij f)
  let J := Equiv.ofBijective g (bij g)
  have bud (e : Sym2 V) := decomposition_coverage hc e
  simp only [coverage_cons] at bud
  have df (i) : pairEdge F i ∉ c₁.edges := by
    intro ha
    have h := bud (pairEdge F i)
    have h3 : pairEdge F i ∈ c₃.edges := (hcy _).mpr (Or.inl ⟨i,rfl⟩)
    simp only [ha,h3,if_true] at h
    split_ifs at h <;> omega
  have dj (i) : pairEdge J i ∉ c₂.edges := by
    intro ha
    have h := bud (pairEdge J i)
    have h3 : pairEdge J i ∈ c₃.edges := (hcy _).mpr (Or.inr ⟨i,rfl⟩)
    simp only [ha,h3,if_true] at h
    split_ifs at h <;> omega
  obtain ⟨P,hP,cp⟩ := pentagon_piece false c₁ h₁ F df
  obtain ⟨Q,hQ,cq⟩ := pentagon_piece true c₂ h₂ J dj
  let B := leftFamily Bool D + P + Q
  have cover (e) : coverage B e = if e ∈ (twoApices G).edgeSet then 1 else 0 := by
    induction e using Sym2.ind with
    | h u v =>
      rw [show coverage B s(u,v) = _ from coverage_add .., coverage_add, left_coverage,cp,cq]
      cases u with
      | inr u =>
        cases v <;> cases u <;> simp [pentagonRegion,leftCount,mem_edgeSet,twoApices]
      | inl u =>
        cases v with
        | inr v => cases v <;> simp [pentagonRegion,leftCount,mem_edgeSet,twoApices]
        | inl v =>
          have h := bud s(u,v)
          have hd : ¬ ((∃ i, pairEdge F i = s(u,v)) ∧ ∃ j, pairEdge J j = s(u,v)) := by
            rintro ⟨⟨i,hi⟩,j,hj⟩
            exact hdis i j (hi.trans hj.symm)
          have hsplit : s(u,v) ∈ c₃.edges ↔ (∃ i, pairEdge F i = s(u,v)) ∨
              ∃ j, pairEdge J j = s(u,v) := hcy _
          simp only [hsplit,mem_edgeSet] at h
          simp only [leftCount,pentagonRegion,mem_edgeSet,twoApices]
          by_cases a : s(u,v) ∈ c₁.edges <;> by_cases b : s(u,v) ∈ c₂.edges <;>
            by_cases p : ∃ i, pairEdge F i = s(u,v) <;>
            by_cases q : ∃ i, pairEdge J i = s(u,v) <;> by_cases adj : G.Adj u v <;>
            simp [a,b,p,q,adj] at h hd ⊢ <;> omega
  obtain ⟨B',hc',hl'⟩ := realize_packing B cover
  refine ⟨B',hc',hl'.trans ?_⟩
  show lengths ((leftFamily Bool D + P) + Q) = _
  have addL (X Y : Multiset (Cycle (completeGraph (V ⊕ Bool)))) :
      lengths (X+Y) = lengths X + lengths Y := Multiset.map_add ..
  have hleft : lengths (leftFamily Bool D) = lengths D :=
    lengths_lift (leftHom G Bool) Sum.inl_injective D
  rw [addL,addL,hleft,hP,hQ,two_mul,Multiset.replicate_add,add_assoc]

theorem even_pentagon_extension {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-2) (b + Multiset.replicate 3 (n-2))) :
    Realizes n (b + Multiset.replicate (n-2) 5) := by
  classical
  obtain ⟨t,ht⟩ := he
  let m := n-2
  let k := m/2
  have hk : m = 2*k := by dsimp [m,k]; omega
  let q : Fin m ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp; omega)
  let I := pairMatching q
  obtain ⟨C,hC,hl⟩ := hb.2 ⟨k,by omega⟩ I (pairMatching_perfect q)
  have hb' : lengths C = ((b + {m}) + {m}) + {m} := by
    rw [hl]
    simp only [add_assoc]
    rfl
  obtain ⟨c₁,C₁,rfl,hl₁,hlC₁⟩ := extract_cycle hb'
  obtain ⟨c₂,C₂,rfl,hl₂,hlC₂⟩ := extract_cycle hlC₁
  obtain ⟨c₃,D,rfl,hl₃,hlD⟩ := extract_cycle hlC₂
  obtain ⟨B,hB,hLB⟩ := double_pentagon (k := k) (by simpa only [Fintype.card_fin] using hk)
    hC (by simpa using hl₁) (by simpa using hl₂) (by simpa using hl₃)
  let tag : Fin m ⊕ Bool ≃ Option (Fin k) × Bool := {
    toFun := Sum.elim (fun x => (some (q x).1,(q x).2)) (fun b => (none,b))
    invFun := fun (i,b) => i.elim (.inr b) (fun j => .inl (q.symm (j,b)))
    left_inv := by rintro (x|x) <;> simp
    right_inv := by rintro ⟨(_|i),b⟩ <;> simp }
  have htag (x y : Fin m ⊕ Bool) :
      (twoApices (completeGraph (Fin m) \ I.spanningCoe)).Adj x y ↔ (tag x).1 ≠ (tag y).1 := by
    cases x with
    | inr x => cases y <;> simp [twoApices,tag]
    | inl x =>
      cases y with
      | inr y => simp [twoApices,tag]
      | inl y =>
        change (x ≠ y ∧ ¬ ((q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2)) ↔
          some (q x).1 ≠ some (q y).1
        simp only [ne_eq,Option.some.injEq]
        constructor
        · rintro ⟨h,hh⟩ heq
          exact hh ⟨heq,fun hs => h (q.injective (Prod.ext heq hs))⟩
        · exact fun h => ⟨fun heq => h (heq ▸ rfl),fun hh => h hh.1⟩
  refine ⟨?_,fun _ J hJ => ?_⟩
  · rintro ⟨j,hj⟩
    omega
  · obtain ⟨r,hr⟩ := matching_coordinates J hJ
    let s : Option (Fin k) ≃ Fin (n/2) := Fintype.equivOfCardEq (by simp; dsimp [m] at hk; omega)
    let z := tag.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
    refine transport_decomposition z ?_ hB (by rw [hLB,hlD,← hk])
    intro u v
    rw [htag]
    change _ ↔ z u ≠ z v ∧ ¬ J.Adj (r (s (tag u).1,(tag u).2)) (r (s (tag v).1,(tag v).2))
    rw [hr,z.injective.ne_iff,s.injective.eq_iff]
    constructor
    · exact fun h => ⟨fun heq => h (heq ▸ rfl),fun hh => h hh.1⟩
    · rintro ⟨h,hh⟩ heq
      exact hh ⟨heq,fun hs => h (tag.injective (Prod.ext heq hs))⟩

end BHP
end

/- ZeroHams -/
section
namespace BHP

theorem nOddNoHamMany3s {n : ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (h1 : AlspachHolds (n-1)) {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 0) (ht : (n-1)/2 ≤ a.count 3) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := odd_predecessor_3 hn ho ha hh ht h1
  exact odd_triangle_extension ho b hb

theorem nOddNoHamMany4s {n : ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (h2 : AlspachHolds (n-2)) {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 0) (ht : (n+1)/2 ≤ a.count 4) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := odd_predecessor_4 hn ho ha hh ht h2
  exact odd_square_extension hn ho b hb

theorem nOddNoHamMany5s {n : ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (h1 : AlspachHolds (n-1)) {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 0) (ht : (n-1)/2 ≤ a.count 5) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := odd_predecessor_5 hn ho ha hh ht h1
  exact odd_pentagon_extension ho b hb

theorem nEvenNoHamMany3s {n : ℕ} (hn : 15 ≤ n) (he : Even n)
    (h1 : AlspachHolds (n-1)) {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 0) (ht : (n-2)/2 ≤ a.count 3) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := even_predecessor_3 hn he ha hh ht h1
  exact even_triangle_extension hn he b hb

theorem nEvenNoHamMany4s {n : ℕ} (hn : 15 ≤ n) (he : Even n)
    (h2 : AlspachHolds (n-2)) {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 0) (ht : (n-2)/2 ≤ a.count 4) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := even_predecessor_4 hn he ha hh ht h2
  exact even_square_extension (by omega) he b hb

theorem nEvenNoHamMany5s {n : ℕ} (hn : 15 ≤ n) (he : Even n)
    (h2 : AlspachHolds (n-2)) {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 0) (ht : n-2 ≤ a.count 5) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := even_predecessor_5 hn he ha hh ht h2
  exact even_pentagon_extension hn he b hb

theorem main_lemma_zero_hams {n : ℕ} (hn : 15 ≤ n)
    (h1 : AlspachHolds (n-1)) (h2 : AlspachHolds (n-2))
    {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n = 0) : Realizes n a := by
  rcases Nat.even_or_odd n with he | ho
  · rcases zero_even_threshold hn he ha hh with ht | ht | ht
    · exact nEvenNoHamMany3s hn he h1 ha hh ht
    · exact nEvenNoHamMany4s hn he h2 ha hh ht
    · exact nEvenNoHamMany5s hn he h2 ha hh ht
  · rcases zero_odd_threshold hn ho ha hh with ht | ht | ht
    · exact nOddNoHamMany3s hn ho h1 ha hh ht
    · exact nOddNoHamMany4s hn ho h2 ha hh ht
    · exact nOddNoHamMany5s hn ho h1 ha hh ht

end BHP
end

/- SmallishShape -/
section
namespace BHP

def shape (n t f p k : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + Multiset.replicate f 4 + Multiset.replicate p 5 +
    (if k = 0 then 0 else {k}) + {n}

theorem one_ham_shape {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) :
    ∃ k, (k = 0 ∨ 6 ≤ k ∧ k < n ∧ k ∈ a) ∧
      a = shape n (a.count 3) (a.count 4) (a.count 5) k := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  have hshape : a = Multiset.replicate (a.count 3) 3 + Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5 + s + {n} := by
    ext x
    simp only [s, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
      Multiset.count_singleton]
    have hb := ha.bounds x
    by_cases hm : x ∈ a
    · have h := hb hm
      split_ifs <;> simp_all <;> omega
    · have hz := Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hmem : k ∈ s := by simp [hk]
    obtain ⟨hm,hl,hu⟩ := Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k ≠ 0 by omega] using hshape⟩

theorem triangles_and_one_length {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : 2 ≤ a.count 3)
    (hf : a.count 4 = 0) (hp : a.count 5 = 0) :
    ∃ t k, 0 < t ∧ 3 ≤ k ∧ k < n ∧ a = Multiset.replicate t 3 + {k} + {n} := by
  obtain ⟨k,hk,he⟩ := one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc : Multiset.replicate (a.count 3) 3 = Multiset.replicate (a.count 3-1) 3 + {3} := by
      rw [← Multiset.replicate_one (a := 3), ← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k ≠ 0 by omega] using he⟩

end BHP
end

/- Smallish15Data -/
section
namespace BHP.Smallish15Data
open SimpleGraph AlspachConjecture Certificate

abbrev graph := completeGraph (Fin 15)

def rows0 : List (List (Fin 15)) :=
  [[7,1,4,14,0],
   [9,8,11,13,1],
   [6,3,12,2,5],
   [0,4,2,11,6],
   [4,3,11,0,12],
   [7,11,12,6,4],
   [3,8,6,1,2],
   [5,1,3,9,11],
   [8,10,7,12,14],
   [10,14,2,9,6],
   [9,13,0,10,12],
   [13,6,14,7,2],
   [10,11,1,12,13],
   [10,4,8,7,5],
   [4,5,14,3,13],
   [8,5,9,14,1],
   [8,2,10,9,0],
   [5,0,3,7,13],
   [5,3,10,1,0,2,6,7,9,4,11,14,13,8,12]]

def rows1 : List (List (Fin 15)) :=
  [[0,11,5,13,6],
   [11,6,1,9,7],
   [14,5,7,4,11],
   [7,14,0,12,10],
   [0,4,9,2,1],
   [4,1,8,10,2],
   [10,5,1,13,4],
   [11,12,8,0,9],
   [13,11,8,6,7],
   [11,3,0,13,2],
   [1,14,9,8,7],
   [6,4,12,13,10],
   [2,7,3,5,0],
   [9,10,3,8,5],
   [12,3,14,10,1],
   [3,6,12,14,2],
   [4,5,12,9,6,2,8,14,13,3],
   [14,6,5,2,12,7,0,10,11,1,3,9,13,8,4]]

def rows2 : List (List (Fin 15)) :=
  [[6,14,4,5],
   [6,8,0,2,1],
   [11,2,13,10,0],
   [9,6,13,5,12],
   [4,11,8,7,13],
   [12,4,10,9,14],
   [3,8,1,0,13],
   [2,7,11,1,3],
   [11,5,14,3,10],
   [3,9,2,6,7],
   [3,5,0,9,4],
   [12,13,9,1,10],
   [11,3,12,8,14],
   [7,4,1,12,0],
   [11,13,14,0,6],
   [4,6,12,2,8],
   [7,14,10,5,1],
   [10,8,9,7,5,2],
   [12,7,10,6,3,0,4,2,14,1,13,8,5,9,11]]

def rows3 : List (List (Fin 15)) :=
  [[0,3,1,14],
   [7,2,12,4],
   [10,6,8,11,9],
   [2,4,11,1,6],
   [1,5,4,8,9],
   [1,10,11,6,12],
   [8,5,3,14,2],
   [14,11,5,10,8],
   [0,2,9,14,6],
   [5,7,6,4,14],
   [12,7,0,10,14],
   [2,1,13,4,10],
   [9,7,11,12,5],
   [13,10,3,8,7],
   [0,5,13,9,12],
   [4,3,6,13,0],
   [3,13,8,1,7],
   [11,2,13,12,3,9,0],
   [3,11,13,14,7,10,12,8,0,1,4,9,6,5,2]]

def rows4 : List (List (Fin 15)) :=
  [[6,5,1,11],
   [11,14,1,3],
   [8,9,1,13],
   [7,9,11,2,3],
   [5,10,9,14,3],
   [14,7,4,13,5],
   [12,4,5,11,8],
   [10,13,9,3,6],
   [7,5,0,1,6],
   [12,5,2,7,13],
   [10,0,6,9,2],
   [13,14,10,11,0],
   [4,3,10,7,0],
   [0,8,10,12,14],
   [11,4,8,3,12],
   [1,8,7,12,2],
   [4,2,6,8,14],
   [2,13,6,4,1,12,9,0],
   [6,14,2,8,5,9,4,10,1,7,11,13,3,0,12]]

def rows5 : List (List (Fin 15)) :=
  [[13,8,6,11],
   [10,7,11,2],
   [8,11,3,7],
   [2,4,0,7],
   [1,2,8,9,6],
   [11,4,12,0,9],
   [12,2,3,14,11],
   [7,5,12,13,4],
   [10,3,9,7,14],
   [10,4,6,0,5],
   [14,1,8,10,0],
   [13,3,1,0,2],
   [6,10,11,1,7],
   [4,5,9,2,14],
   [14,8,12,6,5],
   [5,13,14,9,1],
   [10,13,0,3,12],
   [1,12,9,13,6,3,5,8,4],
   [1,13,7,12,14,6,2,5,11,0,8,3,4,9,10]]

def rows6 : List (List (Fin 15)) :=
  [[9,0,7],
   [4,1,5,14,2],
   [4,7,10,11,9],
   [5,2,10,12,6],
   [4,8,7,13,3],
   [9,14,10,0,8],
   [8,3,2,13,14],
   [13,5,12,14,6],
   [2,6,8,11,0],
   [13,10,9,2,1],
   [3,1,8,12,7],
   [11,13,8,10,5],
   [3,10,1,0,12],
   [11,6,1,7,14],
   [4,11,1,14,0],
   [13,4,5,3,9],
   [4,6,3,11,12],
   [5,7,2,12,9,6,0],
   [4,10,6,7,11,2,8,5,9,1,12,13,0,3,14]]

def rows7 : List (List (Fin 15)) :=
  [[7,5,4],
   [13,8,9,12],
   [8,2,12,5,6],
   [3,6,13,1,4],
   [7,1,10,12,3],
   [14,10,4,2,9],
   [9,4,0,13,5],
   [7,14,8,11,12],
   [6,14,3,11,1],
   [8,1,5,11,10],
   [6,9,3,0,10],
   [7,0,14,11,13],
   [7,6,2,3,10],
   [11,9,0,6,4],
   [8,7,2,11,0],
   [2,5,8,12,14],
   [0,2,13,14,1],
   [4,13,3,5,10,9,1,12],
   [9,7,11,6,12,0,5,14,4,8,3,1,2,10,13]]

def rows8 : List (List (Fin 15)) :=
  [[12,14,3],
   [6,7,4,10],
   [10,5,8,2],
   [4,2,1,13,5],
   [12,7,1,0,10],
   [8,13,11,7,3],
   [10,9,2,3,1],
   [14,10,3,11,5],
   [3,13,12,4,6],
   [9,12,0,11,8],
   [13,14,1,11,4],
   [0,2,14,11,6],
   [13,10,8,14,9],
   [9,3,5,6,1],
   [7,8,4,0,5],
   [2,7,9,6,12],
   [8,0,14,4,1],
   [12,5,2,6,13,7,0,9,11],
   [0,3,4,9,5,1,12,8,6,14,7,10,11,2,13]]

def rows9 : List (List (Fin 15)) :=
  [[6,1,3],
   [7,13,4,8],
   [12,13,5,10],
   [9,4,2,7],
   [5,8,11,0,14],
   [7,14,13,3,12],
   [1,12,9,0,5],
   [7,11,4,0,1],
   [11,5,7,6,2],
   [9,5,6,14,2],
   [7,3,0,2,10],
   [0,6,12,2,8],
   [11,1,13,8,3],
   [9,1,4,3,10],
   [11,9,8,6,13],
   [14,12,4,10,11],
   [2,3,14,4,5],
   [6,10,1,14,9],
   [8,12,0,13,10],
   [8,1,2,13,9,3,5,12,11,6,4,7,0,10,14]]

def rows10 : List (List (Fin 15)) :=
  [[3,10,12],
   [10,14,8,9],
   [4,6,13,3],
   [14,13,8,7],
   [1,3,0,14,11],
   [12,0,1,9,11],
   [13,4,8,1,10],
   [2,5,9,6,1],
   [10,11,5,7,4],
   [1,5,4,0,13],
   [6,2,9,14,12],
   [12,7,1,4,2],
   [6,11,8,0,7],
   [4,12,9,3,14],
   [13,5,3,7,9],
   [2,8,5,0,11],
   [2,10,8,6,14],
   [12,13,2,0,6,3,11,7,10,5],
   [11,4,9,0,10,6,5,14,1,12,8,3,2,7,13]]

def rows11 : List (List (Fin 15)) :=
  [[10,6,5],
   [13,14,12,1],
   [6,0,7,9],
   [5,12,6,11],
   [2,4,10,14],
   [2,0,10,7,6],
   [11,0,12,3,1],
   [8,4,13,10,1],
   [8,11,9,3,6],
   [10,3,8,0,9],
   [12,2,3,14,11],
   [13,8,14,4,3],
   [13,0,5,7,12],
   [14,1,5,13,6],
   [1,2,8,12,4],
   [10,11,2,9,8],
   [9,5,3,7,13],
   [11,4,5,2,7],
   [7,14,9,1,0,4],
   [4,9,12,10,2,13,11,3,0,14,5,8,7,1,6]]

def keys : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,18,0),
   (0,0,16,10),
   (0,1,16,6),
   (0,2,15,7),
   (0,3,14,8),
   (0,4,13,9),
   (1,0,16,7),
   (1,1,15,8),
   (1,2,14,9),
   (1,3,15,0),
   (1,3,13,10),
   (1,4,13,6)]

end BHP.Smallish15Data
end

/- Smallish15Checked -/
section
namespace BHP.Smallish15Data
open SimpleGraph AlspachConjecture Certificate

theorem witness0 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 0 0 18 0 := by
  refine ⟨family graph rows0, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness1 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 0 0 16 10 := by
  refine ⟨family graph rows1, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness2 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 0 1 16 6 := by
  refine ⟨family graph rows2, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness3 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 0 2 15 7 := by
  refine ⟨family graph rows3, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness4 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 0 3 14 8 := by
  refine ⟨family graph rows4, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness5 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 0 4 13 9 := by
  refine ⟨family graph rows5, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness6 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 1 0 16 7 := by
  refine ⟨family graph rows6, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness7 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 1 1 15 8 := by
  refine ⟨family graph rows7, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness8 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 1 2 14 9 := by
  refine ⟨family graph rows8, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness9 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 1 3 15 0 := by
  refine ⟨family graph rows9, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness10 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 1 3 13 10 := by
  refine ⟨family graph rows10, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness11 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 15 1 4 13 6 := by
  refine ⟨family graph rows11, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem certified {t f p k : ℕ} (h : (t,f,p,k) ∈ keys) :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧
      lengths C = shape 15 t f p k := by
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact witness0
  · exact witness1
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11

end BHP.Smallish15Data
end

/- Smallish16Data -/
section
namespace BHP.Smallish16Data
open SimpleGraph AlspachConjecture Certificate

def graph : SimpleGraph (Fin 16) where
  Adj x y := x.val/2 ≠ y.val/2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (x.val/2 ≠ y.val/2))

def rows0 : List (List (Fin 16)) :=
  [[2,10,1,9,15],
   [5,3,4,14,12],
   [7,10,14,3,8],
   [2,0,3,13,8],
   [15,7,14,1,6],
   [13,0,9,4,1],
   [15,0,12,7,1],
   [8,6,13,5,11],
   [7,9,5,10,4],
   [11,14,0,10,13],
   [10,8,0,4,6],
   [2,12,11,9,13],
   [8,4,15,10,12],
   [11,1,8,5,15],
   [0,6,9,3,11],
   [3,7,2,4,12],
   [9,14,5,6,12],
   [2,11,7,5,1],
   [2,14,13,15,3,6],
   [6,14,8,15,12,1,3,10,9,2,5,0,7,13,4,11]]

def rows1 : List (List (Fin 16)) :=
  [[15,6,12,14,13],
   [7,0,4,12,11],
   [0,14,6,3,10],
   [1,13,5,12,7],
   [8,0,2,13,10],
   [15,11,8,4,3],
   [1,2,14,10,4],
   [4,6,10,7,13],
   [14,8,12,9,4],
   [2,15,9,13,6],
   [12,10,9,11,1],
   [11,2,8,15,0],
   [15,4,11,3,5],
   [14,5,10,2,7],
   [9,1,15,7,3],
   [6,5,9,7,8],
   [5,1,3,12,0],
   [9,2,5,11,14,1,8,13,3,0,6],
   [7,5,8,3,14,9,0,13,11,6,1,10,15,12,2,4]]

def rows2 : List (List (Fin 16)) :=
  [[1,13,15,4],
   [8,15,9,1,7],
   [9,6,13,8,0],
   [3,8,5,2,4],
   [2,12,9,3,11],
   [3,13,0,7,12],
   [14,10,6,11,9],
   [1,10,12,5,15],
   [7,9,13,4,11],
   [5,10,13,11,1],
   [8,12,0,4,14],
   [13,14,7,3,5],
   [3,6,12,4,10],
   [2,15,7,5,9],
   [0,10,2,14,5],
   [14,1,2,0,3],
   [6,4,7,2,8],
   [11,12,1,6,15],
   [15,10,8,11,14,6,0],
   [1,3,15,12,14,0,11,5,6,2,13,7,10,9,4,8]]

def rows3 : List (List (Fin 16)) :=
  [[1,9,3,12],
   [9,6,4,0],
   [9,2,1,8,12],
   [15,0,6,11,9],
   [14,8,0,3,1],
   [2,4,3,14,6],
   [2,13,15,5,10],
   [5,0,11,7,2],
   [11,4,8,7,14],
   [5,7,12,11,13],
   [13,3,5,11,1],
   [8,5,12,15,2],
   [10,14,9,13,7],
   [15,4,12,10,8],
   [6,1,7,0,10],
   [4,1,15,10,9],
   [8,6,15,3,11],
   [0,2,12,14,13],
   [13,10,3,7,4,14,5,6],
   [13,8,3,6,12,0,14,2,11,15,7,9,5,1,10,4]]

def rows4 : List (List (Fin 16)) :=
  [[15,1,11,13],
   [11,6,9,15],
   [4,13,14,12],
   [13,0,3,1,6],
   [8,2,7,13,3],
   [10,8,11,5,15],
   [11,7,15,4,9],
   [4,0,14,8,7],
   [6,3,9,0,8],
   [10,4,14,2,1],
   [1,8,13,5,7],
   [9,2,4,6,5],
   [10,14,5,1,9],
   [7,10,3,15,12],
   [3,7,14,11,4],
   [10,2,5,8,12],
   [12,2,11,0,6],
   [13,1,12,0,2],
   [10,0,15,6,14,9,12,3,5],
   [14,3,11,12,5,0,7,9,13,10,6,2,15,8,4,1]]

def rows5 : List (List (Fin 16)) :=
  [[3,0,4,9],
   [10,6,1,4],
   [3,1,15,8],
   [3,10,14,4],
   [12,7,14,3,6],
   [8,13,5,0,14],
   [1,13,14,5,8],
   [11,6,4,15,3],
   [5,1,2,6,9],
   [15,7,5,11,2],
   [6,15,10,7,13],
   [10,5,6,0,12],
   [14,9,7,8,12],
   [10,0,13,9,1],
   [15,13,4,11,0],
   [12,2,14,1,11],
   [2,9,12,3,7],
   [4,12,5,2,8],
   [11,8,10,2,13],
   [9,15,11,7,0],
   [14,6,8,0,2,4,7,1,12,15,5,3,13,10,9,11]]

def rows6 : List (List (Fin 16)) :=
  [[11,13,2,6],
   [1,5,9,15],
   [1,3,13,14],
   [8,1,12,5],
   [3,12,6,4,8],
   [0,6,1,13,7],
   [2,11,8,10,15],
   [12,0,9,10,14],
   [8,7,5,0,14],
   [4,9,6,8,12],
   [13,8,0,2,5],
   [14,11,5,10,3],
   [12,15,11,9,2],
   [10,2,7,9,13],
   [14,5,3,0,4],
   [1,11,0,15,7],
   [7,11,4,1,10],
   [3,4,10,6,15],
   [14,9,12,7,3,6,13,15,4,2],
   [2,8,15,5,6,14,7,4,13,0,10,12,11,3,9,1]]

def rows7 : List (List (Fin 16)) :=
  [[12,4,8,2],
   [14,4,6,5],
   [14,13,6,3],
   [12,15,7,14],
   [12,6,8,3],
   [9,10,4,1,5],
   [8,5,12,1,14],
   [2,15,13,1,7],
   [4,9,3,0,2],
   [15,4,0,10,5],
   [0,7,13,5,11],
   [10,3,5,0,13],
   [1,15,3,4,11],
   [8,0,12,9,7],
   [9,13,8,11,14],
   [11,15,8,10,7],
   [6,0,9,11,2],
   [6,15,10,2,14],
   [10,1,3,7,12],
   [11,6,9,1,2,13],
   [1,8,12,11,3,13,4,7,5,2,9,15,0,14,10,6]]

def rows8 : List (List (Fin 16)) :=
  [[13,10,6,8],
   [0,12,6,4],
   [13,11,8,14],
   [5,8,15,7],
   [3,15,0,8],
   [11,6,2,10,9],
   [0,5,3,7,9],
   [11,15,9,5,12],
   [10,4,8,2,0],
   [9,12,8,10,1],
   [14,3,13,1,7],
   [12,3,0,11,14],
   [2,4,15,12,1],
   [12,2,13,7,4],
   [6,9,13,4,14],
   [13,6,15,1,5],
   [2,7,10,15,5],
   [1,11,3,10,14],
   [9,4,3,1,6,0,7,11,5,14,2],
   [6,5,10,12,7,8,1,4,11,2,15,13,0,14,9,3]]

def rows9 : List (List (Fin 16)) :=
  [[11,1,14],
   [11,3,13,5,15],
   [14,8,4,15,13],
   [9,2,10,4,12],
   [11,4,9,10,6],
   [7,0,10,15,1],
   [9,1,3,8,13],
   [14,4,3,9,0],
   [11,5,9,14,7],
   [8,2,4,0,6],
   [7,10,1,2,13],
   [8,11,9,6,1],
   [5,8,15,6,2],
   [11,12,3,15,0],
   [7,5,14,12,15],
   [12,6,13,0,2],
   [8,12,0,3,7],
   [4,1,5,10,13],
   [7,12,10,3,5,6,14,2],
   [9,15,2,11,13,1,12,5,0,8,10,14,3,6,4,7]]

def rows10 : List (List (Fin 16)) :=
  [[4,6,10],
   [13,0,15,7],
   [12,5,7,3,4],
   [3,1,4,9,10],
   [6,15,3,14,13],
   [12,1,5,11,8],
   [6,11,4,2,9],
   [11,7,4,13,9],
   [10,15,1,7,14],
   [9,12,7,8,14],
   [14,2,10,8,6],
   [0,12,2,1,6],
   [10,7,0,11,13],
   [5,13,2,0,9],
   [5,2,15,12,14],
   [12,3,11,2,6],
   [0,8,3,5,10],
   [8,4,15,9,1],
   [1,11,15,5,8,13,3,0,14],
   [9,3,6,5,0,4,14,11,12,10,1,13,15,8,2,7]]

def rows11 : List (List (Fin 16)) :=
  [[4,2,11],
   [6,13,1,12],
   [0,3,9,7],
   [12,7,1,10,9],
   [12,14,7,3,4],
   [13,2,8,6,9],
   [14,3,1,6,2],
   [6,4,13,3,11],
   [9,11,7,4,1],
   [13,10,14,1,11],
   [4,14,8,12,10],
   [8,11,14,13,7],
   [2,1,8,0,10],
   [0,4,15,2,5],
   [15,3,12,5,6],
   [13,5,3,8,15],
   [10,5,15,0,6],
   [7,5,8,10,15],
   [14,0,11,5,9],
   [12,2,0,9,15],
   [11,15,1,5,14,6,3,10,7,2,9,4,8,13,0,12]]

def rows12 : List (List (Fin 16)) :=
  [[12,10,5],
   [11,3,4,15],
   [5,1,15,0],
   [1,6,5,7,13],
   [0,6,3,12,7],
   [0,3,14,6,13],
   [8,4,1,11,13],
   [8,14,4,13,3],
   [10,2,15,9,13],
   [14,1,2,12,0],
   [10,3,7,9,0],
   [10,9,6,15,8],
   [2,14,5,3,9],
   [7,14,10,6,4],
   [9,12,4,2,5],
   [7,15,12,8,11],
   [2,8,1,9,11],
   [6,11,4,0,8],
   [7,2,13,14,12,11,5,15,10,1],
   [14,11,0,2,6,12,1,3,15,13,5,8,7,10,4,9]]

def rows13 : List (List (Fin 16)) :=
  [[14,3,5],
   [9,13,3,12],
   [7,13,6,4],
   [8,11,9,7],
   [7,12,2,6,5],
   [7,10,14,1,15],
   [3,11,0,5,1],
   [2,10,3,0,8],
   [15,4,14,9,5],
   [13,11,5,12,4],
   [7,11,6,9,3],
   [0,2,7,14,6],
   [8,6,1,12,10],
   [10,1,13,0,9],
   [3,8,15,0,4],
   [15,2,5,13,10],
   [8,4,11,2,1],
   [15,13,8,12,6],
   [0,10,4,2,14],
   [14,11,1,9,15,12],
   [5,8,14,13,2,9,4,1,7,0,12,11,15,3,6,10]]

def rows14 : List (List (Fin 16)) :=
  [[11,6,12],
   [3,1,15,13],
   [6,2,5,10],
   [15,8,7,11],
   [3,14,6,9,7],
   [0,14,2,11,8],
   [4,12,0,11,9],
   [3,15,5,13,11],
   [2,0,13,14,10],
   [5,11,14,8,1],
   [13,6,1,2,9],
   [4,14,7,0,3],
   [2,13,10,1,7],
   [14,12,9,3,5],
   [6,15,4,10,8],
   [4,8,12,10,0],
   [13,1,12,7,4],
   [10,15,7,5,9],
   [0,6,4,1,9,15,2,12,3,8,5],
   [7,13,8,2,4,11,1,14,9,0,15,12,5,6,3,10]]

def rows15 : List (List (Fin 16)) :=
  [[2,5,6],
   [7,15,0,3],
   [6,8,3,1],
   [4,0,12,6],
   [5,3,10,0],
   [4,3,9,10,15],
   [12,3,11,1,7],
   [6,11,15,8,0],
   [0,11,5,13,14],
   [7,13,11,8,5],
   [9,7,8,2,11],
   [14,11,4,7,2],
   [1,2,13,4,12],
   [10,5,15,13,1],
   [0,7,14,4,9],
   [3,13,8,10,14],
   [14,9,15,2,12],
   [4,10,6,9,1],
   [5,1,14,8,12],
   [6,15,12,10,2,9,13],
   [7,11,12,9,5,14,6,3,15,1,8,4,2,0,13,10]]

def rows16 : List (List (Fin 16)) :=
  [[7,4,8],
   [2,0,7,5],
   [4,2,7,10],
   [8,15,4,3],
   [9,5,6,12],
   [6,1,11,3],
   [14,6,10,12,5],
   [0,8,6,9,3],
   [12,0,13,1,3],
   [11,13,14,12,2],
   [13,6,11,0,5],
   [10,1,9,15,5],
   [13,2,1,4,9],
   [1,12,4,13,7],
   [15,0,14,8,13],
   [2,14,3,7,15],
   [4,0,10,15,6],
   [9,10,3,15,11],
   [8,1,14,11,5],
   [10,2,9,14,7,12,11,8],
   [11,7,9,0,6,2,8,12,15,1,5,3,13,10,14,4]]

def rows17 : List (List (Fin 16)) :=
  [[2,7,13],
   [15,3,1],
   [8,14,4,11,1],
   [4,10,2,9,7],
   [14,11,6,3,10],
   [15,8,13,5,7],
   [5,0,6,2,8],
   [0,10,5,11,15],
   [2,15,4,6,5],
   [9,13,15,10,1],
   [15,9,6,1,12],
   [0,12,14,3,4],
   [3,9,11,12,8],
   [7,1,13,0,14],
   [5,14,13,10,12],
   [7,11,8,6,12],
   [6,13,11,2,14],
   [3,0,9,10,7],
   [2,0,8,4,1],
   [3,5,9,4,12],
   [0,7,8,10,6,15,5,1,14,9,12,2,4,13,3,11]]

def rows18 : List (List (Fin 16)) :=
  [[6,12,3],
   [10,8,5],
   [1,2,12,7,8],
   [0,4,6,2,10],
   [12,1,10,13,9],
   [14,13,11,3,4],
   [11,6,15,4,9],
   [4,7,9,5,12],
   [15,11,0,13,3],
   [3,8,6,1,14],
   [5,15,10,3,1],
   [14,2,4,10,9],
   [14,11,7,0,5],
   [10,7,5,11,12],
   [9,15,12,0,3],
   [1,15,0,2,13],
   [8,2,9,6,13],
   [8,14,7,2,15],
   [13,5,6,14,0,8,11,4,1,7],
   [9,1,11,2,5,3,7,15,13,4,8,12,14,10,6,0]]

def rows19 : List (List (Fin 16)) :=
  [[10,1,9],
   [2,12,4],
   [6,15,4,11],
   [3,6,5,0,14],
   [0,15,7,11,13],
   [5,15,10,6,8],
   [7,8,12,9,0],
   [8,15,13,2,11],
   [3,8,1,7,5],
   [9,14,2,1,11],
   [3,15,9,7,13],
   [10,0,12,5,2],
   [3,11,0,2,9],
   [6,4,10,7,2],
   [14,8,4,3,12],
   [8,0,4,9,13],
   [13,5,11,14,6],
   [12,7,4,1,15],
   [1,14,13,10,3],
   [1,5,14,10,12,6],
   [12,1,13,4,14,7,3,0,6,9,5,10,8,2,15,11]]

def rows20 : List (List (Fin 16)) :=
  [[10,0,12],
   [7,2,15],
   [5,13,14,2],
   [10,8,3,9,13],
   [7,14,4,1,12],
   [5,7,0,11,8],
   [15,3,10,4,11],
   [9,6,15,13,0],
   [14,1,6,4,12],
   [6,8,2,11,14],
   [2,6,12,9,4],
   [0,15,5,12,8],
   [10,5,3,1,7],
   [1,9,15,12,2],
   [8,15,1,5,14],
   [3,11,6,10,14],
   [4,0,3,7,13],
   [9,11,13,1,10],
   [4,8,7,11,5,9,2,0,6,13,3],
   [5,0,14,9,7,4,15,10,2,13,8,1,11,12,3,6]]

def rows21 : List (List (Fin 16)) :=
  [[10,0,3],
   [12,9,3],
   [0,8,15,6],
   [0,2,8,5],
   [9,6,8,12,10],
   [13,5,2,14,10],
   [12,15,4,8,11],
   [10,2,12,4,1],
   [1,3,7,0,12],
   [3,4,11,14,6],
   [3,11,6,12,14],
   [14,1,6,4,7],
   [6,13,15,9,5],
   [5,15,10,8,7],
   [2,15,7,11,13],
   [8,1,5,3,13],
   [15,1,11,9,0],
   [1,13,4,2,7],
   [2,9,14,5,11],
   [9,13,0,14,4,10,7],
   [4,9,1,2,6,10,5,12,7,13,14,8,3,15,11,0]]

def rows22 : List (List (Fin 16)) :=
  [[9,2,13],
   [8,10,1],
   [3,12,15,11],
   [15,4,11,1],
   [2,4,8,6],
   [13,5,10,0,6],
   [0,2,12,5,8],
   [1,3,7,5,2],
   [0,11,9,15,13],
   [10,14,9,3,6],
   [15,0,9,5,3],
   [7,10,15,2,11],
   [3,4,9,7,8],
   [5,14,2,7,0],
   [12,10,4,14,0],
   [14,1,5,11,12],
   [13,3,14,6,1],
   [6,4,1,7,15],
   [10,9,12,8,13],
   [8,11,6,12,4,7,13,14],
   [8,15,5,6,9,1,12,7,14,11,13,4,0,3,10,2]]

def rows23 : List (List (Fin 16)) :=
  [[0,11,9],
   [14,1,10],
   [7,4,11,8],
   [15,2,12,9],
   [11,14,8,13],
   [15,4,6,0],
   [5,3,10,8,15],
   [10,7,5,13,2],
   [3,8,12,7,15],
   [9,1,3,12,14],
   [12,4,3,7,1],
   [3,13,1,2,11],
   [7,11,1,5,2],
   [0,4,9,10,13],
   [6,8,0,12,5],
   [6,1,4,14,13],
   [2,14,6,3,9],
   [7,0,14,5,9],
   [11,15,10,12,6],
   [6,15,13,4,8,5,10,0,2],
   [0,5,11,12,15,1,8,2,4,10,6,9,13,7,14,3]]

def rows24 : List (List (Fin 16)) :=
  [[4,6,0],
   [15,6,12],
   [11,5,8,15],
   [2,5,12,4],
   [7,15,13,3],
   [7,5,6,8],
   [2,7,12,0],
   [3,12,11,6,9],
   [3,11,8,12,14],
   [13,14,9,10,7],
   [9,5,10,0,13],
   [10,14,1,15,3],
   [2,13,11,4,14],
   [4,9,2,11,1],
   [6,3,0,8,14],
   [6,1,3,5,13],
   [7,4,15,10,1],
   [9,1,5,0,7],
   [9,15,0,14,11],
   [13,10,12,2,8],
   [8,4,10,2,1],
   [1,13,4,3,8,10,6,2,15,5,14,7,11,0,9,12]]

def rows25 : List (List (Fin 16)) :=
  [[2,1,14],
   [0,9,7],
   [6,12,14,10],
   [13,4,14,3],
   [2,13,9,15],
   [8,12,10,5],
   [8,0,5,7],
   [11,3,9,6,0],
   [13,7,1,8,14],
   [12,5,13,11,7],
   [1,6,3,8,15],
   [9,14,5,11,2],
   [8,10,4,9,11],
   [12,9,1,10,3],
   [8,2,5,3,4],
   [2,12,15,11,6],
   [0,14,11,1,4],
   [10,0,13,15,7],
   [3,7,4,6,15],
   [0,2,4,12,1,5,6,13,10,15],
   [7,14,6,8,13,1,3,0,12,11,4,15,5,9,10,2]]

def keys : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,18,6),
   (0,0,17,11),
   (0,1,17,7),
   (0,2,16,8),
   (0,3,15,9),
   (0,4,16,0),
   (0,4,14,10),
   (0,5,14,6),
   (0,5,13,11),
   (1,0,17,8),
   (1,1,16,9),
   (1,2,17,0),
   (1,2,15,10),
   (1,3,15,6),
   (1,3,14,11),
   (1,4,14,7),
   (1,5,13,8),
   (2,0,18,0),
   (2,0,16,10),
   (2,1,16,6),
   (2,1,15,11),
   (2,2,15,7),
   (2,3,14,8),
   (2,4,13,9),
   (2,5,14,0),
   (2,5,12,10)]

end BHP.Smallish16Data
end

/- Smallish16Checked -/
section
namespace BHP.Smallish16Data
open SimpleGraph AlspachConjecture Certificate

theorem witness0 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 0 18 6 := by
  refine ⟨family graph rows0, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness1 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 0 17 11 := by
  refine ⟨family graph rows1, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness2 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 1 17 7 := by
  refine ⟨family graph rows2, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness3 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 2 16 8 := by
  refine ⟨family graph rows3, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness4 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 3 15 9 := by
  refine ⟨family graph rows4, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness5 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 4 16 0 := by
  refine ⟨family graph rows5, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness6 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 4 14 10 := by
  refine ⟨family graph rows6, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness7 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 5 14 6 := by
  refine ⟨family graph rows7, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness8 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 0 5 13 11 := by
  refine ⟨family graph rows8, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness9 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 0 17 8 := by
  refine ⟨family graph rows9, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness10 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 1 16 9 := by
  refine ⟨family graph rows10, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness11 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 2 17 0 := by
  refine ⟨family graph rows11, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness12 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 2 15 10 := by
  refine ⟨family graph rows12, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness13 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 3 15 6 := by
  refine ⟨family graph rows13, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness14 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 3 14 11 := by
  refine ⟨family graph rows14, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness15 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 4 14 7 := by
  refine ⟨family graph rows15, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness16 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 1 5 13 8 := by
  refine ⟨family graph rows16, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness17 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 0 18 0 := by
  refine ⟨family graph rows17, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness18 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 0 16 10 := by
  refine ⟨family graph rows18, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness19 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 1 16 6 := by
  refine ⟨family graph rows19, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness20 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 1 15 11 := by
  refine ⟨family graph rows20, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness21 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 2 15 7 := by
  refine ⟨family graph rows21, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness22 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 3 14 8 := by
  refine ⟨family graph rows22, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness23 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 4 13 9 := by
  refine ⟨family graph rows23, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness24 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 5 14 0 := by
  refine ⟨family graph rows24, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem witness25 :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧ lengths C = shape 16 2 5 12 10 := by
  refine ⟨family graph rows25, decompose graph ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem certified {t f p k : ℕ} (h : (t,f,p,k) ∈ keys) :
    ∃ C : Multiset (Cycle graph), IsCycleDecomposition graph C ∧
      lengths C = shape 16 t f p k := by
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact witness0
  · exact witness1
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25

end BHP.Smallish16Data
end

/- SmallishSearch -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private theorem keys_15 : ∀ (t : Fin 3) (f : Fin 6) (k : Fin 12),
    ((k : ℕ) = 0 ∨ 6 ≤ (k : ℕ)) → (k : ℕ) ≤ 10 →
    2*(f:ℕ) + 6 ≤ 15 → 3*(t:ℕ) + 10 ≤ 15 →
    ∀ p : Fin 23, 3 ≤ (p:ℕ) → 3*(t:ℕ) + 4*(f:ℕ) + 5*(p:ℕ) + (k:ℕ) + 15 = 105 →
    ((t:ℕ),(f:ℕ),(p:ℕ),(k:ℕ)) ∈ Smallish15Data.keys := by decide +kernel

theorem smallish_15 {a : Multiset ℕ} (ha : IsAncestorList 15 a)
    (hh : a.count 15 = 1) (hp : 3 ≤ a.count 5) : Realizes 15 a := by
  classical
  obtain ⟨k,hk,heq⟩ := one_ham_shape (by decide) ha hh
  have hk' : k ≤ 10 := by
    rcases hk with rfl | ⟨_,hu,hm⟩
    · decide
    · have := ha.five_gap (by omega) k
      have := Multiset.count_pos.mpr hm
      omega
  have hbudget : edgeBudget 15 = 105 := by decide
  have hsum : 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + k + 15 = 105 := by
    have h := (congrArg Multiset.sum heq).symm.trans (ha.total.trans hbudget)
    simp only [shape, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      Multiset.sum_singleton] at h
    split_ifs at h <;> simp only [Multiset.sum_zero, Multiset.sum_singleton] at h <;> omega
  have hf := ha.fives_fours hp
  have ht := ha.fives_threes (by omega)
  have hkey := keys_15 ⟨a.count 3,by omega⟩ ⟨a.count 4,by omega⟩ ⟨k,by omega⟩
    (hk.imp id (fun h => h.1)) hk' hf ht ⟨a.count 5,by omega⟩ hp hsum
  obtain ⟨C,hc,hl⟩ := Smallish15Data.certified hkey
  exact ⟨fun _ => ⟨C,hc,hl.trans heq.symm⟩,fun he => False.elim ((by decide : ¬ Even 15) he)⟩
private theorem keys_16 : ∀ (t : Fin 3) (f : Fin 6) (k : Fin 12),
    ((k : ℕ) = 0 ∨ 6 ≤ (k : ℕ)) → (k : ℕ) ≤ 11 →
    2*(f:ℕ) + 6 ≤ 16 → 3*(t:ℕ) + 10 ≤ 16 →
    ∀ p : Fin 23, 3 ≤ (p:ℕ) → 3*(t:ℕ) + 4*(f:ℕ) + 5*(p:ℕ) + (k:ℕ) + 16 = 112 →
    ((t:ℕ),(f:ℕ),(p:ℕ),(k:ℕ)) ∈ Smallish16Data.keys := by decide +kernel

private def searchLabels : Fin 16 ≃ Fin 8 × Bool := {
    toFun x := (⟨x.val/2,by omega⟩,decide (x.val%2 = 1))
    invFun := fun (i,b) => ⟨2*i.val + b.toNat,by cases b <;> simp <;> omega⟩
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by rintro ⟨i,b⟩; fin_cases i <;> cases b <;> rfl }

theorem smallish_16 {a : Multiset ℕ} (ha : IsAncestorList 16 a)
    (hh : a.count 16 = 1) (hp : 3 ≤ a.count 5) : Realizes 16 a := by
  classical
  obtain ⟨k,hk,heq⟩ := one_ham_shape (by decide) ha hh
  have hk' : k ≤ 11 := by
    rcases hk with rfl | ⟨_,hu,hm⟩
    · decide
    · have := ha.five_gap (by omega) k
      have := Multiset.count_pos.mpr hm
      omega
  have hbudget : edgeBudget 16 = 112 := by decide
  have hsum : 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + k + 16 = 112 := by
    have h := (congrArg Multiset.sum heq).symm.trans (ha.total.trans hbudget)
    simp only [shape, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      Multiset.sum_singleton] at h
    split_ifs at h <;> simp only [Multiset.sum_zero, Multiset.sum_singleton] at h <;> omega
  have hf := ha.fives_fours hp
  have ht := ha.fives_threes (by omega)
  have hkey := keys_16 ⟨a.count 3,by omega⟩ ⟨a.count 4,by omega⟩ ⟨k,by omega⟩
    (hk.imp id (fun h => h.1)) hk' hf ht ⟨a.count 5,by omega⟩ hp hsum
  obtain ⟨C,hc,hl⟩ := Smallish16Data.certified hkey
  refine ⟨fun h => False.elim ((by decide : ¬ Odd 16) h),fun _ I hI => ?_⟩
  obtain ⟨r,hr⟩ := matching_coordinates I hI
  let q := searchLabels
  let g := q.trans r
  refine transport_decomposition g ?_ hc (hl.trans heq.symm)
  intro u v
  change u.val/2 ≠ v.val/2 ↔ g u ≠ g v ∧ ¬ I.Adj (r (q u)) (r (q v))
  rw [hr, g.injective.ne_iff]
  have hpq : (q u).1 = (q v).1 ↔ u.val/2 = v.val/2 := Fin.ext_iff
  constructor
  · intro h
    exact ⟨fun hu => h (hu ▸ rfl),fun hx => h (hpq.mp hx.1)⟩
  · rintro ⟨hne,hm⟩ h
    exact hm ⟨hpq.mpr h,fun hs => hne (q.injective (Prod.ext (hpq.mpr h) hs))⟩

end BHP
end

/- MainAtMostOneHam -/
section
namespace BHP

structure OneConstructions (n : ℕ) (a : Multiset ℕ) : Prop where
  smallish : 17 ≤ n → Smallish n (a.count 4) (a.count 5) → Realizes n a
  noFoursFives : ∀ t k, 0 < t → 3 ≤ k → k < n → a = Multiset.replicate t 3 + {k} + {n} → Realizes n a
  odd3with4 : Odd n → (n-5)/2 ≤ a.count 3 → 1 ≤ a.count 4 → Realizes n a
  odd3with5 : Odd n → (n-5)/2 ≤ a.count 3 → 1 ≤ a.count 5 → Realizes n a
  odd4 : Odd n → (n-3)/2 ≤ a.count 4 → Realizes n a
  odd5 : Odd n → (3*n-11)/2 ≤ a.count 5 → Realizes n a
  even3with4 : Even n → (3*n-14)/2 ≤ a.count 3 → 1 ≤ a.count 4 → Realizes n a
  even3with5 : Even n → (n-6)/2 ≤ a.count 3 → 1 ≤ a.count 5 → Realizes n a
  even4 : Even n → (n-2)/2 ≤ a.count 4 → Realizes n a
  even5 : Even n → 2*n-9 ≤ a.count 5 → Realizes n a

theorem main_lemma_one_ham_of_constructions {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1)
    (build : OneConstructions n a) : Realizes n a := by
  rcases Nat.even_or_odd n with he | ho
  · rcases one_even_threshold hn he ha hh with hs | h3 | h4 | h5
    · by_cases hlarge : 17 ≤ n
      · exact build.smallish hlarge hs
      · rcases (show n = 15 ∨ n = 16 by omega) with rfl|rfl
        · exact smallish_15 ha hh hs.2.1
        · exact smallish_16 ha hh hs.2.1
    · by_cases h4 : 1 ≤ a.count 4
      · exact build.even3with4 he h3 h4
      by_cases h5 : 1 ≤ a.count 5
      · exact build.even3with5 he (by omega) h5
      obtain ⟨t,k,ht,hk,hu,heq⟩ := triangles_and_one_length hn ha hh (by omega) (by omega) (by omega)
      exact build.noFoursFives t k ht hk hu heq
    · exact build.even4 he h4
    · exact build.even5 he h5
  · rcases one_odd_threshold hn ho ha hh with hs | h3 | h4 | h5
    · by_cases hlarge : 17 ≤ n
      · exact build.smallish hlarge hs
      · rcases (show n = 15 ∨ n = 16 by omega) with rfl|rfl
        · exact smallish_15 ha hh hs.2.1
        · exact smallish_16 ha hh hs.2.1
    · by_cases h4 : 1 ≤ a.count 4
      · exact build.odd3with4 ho h3 h4
      by_cases h5 : 1 ≤ a.count 5
      · exact build.odd3with5 ho h3 h5
      obtain ⟨t,k,ht,hk,hu,heq⟩ := triangles_and_one_length hn ha hh (by omega) (by omega) (by omega)
      exact build.noFoursFives t k ht hk hu heq
    · exact build.odd4 ho h4
    · exact build.odd5 ho h5

theorem main_lemma_at_most_one_ham_of_constructions {n : ℕ} (hn : 15 ≤ n)
    (h1 : AlspachHolds (n-1)) (h2 : AlspachHolds (n-2)) (h3 : AlspachHolds (n-3))
    (build : AlspachHolds (n-1) → AlspachHolds (n-2) → AlspachHolds (n-3) →
      ∀ a, IsAncestorList n a → a.count n = 1 → OneConstructions n a)
    {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n ≤ 1) : Realizes n a := by
  rcases Nat.eq_zero_or_pos (a.count n) with h | h
  · exact main_lemma_zero_hams hn h1 h2 ha h
  · have he : a.count n = 1 := by omega
    exact main_lemma_one_ham_of_constructions hn ha he (build h1 h2 h3 a ha he)

end BHP
end

/- OrderedPolygon -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem ordered_polygon {m : ℕ} [NeZero m] (hm : 3 ≤ m) {V : Type*} (f : Fin m ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = m ∧
      ∀ e, e ∈ c.edges ↔ ∃ i, s(f i,f (i+1)) = e := by
  obtain ⟨c,hl⟩ : ∃ c : Cycle (cycleGraph m), c.length = m := by
    obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
    exact ⟨⟨0,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩,cycleGraph.length_cycle⟩
  let q := Equiv.ofBijective (cyclicVertex c hl)
    (Finite.injective_iff_bijective.mp (cyclicVertex c hl).injective)
  let g : cycleGraph m →g completeGraph V := ⟨fun x => f (q.symm x),
    fun h => f.injective.ne (q.symm.injective.ne h.ne)⟩
  have hg : Function.Injective g := f.injective.comp q.symm.injective
  refine ⟨liftCycle g hg c,(Walk.length_map ..).trans hl,fun e => ?_⟩
  change e ∈ (c.walk.map g).edges ↔ _
  rw [Walk.edges_map,List.mem_map]
  have apply_q (i : Fin m) : g (cyclicVertex c hl i) = f i := by
    change f (q.symm (q i)) = f i
    simp
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨i,rfl⟩ := (cyclic_edges c hl d).mp hd
    exact ⟨i,by simp [apply_q]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(cyclic_edges c hl _).mpr ⟨i,rfl⟩,by simp [apply_q]⟩

theorem ordered_edge {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x y : Fin m} (hxy : x < y) :
    (∃ i : Fin m, s(i,i+1) = s(x,y)) ↔ x.val+1 = y.val ∨ x.val = 0 ∧ y.val+1 = m := by
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  have step (i : Fin m) : (i+1 : Fin m).val = if i.val+1 = m then 0 else i.val+1 := by
    rw [Fin.val_add,h1]
    split_ifs with h
    · rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [Sym2.eq_iff]
  constructor
  · rintro ⟨i,⟨rfl,h⟩|⟨rfl,h⟩⟩ <;> have hz := congrArg Fin.val h <;> rw [step] at hz <;>
      change _ < _ at hxy <;> split_ifs at hz <;> omega
  · rintro (h|⟨h,h'⟩)
    · exact ⟨x,Or.inl ⟨rfl,Fin.ext (by rw [step]; split_ifs <;> omega)⟩⟩
    · exact ⟨y,Or.inr ⟨rfl,Fin.ext (by rw [step,if_pos h',h])⟩⟩

end BHP
end

/- HamSquarePatch -/
section
namespace BHP.HamSquarePatch
open SimpleGraph AlspachConjecture

abbrev V (m : ℕ) := Fin (m+3)

def old {m} : Fin m ⊕ Unit → V m
  | .inl i => ⟨i.val,by omega⟩
  | .inr _ => ⟨m+1,by omega⟩

theorem old_inj {m} : Function.Injective (@old m) := by
  rintro (a|⟨⟩) (b|⟨⟩) h <;> have := congrArg Fin.val h <;> simp_all [old,Fin.ext_iff] <;> omega

theorem in_old {m} (v : V m) : (∃ u, old u = v) ↔ v.val ≠ m ∧ v.val ≠ m+2 := by
  constructor
  · rintro ⟨i|⟨⟩,rfl⟩ <;> simp [old]
    omega
  · intro h
    by_cases hlt : v.val < m
    · exact ⟨.inl ⟨_,hlt⟩,Fin.ext rfl⟩
    · exact ⟨.inr (),Fin.ext (by change m+1 = v.val; omega)⟩

private theorem quad {m} (v : Fin 4 → V m) (hv : Function.Injective v) :
    ∃ c : Cycle (completeGraph (V m)), c.length = 4 ∧
    ∀ e, e ∈ c.edges ↔ s(v 0,v 1) = e ∨ s(v 1,v 2) = e ∨ s(v 2,v 3) = e ∨ s(v 3,v 0) = e := by
  obtain ⟨c,hl,he⟩ := ordered_polygon (by decide : 3 ≤ 4) ⟨v,hv⟩
  refine ⟨c,hl,fun e => (he e).trans ?_⟩
  simp only [Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i,h⟩
    fin_cases i <;> first | exact Or.inl h | exact Or.inr (Or.inl h) |
      exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h))
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

private def outerMap {m} (i : Fin ((m-2)/2)) : Fin 4 → V m :=
  ![⟨m,by omega⟩,⟨2*i.val+1,by omega⟩,⟨m+2,by omega⟩,⟨2*i.val+2,by omega⟩]

private theorem outer_inj {m} (i : Fin ((m-2)/2)) : Function.Injective (outerMap i) := by
  intro x y h
  have := congrArg Fin.val h
  fin_cases x <;> fin_cases y <;> simp_all [outerMap] <;> omega

theorem outer {m : ℕ} (hm : Even m) (hm' : 3 ≤ m) :
    ∃ D : Multiset (Cycle (completeGraph (V m))), lengths D = Multiset.replicate ((m-2)/2) 4 ∧
      ∀ x y : V m, x < y → coverage D s(x,y) =
        if 1 ≤ x.val ∧ x.val+2 ≤ m ∧ (y.val = m ∨ y.val = m+2) then 1 else 0 := by
  classical
  choose Q hl he using fun i : Fin ((m-2)/2) => quad _ (outer_inj i)
  refine ⟨indexedFamily Q,by simpa using lengths_indexed Q hl,?_⟩
  intro x y hxy
  have hxy' : x.val < y.val := hxy
  rw [coverage_indexed]
  have memb (i : Fin ((m-2)/2)) : s(x,y) ∈ (Q i).edges ↔
      (x.val = 2*i.val+1 ∨ x.val = 2*i.val+2) ∧ (y.val = m ∨ y.val = m+2) := by
    rw [he]
    simp [outerMap,Fin.ext_iff]
    omega
  simp only [memb]
  split_ifs with hh
  · let j : Fin ((m-2)/2) := ⟨(x.val-1)/2,by obtain ⟨k,hk⟩ := hm; omega⟩
    have eq (i : Fin ((m-2)/2)) :
        ((x.val = 2*i.val+1 ∨ x.val = 2*i.val+2) ∧ (y.val = m ∨ y.val = m+2)) ↔ i = j := by
      rw [Fin.ext_iff]
      dsimp [j]
      omega
    simp only [eq,Finset.filter_eq',Finset.mem_univ,if_true,Finset.card_singleton]
  · have hnone (i : Fin ((m-2)/2)) :
        ¬ ((x.val = 2*i.val+1 ∨ x.val = 2*i.val+2) ∧ (y.val = m ∨ y.val = m+2)) := by omega
    simp [hnone]

private def coreMap (m : ℕ) : Fin 4 → V m :=
  ![⟨m,by omega⟩,⟨0,by omega⟩,⟨m-1,by omega⟩,⟨m+2,by omega⟩]

theorem core {m : ℕ} (hm : 3 ≤ m) :
    ∃ c : Cycle (completeGraph (V m)), c.length = 4 ∧ ∀ x y : V m, x < y →
      (s(x,y) ∈ c.edges ↔ (x.val = 0 ∧ (y.val = m ∨ y.val+1 = m)) ∨
        ((x.val+1 = m ∨ x.val = m) ∧ y.val = m+2)) := by
  have hinj : Function.Injective (coreMap m) := by
    intro x y h
    have := congrArg Fin.val h
    fin_cases x <;> fin_cases y <;> first | rfl | (dsimp [coreMap] at this; omega)
  obtain ⟨c,hl,he⟩ := quad _ hinj
  refine ⟨c,hl,fun x y hxy => ?_⟩
  have hxy' : x.val < y.val := hxy
  rw [he]
  simp only [Sym2.eq_iff,Fin.ext_iff]
  change (((m = x.val ∧ 0 = y.val) ∨ (m = y.val ∧ 0 = x.val)) ∨
    ((0 = x.val ∧ m-1 = y.val) ∨ (0 = y.val ∧ m-1 = x.val)) ∨
    ((m-1 = x.val ∧ m+2 = y.val) ∨ (m-1 = y.val ∧ m+2 = x.val)) ∨
    ((m+2 = x.val ∧ m = y.val) ∨ (m+2 = y.val ∧ m = x.val))) ↔ _
  omega

end BHP.HamSquarePatch
end

/- OnePredecessors -/
section
namespace BHP

private theorem prepare {n p : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 1) (hold : AlspachHolds p) (removed extra : Multiset ℕ)
    (hr : removed ≤ a) (hn : n ∈ removed)
    (hu : ∀ x ∈ a, x < n → x ≤ p) (hx : ∀ x ∈ extra, 3 ≤ x ∧ x ≤ p)
    (hs : edgeBudget n + extra.sum = edgeBudget p + removed.sum) :
    ∃ b, a = b + removed ∧ Realizes p (b + extra) := by
  let b := a - removed
  have hb : b + removed = a := tsub_add_cancel_of_le hr
  refine ⟨b,hb.symm,hold _ ?_ ?_⟩
  · intro x hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · have hm' : x ∈ a := hb ▸ Multiset.mem_add.mpr (.inl hm)
      have hbn : b.count n = 0 := by
        have hc := congrArg (Multiset.count n) hb
        rw [Multiset.count_add,hh] at hc
        have := Multiset.count_pos.mpr hn
        omega
      have hne : x ≠ n := fun eq => Multiset.count_eq_zero.mp hbn (eq ▸ hm)
      have h := ha.bounds x hm'
      exact ⟨h.1,hu x hm' (by omega)⟩
    · exact hx _ hm
  · have h := (congrArg Multiset.sum hb).trans ha.total
    rw [Multiset.sum_add] at h ⊢
    omega

private theorem gap {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) (h4 : 0 < a.count 4)
    (x : ℕ) (hm : x ∈ a) (hu : x < n) : x ≤ n-3 := by
  have := ha.four_gap h4 x
  have := Multiset.count_pos.mpr hm
  omega

private theorem enough {n c d t : ℕ} {a : Multiset ℕ} (hc : c ≠ n) (hd : d ≠ n)
    (hcd : c ≠ d) (ht : t ≤ a.count c) (hd' : 1 ≤ a.count d) (hn : 1 ≤ a.count n) :
    Multiset.replicate t c + {d} + {n} ≤ a := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega

private theorem enoughSquares {n t : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ht : t ≤ a.count 4) (hh : a.count n = 1) : Multiset.replicate t 4 + {n} ≤ a := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega

theorem prepare_odd3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3) (hd : 1 ≤ a.count 4)
    (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + (Multiset.replicate ((n-5)/2) 3 + {4} + {n}) ∧ Realizes (n-1) (b + ({n-2} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (fun _ _ h => by omega)
  · intro x hx
    simp only [Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).1 ho).1
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_odd3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3) (hd : 1 ≤ a.count 5)
    (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + (Multiset.replicate ((n-5)/2) 3 + {5} + {n}) ∧ Realizes (n-1) (b + ({n-1} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (fun _ _ h => by omega)
  · intro x hx
    simp only [Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).1 ho).1
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_even3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (3*n-14)/2 ≤ a.count 3) (hd : 1 ≤ a.count 4)
    (hold : AlspachHolds (n-3)) :
    ∃ b, a = b + (Multiset.replicate ((3*n-14)/2) 3 + {4} + {n}) ∧ Realizes (n-3) (b + ({n-4} + {n-4} + {n-3} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (gap ha hd)
  · intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).2 ho).2
    have hprev : Even (n-2) := by obtain ⟨k,hk⟩ := ho; exact ⟨k-1,by omega⟩
    have hdiff := ((predecessor_budgets (n := n-2) (by omega)).2 hprev).1
    rw [show n-2-1 = n-3 by omega] at hdiff
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_even3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-6)/2 ≤ a.count 3) (hd : 1 ≤ a.count 5)
    (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n}) ∧ Realizes (n-1) (b + ({n-2} + {n-1} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (fun _ _ h => by omega)
  · intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).2 ho).1
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_odd4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-3)/2 ≤ a.count 4)
    (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + (Multiset.replicate ((n-3)/2) 4 + {n}) ∧ Realizes (n-2) (b + ({n-3} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enoughSquares hn ht hh) (by simp) (fun x hx hu => by have := gap ha (by omega) x hx hu; omega)
  · intro x hx
    simp only [Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).1 ho).2
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_even4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-2)/2 ≤ a.count 4)
    (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + (Multiset.replicate ((n-2)/2) 4 + {n}) ∧ Realizes (n-2) (b + ({3} + {n-3} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enoughSquares hn ht hh) (by simp) (fun x hx hu => by have := gap ha (by omega) x hx hu; omega)
  · intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).2 ho).2
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

end BHP
end

/- HamOddSquares -/
section
namespace BHP
open SimpleGraph AlspachConjecture HamSquarePatch

private theorem image_eq {m} {U : Type*} (q : Fin m ⊕ Unit ≃ U)
    (g : completeGraph U →g completeGraph (V m)) (hg : ∀ u, g u = old (q.symm u))
    {x y : V m} (hxy : x < y) :
    (∃ e ∈ (completeGraph U).edgeSet, e.map g = s(x,y)) ↔
    (x.val ≠ m ∧ x.val ≠ m+2) ∧ (y.val ≠ m ∧ y.val ≠ m+2) := by
  rw [image_edge_iff]
  constructor
  · rintro ⟨u,v,rfl,rfl,_⟩
    exact ⟨(in_old _).mp ⟨_,(hg u).symm⟩,(in_old _).mp ⟨_,(hg v).symm⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨u,rfl⟩ := (in_old _).mpr hx
    obtain ⟨v,rfl⟩ := (in_old _).mpr hy
    exact ⟨q u,q v,by simp [hg],by simp [hg],q.injective.ne (fun h => hxy.ne (h ▸ rfl))⟩

private theorem initial_ring {m} [NeZero m] (hm : 3 ≤ m) {x y : V m} (hxy : x < y) :
    (∃ i : Fin m, s(old (.inl i),old (.inl (i+1))) = s(x,y)) ↔
    y.val < m ∧ (x.val+1 = y.val ∨ x.val = 0 ∧ y.val+1 = m) := by
  have emb : Function.Injective (fun i : Fin m => old (.inl i)) :=
    old_inj.comp Sum.inl_injective
  have elim (i : Fin m) (e : s(old (.inl i),old (.inl (i+1))) = s(x,y)) : y.val < m := by
    rcases Sym2.eq_iff.mp e with ⟨_,rfl⟩|⟨rfl,_⟩
    · exact (i+1).isLt
    · exact i.isLt
  by_cases hy : y.val < m
  · let a : Fin m := ⟨x.val,lt_trans hxy hy⟩
    let b : Fin m := ⟨y.val,hy⟩
    have aux (i : Fin m) : s(old (.inl i),old (.inl (i+1))) = s(x,y) ↔ s(i,i+1) = s(a,b) :=
      (Sym2.map.injective emb).eq_iff (a := s(i,i+1)) (b := s(a,b))
    simp only [aux,ordered_edge hm (show a < b from hxy),hy,true_and,a,b]
  · simp only [hy,false_and,iff_false,not_exists]
    exact fun i hi => hy (elim i hi)

private theorem extend_odd_ring {m : ℕ} (hm : 3 ≤ m) (he : Even m)
    (b : Multiset ℕ) (hb : Realizes (m+1) (b + {m})) :
    Realizes (m+3) (b + (Multiset.replicate (m/2) 4 + {m+3})) := by
  classical
  let : NeZero m := ⟨by omega⟩
  have ho : Odd (m+1) := by obtain ⟨k,hk⟩ := he; exact ⟨k,by omega⟩
  obtain ⟨C,hC,hL⟩ := hb.1 ho
  obtain ⟨c,D,rfl,hl,hD⟩ := extract_cycle hL
  obtain ⟨q,hq⟩ := extend_labels (B := Unit) (cyclicVertex c hl) (by simp)
  let g : completeGraph (Fin (m+1)) →g completeGraph (V m) :=
    ⟨fun u => old (q.symm u),fun h => old_inj.ne (q.symm.injective.ne h)⟩
  have hg : Function.Injective g := old_inj.comp q.symm.injective
  have app (i : Fin m) : g (cyclicVertex c hl i) = old (.inl i) := by
    change old (q.symm _) = _
    rw [← hq,q.symm_apply_apply]
  have ring (x y : V m) (hxy : x < y) : s(x,y) ∈ (liftCycle g hg c).edges ↔
      y.val < m ∧ (x.val+1 = y.val ∨ x.val = 0 ∧ y.val+1 = m) := by
    change s(x,y) ∈ (c.walk.map g).edges ↔ _
    rw [Walk.edges_map,List.mem_map,← initial_ring hm hxy]
    constructor
    · rintro ⟨e,hm',he'⟩
      obtain ⟨i,rfl⟩ := (cyclic_edges c hl e).mp hm'
      exact ⟨i,by simpa [app] using he'⟩
    · rintro ⟨i,hi⟩
      refine ⟨_,(cyclic_edges c hl _).mpr ⟨i,rfl⟩,?_⟩
      simpa [app] using hi
  obtain ⟨H,hlen,hH⟩ := ordered_polygon (by omega : 3 ≤ m+3) (Function.Embedding.refl (V m))
  obtain ⟨S,slen,hS⟩ := core hm
  obtain ⟨F,flen,hF⟩ := outer he hm
  let E := D.map (liftCycle g hg)
  let B := H ::ₘ S ::ₘ (E + F)
  have cov (x y : V m) (hxy : x < y) : coverage B s(x,y) = 1 := by
    have old_cov := coverage_lift g hg hC s(x,y)
    simp only [Multiset.map_cons,coverage_cons,ring _ _ hxy,image_eq q g (fun _ => rfl) hxy] at old_cov
    have newH : s(x,y) ∈ H.edges ↔ x.val+1 = y.val ∨ x.val = 0 ∧ y.val+1 = m+3 :=
      (hH _).trans (ordered_edge (by omega) hxy)
    change coverage (H ::ₘ S ::ₘ (E + F)) _ = _
    simp only [coverage_cons,coverage_add,hF _ _ hxy,hS _ _ hxy,newH]
    change (if _ then 1 else 0) + coverage E _ = _ at old_cov
    have hx := x.isLt
    have hy := y.isLt
    have hxy' : x.val < y.val := hxy
    split_ifs at old_cov ⊢ <;> omega
  have decomp : IsCycleDecomposition _ B := by
    apply (decomposition_iff_coverage _).mpr
    intro e he'
    induction e using Sym2.ind with
    | h x y =>
      have hne : x ≠ y := mem_edgeFinset.mp he'
      rcases lt_or_gt_of_ne hne with h|h
      · exact cov x y h
      · simpa only [Sym2.eq_swap] using cov y x h
  refine ⟨fun _ => ⟨B,decomp,?_⟩,?_⟩
  · have eL : lengths E = b := (lengths_lift g hg D).trans hD
    have addL : lengths (E+F) = lengths E + lengths F := Multiset.map_add ..
    have cL (c : Cycle (completeGraph (V m))) (D) : lengths (c ::ₘ D) = c.length ::ₘ lengths D := Multiset.map_cons ..
    simp only [B,cL]
    rw [hlen,slen,addL,eL,flen]
    have ar : m/2 = (m-2)/2+1 := by omega
    rw [ar,Multiset.replicate_add]
    simp only [Multiset.replicate_one,← Multiset.singleton_add]
    ac_rfl
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := he
    omega

theorem one_ham_odd4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-3)/2 ≤ a.count 4)
    (hold : AlspachHolds (n-2)) : Realizes n a := by
  obtain ⟨b,hb,hr⟩ := prepare_odd4 hn ho ha hh ht hold
  obtain ⟨k,hk⟩ := ho
  let m := n-3
  have e : Even m := ⟨k-1,by dsimp [m]; omega⟩
  have h := extend_odd_ring (by dsimp [m]; omega : 3 ≤ m) e b
    (show Realizes (m+1) (b+{m}) by rwa [show m+1 = n-2 by dsimp [m]; omega])
  rw [show m+3 = n by dsimp [m]; omega] at h
  exact hb ▸ h

end BHP
end

/- InsertVertex -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem insert_vertex {U : Type*} {G : SimpleGraph U} (c : Cycle G) :
    ∃ (x y : U) (P : List (Sym2 U)) (H : Cycle (completeGraph (Option U))),
      x = c.base ∧ G.Adj x y ∧ s(x,y) ∉ P ∧ c.edges = s(x,y) :: P ∧
      H.length = c.length+1 ∧ H.edges = s(some x,none) :: s(none,some y) :: P.map (Sym2.map some) := by
  obtain ⟨x,w,hw⟩ := c
  cases w with
  | nil => exact (hw.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g : G →g completeGraph (Option U) := ⟨some,fun h => Option.some_injective _ |>.ne h.ne⟩
    let rest := p.map g
    let middle : (completeGraph (Option U)).Walk none (some x) := .cons (v := some y) (by simp) rest
    let loop : (completeGraph (Option U)).Walk (some x) (some x) := .cons (by simp) middle
    have hp := (Walk.cons_isCycle_iff p h).mp hw
    have hpath : middle.IsPath := by
      apply Walk.IsPath.mk'
      change (none :: (p.map g).support).Nodup
      rw [Walk.support_map,List.nodup_cons]
      exact ⟨by simp [g],hp.1.support_nodup.map (Option.some_injective _)⟩
    have hlen : loop.length = (Walk.cons h p).length + 1 := by
      simp [loop,middle,rest]
    have hc : loop.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      exact ⟨by simpa [loop] using hpath,by have := hw.three_le_length; omega⟩
    exact ⟨x,y,p.edges,⟨_,loop,hc⟩,rfl,h,hp.2,rfl,hlen,by simp [Cycle.edges,loop,middle,rest,g]⟩

end BHP
end

/- CycleTrade -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem pair_trade {V : Type*} {G : SimpleGraph V} (c d c' d' : Cycle G)
    (h : (c.edges : Multiset (Sym2 V)) + d.edges = (c'.edges : Multiset (Sym2 V)) + d'.edges)
    (R : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ d ::ₘ R) e = coverage (c' ::ₘ d' ::ₘ R) e := by
  classical
  have flag (z : Cycle G) :
      (if e ∈ z.edges then 1 else 0) = (z.edges : Multiset (Sym2 V)).count e := by
    rw [Multiset.coe_count]
    split_ifs with he
    · exact (List.count_eq_one_of_mem (l := z.edges) z.isCycle.edges_nodup he).symm
    · exact (List.count_eq_zero_of_not_mem he).symm
  have hc := congrArg (Multiset.count e) h
  simp only [Multiset.count_add] at hc
  simp only [coverage_cons,flag,← Nat.add_assoc,hc]

namespace CycleTrade

private def poly4 : Cycle (completeGraph (Fin 4)) :=
  (Certificate.readCycle (completeGraph (Fin 4)) [0,1,2,3]).get (by decide)

private def poly5 : Cycle (completeGraph (Fin 5)) :=
  (Certificate.readCycle (completeGraph (Fin 5)) [0,1,2,3,4]).get (by decide)

theorem square {V : Type*} (f : Fin 4 ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = 4 ∧
      c.edges = [s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 0)] := by
  let g : completeGraph (Fin 4) →g completeGraph V := ⟨f,fun h => f.injective.ne h⟩
  refine ⟨liftCycle g f.injective poly4,(Walk.length_map ..).trans rfl,?_⟩
  exact (Walk.edges_map ..).trans rfl

theorem pentagon {V : Type*} (f : Fin 5 ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = 5 ∧
      c.edges = [s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 4),s(f 4,f 0)] := by
  let g : completeGraph (Fin 5) →g completeGraph V := ⟨f,fun h => f.injective.ne h⟩
  refine ⟨liftCycle g f.injective poly5,(Walk.length_map ..).trans rfl,?_⟩
  exact (Walk.edges_map ..).trans rfl

end CycleTrade
end BHP
end

/- NearHamilton -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem unique_missing {U : Type*} [Fintype U] {G : SimpleGraph U} (c : Cycle G)
    (h : c.length+1 = Fintype.card U) : ∃! w : U, w ∉ c.walk.support := by
  classical
  let s := c.walk.support.tail.toFinset
  have hs : s.card = c.length := by
    rw [List.toFinset_card_of_nodup c.isCycle.support_nodup,List.length_tail,c.walk.length_support]
    rfl
  have hc : sᶜ.card = 1 := by rw [Finset.card_compl,hs]; omega
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
  have ch (u : U) : u ∉ c.walk.support ↔ u = w := by
    have cp : u ∈ sᶜ ↔ u = w := by simp [hw]
    rw [← cp,Finset.mem_compl]
    apply not_congr
    rw [c.walk.mem_support_iff]
    change (u = c.base ∨ u ∈ c.walk.support.tail) ↔ u ∈ c.walk.support.tail.toFinset
    simp only [List.mem_toFinset]
    exact ⟨fun h => h.elim (fun e => e ▸ c.walk.end_mem_tail_support c.isCycle.not_nil) id,Or.inr⟩
  exact ⟨w,(ch w).mpr rfl,fun u hu => (ch u).mp hu⟩

theorem insert_two_vertices {U : Type*} {G : SimpleGraph U} (c : Cycle G) (w : U)
    (hw : w ∉ c.walk.support) :
    ∃ (y : U) (P : List (Sym2 U)) (H : Cycle (completeGraph (Option U))),
      G.Adj c.base y ∧ s(c.base,y) ∉ P ∧ c.edges = s(c.base,y) :: P ∧
      H.length = c.length+2 ∧ H.edges = s(some c.base,some w) :: s(some w,none) ::
        s(none,some y) :: P.map (Sym2.map some) := by
  obtain ⟨x,p,hp⟩ := c
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g : G →g completeGraph (Option U) := ⟨some,fun h => (Option.some_injective _).ne h.ne⟩
    have hn : w ≠ x ∧ w ∉ p.support := by simpa using hw
    let mid : (completeGraph (Option U)).Walk (some w) (some x) :=
      .cons (v := none) (by simp) (.cons (v := some y) (by simp) (p.map g))
    let loop : (completeGraph (Option U)).Walk (some x) (some x) :=
      .cons (by exact (Option.some_injective _).ne hn.1.symm) mid
    have rest := (Walk.cons_isCycle_iff p h).mp hp
    have path : mid.IsPath := by
      apply Walk.IsPath.mk'
      change (some w :: none :: (p.map g).support).Nodup
      rw [Walk.support_map]
      simp [g,hn.2,rest.1.support_nodup.map (Option.some_injective _)]
    have hl : loop.length = (Walk.cons h p).length+2 := by simp [loop,mid]
    have hc : loop.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [loop] using path,by have := hp.three_le_length; omega⟩
    exact ⟨y,p.edges,⟨_,loop,hc⟩,h,rest.2,rfl,hl,by simp [Cycle.edges,loop,mid,g]⟩

end BHP
end

/- HamTrianglePentagon -/
section
namespace BHP.HamTrianglePentagon
open SimpleGraph AlspachConjecture

def parts (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def mate {k} (p : Fin k × Bool) := (p.1,!p.2)

private def pentEdges {k} (x y : Fin k × Bool) : List (Sym2 (Option (Fin k × Bool))) :=
  [s(none,some (mate x)),s(some (mate x),some x),s(some x,some y),
   s(some y,some (mate y)),s(some (mate y),none)]

private theorem patch {k} (x y : Fin k × Bool) (hxy : x.1 ≠ y.1) :
    ∃ c : Cycle (completeGraph (Option (Fin k × Bool))), c.length = 5 ∧ c.edges = pentEdges x y := by
  let f : Fin 5 → Option (Fin k × Bool) := ![none,some (mate x),some x,some y,some (mate y)]
  have inj : Function.Injective f := by
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    change i ≠ j at hxy
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [f,mate,Ne.symm hxy]
  exact CycleTrade.pentagon ⟨f,inj⟩

private abbrev remaining {k} (x y : Fin k × Bool) :=
  {i : Fin k // i ≠ x.1 ∧ i ≠ y.1}

private def others {k} (x y : Fin k × Bool) : remaining x y × Bool ↪ Fin k × Bool :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl Bool)

private theorem card_other {k} {x y : Fin k × Bool} (hxy : x.1 ≠ y.1) :
    Fintype.card (remaining x y) = k-2 := by
  classical
  let s : Finset (Fin k) := {x.1,y.1}
  have eq : remaining x y ≃ (sᶜ : Finset (Fin k)) := Equiv.subtypeEquivProp (by simp [s])
  rw [Fintype.card_congr eq,Fintype.card_coe,Finset.card_compl]
  simp [s,hxy]

private theorem region_old {k} (x y u v : Fin k × Bool) :
    fanRegion (others x y) (some u) (some v) ↔
      u.1 ≠ x.1 ∧ u.1 ≠ y.1 ∧ u.1 = v.1 ∧ u.2 ≠ v.2 := by
  change (∃ i : remaining x y, s((i.val,false),(i.val,true)) = s(u,v)) ↔ _
  constructor
  · rintro ⟨i,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [i.property.1,i.property.2]
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨⟨u.1,h1,h2⟩,?_⟩
    rcases u with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    cases b <;> cases c <;> simp_all

private theorem region_new {k} (x y u : Fin k × Bool) :
    fanRegion (others x y) none (some u) ↔ u.1 ≠ x.1 ∧ u.1 ≠ y.1 := by
  change (∃ p, (others x y) p = u) ↔ _
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    exact i.property
  · exact fun h => ⟨(⟨u.1,h⟩,u.2),rfl⟩

private theorem matched {k} (p u v : Fin k × Bool) (hne : u ≠ v) :
    s(mate p,p) = s(u,v) ↔ u.1 = p.1 ∧ v.1 = p.1 := by
  rcases p with ⟨i,b⟩
  rcases u with ⟨j,c⟩
  rcases v with ⟨l,d⟩
  cases b <;> cases c <;> cases d <;> simp_all [mate] <;> grind

private def Trade {k} (c : Cycle (parts k)) (long short : ℕ) : Prop :=
  ∀ x y P (H Q : Cycle (completeGraph (Option (Fin k × Bool)))),
    x = c.base → x.1 ≠ y.1 → c.edges = s(x,y) :: P → H.length = c.length+1 →
    H.edges = s(some x,none) :: s(none,some y) :: P.map (Sym2.map some) →
    Q.length = 5 → Q.edges = pentEdges x y →
    ∃ J K : Cycle (completeGraph (Option (Fin k × Bool))), J.length = long ∧ K.length = short ∧
      (J.edges : Multiset (Sym2 (Option (Fin k × Bool)))) + K.edges =
        (H.edges : Multiset (Sym2 (Option (Fin k × Bool)))) + Q.edges

set_option maxHeartbeats 800000 in
private theorem assemble {k} {D : Multiset (Cycle (parts k))}
    {c : Cycle (parts k)} (hC : open Classical in IsCycleDecomposition _ (c ::ₘ D)) :
    ∀ {long short}, Trade c long short →
    ∃ B : Multiset (Cycle (completeGraph (Option (Fin k × Bool)))),
      (open Classical in IsCycleDecomposition _ B) ∧
      lengths B = lengths D + (Multiset.replicate (k-2) 3 + {short} + {long}) := by
  classical
  intro long short trade
  obtain ⟨x,y,P,H,hbase,hxy,hnP,hOld,hH,hEdges⟩ := insert_vertex c
  change x.1 ≠ y.1 at hxy
  obtain ⟨Q,hQ,hEqQ⟩ := patch x y hxy
  have hQE (e) : e ∈ Q.edges ↔ s(none,some (mate x)) = e ∨ s(some (mate x),some x) = e ∨
      s(some x,some y) = e ∨ s(some y,some (mate y)) = e ∨ s(some (mate y),none) = e := by
    rw [hEqQ]
    simp only [pentEdges,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  obtain ⟨T,hT,hTE⟩ := matching_fan (others x y)
  let g : parts k →g completeGraph (Option (Fin k × Bool)) :=
    ⟨some,fun h => (Option.some_injective _).ne h.ne⟩
  have hg : Function.Injective g := Option.some_injective _
  let E := D.map (liftCycle g hg)
  let B := H ::ₘ Q ::ₘ (E+T)
  have old_im (u v : Fin k × Bool) :
      (∃ d ∈ (parts k).edgeSet, d.map g = s(some u,some v)) ↔ u.1 ≠ v.1 := by
    rw [image_edge_iff]
    change (∃ a b, some a = some u ∧ some b = some v ∧ a.1 ≠ b.1) ↔ _
    simp
  have adj_im (u : Fin k × Bool) :
      ¬ ∃ d ∈ (parts k).edgeSet, d.map g = s(none,some u) := by
    rw [image_edge_iff]
    simp [g]
  have mem (L : List (Sym2 (Fin k × Bool))) (u v : Fin k × Bool) :
      s(some u,some v) ∈ L.map (Sym2.map some) ↔ s(u,v) ∈ L :=
    by
      change (Sym2.map some s(u,v)) ∈ L.map (Sym2.map some) ↔ s(u,v) ∈ L
      exact List.mem_map_of_injective (Sym2.map.injective (Option.some_injective _))
  have not_mem (L : List (Sym2 (Fin k × Bool))) (u : Fin k × Bool) :
      s(none,some u) ∉ L.map (Sym2.map some) := by
    rintro h
    obtain ⟨z,_,hz⟩ := List.mem_map.mp h
    induction z using Sym2.ind with
    | h p q => simp at hz
  have oldEdges : (liftCycle g hg c).edges = c.edges.map (Sym2.map some) := Walk.edges_map ..
  have both (u v : Fin k × Bool) (huv : u ≠ v) : coverage B s(some u,some v) = 1 := by
    have oc := coverage_lift g hg hC s(some u,some v)
    simp only [Multiset.map_cons,coverage_cons,oldEdges,mem,hOld,List.mem_cons,old_im] at oc
    change (if _ then 1 else 0) + coverage E _ = _ at oc
    have qeq : s(some u,some v) ∈ Q.edges ↔ s(x,y) = s(u,v) ∨
        (u.1 = x.1 ∧ v.1 = x.1) ∨ (u.1 = y.1 ∧ v.1 = y.1) := by
      rw [hQE]
      have inj (a b : Fin k × Bool) : s(some a,some b) = s(some u,some v) ↔ s(a,b) = s(u,v) :=
        (Sym2.map.injective (Option.some_injective _)).eq_iff (a := s(a,b)) (b := s(u,v))
      simp only [inj,matched _ _ _ huv,show s(y,mate y) = s(mate y,y) from Sym2.eq_swap]
      have hz (p : Fin k × Bool) : s(none,some p) ≠ s(some u,some v) := by simp
      simp only [hz,show s(some (mate y),none) = s(none,some (mate y)) from Sym2.eq_swap,false_or,or_false]
      tauto
    have hHam : s(some u,some v) ∈ H.edges ↔ s(u,v) ∈ P := by
      simp [hEdges,mem]
    change coverage (H ::ₘ Q ::ₘ (E+T)) _ = _
    simp only [coverage_cons,coverage_add,hTE,region_old,hHam,qeq]
    have hne : u.1 = v.1 → u.2 ≠ v.2 := fun h h' => huv (Prod.ext h h')
    by_cases eq : s(x,y) = s(u,v)
    · have hnp : s(u,v) ∉ P := eq ▸ hnP
      have hdiff : u.1 ≠ v.1 := by rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
      have hr : s(u,v) = s(x,y) := eq.symm
      split_ifs at oc ⊢ <;> grind
    · have hr := Ne.symm eq
      split_ifs at oc ⊢ <;> grind
  have cross (u : Fin k × Bool) : coverage B s(none,some u) = 1 := by
    have oc := coverage_lift g hg hC s(none,some u)
    simp only [Multiset.map_cons,coverage_cons,oldEdges,not_mem,adj_im,if_false,zero_add] at oc
    change coverage E _ = 0 at oc
    change coverage (H ::ₘ Q ::ₘ (E+T)) _ = _
    simp only [coverage_cons,coverage_add,hTE,region_new,oc,hEdges,List.mem_cons,not_mem,hQE]
    clear * - x y u hxy
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,d⟩
    rcases u with ⟨l,z⟩
    change i ≠ j at hxy
    by_cases hi : l = i <;> by_cases hj : l = j
    all_goals cases b <;> cases d <;> cases z <;> simp_all [mate] <;> grind
  obtain ⟨J,K,hj,hk,htrade⟩ := trade x y P H Q hbase hxy hOld hH hEdges hQ hEqQ
  refine ⟨J ::ₘ K ::ₘ (E+T),(decomposition_iff_coverage _).mpr ?_,?_⟩
  · intro e he
    rw [pair_trade _ _ _ _ htrade]
    induction e using Sym2.ind with
    | h u v =>
      have hne : u ≠ v := mem_edgeFinset.mp he
      cases u with
      | none =>
        cases v with
        | none => exact (hne rfl).elim
        | some v => exact cross v
      | some u =>
        cases v with
        | none => simpa only [Sym2.eq_swap] using cross u
        | some v => exact both _ _ (fun h => hne (congrArg some h))
  · have cL (d : Cycle (completeGraph (Option (Fin k × Bool)))) (A) :
        lengths (d ::ₘ A) = d.length ::ₘ lengths A := Multiset.map_cons ..
    have lET : lengths (E+T) = lengths E + lengths T := Multiset.map_add ..
    rw [cL,cL,lET,hT,card_other hxy,hk,hj]
    change _ ::ₘ _ ::ₘ (lengths (D.map _) + _) = _
    rw [lengths_lift]
    simp only [← Multiset.singleton_add]
    ac_rfl

private theorem near_trade {k} (c : Cycle (parts k)) (hw : mate c.base ∉ c.walk.support) :
    Trade c (c.length+2) 4 := by
  intro x y P H Q hbase hxy hc hH hHE hQ hQE
  subst x
  obtain ⟨y',P',J,_,_,hc',hj,hJE⟩ := insert_two_vertices c (mate c.base) hw
  have eq := List.cons.inj (hc'.symm.trans hc)
  have ey : y' = y := by rcases Sym2.eq_iff.mp eq.1 with h|h <;> grind
  subst y'
  have ep : P' = P := eq.2
  subst P'
  let f : Fin 4 → Option (Fin k × Bool) := ![none,some c.base,some y,some (mate y)]
  have inj : Function.Injective f := by
    intro u v h
    have ha : c.base ≠ y := fun he => hxy (he ▸ rfl)
    have hb : c.base ≠ mate y := fun he => hxy (show c.base.1 = (mate y).1 from congrArg Prod.fst he)
    have hd : y ≠ mate y := by rcases y with ⟨i,b⟩; cases b <;> simp [mate]
    fin_cases u <;> fin_cases v <;> simp_all [f,Ne.symm ha,Ne.symm hb,Ne.symm hd]
  obtain ⟨K,hk,hKE⟩ := CycleTrade.square ⟨f,inj⟩
  refine ⟨J,K,hj,hk,?_⟩
  rw [hJE,hKE,hHE,hQE]
  change ((s(some c.base,some (mate c.base)) :: s(some (mate c.base),none) :: s(none,some y) ::
    List.map (Sym2.map some) P) : Multiset (Sym2 (Option (Fin k × Bool)))) +
    ([s(none,some c.base),s(some c.base,some y),s(some y,some (mate y)),s(some (mate y),none)] : List (Sym2 (Option (Fin k × Bool)))) = _
  simp only [pentEdges,← Multiset.cons_coe,← Multiset.singleton_add]
  rw [show s(some c.base,some (mate c.base)) = s(some (mate c.base),some c.base) from Sym2.eq_swap,
    show s(some (mate c.base),none) = s(none,some (mate c.base)) from Sym2.eq_swap,
    show s(none,some c.base) = s(some c.base,none) from Sym2.eq_swap]
  ac_rfl

private theorem rotate_missing {k} {c : Cycle (parts k)} {D : Multiset (Cycle (parts k))}
    (hC : open Classical in IsCycleDecomposition _ (c ::ₘ D))
    (hl : c.length+1 = Fintype.card (Fin k × Bool)) :
    ∃ c' : Cycle (parts k), (open Classical in IsCycleDecomposition _ (c' ::ₘ D)) ∧
      c'.length = c.length ∧ mate c'.base ∉ c'.walk.support := by
  classical
  obtain ⟨w,hw,unique⟩ := unique_missing c hl
  have hin : mate w ∈ c.walk.support := by
    by_contra h
    have eq := unique _ h
    rcases w with ⟨i,b⟩
    cases b <;> simp [mate] at eq
  let d : Cycle (parts k) := ⟨mate w,c.walk.rotate (mate w) hin,c.isCycle.rotate hin⟩
  have he (e) : e ∈ d.edges ↔ e ∈ c.edges := (c.walk.rotate_edges _ hin).perm.mem_iff
  refine ⟨d,(decomposition_iff_coverage _).mpr ?_,Walk.length_rotate ..,?_⟩
  · intro e hm
    have h := (decomposition_iff_coverage _).mp hC e hm
    by_cases hmem : e ∈ c.edges <;> simpa only [coverage_cons,he,hmem,if_false,if_true] using h
  · change mate (mate w) ∉ (c.walk.rotate _ hin).support
    have inv : mate (mate w) = w := by rcases w with ⟨i,b⟩; cases b <;> rfl
    simpa only [inv,Walk.mem_support_rotate_iff] using hw

theorem odd_extension {n : ℕ} (hn : 15 ≤ n) (ho : Odd n) (b : Multiset ℕ)
    (h : Realizes (n-1) (b+{n-1})) :
    Realizes n (b+(Multiset.replicate ((n-5)/2) 3 + {5} + {n})) := by
  classical
  obtain ⟨k,hk⟩ := ho
  let q : Fin (n-1) ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨C,hC,hL⟩ := h.2 ⟨k,by omega⟩ (pairMatching q) (pairMatching_perfect q)
  have adj (u v : Fin (n-1)) :
      (completeGraph _ \ (pairMatching q).spanningCoe).Adj u v ↔ (parts k).Adj (q u) (q v) := by
    change (u ≠ v ∧ ¬ ((q u).1 = (q v).1 ∧ (q u).2 ≠ (q v).2)) ↔ (q u).1 ≠ (q v).1
    constructor
    · exact fun hh h => hh.2 ⟨h,fun h' => hh.1 (q.injective (Prod.ext h h'))⟩
    · exact fun hh => ⟨fun h => hh (h ▸ rfl),fun h => hh h.1⟩
  obtain ⟨C',hC',hl'⟩ := transport_decomposition q adj hC hL
  obtain ⟨c,D,rfl,hl,hD⟩ := extract_cycle hl'
  have trade : Trade c (c.length+1) 5 := by
    intro x y P H Q _ _ _ hl _ hq _
    exact ⟨H,Q,hl,hq,rfl⟩
  obtain ⟨B,hB,hBL⟩ := assemble hC' trade
  let r : Option (Fin k × Bool) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun _ => transport_decomposition r (fun _ _ => r.injective.ne_iff.symm) hB ?_,?_⟩
  · rw [hBL,hD,hl,show k-2 = (n-5)/2 by omega,show n-1+1 = n by omega]
  · rintro ⟨j,hj⟩
    omega

theorem odd_square_extension {n : ℕ} (hn : 15 ≤ n) (ho : Odd n) (b : Multiset ℕ)
    (h : Realizes (n-1) (b+{n-2})) :
    Realizes n (b+(Multiset.replicate ((n-5)/2) 3 + {4} + {n})) := by
  classical
  obtain ⟨k,hk⟩ := ho
  let q : Fin (n-1) ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨C,hC,hL⟩ := h.2 ⟨k,by omega⟩ (pairMatching q) (pairMatching_perfect q)
  have adj (u v : Fin (n-1)) :
      (completeGraph _ \ (pairMatching q).spanningCoe).Adj u v ↔ (parts k).Adj (q u) (q v) := by
    change (u ≠ v ∧ ¬ ((q u).1 = (q v).1 ∧ (q u).2 ≠ (q v).2)) ↔ (q u).1 ≠ (q v).1
    constructor
    · exact fun hh h => hh.2 ⟨h,fun h' => hh.1 (q.injective (Prod.ext h h'))⟩
    · exact fun hh => ⟨fun h => hh (h ▸ rfl),fun h => hh h.1⟩
  obtain ⟨C',hC',hl'⟩ := transport_decomposition q adj hC hL
  obtain ⟨c,D,rfl,hl,hD⟩ := extract_cycle hl'
  obtain ⟨d,hd,hlen,hm⟩ := rotate_missing hC' (by simp [hl]; omega)
  obtain ⟨B,hB,hBL⟩ := assemble hd (near_trade d hm)
  let r : Option (Fin k × Bool) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun _ => transport_decomposition r (fun _ _ => r.injective.ne_iff.symm) hB ?_,?_⟩
  · rw [hBL,hD,hlen,hl,show k-2 = (n-5)/2 by omega,show n-2+2 = n by omega]
  · rintro ⟨j,hj⟩
    omega

end BHP.HamTrianglePentagon

namespace BHP

theorem one_ham_odd3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 5) (hold : AlspachHolds (n-1)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_odd3with5 hn ho ha hh ht hp hold
  exact HamTrianglePentagon.odd_extension hn ho b hb

theorem one_ham_odd3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 4) (hold : AlspachHolds (n-1)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_odd3with4 hn ho ha hh ht hp hold
  exact HamTrianglePentagon.odd_square_extension hn ho b hb

end BHP
end

/- IndexedMatchingFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def triVertex {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Fin 3 → Option U :=
  ![none,some (f (i,false)),some (f (i,true))]

private theorem tri_inj {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Function.Injective (triVertex f i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [triVertex,f.injective.eq_iff]

def fanTriangle {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Cycle (completeGraph (Option U)) :=
  liftCycle ⟨triVertex f i,fun h => (tri_inj f i).ne h⟩ (tri_inj f i) triangle

theorem fanTriangle_edges {ι U : Type*} (f : ι × Bool ↪ U) (i) :
    (fanTriangle f i).edges = [s(none,some (f (i,false))),s(some (f (i,false)),some (f (i,true))),
      s(some (f (i,true)),none)] := rfl

private theorem fan_index_unique {ι U : Type*} (f : ι × Bool ↪ U) {i j} {e}
    (hi : e ∈ (fanTriangle f i).edges) (hj : e ∈ (fanTriangle f j).edges) : i = j := by
  simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> simp_all [f.injective.eq_iff]

private theorem fan_union {ι U : Type*} (f : ι × Bool ↪ U) (p q : Option U) :
    (∃ i, s(p,q) ∈ (fanTriangle f i).edges) ↔ fanRegion f p q := by
  cases p with
  | none =>
    cases q with
    | none => simp [fanRegion,fanTriangle_edges]
    | some q =>
      simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false,fanRegion,Set.mem_range]
      constructor
      · rintro ⟨i,h⟩
        simp at h
        rcases h with h|h <;> first | exact ⟨(i,false),h.symm⟩ | exact ⟨(i,true),h.symm⟩
      · rintro ⟨⟨i,b⟩,rfl⟩
        cases b <;> exact ⟨i,by simp⟩
  | some p =>
    cases q with
    | none =>
      simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false,fanRegion,Set.mem_range]
      constructor
      · rintro ⟨i,h⟩
        simp at h
        rcases h with h|h <;> first | exact ⟨(i,false),h.symm⟩ | exact ⟨(i,true),h.symm⟩
      · rintro ⟨⟨i,b⟩,rfl⟩
        cases b <;> exact ⟨i,by simp⟩
    | some q =>
      simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false,fanRegion,pairEdge]
      apply exists_congr
      intro i
      simp
      tauto

theorem indexed_matching_fan {ι U : Type*} [Fintype ι] (f : ι × Bool ↪ U) (u v : Option U) :
    coverage (indexedFamily (fanTriangle f)) s(u,v) =
      (open Classical in if fanRegion f u v then 1 else 0) := by
  classical
  rw [coverage_indexed]
  by_cases h : fanRegion f u v
  · obtain ⟨i,hi⟩ := (fan_union f u v).mpr h
    have eq (j) : s(u,v) ∈ (fanTriangle f j).edges ↔ j = i :=
      ⟨fun hj => fan_index_unique f hj hi,fun hj => hj ▸ hi⟩
    rw [if_pos h]
    apply Finset.card_eq_one.mpr
    exact ⟨i,Finset.ext (fun j => by simp [eq])⟩
  · have hn (i) : s(u,v) ∉ (fanTriangle f i).edges := fun hi => h ((fan_union f u v).mp ⟨i,hi⟩)
    simp [h,hn]

end BHP
end

/- MatchingFanTrade -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem fan_trade {k : ℕ} {U : Type*} {G : SimpleGraph U} (f : Fin k × Bool ↪ U)
    (c : Cycle G) (g : G →g completeGraph (Option U)) (hg : Function.Injective g)
    (gs : ∀ u, g u = some u)
    (hc : ∀ y, s(c.base,y) ∈ c.edges →
      ∃ (p q : Fin k × Bool), f p = c.base ∧ f q = y ∧ p.1 ≠ q.1) :
    ∃ B : Multiset (Cycle (completeGraph (Option U))),
      lengths B = Multiset.replicate (k-2) 3 + {5} + {c.length+1} ∧
      ∀ e, coverage B e = coverage (liftCycle g hg c ::ₘ indexedFamily (fanTriangle f)) e := by
  classical
  obtain ⟨x,y,P,H,hx,_,_,he,hl,hE⟩ := insert_vertex c
  obtain ⟨⟨i,b⟩,⟨j,d⟩,hi,hj,hne⟩ := hc y (by rw [← hx,he]; simp)
  change i ≠ j at hne
  have hx' : f (i,b) = x := hi.trans hx.symm
  let v : Fin 5 → Option U :=
    ![none,some (f (i,!b)),some (f (i,b)),some (f (j,d)),some (f (j,!d))]
  have inj : Function.Injective v := by
    clear * - f i j hne b d v
    intro a c h
    fin_cases a <;> fin_cases c <;> simp_all [v,f.injective.eq_iff,Ne.symm hne]
  obtain ⟨K,hK,hKE⟩ := CycleTrade.pentagon ⟨v,inj⟩
  change K.edges = [s(none,some (f (i,!b))),s(some (f (i,!b)),some (f (i,b))),
    s(some (f (i,b)),some (f (j,d))),s(some (f (j,d)),some (f (j,!d))),s(some (f (j,!d)),none)] at hKE
  let un := (Finset.univ : Finset (Fin k)).val
  obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem (show i ∈ un from (Finset.mem_val.mpr (Finset.mem_univ i)))
  have hjr : j ∈ R := by
    have h : j ∈ un := Finset.mem_val.mpr (Finset.mem_univ j)
    rw [hr,Multiset.mem_cons] at h
    exact h.resolve_left hne.symm
  obtain ⟨S,hs⟩ := Multiset.exists_cons_of_mem hjr
  let L := S.map (fanTriangle f)
  have hsplit : indexedFamily (fanTriangle f) = fanTriangle f i ::ₘ fanTriangle f j ::ₘ L := by
    change un.map _ = _
    rw [hr,hs,Multiset.map_cons,Multiset.map_cons]
  have cards : S.card = k-2 := by
    have hc' : un.card = k := by simp [un]
    rw [hr,hs,Multiset.card_cons,Multiset.card_cons] at hc'
    omega
  have hlen : lengths L = Multiset.replicate (k-2) 3 := by
    change Multiset.map SimpleGraph.Cycle.length (S.map (fanTriangle f)) = _
    rw [Multiset.map_map,← cards]
    rw [show (SimpleGraph.Cycle.length ∘ fanTriangle f) = fun _ => 3 from funext (fun _ => rfl)]
    exact Multiset.map_const' _ _
  have hold : (liftCycle g hg c).edges = s(some x,some y) :: P.map (Sym2.map some) := by
    change (c.walk.map g).edges = _
    rw [Walk.edges_map]
    change c.edges.map (Sym2.map (⇑g)) = _
    rw [show (⇑g) = some from funext gs,he]
    rfl
  have comb : (H.edges : Multiset (Sym2 (Option U))) + K.edges =
      ((liftCycle g hg c).edges : Multiset (Sym2 (Option U))) + (fanTriangle f i).edges + ((fanTriangle f j).edges : Multiset (Sym2 (Option U))) := by
    rw [hE,hKE,hold,fanTriangle_edges,fanTriangle_edges,← hx',← hj]
    cases b <;> cases d <;>
      simp only [Bool.not_false,Bool.not_true,← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,
        add_zero,Sym2.eq_swap] <;> abel
  refine ⟨H ::ₘ K ::ₘ L,?_,fun e => ?_⟩
  · have consL (a : Cycle (completeGraph (Option U))) (D) :
        lengths (a ::ₘ D) = a.length ::ₘ lengths D := Multiset.map_cons ..
    rw [consL,consL,hlen,hl,hK]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have flag (z : Cycle (completeGraph (Option U))) :
        (if e ∈ z.edges then 1 else 0) = (z.edges : Multiset (Sym2 (Option U))).count e := by
      rw [Multiset.coe_count]
      split_ifs with h
      · exact (List.count_eq_one_of_mem (l := z.edges) z.isCycle.edges_nodup h).symm
      · exact (List.count_eq_zero_of_not_mem h).symm
    have co := congrArg (Multiset.count e) comb
    simp only [Multiset.count_add] at co
    simp only [hsplit,coverage_cons,← Nat.add_assoc]
    apply congrArg (· + coverage L e)
    simp only [← flag] at co
    split_ifs at co ⊢ <;> omega

end BHP
end

/- AvoidVertex -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem rebase_away {U : Type*} {G : SimpleGraph U} (c : Cycle G) (z : U) (hlen : 4 ≤ c.length) :
    ∃ d : Cycle G, d.length = c.length ∧ (∀ e, e ∈ d.edges ↔ e ∈ c.edges) ∧
      d.base ≠ z ∧ s(d.base,z) ∉ d.edges := by
  classical
  let m := c.length
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let f := cyclicVertex c (m := m) rfl
  have hsize : 4 ≤ m := hlen
  have hs (i : Fin m) : (i+1 : Fin m).val = if i.val+1 = m then 0 else i.val+1 := by
    have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
    rw [Fin.val_add,h1]
    split_ifs with h
    · rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have exists_i : ∃ i : Fin m, f i ≠ z ∧ s(f i,z) ∉ c.edges := by
    by_cases hz : z ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hz
      have h2 : i+1+1 ≠ i := by
        intro eq
        have hh := congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      have h3 : i+1+1+1 ≠ i := by
        intro eq
        have hh := congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      have hdiff : i+1+1 ≠ i+1 := by
        intro eq
        have hh := congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      refine ⟨i+1+1,f.injective.ne h2,?_⟩
      intro hm
      obtain ⟨j,hj⟩ := (cyclic_edges c (m := m) rfl _).mp hm
      change s(f j,f (j+1)) = s(f (i+1+1),f i) at hj
      simp only [Sym2.eq_iff,f.injective.eq_iff] at hj
      grind
    · refine ⟨0,(fun h => hz ⟨0,h⟩),?_⟩
      intro hm
      obtain ⟨j,hj⟩ := (cyclic_edges c (m := m) rfl _).mp hm
      rcases Sym2.eq_iff.mp hj with h|h
      · exact hz ⟨j+1,h.2⟩
      · exact hz ⟨j,h.1⟩
  obtain ⟨i,hi,he⟩ := exists_i
  have hmem : f i ∈ c.walk.support := c.walk.getVert_mem_support i.val
  let d : Cycle G := ⟨f i,c.walk.rotate (f i) hmem,c.isCycle.rotate hmem⟩
  have edge (e) : e ∈ d.edges ↔ e ∈ c.edges := (c.walk.rotate_edges _ hmem).perm.mem_iff
  exact ⟨d,Walk.length_rotate ..,edge,hi,fun hh => he ((edge _).mp hh)⟩

end BHP
end

/- EvenHamTriangle -/
section
namespace BHP.EvenHamTriangle
open SimpleGraph AlspachConjecture

private def extraPair (ι : Type*) : Option ((ι × Bool) ⊕ Unit) ≃ Option ι × Bool where
  toFun
    | none => (none,false)
    | some (.inr _) => (none,true)
    | some (.inl (i,b)) => (some i,b)
  invFun
    | (none,false) => none
    | (none,true) => some (.inr ())
    | (some i,b) => some (.inl (i,b))
  left_inv := by rintro (_| (⟨_,_⟩|⟨⟩)) <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_)⟩ <;> rfl

private def apart {V T : Type*} (p : V → T) : SimpleGraph V where
  Adj x y := p x ≠ p y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

set_option maxHeartbeats 1200000 in
theorem extend {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-1) ((b + {n-1}) + {n-2})) :
    Realizes n (b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n})) := by
  classical
  obtain ⟨t,ht⟩ := he
  obtain ⟨C,hC,hl⟩ := hb.1 ⟨t-1,by omega⟩
  obtain ⟨c,D,rfl,hcl,hD⟩ := extract_cycle hl
  obtain ⟨E,hE,hLE⟩ := remove_cycle_decomposition hC
  let k := (n-2)/2
  have hlen : c.length = 2*k := by dsimp [k]; omega
  obtain ⟨f,g,hr,hcy,hdis⟩ := alternating_pairs c hlen
  obtain ⟨q,hq⟩ := extend_labels (B := Unit) f (by simp [k]; omega)
  let enc := (Equiv.optionCongr q.symm).trans (extraPair (Fin k))
  let tag (x) := (enc x).1
  have tagN : tag none = none := rfl
  have tagL (i : Fin k) (v) : tag (some (q (.inl (i,v)))) = some i := by
    change ((extraPair _) (some (q.symm (q (.inl (i,v)))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have tagR : tag (some (q (.inr ()))) = none := by
    change ((extraPair _) (some (q.symm (q (.inr ()))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have hRange (x) : x ∈ Set.range g ↔ tag (some x) ≠ none := by
    rw [← hr]
    obtain ⟨(⟨i,v⟩|⟨⟩),rfl⟩ := q.surjective x
    · simp [tagL,Set.mem_range,← hq]
    · simp [tagR,Set.mem_range,← hq]
  have hPair (x y) (hne : x ≠ y) :
      (∃ i, pairEdge f i = s(x,y)) ↔ tag (some x) = tag (some y) := by
    obtain ⟨(⟨i,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective x <;>
      obtain ⟨(⟨j,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective y <;>
      simp [pairEdge,← hq,tagL,tagR] at hne ⊢ <;> grind
  let old : withoutCycle c →g completeGraph (Option (Fin (n-1))) :=
    ⟨some,fun h => fun h' => h.1 (Option.some.inj h')⟩
  have hi : Function.Injective old := Option.some_injective _
  let T := indexedFamily (fanTriangle g)
  have hTc (u v) : coverage T s(u,v) = if fanRegion g u v then 1 else 0 := indexed_matching_fan g u v
  obtain ⟨H,R,eqE,hH,hR⟩ := extract_cycle (hLE.trans hD)
  subst E
  let z := q (.inr ())
  obtain ⟨d,hd,hed,hbase,haway⟩ := rebase_away H z (by omega)
  have covered (u : Fin (n-1)) (hu : u ≠ z) : ∃ p, g p = u := by
    change u ∈ Set.range g
    rw [← hr]
    obtain ⟨a,rfl⟩ := q.surjective u
    cases a with
    | inl p => exact ⟨p,(hq p).symm⟩
    | inr u => cases u; exact (hu rfl).elim
  have select (y) (hy : s(d.base,y) ∈ d.edges) : ∃ p t, g p = d.base ∧ g t = y ∧ p.1 ≠ t.1 := by
    obtain ⟨p,hp⟩ := covered _ hbase
    obtain ⟨t,ht'⟩ := covered y (fun hh => haway (hh ▸ hy))
    refine ⟨p,t,hp,ht',?_⟩
    intro eq
    have hadj := d.walk.edges_subset_edgeSet hy
    change d.base ≠ y ∧ s(d.base,y) ∉ c.edges at hadj
    have hdif : p ≠ t := fun heq => hadj.1 (hp.symm.trans ((congrArg g heq).trans ht'))
    rcases p with ⟨i,bi⟩
    rcases t with ⟨j,bj⟩
    change i = j at eq
    subst j
    have hmem := (hcy s(d.base,y)).2
    apply hadj.2 (hmem (.inr ⟨i,?_⟩))
    cases bi <;> cases bj <;> simp_all [pairEdge]
  obtain ⟨S,hSL,hSC⟩ := fan_trade g d old hi (fun _ => rfl) select
  let P := (H ::ₘ R).map (liftCycle old hi) + T
  have hp (x y) : coverage P s(x,y) = if tag x ≠ tag y then 1 else 0 := by
    rw [show coverage P s(x,y) = _ from coverage_add ..,coverage_lift old hi hE,hTc]
    simp only [image_edge_iff]
    have app (x) : old x = some x := rfl
    have adj (x y) : (withoutCycle c).Adj x y ↔ x ≠ y ∧ s(x,y) ∉ c.edges := Iff.rfl
    simp only [app,adj,hcy]
    cases x with
    | none =>
      cases y with
      | none => simp [fanRegion]
      | some y => simp [fanRegion,hRange,tagN,ne_comm]
    | some x =>
      cases y with
      | none => simp [fanRegion,hRange,tagN]
      | some y =>
        by_cases hne : x = y
        · subst y
          have hh : ¬ ∃ i, pairEdge g i = s(x,x) := by
            rintro ⟨i,hh⟩
            rcases Sym2.eq_iff.mp hh with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
              exact Bool.false_ne_true (congrArg Prod.snd (g.injective (h.trans h'.symm)))
          simp [fanRegion,hh]
        · by_cases hm : ∃ i, pairEdge f i = s(x,y)
          · obtain ⟨i,heq⟩ := hm
            have hg : ¬ ∃ j, pairEdge g j = s(x,y) := by
              rintro ⟨j,hj⟩
              exact hdis i j (heq.trans hj.symm)
            have ht' := (hPair x y hne).mp ⟨i,heq⟩
            have hfPair : ∃ j, pairEdge f j = s(x,y) := ⟨i,heq⟩
            have hno : ¬ ∃ u v : Fin (n-1), some u = some x ∧ some v = some y ∧ u ≠ v ∧
                ¬ ((∃ j, pairEdge f j = s(u,v)) ∨ ∃ j, pairEdge g j = s(u,v)) := by
              rintro ⟨u,v,hu,hv,_,h⟩
              exact h (Option.some.inj hu ▸ Option.some.inj hv ▸ Or.inl hfPair)
            rw [if_neg hno,if_neg (show ¬fanRegion g (some x) (some y) from hg),if_neg (not_not_intro ht')]
          · have ht' := mt (hPair x y hne).mpr hm
            by_cases hg : ∃ j, pairEdge g j = s(x,y) <;> simp [fanRegion,hg,hm,ht',hne]
  let W := R.map (liftCycle old hi) + S
  have equal (e) : coverage W e = coverage P e := by
    have eh : e ∈ (liftCycle old hi d).edges ↔ e ∈ (liftCycle old hi H).edges := by
      change e ∈ (d.walk.map old).edges ↔ e ∈ (H.walk.map old).edges
      simp only [Walk.edges_map,List.mem_map]
      exact exists_congr (fun a => and_congr_left (fun _ => hed a))
    by_cases hm : e ∈ (liftCycle old hi H).edges <;>
      simp only [W,P,T,coverage_add,hSC,Multiset.map_cons,coverage_cons,eh,hm,if_true,if_false] <;> omega
  obtain ⟨B,hB,hLB⟩ := realize_packing (H := apart tag) W (by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa only [equal,mem_edgeSet,apart] using hp x y)
  have plen : lengths W = b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n}) := by
    have lW : lengths W = lengths (R.map (liftCycle old hi)) + lengths S := Multiset.map_add ..
    rw [lW,lengths_lift,hR,hSL,hd,hH,show k-2 = (n-6)/2 by dsimp [k]; omega,
      show n-1+1 = n by omega]
  refine ⟨?_,fun _ I hI => ?_⟩
  · rintro ⟨j,hj⟩
    omega
  · obtain ⟨r,hr'⟩ := matching_coordinates I hI
    let s : Option (Fin k) ≃ Fin (n/2) := Fintype.equivOfCardEq (by simp [k]; omega)
    let z := enc.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
    refine transport_decomposition z ?_ hB (hLB.trans plen)
    intro u v
    change (enc u).1 ≠ (enc v).1 ↔ z u ≠ z v ∧ ¬ I.Adj (r (s (enc u).1,(enc u).2))
      (r (s (enc v).1,(enc v).2))
    rw [hr',z.injective.ne_iff,s.injective.eq_iff]
    constructor
    · exact fun h => ⟨fun e => h (e ▸ rfl),fun hh => h hh.1⟩
    · rintro ⟨h,hh⟩ heq
      exact hh ⟨heq,fun hv => h (enc.injective (Prod.ext heq hv))⟩

end BHP.EvenHamTriangle

namespace BHP

theorem one_ham_even3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (he : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-6)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 5) (hold : AlspachHolds (n-1)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_even3with5 hn he ha hh ht hp hold
  exact EvenHamTriangle.extend hn he b (by convert hb using 1; ac_rfl)

end BHP
end

/- SquareDetour -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem square_detour {U : Type*} {G : SimpleGraph U} (c : Cycle G) (z : U)
    (hz : z ∉ c.walk.support) :
    ∃ (y : U) (P : List (Sym2 U)) (H : Cycle (completeGraph (U ⊕ Bool))),
      G.Adj c.base y ∧ c.edges = s(c.base,y) :: P ∧ H.length = c.length+3 ∧
      H.edges = s(.inl c.base,.inr false) :: s(.inr false,.inl z) ::
        s(.inl z,.inr true) :: s(.inr true,.inl y) :: P.map (Sym2.map Sum.inl) := by
  obtain ⟨x,p,hp⟩ := c
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g : G →g completeGraph (U ⊕ Bool) := ⟨Sum.inl,fun h => Sum.inl_injective.ne h.ne⟩
    have hn : z ≠ x ∧ z ∉ p.support := by simpa using hz
    let mid : (completeGraph (U ⊕ Bool)).Walk (.inr false) (.inl x) :=
      .cons (v := .inl z) (by simp) (.cons (v := .inr true) (by simp)
        (.cons (v := .inl y) (by simp) (p.map g)))
    let loop : (completeGraph (U ⊕ Bool)).Walk (.inl x) (.inl x) :=
      .cons (by simp) mid
    have rest := (Walk.cons_isCycle_iff p h).mp hp
    have path : mid.IsPath := by
      apply Walk.IsPath.mk'
      change (Sum.inr false :: Sum.inl z :: Sum.inr true :: (p.map g).support).Nodup
      rw [Walk.support_map]
      simp [g,hn.2,rest.1.support_nodup.map Sum.inl_injective]
    have hl : loop.length = (Walk.cons h p).length+3 := by simp [loop,mid]
    have hc : loop.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [loop] using path,by have := hp.three_le_length; omega⟩
    exact ⟨y,p.edges,⟨_,loop,hc⟩,h,rfl,hl,by simp [Cycle.edges,loop,mid,g]⟩

theorem triangle_vertices {U : Type*} {G : SimpleGraph U} (c : Cycle G) (hc : c.length = 3) :
    ∃ x y z : U, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ c.edges = [s(x,y),s(y,z),s(z,x)] := by
  obtain ⟨x,p,hp⟩ := c
  change p.length = 3 at hc
  cases p with
  | nil => simp at hc
  | @cons _ y _ h p =>
    cases p with
    | nil => simp at hc
    | @cons _ z _ h' p =>
      cases p with
      | nil => simp at hc
      | @cons _ r _ h'' p =>
        have h0 : p.length = 0 := by simpa using hc
        cases p with
        | nil => exact ⟨x,y,z,h.ne,h'.ne,h''.ne,rfl⟩
        | cons _ _ => simp at h0

theorem choose_triangle {U : Type*} {G : SimpleGraph U} (c : Cycle G) (hc : c.length = 3) (z : U) :
    ∃ x w u : U, x ≠ z ∧ w ≠ z ∧ x ≠ w ∧ w ≠ u ∧ u ≠ x ∧
      (c.edges : Multiset (Sym2 U)) = ↑[s(x,w),s(w,u),s(u,x)] := by
  obtain ⟨a,b,d,hab,hbd,hda,hE⟩ := triangle_vertices c hc
  by_cases ha : a = z
  · subst z
    refine ⟨b,d,a,hab.symm,hda,hbd,hda,hab,?_⟩
    rw [hE]
    simp only [← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl
  by_cases hb : b = z
  · subst z
    refine ⟨d,a,b,hbd.symm,hab,hda,hab,hbd,?_⟩
    rw [hE]
    simp only [← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl
  exact ⟨a,b,d,ha,hb,hab,hbd,hda,by rw [hE]⟩

end BHP
end

/- SquareFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def squareOrder {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Fin 4 → U ⊕ Bool :=
  ![.inr false,.inl (f (i,false)),.inr true,.inl (f (i,true))]

private theorem squareOrder_inj {ι U : Type*} (f : ι × Bool ↪ U) (i) :
    Function.Injective (squareOrder f i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [squareOrder,f.injective.eq_iff]

theorem square_fan {ι U : Type*} [Fintype ι] (f : ι × Bool ↪ U) :
    ∃ F : Multiset (Cycle (completeGraph (U ⊕ Bool))),
      lengths F = Multiset.replicate (Fintype.card ι) 4 ∧
      (∀ x y : U, coverage F s(.inl x,.inl y) = 0) ∧
      (∀ b c : Bool, coverage F s(.inr b,.inr c) = 0) ∧
      ∀ x : U, ∀ b : Bool, coverage F s(.inl x,.inr b) =
        (open Classical in if x ∈ Set.range f then 1 else 0) := by
  classical
  choose C hL hE using fun i => CycleTrade.square ⟨squareOrder f i,squareOrder_inj f i⟩
  refine ⟨indexedFamily C,lengths_indexed _ hL,?_,?_,?_⟩
  · intro x y
    rw [coverage_indexed]
    simp [hE,squareOrder]
  · intro b c
    rw [coverage_indexed]
    simp [hE,squareOrder]
  · intro x b
    rw [coverage_indexed]
    have pred (i) : s(Sum.inl x,Sum.inr b) ∈ (C i).edges ↔ f (i,false) = x ∨ f (i,true) = x := by
      cases b <;> simp [hE,squareOrder] <;> tauto
    simp only [pred]
    by_cases h : x ∈ Set.range f
    · rw [if_pos h]
      obtain ⟨⟨j,d⟩,rfl⟩ := h
      apply Finset.card_eq_one.mpr
      refine ⟨j,Finset.ext (fun i => ?_)⟩
      cases d <;> simp [f.injective.eq_iff]
    · have hn (i) : ¬ (f (i,false) = x ∨ f (i,true) = x) := by
        rintro (rfl|rfl) <;> exact h ⟨_,rfl⟩
      simp [h,hn]

end BHP
end

/- MatchPacking -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def across {ι V : Type*} (part : V → ι) : SimpleGraph V where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

open Classical in
theorem realize_matching_packing {n : ℕ} (he : Even n) {V ι : Type*} [Fintype V] [Fintype ι]
    (enc : V ≃ ι × Bool) (hi : Fintype.card ι = n/2) {a : Multiset ℕ}
    (C : Multiset (Cycle (completeGraph V))) (hlen : lengths C = a)
    (hc : ∀ x y, coverage C s(x,y) = if (enc x).1 ≠ (enc y).1 then 1 else 0) : Realizes n a := by
  classical
  let tag (x) := (enc x).1
  obtain ⟨B,hB,hL⟩ := realize_packing (H := across tag) C (by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa only [mem_edgeSet,across,tag] using hc x y)
  refine ⟨fun ho => False.elim (Nat.not_odd_iff_even.mpr he ho),fun _ I hI => ?_⟩
  obtain ⟨r,hr⟩ := matching_coordinates I hI
  let s : ι ≃ Fin (n/2) := Fintype.equivOfCardEq (by simpa using hi)
  let z := enc.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
  refine transport_decomposition z ?_ hB (hL.trans hlen)
  intro u v
  change (enc u).1 ≠ (enc v).1 ↔ z u ≠ z v ∧ ¬ I.Adj (r (s (enc u).1,(enc u).2)) (r (s (enc v).1,(enc v).2))
  rw [hr,z.injective.ne_iff,s.injective.eq_iff]
  constructor
  · exact fun h => ⟨fun e => h (e ▸ rfl),fun hh => h hh.1⟩
  · rintro ⟨h,hh⟩ eq
    exact hh ⟨eq,fun hv => h (enc.injective (Prod.ext eq hv))⟩

end BHP
end

/- EvenSquareTrade -/
section
namespace BHP.EvenSquareTrade
open SimpleGraph AlspachConjecture

private abbrev V (U : Type*) := U ⊕ Bool
private abbrev K (U : Type*) := completeGraph (V U)

private def embed {U} (G : SimpleGraph U) : G →g K U :=
  ⟨Sum.inl,fun h => Sum.inl_injective.ne h.ne⟩

private theorem count_edges {U : Type*} {G : SimpleGraph U} (c : Cycle G) (e : Sym2 U) :
    (open Classical in if e ∈ c.edges then 1 else 0) = (open Classical in (c.edges : Multiset (Sym2 U)).count e) := by
  classical
  rw [Multiset.coe_count]
  split_ifs with he
  · exact (List.count_eq_one_of_mem (l := c.edges) c.isCycle.edges_nodup he).symm
  · exact (List.count_eq_zero_of_not_mem he).symm

private theorem split_squares {U : Type*} [DecidableEq U] {G : SimpleGraph U} (H C : Cycle G) (z w u : U)
    (hz : z ∉ H.walk.support) (hxw : H.base ≠ w) (hwu : w ≠ u)
    (hux : u ≠ H.base)
    (htri : (C.edges : Multiset (Sym2 U)) = ↑[s(H.base,w),s(w,u),s(u,H.base)])
    (dis : ∀ e ∈ H.edges, e ∉ C.edges) :
    ∃ (y : U) (J A B : Cycle (K U)), y ≠ H.base ∧ y ≠ w ∧ y ≠ z ∧
      J.length = H.length+3 ∧ A.length = 4 ∧ B.length = 4 ∧
      ∀ e, (
        (J.edges : Multiset (Sym2 (V U))).count e + (A.edges : Multiset (Sym2 (V U))).count e +
        (B.edges : Multiset (Sym2 (V U))).count e =
        ((liftCycle (embed G) Sum.inl_injective H).edges : Multiset (Sym2 (V U))).count e +
        ((liftCycle (embed G) Sum.inl_injective C).edges : Multiset (Sym2 (V U))).count e +
        ([s(.inr false,.inl H.base),s(.inl H.base,.inr true),s(.inr true,.inl y),s(.inl y,.inr false),
          s(.inr false,.inl w),s(.inl w,.inr true),s(.inr true,.inl z),s(.inl z,.inr false)]
          : List (Sym2 (V U))).count e) := by
  classical
  obtain ⟨y,P,J,hxy,hE,hl,hJ⟩ := square_detour H z hz
  have hem : s(H.base,y) ∈ H.edges := by simp [hE]
  have hyz : y ≠ z := fun he => hz (he ▸ H.walk.snd_mem_support_of_mem_edges hem)
  have hnot := dis _ hem
  have hsym : ∀ v ∈ [s(H.base,w),s(w,u),s(u,H.base)], v ∈ C.edges := by
    intro v hv
    change v ∈ (C.edges : Multiset (Sym2 U))
    rw [htri]
    exact hv
  have hyw : y ≠ w := fun eq => hnot (eq ▸ hsym _ (by simp))
  have hxu := hux.symm
  let v : Fin 4 → V U := ![.inr false,.inl y,.inl H.base,.inl w]
  let t : Fin 4 → V U := ![.inr true,.inl H.base,.inl u,.inl w]
  have hvi : Function.Injective v := by
    have hyx := hxy.ne.symm
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [v]
  have hti : Function.Injective t := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [t]
  obtain ⟨A,hA,hAE⟩ := CycleTrade.square ⟨v,hvi⟩
  obtain ⟨B,hB,hBE⟩ := CycleTrade.square ⟨t,hti⟩
  change A.edges = [s(.inr false,.inl y),s(.inl y,.inl H.base),s(.inl H.base,.inl w),s(.inl w,.inr false)] at hAE
  change B.edges = [s(.inr true,.inl H.base),s(.inl H.base,.inl u),s(.inl u,.inl w),s(.inl w,.inr true)] at hBE
  refine ⟨y,J,A,B,hxy.ne.symm,hyw,hyz,hl,hA,hB,fun e => ?_⟩
  have liftE (d : Cycle G) : ((liftCycle (embed G) Sum.inl_injective d).edges : Multiset (Sym2 (V U))) =
      (d.edges : Multiset (Sym2 U)).map (Sym2.map Sum.inl) := by
    rw [Multiset.map_coe]
    exact congrArg Multiset.ofList (Walk.edges_map ..)
  simp only [← Multiset.coe_count,← Multiset.count_add,liftE,htri,hE,hJ,hAE,hBE]
  congr 1
  simp only [Multiset.map_add,Multiset.map_singleton,Multiset.map_coe,Sym2.map_mk,← Multiset.cons_coe,
    ← Multiset.singleton_add,Multiset.coe_nil,add_zero,Sym2.eq_swap]
  abel

private def crossEdges {U : Type*} (x y w z : U) : List (Sym2 (V U)) :=
  [s(.inr false,.inl x),s(.inl x,.inr true),s(.inr true,.inl y),s(.inl y,.inr false),
   s(.inr false,.inl w),s(.inl w,.inr true),s(.inr true,.inl z),s(.inl z,.inr false)]

private theorem residual {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ} (hcard : Fintype.card U = 4+k*2)
    (x y w z : U) (hxy : x ≠ y) (hxw : x ≠ w) (hxz : x ≠ z)
    (hyw : y ≠ w) (hyz : y ≠ z) (hwz : w ≠ z) :
    ∃ F : Multiset (Cycle (K U)), lengths F = Multiset.replicate k 4 ∧
      ∀ a b : V U, (
        (crossEdges x y w z).count s(a,b) + coverage F s(a,b) =
          if (a.isLeft ≠ b.isLeft) then 1 else 0) := by
  classical
  let v : Fin 4 → U := ![x,y,w,z]
  have hinj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v]
  obtain ⟨q,hq⟩ := extend_labels (B := Fin k × Bool) ⟨v,hinj⟩ (by simp [hcard])
  let f : Fin k × Bool ↪ U := Function.Embedding.inr.trans q.toEmbedding
  obtain ⟨F,hL,hOld,hNew,hCross⟩ := square_fan f
  have outside (a : U) : a ∈ Set.range f ↔ a ≠ x ∧ a ≠ y ∧ a ≠ w ∧ a ≠ z := by
    have ch : a ∈ Set.range f ↔ ¬ ∃ i : Fin 4, v i = a := by
      obtain ⟨u,rfl⟩ := q.surjective a
      cases u with
      | inl i =>
        have hnot : q (.inl i) ∉ Set.range f := by
          rintro ⟨j,hj⟩
          exact Sum.inr_ne_inl (q.injective (show q (.inr j) = q (.inl i) from hj))
        exact iff_of_false hnot (fun h => h ⟨i,(hq i).symm⟩)
      | inr j => exact iff_of_true ⟨j,rfl⟩ (by rintro ⟨i,h⟩; exact Sum.inl_ne_inr (q.injective ((hq i).trans h)))
    rw [ch]
    constructor
    · intro h
      exact ⟨fun e => h ⟨0,e.symm⟩,fun e => h ⟨1,e.symm⟩,fun e => h ⟨2,e.symm⟩,fun e => h ⟨3,e.symm⟩⟩
    · rintro ⟨h1,h2,h3,h4⟩ ⟨i,hi⟩
      fin_cases i <;> simp_all [v]
  have cross (a : U) (b : Bool) :
      (crossEdges x y w z).count s(.inl a,.inr b) + coverage F s(.inl a,.inr b) = 1 := by
    rw [hCross]
    simp only [outside]
    clear * - x y w z a b hxy hxw hxz hyw hyz hwz
    cases b <;> simp [crossEdges,List.count_cons] <;> split_ifs <;> grind
  refine ⟨F,by simpa using hL,?_⟩
  rintro (a|a) (b|b)
  · simp [hOld,crossEdges]
  · exact cross a b
  · rw [if_pos (show (Sum.inr a : V U).isLeft ≠ (Sum.inl b : V U).isLeft from Bool.false_ne_true)]
    simpa only [Sym2.eq_swap] using cross b a
  · simp [hNew,crossEdges]

private theorem cover_cons_count {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    (c : Cycle G) (D : Multiset (Cycle G)) (e : Sym2 U) :
    coverage (c ::ₘ D) e = (c.edges : Multiset (Sym2 U)).count e + coverage D e := by
  classical
  rw [coverage_cons,Multiset.coe_count]
  split_ifs with h
  · rw [List.count_eq_one_of_mem (l := c.edges) c.isCycle.edges_nodup h]
  · rw [List.count_eq_zero_of_not_mem h]

private def pairCoords {ι U : Type*} (r : U ≃ ι × Bool) : V U ≃ Option ι × Bool where
  toFun
    | .inl a => (some (r a).1,(r a).2)
    | .inr b => (none,b)
  invFun
    | (some i,b) => .inl (r.symm (i,b))
    | (none,b) => .inr b
  left_inv := by rintro (a|b) <;> simp
  right_inv := by rintro ⟨(_|i),b⟩ <;> simp

set_option maxHeartbeats 1600000 in
theorem extend {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-2) (b+({3}+{n-3} : Multiset ℕ))) :
    Realizes n (b+(Multiset.replicate ((n-2)/2) 4 + {n})) := by
  classical
  obtain ⟨t,ht⟩ := he
  let k := (n-2)/2
  let U := Fin (n-2)
  let r : U ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp [U,k]; omega)
  let I := pairMatching r
  let G := completeGraph U \ I.spanningCoe
  obtain ⟨D,hD,hL⟩ := hb.2 ⟨k,by dsimp [k]; omega⟩ I (pairMatching_perfect r)
  have hadj (p q : U) : G.Adj p q ↔ (r p).1 ≠ (r q).1 := by
    change (p ≠ q ∧ ¬ ((r p).1 = (r q).1 ∧ (r p).2 ≠ (r q).2)) ↔ _
    constructor
    · exact fun h e => h.2 ⟨e,fun e' => h.1 (r.injective (Prod.ext e e'))⟩
    · exact fun h => ⟨fun e => h (e ▸ rfl),fun h' => h h'.1⟩
  have hDec : IsCycleDecomposition G D := change_decomposition_instances hD
  have hh : lengths D = (b+{3})+{n-3} := hL.trans (add_assoc ..).symm
  obtain ⟨H,D',rfl,hl,hD'⟩ := extract_cycle hh
  obtain ⟨C,R,rfl,h3,hR⟩ := extract_cycle hD'
  obtain ⟨z,hz,onlyZ⟩ := unique_missing H (by simp [hl]; omega)
  obtain ⟨x,w,u,hxz,hwz,hxw,hwu,hux,htri⟩ := choose_triangle C h3 z
  have hx : x ∈ H.walk.support := by by_contra h; exact hxz (onlyZ x h)
  let d : Cycle G := ⟨x,H.walk.rotate x hx,H.isCycle.rotate hx⟩
  have hde (e) : e ∈ d.edges ↔ e ∈ H.edges := (H.walk.rotate_edges _ hx).perm.mem_iff
  have hdL : d.length = H.length := Walk.length_rotate ..
  have hdz : z ∉ d.walk.support := by simpa only [d,Walk.mem_support_rotate_iff] using hz
  have hdis (e) (hm : e ∈ d.edges) : e ∉ C.edges := by
    intro hc
    have heG := C.walk.edges_subset_edgeSet hc
    have h := decomposition_coverage hDec e
    rw [if_pos heG] at h
    simp only [coverage_cons,hde e |>.mp hm,hc,if_true] at h
    omega
  obtain ⟨y,J,A,B,hyx,hyw,hyz,hj,hA,hB,trade⟩ :=
    split_squares d C z w u hdz hxw hwu hux htri hdis
  let l := (n-6)/2
  obtain ⟨F,flen,fill⟩ := residual (k := l) (U := U) (by dsimp [l,U]; simp; omega) x y w z hyx.symm hxw hxz hyw hyz hwz
  let g := embed G
  let E := R.map (liftCycle g Sum.inl_injective)
  let P := J ::ₘ A ::ₘ B ::ₘ (E+F)
  let enc := pairCoords r
  apply realize_matching_packing (he := (show Even n from ⟨t,ht⟩)) enc (by simp [k]; omega) P
  · have consL (c : Cycle (K U)) (D) : lengths (c ::ₘ D) = c.length ::ₘ lengths D := Multiset.map_cons ..
    have addL : lengths (E+F) = lengths E + lengths F := Multiset.map_add ..
    change lengths (J ::ₘ A ::ₘ B ::ₘ (E+F)) = _
    rw [consL,consL,consL,addL,hj,hA,hB,flen,hdL,hl,show n-3+3 = n by omega]
    have eL : lengths E = b := (lengths_lift ..).trans hR
    rw [eL,show (n-2)/2 = l+2 by dsimp [l]; omega,Multiset.replicate_add]
    simp only [← Multiset.singleton_add,show Multiset.replicate 2 4 = {4} + ({4} : Multiset ℕ) by decide]
    ac_rfl
  · intro a b'
    let e := s(a,b')
    have hfull := coverage_lift g Sum.inl_injective hDec e
    have liftmem : e ∈ (liftCycle g Sum.inl_injective d).edges ↔ e ∈ (liftCycle g Sum.inl_injective H).edges := by
      change e ∈ (d.walk.map g).edges ↔ e ∈ (H.walk.map g).edges
      simp only [Walk.edges_map,List.mem_map]
      exact exists_congr (fun v => and_congr_left (fun _ => hde v))
    have rotcount : ((liftCycle g Sum.inl_injective d).edges : Multiset (Sym2 (V U))).count e =
        ((liftCycle g Sum.inl_injective H).edges : Multiset (Sym2 (V U))).count e := by
      rw [Multiset.coe_count,Multiset.coe_count]
      by_cases h : e ∈ (liftCycle g Sum.inl_injective d).edges
      · rw [List.count_eq_one_of_mem (l := (liftCycle g _ d).edges) (liftCycle g _ d).isCycle.edges_nodup h,
          List.count_eq_one_of_mem (l := (liftCycle g _ H).edges) (liftCycle g _ H).isCycle.edges_nodup (liftmem.mp h)]
      · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (mt liftmem.mpr h)]
    have tr := trade e
    change _ = ((liftCycle g Sum.inl_injective d).edges : Multiset (Sym2 (V U))).count e +
      ((liftCycle g Sum.inl_injective C).edges : Multiset (Sym2 (V U))).count e + (crossEdges x y w z).count e at tr
    rw [rotcount] at tr
    have eqF := fill a b'
    change (crossEdges x y w z).count e + coverage F e = _ at eqF
    change coverage (J ::ₘ A ::ₘ B ::ₘ (E+F)) e = _
    simp only [Multiset.map_cons,cover_cons_count] at hfull
    simp only [cover_cons_count,coverage_add]
    change _ + (_ + coverage E e) = _ at hfull
    have region : (if ∃ v ∈ G.edgeSet, v.map g = e then 1 else 0) +
        (if a.isLeft ≠ b'.isLeft then 1 else 0) =
        (if (enc a).1 ≠ (enc b').1 then 1 else 0) := by
      simp only [e,image_edge_iff]
      have app (v) : g v = Sum.inl v := rfl
      cases a <;> cases b' <;> simp [app,enc,pairCoords,hadj]
    have same (p : Prop) (d₁ d₂ : Decidable p) :
        @ite ℕ p d₁ 1 0 = @ite ℕ p d₂ 1 0 := by rw [Subsingleton.elim d₁ d₂]
    refine Eq.trans ?_ (Eq.trans (congrArg₂ (· + ·) hfull eqF) ?_)
    · rw [← Nat.add_assoc,← Nat.add_assoc,tr]
      ac_rfl
    · refine Eq.trans ?_ (region.trans (same _ _ _))
      exact congrArg₂ (· + ·) (same _ _ _) (same _ _ _)

end BHP.EvenSquareTrade

namespace BHP

theorem one_ham_even4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (he : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-2)/2 ≤ a.count 4)
    (hold : AlspachHolds (n-2)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_even4 hn he ha hh ht hold
  exact EvenSquareTrade.extend hn he b hb

end BHP
end

/- PlacedFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem mapped_coverage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (hg : Function.Injective g) (P : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (P.map (liftCycle g hg)) (e.map g) = coverage P e := by
  classical
  unfold coverage
  rw [Multiset.filter_map,Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro c _
  simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hg]

theorem outside_coverage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (hg : Function.Injective g) (P : Multiset (Cycle G)) {e : Sym2 W}
    (hn : ∀ a : Sym2 V, a.map g ≠ e) : coverage (P.map (liftCycle g hg)) e = 0 := by
  classical
  unfold coverage
  rw [Multiset.filter_map,Multiset.card_map,Multiset.card_eq_zero,Multiset.filter_eq_nil]
  intro c _ he
  change e ∈ (c.walk.map g).edges at he
  rw [Walk.edges_map,List.mem_map] at he
  obtain ⟨a,_,h⟩ := he
  exact hn a h

def apexHom {U A : Type*} (a : A) : completeGraph (Option U) →g completeGraph (U ⊕ A) where
  toFun := fun v => v.elim (.inr a) Sum.inl
  map_rel' := by
    rintro (_|u) (_|v) h <;> simp_all

theorem apex_inj {U A : Type*} (a : A) : Function.Injective (apexHom (U := U) a) := by
  rintro (_|u) (_|v) h <;> simp_all [apexHom]

noncomputable def placedFan {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a : A) :=
  (indexedFamily (fanTriangle f)).map (liftCycle (apexHom a) (apex_inj a))

theorem placed_lengths {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a : A) :
    lengths (placedFan f a) = Multiset.replicate (Fintype.card ι) 3 :=
  (lengths_lift ..).trans (lengths_indexed _ (fun _ => rfl))

open Classical in
theorem placed_old {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a : A) (x y : U) :
    coverage (placedFan f a) s(.inl x,.inl y) = if ∃ i, pairEdge f i = s(x,y) then 1 else 0 := by
  classical
  have h := (mapped_coverage (apexHom a) (apex_inj a) _ s(some x,some y)).trans (indexed_matching_fan f _ _)
  change coverage _ ((s(some x,some y)).map (apexHom a)) = _
  by_cases hp : ∃ i, pairEdge f i = s(x,y) <;> simpa only [placedFan,fanRegion,hp,if_true,if_false] using h

open Classical in
theorem placed_cross {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a b : A) (x : U) :
    coverage (placedFan f a) s(.inl x,.inr b) = if a = b ∧ x ∈ Set.range f then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst b
    have ht := (mapped_coverage (apexHom a) (apex_inj a) _ s(some x,none)).trans (indexed_matching_fan f _ _)
    change coverage _ ((s(some x,none)).map (apexHom a)) = _
    by_cases hp : x ∈ Set.range f <;> simpa only [placedFan,fanRegion,hp,if_true,if_false,eq_self,true_and] using ht
  · rw [if_neg (fun hh => h hh.1)]
    apply outside_coverage
    intro e
    induction e using Sym2.ind with
    | h u v => cases u <;> cases v <;> simp [apexHom,h]

theorem placed_new {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a b c : A) :
    coverage (placedFan f a) s(.inr b,.inr c) = 0 := by
  classical
  by_cases h : a = b ∧ a = c
  · obtain ⟨rfl,rfl⟩ := h
    change coverage _ ((s((none : Option U),none)).map (apexHom a)) = _
    simpa [placedFan,fanRegion] using (mapped_coverage (apexHom a) (apex_inj a) _ s(none,none)).trans (indexed_matching_fan f _ _)
  · apply outside_coverage
    intro e
    induction e using Sym2.ind with
    | h u v =>
      cases u <;> cases v <;> simp_all [apexHom]
      grind

end BHP
end

/- ThreeVertexTrade -/
section
namespace BHP.ThreeVertexTrade
open SimpleGraph AlspachConjecture

abbrev V (U : Type*) := U ⊕ Fin 3
private abbrev K (U : Type*) := completeGraph (V U)

private theorem detour {U : Type*} {G : SimpleGraph U} (c : Cycle G) :
    ∃ (y : U) (P : List (Sym2 U)) (H : Cycle (K U)), G.Adj c.base y ∧ c.edges = s(c.base,y) :: P ∧
      H.length = c.length+3 ∧ H.edges = s(.inl c.base,.inr 1) :: s(.inr 1,.inr 0) ::
        s(.inr 0,.inr 2) :: s(.inr 2,.inl y) :: P.map (Sym2.map Sum.inl) := by
  obtain ⟨x,p,hp⟩ := c
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g := leftHom G (Fin 3)
    let mid : (K U).Walk (.inr 1) (.inl x) :=
      .cons (v := .inr 0) (by simp [K]) (.cons (v := .inr 2) (by simp [K])
        (.cons (v := .inl y) (by simp [K]) (p.map g)))
    let loop : (K U).Walk (.inl x) (.inl x) := .cons (by simp [K]) mid
    have path : mid.IsPath := by
      apply Walk.IsPath.mk'
      change (Sum.inr 1 :: Sum.inr 0 :: Sum.inr 2 :: (p.map g).support).Nodup
      rw [Walk.support_map]
      have hpath := ((Walk.cons_isCycle_iff p h).mp hp).1.support_nodup.map
        (Sum.inl_injective (β := Fin 3))
      change (Sum.inr 1 :: Sum.inr 0 :: Sum.inr 2 :: List.map Sum.inl p.support : List (U ⊕ Fin 3)).Nodup
      simpa only [List.nodup_cons,List.mem_cons,List.mem_map,Sum.inr.injEq,reduceCtorEq,
        exists_false,and_false,not_false_eq_true,or_false,Fin.reduceEq,false_or,true_and] using hpath
    have hl : loop.length = (Walk.cons h p).length+3 := by
      change (p.map g).length+4 = p.length+4
      rw [Walk.length_map]
    have hcy : loop.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [loop] using path,by have := hp.three_le_length; omega⟩
    exact ⟨y,p.edges,⟨_,loop,hcy⟩,h,rfl,hl,by simp [Cycle.edges,loop,mid,g,leftHom]⟩

def extras {U : Type*} (x : U) : List (Sym2 (V U)) :=
  [s(.inl x,.inr 1),s(.inl x,.inr 2),s(.inr 0,.inr 1),s(.inr 0,.inr 2)]

theorem trade {k : ℕ} {U : Type*} [DecidableEq U] {G : SimpleGraph U} (f : Fin k × Bool ↪ U)
    (c : Cycle G) (hx : c.base ∉ Set.range f)
    (hy : ∀ y, G.Adj c.base y → y ∈ Set.range f) :
    ∃ J : Multiset (Cycle (K U)), lengths J = Multiset.replicate (k-1) 3 + {4} + {c.length+3} ∧
      ∀ e, coverage J e = coverage (leftFamily (Fin 3) ({c} : Multiset _) + placedFan f (2 : Fin 3)) e +
        (extras c.base).count e := by
  classical
  obtain ⟨y,P,H,hxy,hE,hl,hHE⟩ := detour c
  obtain ⟨⟨i,b⟩,hi⟩ := hy y hxy
  let z := f (i,!b)
  have hxz : c.base ≠ z := fun h => hx ⟨_,h.symm⟩
  have hyz : y ≠ z := by
    rw [← hi]
    exact f.injective.ne (by cases b <;> simp)
  let v : Fin 4 → V U := ![.inr 2,.inl c.base,.inl y,.inl z]
  have hvi : Function.Injective v := by
    clear * - v hxz hyz hxy
    have hne := hxy.ne
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [v]
  obtain ⟨Q,hQ,hQE⟩ := CycleTrade.square ⟨v,hvi⟩
  change Q.edges = [s(.inr 2,.inl c.base),s(.inl c.base,.inl y),s(.inl y,.inl z),s(.inl z,.inr 2)] at hQE
  let idx := (Finset.univ : Finset (Fin k)).val
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem (show i ∈ idx from Finset.mem_val.mpr (Finset.mem_univ i))
  let T := (R.map (fanTriangle f)).map (liftCycle (apexHom (2 : Fin 3)) (apex_inj _))
  let A := liftCycle (apexHom (2 : Fin 3)) (apex_inj _) (fanTriangle f i)
  have hs : placedFan f (2 : Fin 3) = A ::ₘ T := by
    change (idx.map (fanTriangle f)).map _ = _
    rw [hR,Multiset.map_cons,Multiset.map_cons]
  have hT : lengths T = Multiset.replicate (k-1) 3 := by
    have hc : R.card = k-1 := by
      have h' : idx.card = k := by simp [idx]
      rw [hR,Multiset.card_cons] at h'
      omega
    rw [← hc]
    apply (lengths_lift ..).trans
    change Multiset.map SimpleGraph.Cycle.length (R.map (fanTriangle f)) = _
    rw [Multiset.map_map,show (SimpleGraph.Cycle.length ∘ fanTriangle f) = fun _ => 3 from funext (fun _ => rfl)]
    exact Multiset.map_const' .. 
  have hAE : A.edges = [s(.inr 2,.inl (f (i,false))),s(.inl (f (i,false)),.inl (f (i,true))),
      s(.inl (f (i,true)),.inr 2)] := rfl
  let L := liftCycle (leftHom G (Fin 3)) Sum.inl_injective c
  have hLE : L.edges = s(.inl c.base,.inl y) :: P.map (Sym2.map Sum.inl) :=
    (Walk.edges_map ..).trans (congrArg (List.map (Sym2.map Sum.inl)) hE)
  have hbag : (H.edges : Multiset (Sym2 (V U))) + Q.edges = (L.edges : Multiset (Sym2 (V U))) +
      A.edges + ↑(extras c.base) := by
    rw [hHE,hQE,hLE,hAE,← hi]
    cases b <;> simp only [z,extras,Bool.not_false,Bool.not_true,← Multiset.cons_coe,← Multiset.singleton_add,
      Multiset.coe_nil,add_zero,Sym2.eq_swap] <;> abel
  refine ⟨H ::ₘ Q ::ₘ T,?_,fun e => ?_⟩
  · have consL (a : Cycle (K U)) (D) : lengths (a ::ₘ D) = a.length ::ₘ lengths D := Multiset.map_cons ..
    rw [consL,consL,hl,hQ,hT]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have hflag (a : Cycle (K U)) : (a.edges : Multiset (Sym2 (V U))).count e =
        if e ∈ a.edges then 1 else 0 := by
      rw [Multiset.coe_count]
      split_ifs with h
      · exact List.count_eq_one_of_mem a.isCycle.edges_nodup h
      · exact List.count_eq_zero_of_not_mem h
    have hh := congrArg (Multiset.count e) hbag
    simp only [Multiset.count_add,hflag,Multiset.coe_count] at hh
    have hsingleton : leftFamily (Fin 3) ({c} : Multiset _) = L ::ₘ 0 := rfl
    rw [hs,hsingleton,coverage_add]
    simp only [coverage_cons,show coverage (0 : Multiset (Cycle (K U))) e = 0 by simp [coverage]]
    split_ifs at hh ⊢ <;> omega

end BHP.ThreeVertexTrade
end

/- EvenThreeFour -/
section
namespace BHP.EvenThreeFour
open SimpleGraph AlspachConjecture ThreeVertexTrade

private def label {k U} (q : (Fin k × Bool) ⊕ Unit ≃ U) :
    U ⊕ Fin 3 ≃ (Fin k ⊕ Bool) × Bool where
  toFun
    | .inl u => match q.symm u with
      | .inl (i,b) => (.inl i,b)
      | .inr _ => (.inr false,false)
    | .inr i => ![(.inr false,true),(.inr true,false),(.inr true,true)] i
  invFun
    | (.inl i,b) => .inl (q (.inl (i,b)))
    | (.inr false,false) => .inl (q (.inr ()))
    | (.inr false,true) => .inr 0
    | (.inr true,false) => .inr 1
    | (.inr true,true) => .inr 2
  left_inv := by
    rintro (u|i)
    · obtain ⟨(⟨i,b⟩|⟨⟩),rfl⟩ := q.surjective u <;> simp
    · fin_cases i <;> rfl
  right_inv := by rintro ⟨(i|(_|_)),(_|_)⟩ <;> simp

private theorem labels {k U} {f : Fin k × Bool ↪ U} (q : (Fin k × Bool) ⊕ Unit ≃ U)
    (hq : ∀ p, q (.inl p) = f p) :
    (∀ x, x ∈ Set.range f ↔ x ≠ q (.inr ())) ∧
    (∀ x y, x ≠ y → ((∃ i, pairEdge f i = s(x,y)) ↔
      (label q (.inl x)).1 = (label q (.inl y)).1)) ∧
    (∀ x (i : Fin 3), (label q (.inl x)).1 = (label q (.inr i)).1 ↔
      x = q (.inr ()) ∧ i = 0) := by
  constructor
  · intro x
    obtain ⟨(p|⟨⟩),rfl⟩ := q.surjective x
    · exact iff_of_true ⟨p,(hq p).symm⟩ (q.injective.ne Sum.inl_ne_inr)
    · simp only [ne_self_iff_false,iff_false]
      rintro ⟨p,h⟩
      exact Sum.inl_ne_inr (q.injective ((hq p).trans h))
  constructor
  · intro x y hn
    obtain ⟨(⟨i,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective x <;>
      obtain ⟨(⟨j,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective y <;>
      simp [label,pairEdge,← hq,q.injective.eq_iff] at hn ⊢ <;> grind
  · intro x i
    obtain ⟨(⟨j,b⟩|⟨⟩),rfl⟩ := q.surjective x <;> fin_cases i <;> simp [label,q.injective.eq_iff]

set_option maxHeartbeats 1600000 in
theorem extend {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-3) (b+({n-4}+{n-4}+{n-3} : Multiset ℕ))) :
    Realizes n (b+(Multiset.replicate ((3*n-14)/2) 3 + {4} + {n})) := by
  classical
  obtain ⟨t,ht⟩ := he
  let U := Fin (n-3)
  let k := (n-4)/2
  obtain ⟨D,hD,hL⟩ := hb.1 ⟨t-2,by omega⟩
  have hh : lengths D = b+{n-4}+{n-4}+{n-3} := hL.trans (by ac_rfl)
  obtain ⟨H,D',rfl,hl,hD'⟩ := extract_cycle hh
  obtain ⟨c₁,D'',rfl,h₁,hD''⟩ := extract_cycle hD'
  obtain ⟨c₂,R,rfl,h₂,hR⟩ := extract_cycle hD''
  obtain ⟨f₁,g₁,hr₁,hc₁,hd₁⟩ := alternating_pairs c₁ (show c₁.length = 2*k by dsimp [k]; omega)
  obtain ⟨f₂,g₂,hr₂,hc₂,hd₂⟩ := alternating_pairs c₂ (show c₂.length = 2*k by dsimp [k]; omega)
  obtain ⟨q₁,hq₁⟩ := extend_labels (B := Unit) f₁ (by simp [k]; omega)
  obtain ⟨q₂,hq₂⟩ := extend_labels (B := Unit) f₂ (by simp [k]; omega)
  obtain ⟨r₁,pairs,newPair⟩ := labels q₁ hq₁
  have r₂ := (labels q₂ hq₂).1
  let x := q₂ (.inr ())
  have hsp : x ∈ H.walk.support := by
    let v := cyclicVertex H hl
    obtain ⟨i,h⟩ := (Finite.injective_iff_bijective.mp v.injective).surjective x
    exact h ▸ H.walk.getVert_mem_support i.val
  let d : Cycle (completeGraph U) := ⟨x,H.walk.rotate x hsp,H.isCycle.rotate hsp⟩
  have dE (e) : e ∈ d.edges ↔ e ∈ H.edges := (H.walk.rotate_edges x hsp).perm.mem_iff
  have dl : d.length = H.length := Walk.length_rotate ..
  have off : d.base ∉ Set.range g₂ := by rw [← hr₂,r₂]; exact not_not_intro rfl
  have on (y) (h : (completeGraph U).Adj d.base y) : y ∈ Set.range g₂ := by
    rw [← hr₂,r₂]
    exact h.symm
  obtain ⟨J,jL,jCov⟩ := ThreeVertexTrade.trade g₂ d off on
  let A := placedFan g₁ (0 : Fin 3)
  let B := placedFan f₂ (1 : Fin 3)
  let L := leftFamily (Fin 3) R
  let P := L + J + A + B
  let enc := label q₁
  refine realize_matching_packing (show Even n from ⟨t,ht⟩) enc (by simp [k]; omega) P ?_ ?_
  · have addL (a b : Multiset (Cycle (completeGraph (U ⊕ Fin 3)))) : lengths (a+b) = lengths a + lengths b :=
      Multiset.map_add ..
    have lR : lengths L = b := (lengths_lift ..).trans hR
    have la : lengths A = Multiset.replicate k 3 := by simpa [A] using placed_lengths g₁ (0 : Fin 3)
    have lb : lengths B = Multiset.replicate k 3 := by simpa [B] using placed_lengths f₂ (1 : Fin 3)
    rw [show P = L+J+A+B from rfl,addL,addL,addL,lR,jL,la,lb,dl,hl,
      show n-3+3 = n by omega,show (3*n-14)/2 = k-1+k+k by dsimp [k]; omega,
      Multiset.replicate_add,Multiset.replicate_add]
    ac_rfl
  · intro u v
    by_cases hUV : u = v
    · subst v
      have zero : coverage P s(u,u) = 0 := by
        by_contra! h
        exact (edge_of_positive_coverage (C := P) (by omega : 0 < coverage P s(u,u)) : s(u,u) ∈ (completeGraph (U ⊕ Fin 3)).edgeSet) rfl
      rw [zero,if_neg (not_not_intro rfl)]
    change coverage (L+J+A+B) s(u,v) = _
    rw [coverage_add,coverage_add,coverage_add,jCov,coverage_add]
    rcases u with u|i <;> rcases v with v|j
    · simp only [L,A,B,left_coverage,leftCount,placed_old]
      have ho := decomposition_coverage hD s(u,v)
      have edge : s(u,v) ∈ (completeGraph U).edgeSet := fun eq => hUV (congrArg Sum.inl eq)
      rw [if_pos edge] at ho
      simp only [coverage_cons,hc₁,hc₂] at ho
      have sing : coverage ({d} : Multiset _) s(u,v) = if s(u,v) ∈ H.edges then 1 else 0 := by
        change coverage (d ::ₘ 0) _ = _
        rw [coverage_cons,show coverage (0 : Multiset (Cycle (completeGraph U))) s(u,v) = 0 by simp [coverage],add_zero]
        have hmem := dE s(u,v)
        split_ifs <;> tauto
      rw [sing]
      have zero : (extras d.base).count s(Sum.inl u,Sum.inl v) = 0 := by simp [extras]
      rw [zero]
      have excl₁ : (∃ i, pairEdge f₁ i = s(u,v)) → ¬∃ j, pairEdge g₁ j = s(u,v) := by
        rintro ⟨i,hi⟩ ⟨j,hj⟩
        exact hd₁ _ _ (hi.trans hj.symm)
      have excl₂ : (∃ i, pairEdge f₂ i = s(u,v)) → ¬∃ j, pairEdge g₂ j = s(u,v) := by
        rintro ⟨i,hi⟩ ⟨j,hj⟩
        exact hd₂ _ _ (hi.trans hj.symm)
      have heq : u ≠ v := fun eq => hUV (congrArg Sum.inl eq)
      have matchEq := pairs u v heq
      dsimp only [enc]
      clear * - ho excl₁ excl₂ matchEq
      split_ifs at ho ⊢ <;> grind
    · simp only [L,A,B,left_coverage,leftCount,placed_cross,zero_add]
      have rA : u ∈ Set.range g₁ ↔ u ≠ q₁ (.inr ()) := hr₁ ▸ r₁ u
      have rB : u ∈ Set.range g₂ ↔ u ≠ x := hr₂ ▸ r₂ u
      have rr := newPair u j
      dsimp only [enc]
      fin_cases j <;> simp [extras,d,rA,rB,r₂,List.count_cons] at rr ⊢ <;> split_ifs <;> grind
    · have symmetry : s(Sum.inr i,Sum.inl v) = s(Sum.inl v,Sum.inr i) := Sym2.eq_swap
      rw [symmetry]
      simp only [L,A,B,left_coverage,leftCount,placed_cross,zero_add]
      have rA : v ∈ Set.range g₁ ↔ v ≠ q₁ (.inr ()) := hr₁ ▸ r₁ v
      have rB : v ∈ Set.range g₂ ↔ v ≠ x := hr₂ ▸ r₂ v
      have rr := newPair v i
      dsimp only [enc]
      fin_cases i <;> simp [extras,d,rA,rB,r₂,List.count_cons] at rr ⊢ <;> split_ifs <;> grind
    · simp only [L,A,B,left_coverage,leftCount,placed_new,zero_add,add_zero]
      fin_cases i <;> fin_cases j <;> simp [extras,label,enc]

end BHP.EvenThreeFour

namespace BHP

theorem one_ham_even3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (he : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (3*n-14)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 4) (hold : AlspachHolds (n-3)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_even3with4 hn he ha hh ht hp hold
  exact EvenThreeFour.extend hn he b hb

end BHP
end

/- SmallException -/
section
namespace BHP

theorem triangles_small_exception {n : ℕ} (hn : 15 ≤ n) (h1 : AlspachHolds (n-1))
    (h3 : AlspachHolds (n-3)) {t k : ℕ} (hk : k = 4 ∨ k = 5)
    {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n = 1)
    (heq : a = Multiset.replicate t 3 + {k} + {n}) : Realizes n a := by
  have counts (j : ℕ) (hj : j = 4 ∨ j = 5) :
      a.count j = if j = k then 1 else 0 := by
    rw [heq]
    simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
    split_ifs <;> omega
  have hf := counts 4 (Or.inl rfl)
  have hp := counts 5 (Or.inr rfl)
  have hs : ¬ Smallish n (a.count 4) (a.count 5) := by intro h; have := h.2.1; split_ifs at hp <;> omega
  rcases Nat.even_or_odd n with he|ho
  · have h := one_even_threshold hn he ha hh
    have ht : (3*n-14)/2 ≤ a.count 3 := by
      rcases h with h|h|h|h
      · exact (hs h).elim
      · exact h
      · split_ifs at hf <;> omega
      · split_ifs at hp <;> omega
    rcases hk with rfl|rfl
    · exact one_ham_even3with4 hn he ha hh ht (by simpa using hf.ge) h3
    · exact one_ham_even3with5 hn he ha hh (by omega) (by simpa using hp.ge) h1
  · have h := one_odd_threshold hn ho ha hh
    have ht : (n-5)/2 ≤ a.count 3 := by
      rcases h with h|h|h|h
      · exact (hs h).elim
      · exact h
      · split_ifs at hf <;> omega
      · split_ifs at hp <;> omega
    rcases hk with rfl|rfl
    · exact one_ham_odd3with4 hn ho ha hh ht (by simpa using hf.ge) h1
    · exact one_ham_odd3with5 hn ho ha hh ht (by simpa using hp.ge) h1

end BHP
end

open BHP

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H1]
  intro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ caseH
  have ha : BHP.IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  by_cases hz : a.count n = 0
  · exact main_lemma_zero_hams hn h1 h2 ha hz
  have hh : a.count n = 1 := by omega
  have other := caseH.resolve_right hz
  apply main_lemma_one_ham_of_constructions hn ha hh
  exact {
    smallish := fun _ hs => (other.1 hs).elim
    odd4 := fun ho ht => one_ham_odd4 hn ho ha hh ht h2
    noFoursFives := by
      intro t k ht hk hu heq
      by_cases hs : k = 4 ∨ k = 5
      · exact triangles_small_exception hn h1 h3 hs ha hh heq
      · exact (other.2.1 ⟨t,k,ht,by omega,hu,heq⟩).elim
    odd3with4 := fun ho ht hf => one_ham_odd3with4 hn ho ha hh ht hf h1
    odd3with5 := fun ho ht hp => one_ham_odd3with5 hn ho ha hh ht hp h1
    odd5 := fun ho hp => (other.2.2 (.inl ⟨ho,hp⟩)).elim
    even3with4 := fun he ht hp => one_ham_even3with4 hn he ha hh ht hp h3
    even3with5 := fun he ht hp => one_ham_even3with5 hn he ha hh ht hp h1
    even4 := fun he ht => one_ham_even4 hn he ha hh ht h2
    even5 := fun he hp => (other.2.2 (.inr ⟨he,hp⟩)).elim
  }

