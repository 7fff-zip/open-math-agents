import OMAReductions.R_oeis_a393028_R1

/-!
# A393028, the finite initial segment `1543 < n < 739602`

Call a representation good when all its bases exceed one. If `m` and `m - 1` both have good
representations, the lemma `add_one` of the reduction turns the one of `m - 1` into a
representation of `m` that starts with base one, so `m` has two distinct representations.

Good representations are produced in the form `l ++ [(b, 2)]`, where `l` is a prefix with bases
in `[2, k]`, exponents at least `3` (strictly decreasing, bases strictly increasing) and value
at most `120000`, and `b > k`. The prefixes are enumerated by `levels`; a bit mask of their values,
shifted by `b ^ 2` for the admissible `b` and three tiers `k = 5, 8, 11`, covers every
`1543 ≤ m ≤ 739601` except `1702, 1775, 1790, 1891, 1918`. This covering is one kernel
evaluation of big natural number operations (`chk`). The value `1702` has an explicit good
representation; `1775, 1790, 1891, 1918` have none, so the eight values `n` with `n` or `n - 1`
among them get two explicit representations each.
-/

namespace OMA.A393028H1

open OMA.S_oeis_a393028

/-- One more term after a prefix whose last term is `(s, x)` and whose value is `v`:
a base in `(s, k]`, an exponent in `[3, x)`, value at most `R`. -/
def step (k R : ℕ) (st : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' (st.1 + 1) (k - st.1)).flatMap fun s =>
    ((List.range' 3 (st.2.1 - 3)).filter fun x => st.2.2 + s ^ x ≤ R).map
      fun x => (s, x, st.2.2 + s ^ x)

/-- All states reachable in at most `j` steps from the states `lv`. -/
def levels (k R : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, lv => lv
  | j + 1, lv => lv ++ levels k R j (lv.flatMap (step k R))

/-- Bit mask of the values of a list of states. -/
def mask (L : List (ℕ × ℕ × ℕ)) : ℕ := L.foldr (fun st acc => acc ||| 2 ^ st.2.2) 0

/-- Bit mask of prefix values for the tier `k`. -/
def gmask (k R : ℕ) : ℕ := mask (levels k R 8 [(1, 40, 0)])

/-- The mask `M` shifted by `b ^ 2` for `n` consecutive values of `b`. -/
def cov (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, b => (M <<< (b * b)) ||| cov M n (b + 1)

/-- The covering mask, together with the five values covered separately. -/
def bigX : ℕ :=
  cov (gmask 5 120000) 3 6 ||| cov (gmask 8 120000) 3 9 ||| cov (gmask 11 120000) 849 12 |||
    (2 ^ 1702 ||| 2 ^ 1775 ||| 2 ^ 1790 ||| 2 ^ 1891 ||| 2 ^ 1918)

/-- The number of values `1543 ≤ m ≤ 739601`. -/
def K : ℕ := 738059

set_option maxRecDepth 100000 in
theorem chk : (bigX >>> 1543) % 2 ^ K = 2 ^ K - 1 := by decide +kernel

/-- The invariant of a state `(s, x, v)`: a prefix (newest term first) with value `v`. -/
def Inv (k : ℕ) (st : ℕ × ℕ × ℕ) : Prop :=
  ∃ l : List (ℕ × ℕ), l.Pairwise (fun p q => q.1 < p.1 ∧ p.2 < q.2) ∧
    (∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ st.1 ∧ p.1 ≤ k ∧ st.2.1 ≤ p.2 ∧ 3 ≤ p.2) ∧
    (l.map fun p => p.1 ^ p.2).sum = st.2.2 ∧ 1 ≤ st.1

theorem inv_step {k R : ℕ} {st st' : ℕ × ℕ × ℕ} (h : Inv k st) (hm : st' ∈ step k R st) :
    Inv k st' := by
  obtain ⟨s, x, v⟩ := st
  obtain ⟨l, hpw, hb, hs, h1⟩ := h
  simp only [step, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'] at hm
  obtain ⟨s', ⟨i, hi, rfl⟩, x', ⟨⟨j, hj, rfl⟩, _⟩, rfl⟩ := hm
  simp only at h1
  refine ⟨(s + 1 + 1 * i, 3 + 1 * j) :: l, ?_, ?_, ?_, by simp only; omega⟩
  · refine List.Pairwise.cons ?_ hpw
    intro q hq
    have := hb q hq
    simp only at this ⊢
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only
      omega
    · have := hb p hp
      simp only at this ⊢
      omega
  · simp only [List.map_cons, List.sum_cons]
    simp only at hs
    omega

theorem inv_levels {k R : ℕ} : ∀ (j : ℕ) (lv : List (ℕ × ℕ × ℕ)),
    (∀ st ∈ lv, Inv k st) → ∀ st ∈ levels k R j lv, Inv k st
  | 0, lv, h => by
    intro st hst
    exact h st hst
  | j + 1, lv, h => by
    intro st hst
    simp only [levels, List.mem_append] at hst
    rcases hst with hst | hst
    · exact h st hst
    · refine inv_levels j _ ?_ st hst
      intro st' hst'
      obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hst'
      exact inv_step (h a ha) hb

theorem mask_sound : ∀ (L : List (ℕ × ℕ × ℕ)) (i : ℕ),
    (mask L).testBit i = true → ∃ st ∈ L, st.2.2 = i
  | [], i, h => by simp [mask] at h
  | a :: L, i, h => by
    have e : mask (a :: L) = mask L ||| 2 ^ a.2.2 := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · obtain ⟨st, hst, he⟩ := mask_sound L i h
      exact ⟨st, List.mem_cons_of_mem _ hst, he⟩
    · exact ⟨a, List.mem_cons_self, by simpa using h⟩

theorem gmask_sound {k R i : ℕ} (h : (gmask k R).testBit i = true) :
    ∃ s x : ℕ, Inv k (s, x, i) := by
  obtain ⟨⟨s, x, v⟩, hst, rfl⟩ := mask_sound _ i h
  refine ⟨s, x, inv_levels 8 _ ?_ _ hst⟩
  intro st hst
  simp only [List.mem_singleton] at hst
  subst hst
  exact ⟨[], List.Pairwise.nil, by simp, by simp, by simp⟩

theorem cov_sound (M : ℕ) : ∀ (n b i : ℕ), (cov M n b).testBit i = true →
    ∃ c, b ≤ c ∧ c < b + n ∧ c * c ≤ i ∧ M.testBit (i - c * c) = true
  | 0, b, i, h => by simp [cov] at h
  | n + 1, b, i, h => by
    have e : cov M (n + 1) b = (M <<< (b * b)) ||| cov M n (b + 1) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨b, le_rfl, by omega, h1, h2⟩
    · obtain ⟨c, h1, h2, h3, h4⟩ := cov_sound M n (b + 1) i h
      exact ⟨c, by omega, by omega, h3, h4⟩

theorem bits_of_eq {X lo n : ℕ} (h : (X >>> lo) % 2 ^ n = 2 ^ n - 1) {j : ℕ} (hj : j < n) :
    X.testBit (lo + j) = true := by
  have h' : ((X >>> lo) % 2 ^ n).testBit j = (2 ^ n - 1).testBit j := by rw [h]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at h'
  simpa [hj] using h'

theorem bigX_bit {m : ℕ} (h1 : 1543 ≤ m) (h2 : m < 739602) : bigX.testBit m = true := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 1543 + j := ⟨m - 1543, by omega⟩
  have hlt : j < K := by unfold K; omega
  exact bits_of_eq chk hlt

theorem head_ne_one {L : List (ℕ × ℕ)} (h : ∀ p ∈ L, 1 < p.1) :
    L.head?.map Prod.fst ≠ some 1 := by
  cases L with
  | nil => simp
  | cons p tail =>
    have := h p List.mem_cons_self
    simp only [List.head?_cons, Option.map_some, ne_eq, Option.some.injEq]
    omega

/-- A prefix of tier `k` followed by a square with base `c > k` is a good representation. -/
theorem good_of_inv {k c m s x : ℕ} (hk : k < c) (hc1 : 1 < c) (h : Inv k (s, x, m - c * c))
    (hc : c * c ≤ m) : ∃ l, IsRep m l ∧ ∀ p ∈ l, 1 < p.1 := by
  obtain ⟨l, hpw, hb, hs, -⟩ := h
  simp only at hb hs
  have hall : ∀ p ∈ l.reverse ++ [(c, 2)], 1 < p.1 ∧ 2 ≤ p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have := hb p (List.mem_reverse.mp hp)
      omega
    · simp only [List.mem_singleton] at hp
      subst hp
      simp only
      omega
  refine ⟨l.reverse ++ [(c, 2)], ⟨by simp, ?_, ?_, ?_, ?_⟩, fun p hp => (hall p hp).1⟩
  · intro p hp
    have := hall p hp
    omega
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_reverse.mpr hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb'
    simp only [List.mem_singleton] at hb'
    subst hb'
    have := hb a (List.mem_reverse.mp ha)
    simp only
    omega
  · simp only [List.map_append, List.map_reverse, List.sum_append, List.sum_reverse,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hs]
    have : c ^ 2 = c * c := by ring
    omega
  · intro hh
    exact absurd hh (head_ne_one fun p hp => (hall p hp).1)

theorem good (m : ℕ) (h1 : 1543 ≤ m) (h2 : m < 739602)
    (hx : m ≠ 1775 ∧ m ≠ 1790 ∧ m ≠ 1891 ∧ m ≠ 1918) :
    ∃ l, IsRep m l ∧ ∀ p ∈ l, 1 < p.1 := by
  have hb := bigX_bit h1 h2
  have e : bigX = cov (gmask 5 120000) 3 6 ||| cov (gmask 8 120000) 3 9 |||
      cov (gmask 11 120000) 849 12 |||
      (2 ^ 1702 ||| 2 ^ 1775 ||| 2 ^ 1790 ||| 2 ^ 1891 ||| 2 ^ 1918) := rfl
  rw [e] at hb
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  rcases hb with ((hb | hb) | hb) | ((((hb | hb) | hb) | hb) | hb)
  · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := cov_sound _ _ _ _ hb
    obtain ⟨s, x, hi⟩ := gmask_sound hc4
    exact good_of_inv (by omega) (by omega) hi hc3
  · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := cov_sound _ _ _ _ hb
    obtain ⟨s, x, hi⟩ := gmask_sound hc4
    exact good_of_inv (by omega) (by omega) hi hc3
  · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := cov_sound _ _ _ _ hb
    obtain ⟨s, x, hi⟩ := gmask_sound hc4
    exact good_of_inv (by omega) (by omega) hi hc3
  · subst hb
    refine ⟨[(2, 7), (3, 5), (11, 3)], ?_, by decide⟩
    unfold IsRep
    decide
  all_goals omega

theorem two_reps (n : ℕ) (l₁ l₂ : List (ℕ × ℕ)) (h : l₁ ≠ l₂) (h₁ : IsRep n l₁)
    (h₂ : IsRep n l₂) : InSeq n := ⟨l₁, l₂, h, h₁, h₂⟩

end OMA.A393028H1

open OMA.S_oeis_a393028 OMA.A393028H1

theorem OMA.solution : OMA.R_oeis_a393028_R1.H1 := by
  intro n h1 h2
  by_cases hx : n = 1775 ∨ n = 1776 ∨ n = 1790 ∨ n = 1791 ∨ n = 1891 ∨ n = 1892 ∨
      n = 1918 ∨ n = 1919
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact two_reps _ [(1, 6), (4, 5), (5, 3), (25, 2)] [(1, 7), (2, 6), (3, 4), (9, 3), (30, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(2, 6), (3, 5), (4, 4), (9, 3), (22, 2)] [(2, 6), (7, 3), (37, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(1, 6), (2, 5), (3, 4), (10, 3), (26, 2)]
        [(1, 7), (2, 6), (4, 5), (5, 3), (24, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(2, 6), (3, 4), (5, 3), (39, 2)] [(2, 6), (3, 5), (10, 3), (22, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(1, 7), (2, 6), (3, 4), (4, 3), (41, 2)]
        [(1, 7), (2, 6), (4, 4), (9, 3), (29, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(2, 4), (3, 3), (43, 2)] [(2, 5), (11, 3), (23, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(1, 6), (2, 5), (4, 4), (9, 3), (30, 2)] [(1, 6), (2, 5), (9, 3), (34, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
    · exact two_reps _ [(2, 5), (3, 4), (5, 3), (41, 2)] [(2, 7), (3, 3), (42, 2)]
        (by decide) (by unfold IsRep; decide) (by unfold IsRep; decide)
  · obtain ⟨u, hu, pu⟩ := good n (by omega) h2 (by omega)
    obtain ⟨v, hv, pv⟩ := good (n - 1) (by omega) (by omega) (by omega)
    obtain ⟨w, hw1, hw2⟩ := OMA.R_oeis_a393028_R1.add_one hv pv
    rw [Nat.sub_add_cancel (by omega)] at hw2
    refine ⟨u, w, ?_, hu, hw2⟩
    rintro rfl
    exact head_ne_one pu hw1
