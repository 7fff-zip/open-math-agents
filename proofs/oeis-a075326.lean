import OMAStatements.S_oeis_a075326

/-!
The anti-k-nacci terms occupy one position in each consecutive block of k² + 1 positive
integers. Removing that position leaves k batches of k addends. This is the block
construction of Fokkink and Joshi, *Anti-recurrence sequences*, §4.
https://math.colgate.edu/~integers/aa24/aa24.pdf
-/

namespace A075326

private def period (k : ℕ) : ℕ := k * k + 1
private def tri (k : ℕ) : ℕ := k * (k + 1) / 2
private def half (k : ℕ) : ℕ := (k - 1) / 2
private def first (k : ℕ) : ℕ := tri k - half k
/-- The number of addends in batch `j` that shift by one to skip position `r`. -/
private def clip (k j r : ℕ) : ℕ := min k (k * (j + 1) + 1 - r)
private def next (k j r : ℕ) : ℕ := tri k + clip k j r - j

private theorem block_constants {k : ℕ} (hk : 2 ≤ k) :
    half k < k ∧ k < first k ∧ k * half k + 1 < first k ∧
      first k + k - 1 ≤ k * (half k + 2) ∧ first k + k - 1 ≤ period k ∧
      first k = (k ^ 2 + 2) / 2 := by
  have hp := Nat.mod_add_div k 2
  have hm := Nat.mod_lt k (by decide : 0 < 2)
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with he | ho
  · obtain ⟨h, rfl⟩ : ∃ h : ℕ, k = 2 * (h + 1) := ⟨k / 2 - 1, by omega⟩
    have ht : tri (2 * (h + 1)) = (h + 1) * (2 * (h + 1) + 1) := by
      unfold tri
      have e : 2 * (h + 1) * (2 * (h + 1) + 1) =
          ((h + 1) * (2 * (h + 1) + 1)) * 2 := by ring
      rw [e, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hh : half (2 * (h + 1)) = h := by unfold half; omega
    have hd : ((2 * (h + 1)) ^ 2 + 2) / 2 = 2 * (h + 1) * (h + 1) + 1 := by
      have e : (2 * (h + 1)) ^ 2 + 2 = (2 * (h + 1) * (h + 1) + 1) * 2 := by ring
      rw [e, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hf : first (2 * (h + 1)) = 2 * (h + 1) * (h + 1) + 1 := by
      unfold first
      rw [ht, hh]
      have e : (h + 1) * (2 * (h + 1) + 1) = 2 * (h + 1) * (h + 1) + 1 + h :=
        by ring
      omega
    rw [hf, hh, hd]
    unfold period
    refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_, rfl⟩
    · apply Nat.sub_le_of_le_add
      nlinarith
    · apply Nat.sub_le_of_le_add
      nlinarith
  · obtain ⟨h, rfl⟩ : ∃ h : ℕ, k = 2 * (h + 1) + 1 := ⟨k / 2 - 1, by omega⟩
    have ht : tri (2 * (h + 1) + 1) = (2 * (h + 1) + 1) * (h + 2) := by
      unfold tri
      have e : (2 * (h + 1) + 1) * (2 * (h + 1) + 1 + 1) =
          ((2 * (h + 1) + 1) * (h + 2)) * 2 := by ring
      rw [e, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hh : half (2 * (h + 1) + 1) = h + 1 := by unfold half; omega
    have hd : ((2 * (h + 1) + 1) ^ 2 + 2) / 2 = (2 * (h + 1) + 1) * (h + 1) + h + 2 := by
      have e : (2 * (h + 1) + 1) ^ 2 + 2 =
          ((2 * (h + 1) + 1) * (h + 1) + h + 2) * 2 + 1 := by ring
      rw [e]; omega
    have hf : first (2 * (h + 1) + 1) = (2 * (h + 1) + 1) * (h + 1) + h + 2 := by
      unfold first
      rw [ht, hh]
      have e : (2 * (h + 1) + 1) * (h + 2) =
          (2 * (h + 1) + 1) * (h + 1) + h + 2 + (h + 1) := by ring
      omega
    rw [hf, hh, hd]
    unfold period
    refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_, rfl⟩
    · apply Nat.sub_le_of_le_add
      nlinarith
    · apply Nat.sub_le_of_le_add
      nlinarith

private theorem half_le_tri {k : ℕ} (hk : 2 ≤ k) : half k ≤ tri k := by
  obtain ⟨_, hf, _, _, _, _⟩ := block_constants hk
  unfold first at hf
  omega

private theorem next_bounds {k j r : ℕ} (hk : 2 ≤ k) (hj : j < k)
    (hlo : first k ≤ r) (hhi : r ≤ first k + k - 1) :
    first k ≤ next k j r ∧ next k j r ≤ first k + k - 1 := by
  obtain ⟨hhalf, hfirst, hleft, hright, _, _⟩ := block_constants hk
  have htri := half_le_tri hk
  have hfirstEq : first k + half k = tri k := by unfold first; omega
  have hc : clip k j r ≤ k := min_le_left _ _
  have hsmall (hj : j < half k) : clip k j r = 0 := by
    have hm := Nat.mul_le_mul_left k (show j + 1 ≤ half k by omega)
    unfold clip
    have hz : k * (j + 1) + 1 - r = 0 := by omega
    rw [hz, Nat.min_zero]
  have hmiddle (hj : j = half k) : clip k j r < k := by
    have hm : k * (j + 1) = k * half k + k := by rw [hj, Nat.mul_succ]
    have hle := min_le_right k (k * (j + 1) + 1 - r)
    unfold clip
    omega
  have hmiddle' (hj : j = half k + 1) : 1 ≤ clip k j r := by
    have hm : k * (j + 1) = k * (half k + 2) := congrArg (k * ·) (by omega)
    exact le_min (by omega) (by omega)
  have hlarge (hj : half k + 1 < j) : clip k j r = k := by
    have hm := Nat.mul_le_mul_left k (show half k + 2 ≤ j by omega)
    unfold clip
    rw [Nat.mul_succ]
    exact min_eq_left (by omega)
  unfold next
  rcases lt_trichotomy j (half k) with h | h | h
  · have := hsmall h
    omega
  · have := hmiddle h
    omega
  · by_cases h' : j = half k + 1
    · have := hmiddle' h'
      omega
    · have := hlarge (by omega)
      omega

/-- The within-block position of the indexed positive term. -/
private def offset (k n : ℕ) : ℕ :=
  if _h : 2 ≤ k ∧ 0 < n then next k (n % k) (offset k (n / k)) else tri k
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 (by omega)

private theorem offset_bounds {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    first k ≤ offset k n ∧ offset k n ≤ first k + k - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [offset]
    split
    · rename_i h
      obtain ⟨hl, hr⟩ := ih (n / k) (Nat.div_lt_self h.2 (by omega))
      exact next_bounds hk (Nat.mod_lt _ (by omega)) hl hr
    · have hhalf := (block_constants hk).1
      have htri := half_le_tri hk
      unfold first
      omega

private theorem offset_step {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    offset k n = next k (n % k) (offset k (n / k)) := by
  by_cases hn : n = 0
  · subst n
    have ho : offset k 0 = tri k := by rw [offset]; simp
    have hl := (offset_bounds hk 0).1
    have hf := (block_constants hk).2.1
    simp [ho, next, clip, show k + 1 - tri k = 0 by omega]
  · conv_lhs => rw [offset]
    exact dif_pos ⟨hk, Nat.pos_of_ne_zero hn⟩

end A075326
namespace A075326

private def term (k n : ℕ) : ℕ := n * period k + offset k n

/-- Enumerate the positive integers outside the modeled terms in increasing order. -/
private def addend (k i : ℕ) : ℕ :=
  let q := i / (k * k)
  let t := i % (k * k)
  q * period k + (t + 1) + if offset k q ≤ t + 1 then 1 else 0

private theorem offset_window {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    k < offset k q ∧ offset k q ≤ period k := by
  obtain ⟨hl, hr⟩ := offset_bounds hk q
  obtain ⟨_, hf, _, _, hp, _⟩ := block_constants hk
  omega

private theorem addend_block {k t : ℕ} (hk : 2 ≤ k) (q : ℕ) (ht : t < k * k) :
    addend k (k * k * q + t) =
      q * period k + (t + 1) + if offset k q ≤ t + 1 then 1 else 0 := by
  have hp : 0 < k * k := Nat.mul_pos (by omega) (by omega)
  unfold addend
  simp only [Nat.mul_add_div hp, Nat.mul_add_mod, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht,
    Nat.add_zero]

private theorem addend_window {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    i / (k*k) * period k < addend k i ∧
      addend k i ≤ (i / (k*k) + 1) * period k := by
  have hp : 0 < k * k := Nat.mul_pos (by omega) (by omega)
  have ht := Nat.mod_lt i hp
  unfold addend
  dsimp only
  rw [Nat.add_mul, one_mul]
  unfold period
  split <;> omega

private theorem term_window {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    q * period k < term k q ∧ term k q ≤ (q + 1) * period k := by
  have ho := offset_window hk q
  unfold term
  rw [Nat.add_mul, one_mul]
  omega

private theorem addend_strict {k : ℕ} (hk : 2 ≤ k) : StrictMono (addend k) := by
  intro i j hij
  let s := k * k
  have hp : 0 < s := Nat.mul_pos (by omega) (by omega)
  have hq := Nat.div_le_div_right (c := s) (le_of_lt hij)
  by_cases h : i / s = j / s
  · have hi := Nat.mod_add_div i s
    have hj := Nat.mod_add_div j s
    have ht : i % s < j % s := by rw [h] at hi; omega
    change i / (k*k) = j / (k*k) at h
    change i % (k*k) < j % (k*k) at ht
    unfold addend
    dsimp only
    rw [h]
    split <;> split <;> omega
  · have h' : i / (k*k) + 1 ≤ j / (k*k) := by change i / s + 1 ≤ j / s; omega
    exact (addend_window hk i).2.trans_lt
      ((Nat.mul_le_mul_right _ h').trans_lt (addend_window hk j).1)

private theorem term_ne_addend {k : ℕ} (hk : 2 ≤ k) (q i : ℕ) :
    term k q ≠ addend k i := by
  rcases lt_trichotomy q (i / (k*k)) with h | h | h
  · exact ne_of_lt ((term_window hk q).2.trans_lt
      ((Nat.mul_le_mul_right _ h).trans_lt (addend_window hk i).1))
  · unfold term addend
    dsimp only
    rw [h]
    split <;> omega
  · exact ne_of_gt ((addend_window hk i).2.trans_lt
      ((Nat.mul_le_mul_right _ h).trans_lt (term_window hk q).1))

private theorem classify {k : ℕ} (hk : 2 ≤ k) (x : ℕ) (hx : 0 < x) :
    (∃ q, x = term k q) ∨ ∃ i, x = addend k i := by
  let q := (x - 1) / period k
  let r := (x - 1) % period k + 1
  have hp : 0 < period k := by unfold period; omega
  have hr : 0 < r ∧ r ≤ period k := by
    have hm := Nat.mod_lt (x - 1) hp
    dsimp [r]
    omega
  have hx' : x = q * period k + r := by
    have hm := Nat.mod_add_div (x - 1) (period k)
    dsimp [q, r]
    rw [Nat.mul_comm (period k)] at hm
    omega
  have ho := offset_window hk q
  rcases lt_trichotomy r (offset k q) with h | h | h
  · right
    refine ⟨k*k*q+(r-1), ?_⟩
    have ht : r - 1 < k*k := by unfold period at *; omega
    rw [addend_block hk q ht, if_neg (by omega), hx']
    omega
  · exact Or.inl ⟨q, by rw [hx', h, term]⟩
  · right
    refine ⟨k*k*q+(r-2), ?_⟩
    have ht : r - 2 < k*k := by unfold period at *; omega
    rw [addend_block hk q ht, if_pos (by omega), hx']
    omega

private theorem quotient_addend {k i n : ℕ} (hk : 2 ≤ k) (hi : i < k) :
    (k * n + i) / (k*k) = n / k ∧
      (k * n + i) % (k*k) = k * (n % k) + i := by
  have hk' : 0 < k := by omega
  have hp : 0 < k*k := Nat.mul_pos hk' hk'
  have hn := Nat.mod_add_div n k
  have hm := Nat.mod_lt n hk'
  have hr : k * (n % k) + i < k*k := by
    have hl := Nat.mul_le_mul_left k (show n % k + 1 ≤ k by omega)
    rw [Nat.mul_succ] at hl
    omega
  have he : k * n + i = k*k*(n/k)+(k*(n%k)+i) := by
    calc
      k * n + i = k * (n % k + k * (n / k)) + i := by rw [hn]
      _ = _ := by ring
  rw [he, Nat.mul_add_div hp, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, Nat.add_zero]
  exact ⟨rfl, rfl⟩

/-- Every term before an addend of batch `n` has already been used at step `n`. -/
private theorem earlier_hole {k n i q : ℕ} (hk : 2 ≤ k) (hi : i < k)
    (h : term k q ≤ addend k (k*n+i)) : q < n := by
  have hq := (quotient_addend hk (n := n) hi).1
  have ha := (addend_window hk (k*n+i)).2
  rw [hq] at ha
  have hqq : q ≤ n/k := by
    by_contra! hlt
    have hp := Nat.mul_le_mul_right (period k) (show n/k+1 ≤ q by omega)
    have ht := (term_window hk q).1
    omega
  by_cases hn : n = 0
  · subst n
    have hq0 : q = 0 := by simpa using hqq
    subst q
    have hu := (offset_window hk 0).1
    have hi' : i < k*k := by
      have hp := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
      omega
    simp only [Nat.mul_zero, Nat.zero_add] at h
    have hb := addend_block hk 0 hi'
    simp only [Nat.mul_zero, Nat.zero_add, if_neg (show ¬offset k 0 ≤ i + 1 by omega),
      Nat.add_zero] at hb
    unfold term at h
    omega
  · exact hqq.trans_lt (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))

private theorem nth_addend {k n : ℕ} (hk : 2 ≤ k) {U : Finset ℕ}
    (hU : ∀ x : ℕ, x ∈ U ↔
      x = 0 ∨ (∃ q < n, x = term k q) ∨ (∃ i < k*n, x = addend k i))
    {i : ℕ} (hi : i < k) :
    Nat.nth (fun x => x ∉ U) i = addend k (k*n+i) := by
  have hInf : (Set.ofPred (fun x : ℕ => x ∉ U)).Infinite := U.finite_toSet.infinite_compl
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply (Nat.isLeast_nth_of_infinite hInf (n := i)).unique
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hU]
      rintro (hz | ⟨q, hq, hEq⟩ | ⟨j, hj, hEq⟩)
      · have hp := (addend_window hk (k*n+i)).1
        omega
      · exact term_ne_addend hk q _ hEq.symm
      · have hlt := addend_strict hk (show j < k*n+i by omega)
        omega
    · intro j hj
      rw [ih j hj (hj.trans hi)]
      exact addend_strict hk (by omega)
    · intro x hx
      rcases hx with ⟨hx, hprior⟩
      by_contra! hlt
      have hpos : 0 < x := by
        by_contra! h
        exact hx ((hU x).2 (Or.inl (by omega)))
      rcases classify hk x hpos with ⟨q, hq⟩ | ⟨j, hj⟩
      · exact hx ((hU x).2 (Or.inr (Or.inl ⟨q, earlier_hole hk hi (hq ▸ hlt.le), hq⟩)))
      · have hj' : j < k*n+i := (addend_strict hk).lt_iff_lt.mp (hj ▸ hlt)
        by_cases hjlt : j < k*n
        · exact hx ((hU x).2 (Or.inr (Or.inr ⟨j, hjlt, hj⟩)))
        · let l := j - k*n
          have hl : l < i := by dsimp [l]; omega
          have hji : j = k*n+l := by dsimp [l]; omega
          have hh := hprior l hl
          rw [ih l hl (hl.trans hi), ← hji, ← hj] at hh
          exact (lt_irrefl x hh)

end A075326
namespace A075326

private theorem tri_eq_sum (k : ℕ) : tri k = k + ∑ i ∈ Finset.range k, i := by
  unfold tri
  have hs := Finset.sum_range_id_mul_two k
  have h : k * (k + 1) = (k + ∑ i ∈ Finset.range k, i) * 2 := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one] at hs
      rw [Nat.add_mul (k+1) (∑ i ∈ Finset.range (k+1), i) 2, hs]
      ring
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem sum_tail (k t : ℕ) :
    (∑ i ∈ Finset.range k, if t ≤ i then (1 : ℕ) else 0) = k-t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

private theorem sum_addends {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (∑ i ∈ Finset.range k, addend k (k*n+i)) = term k n := by
  let q := n / k
  let j := n % k
  let r := offset k q
  let b := q * period k + k * j + 1
  have he (i : ℕ) (hi : i < k) :
      addend k (k*n+i) = b + i + if r - (k*j+1) ≤ i then 1 else 0 := by
    obtain ⟨hq, hj⟩ := quotient_addend hk (n := n) hi
    unfold addend
    dsimp only
    rw [hq, hj]
    change q * period k + (k*j+i+1) + (if r ≤ k*j+i+1 then 1 else 0) =
      b + i + if r - (k*j+1) ≤ i then 1 else 0
    have hh : (r ≤ k*j+i+1) ↔ r - (k*j+1) ≤ i := by omega
    simp only [hh]
    dsimp [b]
    omega
  have hs : (∑ i ∈ Finset.range k, addend k (k*n+i)) =
      k*b + (∑ i ∈ Finset.range k, i) + (k - (r - (k*j+1))) := by
    calc
      _ = ∑ i ∈ Finset.range k, (b + i + if r - (k*j+1) ≤ i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact he i (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_tail]
        simp
  have hc : k - (r - (k*j+1)) = clip k j r := by
    unfold clip
    rw [Nat.mul_succ]
    omega
  have hn : n = j + k*q := (Nat.mod_add_div n k).symm
  have hbase : k*b+j = n*period k+k := by
    dsimp [b]
    rw [hn]
    unfold period
    ring
  have htri : k + (∑ i ∈ Finset.range k, i) = tri k := (tri_eq_sum k).symm
  have hbound : k ≤ tri k := by omega
  have hj : j < k := Nat.mod_lt _ (by omega)
  rw [hs, hc, term, offset_step hk n]
  change k*b + (∑ i ∈ Finset.range k, i) + clip k j r = n*period k + next k j r
  unfold next
  omega

private theorem earlier_or_batch {k n : ℕ} (f : ℕ → ℕ) (x : ℕ) :
    (∃ j < k*(n+1), x = f j) ↔
      (∃ j < k*n, x = f j) ∨ ∃ i < k, x = f (k*n+i) := by
  rw [Nat.mul_succ]
  constructor
  · rintro ⟨j, hj, hx⟩
    by_cases h : j < k*n
    · exact Or.inl ⟨j, h, hx⟩
    · have hEq : k*n+(j-k*n) = j := by omega
      refine Or.inr ⟨j-k*n, by omega, ?_⟩
      rwa [hEq]
  · rintro (⟨j, hj, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨j, by omega, hx⟩
    · exact ⟨k*n+i, by omega, hx⟩

open OMA.S_oeis_a075326 in
private theorem st_model {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (0 < n → anti k n = term k (n-1)) ∧
    ∀ x : ℕ, x ∈ (st k n).2 ↔
      x = 0 ∨ (∃ q < n, x = term k q) ∨ (∃ i < k*n, x = addend k i) := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    have hNth {i : ℕ} (hi : i < k) :
        Nat.nth (fun x => x ∉ (st k n).2) i = addend k (k*n+i) :=
      nth_addend hk ih.2 hi
    have hsum : (∑ i ∈ Finset.range k, Nat.nth (fun x => x ∉ (st k n).2) i) = term k n := by
      calc
        _ = ∑ i ∈ Finset.range k, addend k (k*n+i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hNth (Finset.mem_range.mp hi)
        _ = _ := sum_addends hk n
    constructor
    · intro _
      simpa only [anti, st, Nat.succ_sub_one] using hsum
    · intro x
      rw [st]
      simp only [Finset.mem_union, Finset.mem_singleton]
      rw [hsum]
      have himg : x ∈ (Finset.range k).image (fun i => Nat.nth (fun x => x ∉ (st k n).2) i) ↔
          ∃ i < k, x = addend k (k*n+i) := by
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm.trans (hNth hi)⟩,
          fun ⟨i, hi, he⟩ => ⟨i, hi, (hNth hi).trans he.symm⟩⟩
      rw [himg, ih.2 x, earlier_or_batch]
      have hterm : (∃ q < n+1, x = term k q) ↔
          (∃ q < n, x = term k q) ∨ x = term k n := by
        constructor
        · rintro ⟨q, hq, hEq⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with h | rfl
          · exact Or.inl ⟨q, h, hEq⟩
          · exact Or.inr hEq
        · rintro (⟨q, hq, hEq⟩ | hEq)
          · exact ⟨q, by omega, hEq⟩
          · exact ⟨n, by omega, hEq⟩
      rw [hterm]
      constructor
      · rintro (((hz | ht | ha) | hb) | hn)
        · exact Or.inl hz
        · exact Or.inr (Or.inl (Or.inl ht))
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr hb))
        · exact Or.inr (Or.inl (Or.inr hn))
      · rintro (hz | (ht | hn) | (ha | hb))
        · exact Or.inl (Or.inl (Or.inl hz))
        · exact Or.inl (Or.inl (Or.inr (Or.inl ht)))
        · exact Or.inr hn
        · exact Or.inl (Or.inl (Or.inr (Or.inr ha)))
        · exact Or.inl (Or.inr hb)

end A075326
namespace A075326

private theorem offset_two (n : ℕ) : offset 2 n = 3 ∨ offset 2 n = 4 := by
  have h := offset_bounds (by decide : 2 ≤ 2) n
  norm_num [first, tri, half] at h
  omega

private theorem offset_two_even (m : ℕ) : offset 2 (2*m) = 3 := by
  rw [offset_step (by decide : 2 ≤ 2) (2*m)]
  rw [show 2*m%2 = 0 by omega, show 2*m/2=m by omega]
  rcases offset_two m with h | h <;> norm_num [next, clip, tri, h]

private theorem offset_two_odd (m : ℕ) : offset 2 (2*m+1) = 7 - offset 2 m := by
  rw [offset_step (by decide : 2 ≤ 2) (2*m+1)]
  rw [show (2*m+1)%2 = 1 by omega, show (2*m+1)/2=m by omega]
  rcases offset_two m with h | h <;> norm_num [next, clip, tri, h]

private theorem term_even (m : ℕ) : term 2 (2*m) = 10*m + 3 := by
  rw [term, offset_two_even]
  norm_num [period]
  omega

private theorem term_four_one (m : ℕ) : term 2 (4*m+1) = 20*m + 9 := by
  rw [show 4*m+1=2*(2*m)+1 by omega, term, offset_two_odd, offset_two_even]
  norm_num [period]
  omega

private theorem term_eight_three (m : ℕ) : term 2 (8*m+3) = 40*m + 18 := by
  rw [show 8*m+3=2*(2*(2*m)+1)+1 by omega, term,
    offset_two_odd, offset_two_odd, offset_two_even]
  norm_num [period]
  omega

open OMA.S_oeis_a075326

private theorem a_succ (n : ℕ) : a (n+1) = term 2 n := by
  simpa only [a, Nat.add_sub_cancel] using (st_model (by decide : 2 ≤ 2) (n+1)).1 (by omega)

private theorem residue_five (n : ℕ) : a (n+1) % 5 = 3 ∨ a (n+1) % 5 = 4 := by
  rw [a_succ, term]
  change (n*5+offset 2 n)%5 = 3 ∨ (n*5+offset 2 n)%5 = 4
  rw [Nat.mul_add_mod']
  rcases offset_two n with h | h <;> simp [h]

private theorem all_residues {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ i < k, anti k (n+1) % (k^2+1) = ((k^2+2)/2+i) % (k^2+1) := by
  have he := (st_model hk (n+1)).1 (by omega)
  simp only [Nat.add_sub_cancel] at he
  obtain ⟨hlo, hhi⟩ := offset_bounds hk n
  refine ⟨offset k n - first k, by omega, ?_⟩
  rw [show k^2+1=period k by simp [period, pow_two], ← (block_constants hk).2.2.2.2.2, he, term,
    Nat.mul_add_mod']
  congr 1
  omega

private theorem five_forms (n : ℕ) :
    a (n+1) % 10 = 3 ∨ a (n+1) % 20 = 9 ∨ a (n+1) % 40 = 18 ∨
      a (n+1) % 40 = 38 ∨ a (n+1) % 40 = 39 := by
  rw [a_succ]
  rcases (show n%2=0 ∨ n%4=1 ∨ n%8=3 ∨ n%8=7 by omega) with h | h | h | h
  · have he : n = 2*(n/2) := by omega
    have ha : term 2 n = 10*(n/2)+3 := (congrArg (term 2) he).trans (term_even (n/2))
    simp [ha]
  · have he : n = 4*(n/4)+1 := by omega
    have ha : term 2 n = 20*(n/4)+9 := (congrArg (term 2) he).trans (term_four_one (n/4))
    simp [ha]
  · have he : n = 8*(n/8)+3 := by omega
    have ha : term 2 n = 40*(n/8)+18 := (congrArg (term 2) he).trans (term_eight_three (n/8))
    simp [ha]
  · have he : n = 8*(n/8)+7 := by omega
    have hb : n*period 2 = 40*(n/8)+35 := by
      rw [show period 2 = 5 by decide]
      omega
    rw [term, hb, Nat.add_assoc, Nat.mul_add_mod]
    rcases offset_two n with h' | h' <;> simp [h']

private theorem has_square (j : ℕ) (hj : j % 10 = 3 ∨ j % 10 = 7) : ∃ n, a n = j^2 := by
  have hmod : j^2 % 20 = 9 := by
    rw [Nat.pow_mod]
    rcases (show j%20=3 ∨ j%20=7 ∨ j%20=13 ∨ j%20=17 by omega) with h | h | h | h <;>
      norm_num [h]
  let m := (j^2)/20
  refine ⟨4*m+1+1, ?_⟩
  rw [a_succ, term_four_one]
  dsimp [m]
  omega

private theorem has_cube (j : ℕ) (hj : j % 10 = 7) : ∃ n, a n = j^3 := by
  have hmod : j^3 % 10 = 3 := by rw [Nat.pow_mod, hj]
  let m := (j^3)/10
  refine ⟨2*m+1, ?_⟩
  rw [a_succ, term_even]
  dsimp [m]
  omega

end A075326

theorem OMA.solution : type_of% @OMA.S_oeis_a075326.main := by
  refine ⟨?_, ?_, ?_, A075326.has_square, A075326.has_cube⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact A075326.residue_five n
  · intro k hk n hn
    cases n with
    | zero => omega
    | succ n => exact A075326.all_residues hk n
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact A075326.five_forms n
