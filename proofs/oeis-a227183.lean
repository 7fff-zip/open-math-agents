import OMAStatements.S_oeis_a227183

/-!
# oeis-a227183: binary run lengths encode every partition exactly once

Write `P k = parts (runs (bits k))` and `M k` for the multiset of `P k`. Appending a low bit to
`q ≠ 0` either extends the first run (when the new bit equals the lowest bit of `q`), which adds `1`
to every part, or starts a new run of length `1`, which adds a part `1`:
`M (2q + e) = (M q).map (· + 1)` or `M (2q + e) = 1 ::ₘ M q`.
The second case is exactly the one with `1 ∈ M (2q + e)`, so by strong induction `k ↦ M k` is a
bijection from `ℕ` onto the finite multisets of positive integers, mapping `{k | a k = n}` onto the
partitions of `n`. Also `M (2^n - 1) = {n}`, and `a` grows by at least one per bit, so `k < 2^(a k)`.
-/

-- Problem: OEIS A227183 (partitions encoded by binary run lengths)
-- Credit: @SulkBash

open OMA.S_oeis_a227183

namespace A227183

lemma runsAux_succ (l : List Bool) (b : Bool) (c : ℕ) :
    ∃ h t, runsAux l b c = h :: t ∧ runsAux l b (c + 1) = (h + 1) :: t := by
  induction l generalizing b c with
  | nil => exact ⟨c, [], by simp [runsAux], by simp [runsAux]⟩
  | cons x l ih =>
    by_cases hx : x = b
    · obtain ⟨h, t, h1, h2⟩ := ih b (c + 1)
      exact ⟨h, t, by simp [runsAux, hx, h1], by simp [runsAux, hx, h2]⟩
    · exact ⟨c, runsAux l x 1, by simp [runsAux, hx], by simp [runsAux, hx]⟩

lemma runsAux_pos (l : List Bool) (b : Bool) (c : ℕ) (hc : 1 ≤ c) :
    ∀ r ∈ runsAux l b c, 1 ≤ r := by
  induction l generalizing b c with
  | nil => intro r hr; simp [runsAux] at hr; omega
  | cons x l ih =>
    intro r hr
    by_cases hx : x = b
    · simp only [runsAux, hx, if_true] at hr
      exact ih b (c + 1) (by omega) r hr
    · simp only [runsAux, hx, if_false, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hc
      · exact ih x 1 le_rfl r hr

lemma runs_pos (l : List Bool) : ∀ r ∈ runs l, 1 ≤ r := by
  cases l with
  | nil => simp [runs]
  | cons x l => exact runsAux_pos l x 1 le_rfl

lemma partsAux_succ (rs : List ℕ) (p : ℕ) (hp : 1 ≤ p) (hrs : ∀ r ∈ rs, 1 ≤ r) :
    partsAux (p + 1) rs = (partsAux p rs).map (· + 1) := by
  induction rs generalizing p with
  | nil => simp [partsAux]
  | cons r rs ih =>
    have hr : 1 ≤ r := hrs r (by simp)
    have e : p + 1 + r - 1 = (p + r - 1) + 1 := by omega
    simp only [partsAux, e, List.map_cons]
    rw [ih (p + r - 1) (by omega) (fun x hx => hrs x (by simp [hx]))]

lemma partsAux_pos (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) :
    ∀ p : ℕ, 1 ≤ p → ∀ x ∈ partsAux p rs, 1 ≤ x := by
  induction rs with
  | nil => simp [partsAux]
  | cons r rs ih =>
    intro p hp x hx
    have hr : 1 ≤ r := hrs r (by simp)
    have ih := ih (fun y hy => hrs y (by simp [hy]))
    simp only [partsAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih (p + r - 1) (by omega) x hx

lemma parts_pos (ρ : List ℕ) (hρ : ∀ r ∈ ρ, 1 ≤ r) : ∀ x ∈ parts ρ, 1 ≤ x := by
  cases ρ with
  | nil => simp [parts]
  | cons r rs =>
    intro x hx
    simp only [parts, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hρ x (by simp)
    · exact partsAux_pos rs (fun y hy => hρ y (by simp [hy])) r (hρ r (by simp)) x hx

lemma parts_one_cons (ρ : List ℕ) : parts (1 :: ρ) = 1 :: parts ρ := by
  cases ρ with
  | nil => simp [parts, partsAux]
  | cons r rs =>
    have e : 1 + r - 1 = r := by omega
    simp [parts, partsAux, e]

/-- The parts list of `k`. -/
def P (k : ℕ) : List ℕ := parts (runs (Nat.bits k))

/-- The multiset of parts of `k`. -/
def M (k : ℕ) : Multiset ℕ := (P k : Multiset ℕ)

lemma a_eq (k : ℕ) : a k = (M k).sum := by
  simp [a, M, P]

lemma bits_of_ne {q : ℕ} (hq : q ≠ 0) : Nat.bits q = decide (q % 2 = 1) :: Nat.bits (q / 2) := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have e : q = 2 * (q / 2) := by omega
    have hq2 : q / 2 ≠ 0 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit0_bits _ hq2]
    simp [h]
  · have e : q = 2 * (q / 2) + 1 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit1_bits]
    simp [h]

lemma P_cons (b : Bool) {q : ℕ} (hq : q ≠ 0) :
    parts (runs (b :: Nat.bits q)) =
      if decide (q % 2 = 1) = b then (P q).map (· + 1) else 1 :: P q := by
  unfold P
  rw [bits_of_ne hq]
  set c := decide (q % 2 = 1)
  set l := Nat.bits (q / 2)
  by_cases h : c = b
  · rw [if_pos h, ← h]
    obtain ⟨h0, t, h1, h2⟩ := runsAux_succ l c 1
    have hpos := runsAux_pos l c 1 le_rfl
    rw [h1] at hpos
    have hr : runs (c :: c :: l) = (h0 + 1) :: t := by
      simp only [runs, runsAux, if_true]
      exact h2
    have hr' : runs (c :: l) = h0 :: t := by simp only [runs]; exact h1
    rw [hr, hr']
    simp only [parts, List.map_cons]
    rw [partsAux_succ t h0 (hpos h0 (by simp)) (fun x hx => hpos x (by simp [hx]))]
  · rw [if_neg h]
    have hr : runs (b :: c :: l) = 1 :: runs (c :: l) := by
      simp only [runs, runsAux]
      rw [if_neg h]
    rw [hr, parts_one_cons]

lemma M_zero : M 0 = 0 := by simp [M, P, parts, runs]

lemma M_one : M 1 = {1} := by
  have h : Nat.bits 1 = [true] := by
    simp
  simp [M, P, h, runs, runsAux, parts, partsAux]

lemma M_even {q : ℕ} (hq : q ≠ 0) :
    M (2 * q) = if q % 2 = 0 then (M q).map (· + 1) else 1 ::ₘ M q := by
  unfold M
  rw [show P (2 * q) = parts (runs (false :: Nat.bits q)) by
    simp only [P]; rw [Nat.bit0_bits _ hq]]
  rw [P_cons false hq]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · simp [h]
  · simp [h]

lemma M_odd (q : ℕ) :
    M (2 * q + 1) = if q ≠ 0 ∧ q % 2 = 1 then (M q).map (· + 1) else 1 ::ₘ M q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [M_one, M_zero]
  · unfold M
    rw [show P (2 * q + 1) = parts (runs (true :: Nat.bits q)) by
      simp only [P]; rw [Nat.bit1_bits]]
    rw [P_cons true (by omega)]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · simp [h]
    · simp [h, show q ≠ 0 by omega]

/-- The two shapes of `M k` for `k ≠ 0`, with `q = k / 2`. -/
lemma M_cases {k : ℕ} (hk : k ≠ 0) :
    (M k = (M (k / 2)).map (· + 1) ∧ k / 2 ≠ 0 ∧ k % 2 = (k / 2) % 2) ∨
    (M k = 1 ::ₘ M (k / 2) ∧ (k / 2 = 0 ∨ k % 2 ≠ (k / 2) % 2)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · have e : k = 2 * (k / 2) := by omega
    have hq : k / 2 ≠ 0 := by omega
    have hM := M_even hq
    rw [← e] at hM
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with hq2 | hq2
    · left; rw [if_pos hq2] at hM; exact ⟨hM, hq, by omega⟩
    · right; rw [if_neg (by omega)] at hM; exact ⟨hM, Or.inr (by omega)⟩
  · have e : k = 2 * (k / 2) + 1 := by omega
    have hM := M_odd (k / 2)
    rw [← e] at hM
    by_cases hc : k / 2 ≠ 0 ∧ (k / 2) % 2 = 1
    · left; rw [if_pos hc] at hM; exact ⟨hM, hc.1, by omega⟩
    · right; rw [if_neg hc] at hM
      refine ⟨hM, ?_⟩
      by_cases h0 : k / 2 = 0
      · exact Or.inl h0
      · exact Or.inr (by omega)

lemma M_pos (k : ℕ) : ∀ x ∈ M k, 1 ≤ x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [M_zero]
    · have hlt : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      rcases M_cases (by omega : k ≠ 0) with ⟨hM, -, -⟩ | ⟨hM, -⟩
      · intro x hx
        rw [hM, Multiset.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        omega
      · intro x hx
        rw [hM, Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · exact ih _ hlt x hx

lemma M_eq_zero {k : ℕ} (h : M k = 0) : k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_contra hk
    have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by norm_num)
    rcases M_cases hk with ⟨hM, hq, -⟩ | ⟨hM, -⟩
    · rw [hM, Multiset.map_eq_zero] at h
      exact hq (ih _ hlt h)
    · rw [hM] at h
      exact Multiset.cons_ne_zero h

lemma one_not_mem_map (S : Multiset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) : 1 ∉ S.map (· + 1) := by
  intro h
  rw [Multiset.mem_map] at h
  obtain ⟨y, hy, hy1⟩ := h
  have := hS y hy
  omega

lemma M_inj : ∀ k₁ k₂ : ℕ, M k₁ = M k₂ → k₁ = k₂ := by
  intro k₁
  induction k₁ using Nat.strong_induction_on with
  | _ k₁ ih =>
    intro k₂ h
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · rw [M_zero] at h; exact (M_eq_zero h.symm).symm
    rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · rw [M_zero] at h; exact M_eq_zero h
    have hlt : k₁ / 2 < k₁ := Nat.div_lt_self hk₁ (by norm_num)
    have d₁ := Nat.div_add_mod k₁ 2
    have d₂ := Nat.div_add_mod k₂ 2
    rcases M_cases (by omega : k₁ ≠ 0) with ⟨h₁, hq₁, he₁⟩ | ⟨h₁, hc₁⟩ <;>
      rcases M_cases (by omega : k₂ ≠ 0) with ⟨h₂, hq₂, he₂⟩ | ⟨h₂, hc₂⟩
    · -- both map
      have hm : M (k₁ / 2) = M (k₂ / 2) := by
        rw [h₁, h₂] at h
        exact Multiset.map_injective (add_left_injective 1) h
      have hq := ih _ hlt _ hm
      omega
    · -- map vs cons: impossible
      exfalso
      have h1 : 1 ∈ M k₂ := by rw [h₂]; exact Multiset.mem_cons_self _ _
      rw [← h, h₁] at h1
      exact one_not_mem_map _ (M_pos _) h1
    · exfalso
      have h1 : 1 ∈ M k₁ := by rw [h₁]; exact Multiset.mem_cons_self _ _
      rw [h, h₂] at h1
      exact one_not_mem_map _ (M_pos _) h1
    · -- both cons
      have hm : M (k₁ / 2) = M (k₂ / 2) := by
        rw [h₁, h₂] at h
        exact (Multiset.cons_inj_right 1).mp h
      have hq := ih _ hlt _ hm
      rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂ <;> omega

lemma map_sub_add (S : Multiset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    (S.map (· - 1)).map (· + 1) = S := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id S]
  apply Multiset.map_congr rfl
  intro x hx
  have := hS x hx
  simp only [Function.comp, id]
  omega

lemma sum_map_sub_add (S : Multiset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    (S.map (· - 1)).sum + Multiset.card S = S.sum := by
  have h := congrArg Multiset.sum (map_sub_add S hS)
  rw [Multiset.sum_map_add] at h
  simp only [Multiset.map_id'] at h
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.card_map] at h
  exact h

lemma M_surj : ∀ S : Multiset ℕ, (∀ x ∈ S, 1 ≤ x) → ∃ k, M k = S := by
  intro S
  induction h : S.sum using Nat.strong_induction_on generalizing S with
  | _ s ih =>
    intro hS
    by_cases h0 : S = 0
    · exact ⟨0, by rw [h0, M_zero]⟩
    by_cases h1 : 1 ∈ S
    · -- a part equal to one: remove it
      set S' := S.erase 1
      have hS' : ∀ x ∈ S', 1 ≤ x := fun x hx => hS x (Multiset.mem_of_mem_erase hx)
      have hsum : S'.sum + 1 = S.sum := by
        have := Multiset.sum_erase h1
        simp only [S'] at this ⊢
        omega
      obtain ⟨q, hq⟩ := ih S'.sum (by omega) S' rfl hS'
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · refine ⟨1, ?_⟩
        rw [M_zero] at hq
        rw [M_one, ← Multiset.cons_erase h1, show S.erase 1 = 0 from hq.symm]
        rfl
      · rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
        · refine ⟨2 * q + 1, ?_⟩
          rw [M_odd, if_neg (by omega), hq, Multiset.cons_erase h1]
        · refine ⟨2 * q, ?_⟩
          rw [M_even (by omega), if_neg (by omega), hq, Multiset.cons_erase h1]
    · -- all parts at least two: subtract one from each
      have hS2 : ∀ x ∈ S, 2 ≤ x := by
        intro x hx
        have := hS x hx
        have hne : x ≠ 1 := fun e => h1 (e ▸ hx)
        omega
      set S' := S.map (· - 1)
      have hS' : ∀ x ∈ S', 1 ≤ x := by
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := hS2 y hy
        omega
      have hcard : 0 < Multiset.card S := Multiset.card_pos.mpr h0
      have hsum : S'.sum + Multiset.card S = S.sum := sum_map_sub_add S hS
      obtain ⟨q, hq⟩ := ih S'.sum (by omega) S' rfl hS'
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, M_zero] at hq
        have : S' ≠ 0 := by simp [S', h0]
        exact this hq.symm
      rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
      · refine ⟨2 * q, ?_⟩
        rw [M_even hqne, if_pos hq2, hq, map_sub_add S hS]
      · refine ⟨2 * q + 1, ?_⟩
        rw [M_odd, if_pos ⟨hqne, hq2⟩, hq, map_sub_add S hS]

lemma M_pow (n : ℕ) : M (2 ^ n - 1) = if n = 0 then 0 else {n} := by
  induction n with
  | zero => simp [M_zero]
  | succ n ih =>
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by omega
    rw [e, M_odd]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [M_zero]
    · have hodd : (2 ^ n - 1) % 2 = 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      have hne : 2 ^ n - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      rw [if_pos ⟨hne, hodd⟩, ih, if_neg (by omega)]
      simp

lemma lt_two_pow (k : ℕ) : k + 1 ≤ 2 ^ a k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [a_eq, M_zero]
    · have hlt : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      have hih := ih _ hlt
      have hd := Nat.div_add_mod k 2
      have hmod := Nat.mod_lt k (show 0 < 2 by norm_num)
      have hstep : a (k / 2) + 1 ≤ a k := by
        rw [a_eq, a_eq]
        rcases M_cases (by omega : k ≠ 0) with ⟨hM, hq, -⟩ | ⟨hM, -⟩
        · rw [hM, Multiset.sum_map_add]
          simp only [Multiset.map_id']
          rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
          have : M (k / 2) ≠ 0 := fun h => hq (M_eq_zero h)
          have := Multiset.card_pos.mpr this
          omega
        · rw [hM, Multiset.sum_cons]
          omega
      calc k + 1 ≤ 2 * (k / 2 + 1) := by omega
        _ ≤ 2 * 2 ^ a (k / 2) := by omega
        _ = 2 ^ (a (k / 2) + 1) := by ring
        _ ≤ 2 ^ a k := Nat.pow_le_pow_right (by norm_num) hstep

/-- The level set of `a` is in bijection with the partitions of `n`. -/
noncomputable def toPartition (n : ℕ) : {k : ℕ // a k = n} → Nat.Partition n := fun k =>
  ⟨M k.1, fun {i} hi => M_pos k.1 i hi, by rw [← a_eq]; exact k.2⟩

lemma toPartition_bijective (n : ℕ) : Function.Bijective (toPartition n) := by
  constructor
  · intro k₁ k₂ h
    have hM : M k₁.1 = M k₂.1 := congrArg Nat.Partition.parts h
    exact Subtype.ext (M_inj _ _ hM)
  · intro p
    obtain ⟨k, hk⟩ := M_surj p.parts (fun x hx => p.parts_pos hx)
    have hak : a k = n := by rw [a_eq, hk, p.parts_sum]
    refine ⟨⟨k, hak⟩, ?_⟩
    exact Nat.Partition.ext hk

end A227183

open A227183 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227183.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · have e := Equiv.ofBijective _ (toPartition_bijective n)
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  · rw [a_eq, M_pow]
    split_ifs with h
    · simp [h]
    · simp
  · intro k hk
    have := lt_two_pow k
    rw [hk] at this
    omega
