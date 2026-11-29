import OMAStatements.S_oeis_a353990

namespace OMA.P_oeis_a353990

open OMA.S_oeis_a353990

private noncomputable def head (k : ℕ) : ℕ := (terms k).headD 0

private def eligible (m x : ℕ) : Prop :=
  Nat.Coprime m x ∧ m ≠ x + 1 ∧ m &&& x = 0

private lemma power_disjoint {x k : ℕ} (hx : x < 2 ^ k) : 2 ^ k &&& x = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    simp [Nat.testBit_eq_false_of_lt hx]
  · simp [h]

private lemma even_neighbor {x : ℕ} (hx : 0 < x) (he : Even x) (B : ℕ) :
    ∃ y, B < y ∧ Odd y ∧ eligible y x := by
  let k := B + x + 1
  let y := 2 ^ k * x + 1
  have hk : B + x + 1 < 2 ^ k := Nat.lt_two_pow_self
  have hy : 2 ^ k ≤ 2 ^ k * x := by
    simpa using Nat.mul_le_mul_left (2 ^ k) (show 1 ≤ x by omega)
  have hmod : y % 2 ^ k = 1 := by
    dsimp [y]
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hkpos : 0 < k := by dsimp [k]; omega
  have hd : 2 ∣ 2 ^ k := by
    change 2 ^ 1 ∣ 2 ^ k
    exact Nat.pow_dvd_pow 2 hkpos
  have hodd : y % 2 = 1 := by
    have h := Nat.mod_mod_of_dvd y hd
    rw [hmod] at h
    simpa using h.symm
  refine ⟨y, by dsimp [y]; omega, ?_, ?_, by dsimp [y]; omega, ?_⟩
  · exact (Nat.not_even_iff_odd.mp (Nat.not_even_iff.mpr hodd))
  · exact (Nat.coprime_mul_right_add_left 1 x (2 ^ k)).mpr (Nat.coprime_one_left x)
  · apply Nat.zero_of_testBit_eq_false
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < k
    · have ht := Nat.testBit_mod_two_pow y k i
      rw [hmod] at ht
      simp [hi] at ht
      rw [← ht]
      by_cases hz : i = 0
      · subst i
        simp [Nat.testBit_zero, Nat.even_iff.mp he]
      · have h1 := Nat.testBit_two_pow (n := 0) (m := i)
        simp [Ne.symm hz] at h1
        simp [h1]
    · have hx' : x < 2 ^ i :=
        lt_of_lt_of_le (by omega : x < 2 ^ k) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_eq_false_of_lt hx']

private lemma step {k : ℕ} (hx : 0 < head k) :
    0 < head (k + 1) ∧ head (k + 1) ∉ terms k ∧ eligible (head (k + 1)) (head k) := by
  let B := (terms k).sum + head k + 1
  have hex : ∃ m, B < m ∧ eligible m (head k) := by
    by_cases he : Even (head k)
    · obtain ⟨m, hm, _, h⟩ := even_neighbor hx he B
      exact ⟨m, hm, h⟩
    · have hp : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
      refine ⟨2 ^ (B + 1), by omega, ?_, ?_, power_disjoint ?_⟩
      · exact (Nat.coprime_pow_left_iff (by omega) 2 _).mpr
          (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp he))
      · have hB : B = (terms k).sum + head k + 1 := rfl
        omega
      · have hB : B = (terms k).sum + head k + 1 := rfl
        omega
  obtain ⟨m, hm, h⟩ := hex
  change 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    eligible (next (terms k)) (head k)
  exact Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ n ∉ terms k ∧ eligible n (head k)}) ⟨m, by dsimp [B] at hm; omega,
    fun hmem => by have := List.le_sum_of_mem hmem; dsimp [B] at hm; omega, h⟩

private lemma positive (k : ℕ) : 0 < head k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact (step ih).1

private lemma head_mem {i j : ℕ} (h : i ≤ j) : head i ∈ terms j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [head, terms]
  | succ j ih =>
    rw [terms, List.mem_cons]
    by_cases e : i = j + 1
    · subst i
      exact Or.inl rfl
    · exact Or.inr (ih (by omega))

private lemma mem_has_index {m k : ℕ} (h : m ∈ terms k) :
    ∃ i ≤ k, head i = m := by
  induction k with
  | zero =>
    simp [terms] at h
    exact ⟨0, le_rfl, h.symm⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k + 1, le_rfl, h.symm⟩
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩

private lemma head_injective : Function.Injective head := by
  have hne : ∀ i j : ℕ, i < j → head i ≠ head j := by
    intro i j hlt
    cases j with
    | zero => omega
    | succ j =>
      intro e
      exact (step (positive j)).2.1 (e ▸ head_mem (show i ≤ j by omega))
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (hne i j h e).elim
  · exact h
  · exact (hne j i h e.symm).elim

private lemma next_le {k m : ℕ} (hm : 0 < m) (hmiss : m ∉ Set.range head)
    (he : eligible m (head k)) : head (k + 1) ≤ m :=
  Nat.sInf_le (show m ∈ {n : ℕ | 0 < n ∧ n ∉ terms k ∧ eligible n (head k)} from
    ⟨hm, fun h => by
      obtain ⟨i, _, hi⟩ := mem_has_index h
      exact hmiss ⟨i, hi⟩, he⟩)

/-- A missing value can be eligible only when the next term is bounded by that value. -/
private lemma eventually_ineligible {m : ℕ} (hm : 0 < m) (missing : m ∉ Set.range head) :
    ∃ N : ℕ, ∀ k ≥ N, ¬ eligible m (head k) := by
  let S : Set ℕ := {k | head (k + 1) ≤ m}
  have hf : S.Finite := (Set.finite_le_nat m).of_injOn
    (f := fun k => head (k + 1)) (fun _ hk => hk)
    (fun _ _ _ _ e => Nat.succ.inj (head_injective e))
  obtain ⟨B, hB⟩ := hf.bddAbove
  refine ⟨B + 1, fun k hk he => ?_⟩
  have hsmall : k ∈ S := next_le hm missing he
  have := hB hsmall
  omega

private lemma odd_power {x k : ℕ} (hx : Odd x) (hk : 0 < k)
    (hb : x.testBit k = false) (hne : 2 ^ k ≠ x + 1) : eligible (2 ^ k) x := by
  refine ⟨(Nat.coprime_pow_left_iff hk 2 x).mpr (Nat.coprime_two_left.mpr hx), hne, ?_⟩
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    simp [hb]
  · simp [h]

private lemma bit_false_of_disjoint {x y i : ℕ} (h : y &&& x = 0)
    (hi : x.testBit i = true) : y.testBit i = false := by
  have e := congrArg (fun n : ℕ => n.testBit i) h
  simpa [Nat.testBit_land, hi] using e

/-- At a late odd term, the least unset bit at or above K gives a missing power
that bounds the next term. Every bit from K up to that bit is set in the odd term. -/
private lemma no_missing_powers_tail {K : ℕ} (hK : 0 < K)
    (missing : ∀ j ≥ K, 2 ^ j ∉ Set.range head) : False := by
  classical
  obtain ⟨B, hB⟩ := (Set.finite_le_nat (2 ^ K)).of_injOn
    (f := fun k => head (k + 1)) (s := {k | head (k + 1) ≤ 2 ^ K})
    (fun _ hk => hk) (fun _ _ _ _ e => Nat.succ.inj (head_injective e)) |>.bddAbove
  have hodd : ∃ k > B, Odd (head k) := by
    by_cases he : Even (head (B + 1))
    · refine ⟨B + 2, by omega, Nat.not_even_iff_odd.mp ?_⟩
      intro he'
      have hd := Nat.dvd_gcd (even_iff_two_dvd.mp he') (even_iff_two_dvd.mp he)
      rw [(step (positive (B + 1))).2.2.1.gcd_eq_one] at hd
      omega
    · exact ⟨B + 1, by omega, Nat.not_even_iff_odd.mp he⟩
  obtain ⟨k, hk, ho⟩ := hodd
  let x := head k
  let y := head (k + 1)
  have hxy : y &&& x = 0 := (step (positive k)).2.2.2.2
  have hyp : 0 < y := positive _
  have hyK : 2 ^ K < y := by
    by_contra! h
    exact (not_le_of_gt hk) (hB h)
  have hy_lt {j : ℕ} (hj : K ≤ j) (hb : x.testBit j = false)
      (hne : 2 ^ j ≠ x + 1) : y < 2 ^ j :=
    lt_of_le_of_ne (next_le (Nat.two_pow_pos j) (missing j hj)
      (odd_power ho (by omega) hb hne)) (fun e => missing j hj ⟨k + 1, e⟩)
  -- If the power is the forbidden successor, all its lower bits are set in x.
  by_cases hspecial : ∃ j ≥ K, 2 ^ j = x + 1
  · obtain ⟨j, hj, he⟩ := hspecial
    have hx : x = 2 ^ j - 1 := by omega
    have hp := Nat.two_pow_pos j
    have hlt : y < 2 ^ (j + 1) := hy_lt (by omega)
      (by rw [hx, Nat.testBit_two_pow_sub_one]; simp)
      (by rw [pow_succ]; omega)
    have hb : ∀ i < j, y.testBit i = false := fun i hi =>
      bit_false_of_disjoint hxy (by rw [hx, Nat.testBit_two_pow_sub_one]; simp [hi])
    by_cases hyj : y.testBit j = true
    · apply missing j hj
      refine ⟨k + 1, Nat.eq_of_testBit_eq fun i => ?_⟩
      change y.testBit i = (2 ^ j).testBit i
      rw [Nat.testBit_two_pow]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [hb i h, ne_of_gt h]
      · simp [hyj]
      · have hle := Nat.pow_le_pow_right (show 0 < 2 by decide) (show j + 1 ≤ i by omega)
        simp [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hle), ne_of_lt h]
    · have hz : y = 0 := Nat.zero_of_testBit_eq_false fun i => by
        rcases lt_trichotomy i j with h | rfl | h
        · exact hb i h
        · exact Bool.eq_false_iff.mpr hyj
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
  · have hex : ∃ j, K ≤ j ∧ x.testBit j = false := by
      refine ⟨K + x, by omega, Nat.testBit_eq_false_of_lt ?_⟩
      exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    let j := Nat.find hex
    have hj : K ≤ j ∧ x.testBit j = false := Nat.find_spec hex
    have hlt : y < 2 ^ j := hy_lt hj.1 hj.2 (fun e => hspecial ⟨j, hj.1, e⟩)
    have hy : y % 2 ^ K = y := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < K
      · simp [hi]
      · have hb : y.testBit i = false := by
          by_cases hij : i < j
          · have hn := Nat.find_min hex (show i < Nat.find hex from hij)
            have ht : x.testBit i = true := by
              cases e : x.testBit i
              · exact (hn ⟨by omega, e⟩).elim
              · rfl
            exact bit_false_of_disjoint hxy ht
          · exact Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hb]
    have := Nat.mod_lt y (Nat.two_pow_pos K)
    omega

private lemma odd_appears {m : ℕ} (hm : Odd m) : m ∈ Set.range head := by
  by_contra missing
  obtain ⟨N, hN⟩ := eventually_ineligible (show 0 < m by obtain ⟨c, hc⟩ := hm; omega) missing
  let K := (terms N).sum + m + 2
  have hK : K = (terms N).sum + m + 2 := rfl
  apply no_missing_powers_tail (K := K) (by omega)
  intro j hj
  have hp : j < 2 ^ j := Nat.lt_two_pow_self
  rintro ⟨i, hi⟩
  by_cases hle : i ≤ N
  · have hmem : 2 ^ j ∈ terms N := hi ▸ head_mem hle
    have := List.le_sum_of_mem hmem
    omega
  · apply hN i (by omega)
    rw [hi]
    exact ⟨((Nat.coprime_pow_left_iff (by omega) 2 m).mpr
      (Nat.coprime_two_left.mpr hm)).symm, by omega,
      by rw [Nat.land_comm]; exact power_disjoint (by omega)⟩

private lemma appears {m : ℕ} (hm : 0 < m) : m ∈ Set.range head := by
  by_cases he : Even m
  · by_contra missing
    obtain ⟨N, hN⟩ := eventually_ineligible hm missing
    obtain ⟨y, hy, ho, hc⟩ := even_neighbor hm he ((terms N).sum + m + 1)
    obtain ⟨i, hi⟩ := odd_appears ho
    have hlt : N < i := by
      by_contra! h
      have hmem : y ∈ terms N := hi ▸ head_mem h
      have := List.le_sum_of_mem hmem
      omega
    apply hN i (by omega)
    rw [hi]
    exact ⟨hc.1.symm, by omega, by rw [Nat.land_comm]; exact hc.2.2⟩
  · exact odd_appears (Nat.not_even_iff_odd.mp he)

theorem solution : type_of% @OMA.S_oeis_a353990.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    exact positive (n - 1)
  · intro i hi j hj e
    have h := head_injective (show head (i - 1) = head (j - 1) from e)
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    omega
  · intro m hm
    obtain ⟨k, hk⟩ := appears (show 0 < m from hm)
    exact ⟨k + 1, Nat.succ_pos k, by simpa [a, head] using hk⟩

end OMA.P_oeis_a353990

theorem OMA.solution : type_of% @OMA.S_oeis_a353990.main := OMA.P_oeis_a353990.solution
