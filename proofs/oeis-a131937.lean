import OMAStatements.S_oeis_a131937

open OMA.S_oeis_a131937

private theorem term_mem {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) (n : ℕ) :
    complementTerm a n ∈ positiveComplement a :=
  Nat.nth_mem_of_infinite ha n

private theorem step_first (a : ℕ → ℕ) : step a 0 = complementTerm a 0 := by
  simp [step]

private theorem step_gap {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) (n : ℕ) :
    step a n + 1 < step a (n + 1) := by
  have hmono : StrictMono (complementTerm a) := Nat.nth_strictMono ha
  have hpos : 0 < complementTerm a 0 := (term_mem ha 0).1
  have hlt : complementTerm a 0 < complementTerm a (n + 1) :=
    hmono (Nat.zero_lt_succ n)
  simp only [step, Finset.sum_range_succ _ (n + 1)]
  omega

private theorem step_mono {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    StrictMono (step a) :=
  strictMono_nat_of_lt_succ fun n => by have := step_gap ha n; omega

private theorem step_complement_infinite {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    (positiveComplement (step a)).Infinite := by
  let skipped : ℕ → ℕ := fun n => step a n + 1
  have hmono : StrictMono (step a) := step_mono ha
  have hinj : Function.Injective skipped := by
    intro i j h
    change step a i + 1 = step a j + 1 at h
    exact hmono.injective (Nat.add_right_cancel h)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨Nat.zero_lt_succ _, ?_⟩
  rintro ⟨j, hj⟩
  change step a j = step a n + 1 at hj
  rcases le_or_gt j n with hjn | hnj
  · have := hmono.monotone hjn
    omega
  · have hle : step a (n + 1) ≤ step a j := hmono.monotone (Nat.succ_le_of_lt hnj)
    have := step_gap ha n
    omega

private theorem step_first_eq_one {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    step a 0 = 1 ↔ 1 ∉ Set.range a := by
  rw [step_first]
  constructor
  · intro h
    have hm := term_mem ha 0
    rw [h] at hm
    exact hm.2
  · intro h
    have hmin := Nat.isLeast_nth_of_infinite ha 0
    have hle : complementTerm a 0 ≤ 1 :=
      hmin.2 ⟨⟨by decide, h⟩, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    have hpos : 0 < complementTerm a 0 := (term_mem ha 0).1
    omega

private theorem one_mem_step {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    1 ∈ Set.range (step a) ↔ 1 ∉ Set.range a := by
  rw [← step_first_eq_one ha]
  constructor
  · rintro ⟨n, hn⟩
    have hle := (step_mono ha).monotone (Nat.zero_le n)
    have hpos : 0 < step a 0 := step_first a ▸ (term_mem ha 0).1
    omega
  · exact fun h => ⟨0, h⟩

private theorem a_iter_invariant {seed : ℕ → ℕ} (hs : (positiveComplement seed).Infinite)
    (k : ℕ) : (positiveComplement (aIter seed k)).Infinite ∧
      (1 ∈ Set.range (aIter seed k) ↔ 1 ∈ Set.range seed) := by
  induction k with
  | zero => exact ⟨hs, Iff.rfl⟩
  | succ k ih =>
    obtain ⟨hinf, hmem⟩ := ih
    have hnext := step_complement_infinite hinf
    rw [aIter]
    refine ⟨step_complement_infinite hnext, ?_⟩
    rw [one_mem_step hnext, one_mem_step hinf, not_not, hmem]

private theorem b_first_eq_one {seed : ℕ → ℕ} (hs : (positiveComplement seed).Infinite)
    (k : ℕ) : bIter seed k 0 = 1 ↔ 1 ∉ Set.range seed := by
  obtain ⟨hinf, hmem⟩ := a_iter_invariant hs k
  rw [bIter, step_first_eq_one hinf, hmem]

private theorem parity_complement_infinite (p q : ℕ) (hparity : p % 2 ≠ q % 2)
    (hq : 0 < q) : (positiveComplement (fun n => 2 * n + p)).Infinite := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + q) := by
    intro i j h
    change 2 * i + q = 2 * j + q at h
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨?_, ?_⟩
  · change 0 < 2 * n + q
    omega
  rintro ⟨j, hj⟩
  change 2 * j + p = 2 * n + q at hj
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131937.main) := by
  rintro ⟨_, b, _, hlimits⟩
  let odds : ℕ → ℕ := fun n => 2 * n + 1
  let evens : ℕ → ℕ := fun n => 2 * n + 2
  have hodd := parity_complement_infinite 1 2 (by decide) (by decide)
  have heven := parity_complement_infinite 2 1 (by decide) (by decide)
  have hmem : 1 ∈ Set.range odds := ⟨0, rfl⟩
  have hnotmem : 1 ∉ Set.range evens := by
    rintro ⟨n, hn⟩
    change 2 * n + 2 = 1 at hn
    omega
  obtain ⟨i, hi⟩ := (hlimits odds (by intro n; change 0 < 2 * n + 1; omega) hodd).2 0
  obtain ⟨j, hj⟩ := (hlimits evens (by intro n; change 0 < 2 * n + 2; omega) heven).2 0
  have hfirst : b 0 = 1 := (hj j le_rfl).symm.trans ((b_first_eq_one heven j).2 hnotmem)
  have hbad : bIter odds i 0 = 1 := (hi i le_rfl).trans hfirst
  exact ((b_first_eq_one hodd i).1 hbad) hmem
