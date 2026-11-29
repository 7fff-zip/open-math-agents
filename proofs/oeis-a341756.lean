import OMAStatements.S_oeis_a341756

namespace OMA.S_oeis_a341756

private def digitsWithFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: digitsWithFuel f (n / 10)

private theorem digitsWithFuel_eq (f n : ℕ) (h : n < 10 ^ f) :
    digitsWithFuel f n = Nat.digits 10 n := by
  induction f generalizing n with
  | zero => have : n = 0 := by simpa using h
            subst n
            rfl
  | succ f ih =>
    by_cases hn : n = 0
    · simp [hn, digitsWithFuel]
    · rw [digitsWithFuel, if_neg hn, Nat.digits_def' (by decide : 1 < 10)
        (Nat.pos_of_ne_zero hn), ih]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa [pow_succ] using h)

private def goodBool (k : ℕ) : Bool :=
  (digitsWithFuel 6 (2 * k + 1)).any fun d =>
    (digitsWithFuel 6 k).contains d || (digitsWithFuel 6 (k + 1)).contains d

private theorem goodBool_eq (k : ℕ) (hk : k ≤ 52235) : goodBool k = true ↔ good k := by
  unfold goodBool good
  rw [digitsWithFuel_eq, digitsWithFuel_eq, digitsWithFuel_eq]
  · simp
  all_goals (norm_num; omega)

private theorem run_eq_of_first_bad {k r : ℕ} (hb : ¬ good (k + r))
    (hg : ∀ j < r, good (k + j)) : run k = r := by
  apply IsLeast.csInf_eq
  refine ⟨hb, ?_⟩
  intro j hj
  exact le_of_not_gt fun h => hj (hg j h)

private def score (r : ℕ) : ℕ := if r = 0 then 0 else r + 1

private def prevRun (k r : ℕ) : ℕ := if goodBool k then r + 1 else 0

private theorem run_step {k : ℕ} (hkb : k < 52235) (hb : ¬ good 52235) :
    run k = prevRun k (run (k + 1)) := by
  unfold prevRun
  have test := goodBool_eq k (by omega)
  split
  next h =>
    have hg := test.mp h
    have hne : {j | ¬ good (k + 1 + j)}.Nonempty :=
      ⟨52235 - (k + 1), by
        change ¬ good (k + 1 + (52235 - (k + 1)))
        rwa [show k + 1 + (52235 - (k + 1)) = 52235 by omega]⟩
    have hbad : ¬ good (k + 1 + run (k + 1)) := csInf_mem hne
    apply run_eq_of_first_bad
    · rwa [show k + (run (k + 1) + 1) = k + 1 + run (k + 1) by omega]
    · intro j hj
      by_cases hz : j = 0
      · simpa [hz] using hg
      · by_contra hbad'
        have hle : run (k + 1) ≤ j - 1 := csInf_le' (show
          j - 1 ∈ {j | ¬ good (k + 1 + j)} by
            change ¬ good (k + 1 + (j - 1))
            rwa [show k + 1 + (j - 1) = k + j by omega])
        omega
  next h =>
    apply run_eq_of_first_bad
    · simpa using fun hg : good k => h (test.mpr hg)
    · omega

-- Traverse a block backwards, carrying the run at its right endpoint.
private def checkBlock (cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => score r == cap
  | len + 1, hi, r =>
    let r' := prevRun (hi - 1) r
    (score r' ≤ cap) && checkBlock cap len (hi - 1) r'

private theorem block_sound {cap len hi r : ℕ} (hlen : len ≤ hi) (hhi : hi ≤ 52235)
    (hb : ¬ good 52235) (hr : run hi = r) (hc : checkBlock cap len hi r = true) :
    A341755 (hi - len) = cap ∧ ∀ k, hi - len ≤ k → k < hi → A341755 k ≤ cap := by
  induction len generalizing hi r with
  | zero =>
    simp only [checkBlock, beq_iff_eq] at hc
    refine ⟨?_, by omega⟩
    simpa [A341755, score, hr] using hc
  | succ len ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hstep := run_step (k := hi - 1) (by omega) hb
    rw [show hi - 1 + 1 = hi by omega, hr] at hstep
    obtain ⟨heq, hbound⟩ := ih (by omega) (by omega) hstep hc.2
    constructor
    · rw [show hi - (len + 1) = hi - 1 - len by omega]
      exact heq
    · intro k hk hk'
      by_cases h : k = hi - 1
      · subst k
        simpa [A341755, score, hstep] using hc.1
      · exact hbound k (by omega) (by omega)

private def rows : List (ℕ × ℕ) :=
  [(48886, 3350), (23936, 2731), (9444, 1670), (4886, 350), (2393, 274),
   (944, 170), (486, 48), (239, 28), (94, 20), (48, 6), (9, 5), (0, 2)]

private def checkRows : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], hi, _, _ => hi == 0
  | (lo, v) :: rest, hi, r, cap =>
    (lo < hi) && (2 ≤ v) && (v ≤ cap) && checkBlock v (hi - lo) hi r &&
      checkRows rest lo (v - 1) (v - 1)

private def recordAt (k : ℕ) : Prop := ∀ m < k, A341755 m < A341755 k

private theorem rows_sound {rs : List (ℕ × ℕ)} {hi r cap : ℕ} (hhi : hi ≤ 52235)
    (hb : ¬ good 52235) (hr : run hi = r) (hc : checkRows rs hi r cap = true) :
    (∀ k < hi, A341755 k ≤ cap) ∧
      ∀ v, (∃ k < hi, A341755 k = v ∧ recordAt k) ↔ v ∈ rs.map Prod.snd := by
  induction rs generalizing hi r cap with
  | nil =>
    have : hi = 0 := by simpa [checkRows] using hc
    subst hi
    simp
  | cons row rest ih =>
    obtain ⟨lo, v⟩ := row
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hlo, hv⟩, hcap⟩, hblock⟩, hrest⟩ := hc
    obtain ⟨heq, hbound⟩ := block_sound (Nat.sub_le hi lo) hhi hb hr hblock
    rw [show hi - (hi - lo) = lo by omega] at heq hbound
    have hrun : run lo = v - 1 := by
      unfold A341755 at heq
      split at heq <;> omega
    obtain ⟨hprev, hrec⟩ := ih (by omega) hrun hrest
    refine ⟨fun k hk => ?_, fun w => ?_⟩
    · by_cases h : k < lo
      · have := hprev k h
        omega
      · exact (hbound k (by omega) hk).trans hcap
    · simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨k, hk, hw, hrecord⟩
        rcases lt_trichotomy k lo with h | rfl | h
        · exact Or.inr ((hrec w).1 ⟨k, h, hw, hrecord⟩)
        · exact Or.inl (hw.symm.trans heq)
        · have hlt := hrecord lo h
          have hle := hbound k h.le hk
          omega
      · rintro (rfl | h)
        · exact ⟨lo, hlo, heq, fun m hm => by have := hprev m hm; omega⟩
        · obtain ⟨k, hk, hw, hrecord⟩ := (hrec w).2 h
          exact ⟨k, hk.trans hlo, hw, hrecord⟩

private theorem last_bad : ¬ good 52235 := by
  rw [← goodBool_eq 52235 le_rfl]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : checkRows rows 52235 0 3350 = true := by
  decide +kernel

private theorem records_through (v : ℕ) (hv : v ≤ 3350) :
    v ∈ recSet ↔ v ∈ rows.map Prod.snd := by
  have hzero : run 52235 = 0 := run_eq_of_first_bad (by simpa using last_bad) (by omega)
  have h := (rows_sound le_rfl last_bad hzero checked).2
  rw [← h v]
  constructor
  · rintro ⟨k, hk, hrec⟩
    refine ⟨k, ?_, hk, ?_⟩
    · by_contra! hn
      have hm : A341755 48886 = 3350 :=
        (block_sound (hi := 52235) (len := 3349) (by decide) le_rfl last_bad hzero
          (by
            have hc := checked
            simp only [rows, checkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
            exact hc.1.2)).1
      have := hrec 48886 (by omega)
      omega
    · simpa [recordAt, hk] using hrec
  · rintro ⟨k, -, hk, hrec⟩
    exact ⟨k, hk, by simpa [recordAt, hk] using hrec⟩

private theorem a_eq_of_count {n v : ℕ} (hv : v ≤ 3350)
    (hm : v ∈ rows.map Prod.snd)
    (hc : Nat.count (fun w => w ∈ rows.map Prod.snd) v = n - 1) :
    a n = v := by
  classical
  have hcount : Nat.count (fun w => w ∈ recSet) v = n - 1 := by
    calc
      _ = Nat.count (fun w => w ∈ rows.map Prod.snd) v := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        congr 1
        exact Finset.filter_congr fun w hw => records_through w
          ((Finset.mem_range.mp hw).le.trans hv)
      _ = _ := hc
  unfold a
  rw [← hcount]
  exact Nat.nth_count ((records_through v hv).2 hm)

end OMA.S_oeis_a341756

open OMA.S_oeis_a341756 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341756.main) := by
  intro h
  have h₉ : a 9 = 350 := a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have h₁₂ : a 12 = 3350 := a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have hc := h 9 (by decide) (by decide)
  change |(a 12 : ℚ) / 10 - (a 9 : ℚ)| ≤ 10 at hc
  norm_num [h₁₂, h₉] at hc
