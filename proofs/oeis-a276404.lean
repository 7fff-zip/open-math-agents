import OMAStatements.S_oeis_a276404

namespace OMA.S_oeis_a276404

-- Bit i records whether i belongs to the represented set.
private def mark (s i : Nat) : Nat := s ||| (1 <<< i)

private def scan (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i => if p i then some i else scan p fuel (i + 1)

private structure State where
  x : Nat
  d : Nat
  u : Nat
  f : Nat

-- Search immediately above the known occupied prefixes. If the least available
-- difference gives an occupied coordinate, this certificate step fails.
private def step (s : State) : Option State := do
  let x ← scan (fun i => !s.u.testBit i) 2 (s.x + 1)
  let d ← scan (fun i => !s.f.testBit i) 2 (s.d + 1)
  let y := x + d
  if s.u.testBit y then none
  else pure ⟨x, d, mark (mark s.u x) y, mark (mark s.f (y - x)) (y + x)⟩

private def initial : State := ⟨1, 1, 6, 10⟩

private def run : Nat → State → Option State
  | 0, s => some s
  | k + 1, s => step s >>= run k

private theorem mark_spec (s i j : Nat) :
    (mark s i).testBit j = true ↔ s.testBit j = true ∨ j = i := by
  simp only [mark, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]
  rw [eq_comm (a := i) (b := j)]

private theorem scan_spec (p : Nat → Bool) (fuel i j : Nat)
    (h : scan p fuel i = some j) :
    i ≤ j ∧ p j = true ∧ ∀ z, i ≤ z → z < j → p z = false := by
  induction fuel generalizing i with
  | zero => simp [scan] at h
  | succ fuel ih =>
    cases hp : p i with
    | true =>
      simp [scan, hp] at h
      subst j
      exact ⟨le_rfl, hp, fun z hz hlt => False.elim (Nat.not_lt_of_ge hz hlt)⟩
    | false =>
      simp only [scan, hp, Bool.false_eq_true, if_false] at h
      obtain ⟨hij, hj, hs⟩ := ih (i + 1) h
      refine ⟨by omega, hj, fun z hz hlt => ?_⟩
      by_cases he : z = i
      · simpa [he] using hp
      · exact hs z (by omega) hlt

private def Represents (s : State) (l : List (Nat × Nat)) : Prop :=
  (∀ j, s.u.testBit j = true ↔ j ∈ used l) ∧
  (∀ j, s.f.testBit j = true ↔ j ∈ forb l) ∧
  (∀ j, 0 < j → j ≤ s.x → s.u.testBit j = true) ∧
  (∀ j, 0 < j → j ≤ s.d → s.f.testBit j = true) ∧
  s.x = (l.headD (0, 0)).1

private theorem initial_spec : Represents initial (hist 0) := by
  have hu : (6 : Nat) = mark (mark 0 1) 2 := by decide
  have hf : (10 : Nat) = mark (mark 0 1) 3 := by decide
  unfold Represents
  simp only [initial, hist, List.headD_cons, hu, hf, mark_spec, Nat.zero_testBit,
    Bool.false_eq_true, false_or]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro j
    simp [used]
  · intro j
    simp [forb]
  · intro j hp hj
    exact Or.inl (by omega)
  · intro j hp hj
    exact Or.inl (by omega)

private theorem step_spec {s q : State} {l : List (Nat × Nat)}
    (hr : Represents s l) (h : step s = some q) :
    Represents q ((nextX l, nextY l (nextX l)) :: l) := by
  rcases hr with ⟨hu, hf, hpu, hpf, _⟩
  unfold step at h
  cases hx : scan (fun i => !s.u.testBit i) 2 (s.x + 1) with
  | none => simp [hx] at h
  | some x =>
    cases hd : scan (fun i => !s.f.testBit i) 2 (s.d + 1) with
    | none => simp [hx, hd] at h
    | some d =>
      cases hy : s.u.testBit (x + d) with
      | true => simp [hx, hd, hy] at h
      | false =>
        simp [hx, hd, hy] at h
        subst q
        obtain ⟨hxl, hxu, hxskip⟩ := scan_spec _ _ _ _ hx
        obtain ⟨hdl, hdf, hdskip⟩ := scan_spec _ _ _ _ hd
        simp only [Bool.not_eq_true', Bool.not_eq_false'] at hxu hdf hxskip hdskip
        have ux (j : Nat) (hp : 0 < j) (hj : j < x) : s.u.testBit j = true := by
          by_cases hle : j ≤ s.x
          · exact hpu j hp hle
          · exact hxskip j (by omega) hj
        have fd (j : Nat) (hp : 0 < j) (hj : j < d) : s.f.testBit j = true := by
          by_cases hle : j ≤ s.d
          · exact hpf j hp hle
          · exact hdskip j (by omega) hj
        have hxok : x ∈ {z | 0 < z ∧ z ∉ used l} :=
          ⟨by omega, fun hh => by simpa [hxu] using (hu x).2 hh⟩
        have ex : nextX l = x := by
          refine le_antisymm (Nat.sInf_le hxok) (Nat.le_of_not_gt ?_)
          intro hh
          have hm := Nat.sInf_mem ⟨x, hxok⟩
          change 0 < nextX l ∧ nextX l ∉ used l at hm
          exact hm.2 ((hu _).1 (ux _ hm.1 hh))
        have hyok : x + d ∈ {z | x < z ∧ z ∉ used l ∧ z - x ∉ forb l} := by
          refine ⟨by omega, ?_, ?_⟩
          · intro hh
            simpa [hy] using (hu _).2 hh
          · intro hh
            have hs : x + d - x = d := by omega
            simpa [hs, hdf] using (hf _).2 hh
        have ey : nextY l x = x + d := by
          refine le_antisymm (Nat.sInf_le hyok) (Nat.le_of_not_gt ?_)
          intro hh
          have hm := Nat.sInf_mem ⟨x + d, hyok⟩
          change x < nextY l x ∧ nextY l x ∉ used l ∧ nextY l x - x ∉ forb l at hm
          exact hm.2.2 ((hf _).1 (fd _ (by omega) (by omega)))
        rw [ex, ey]
        refine ⟨?_, ?_, ?_, ?_, rfl⟩
        · intro j
          simp only [mark_spec, hu, used, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
          simp only [or_assoc, or_comm, or_left_comm]
        · intro j
          have hs : x + d - x = d := by omega
          simp only [mark_spec, hf, forb, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, hs]
          simp only [or_assoc, or_comm, or_left_comm]
        · intro j hp hj
          simp only [mark_spec]
          rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · exact Or.inl (Or.inl (ux j hp hj))
          · exact Or.inl (Or.inr rfl)
        · intro j hp hj
          simp only [mark_spec]
          rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · exact Or.inl (Or.inl (fd j hp hj))
          · exact Or.inl (Or.inr rfl)

private theorem run_spec (k n : Nat) (s q : State)
    (hs : Represents s (hist n)) (h : run k s = some q) :
    Represents q (hist (n + k)) := by
  induction k generalizing n s with
  | zero =>
    simp [run] at h
    subst q
    simpa using hs
  | succ k ih =>
    cases he : step s with
    | none => simp [run, he] at h
    | some v =>
      have hv : Represents v (hist (n + 1)) := step_spec hs he
      have ht := ih (n + 1) v hv (by simpa [run, he] using h)
      rwa [show n + 1 + k = n + (k + 1) by omega] at ht

-- Check every step by kernel reduction. Success certifies both minima via run_spec.
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem trace_result : (run 23426 initial).map State.x = some 36163 := by
  decide +kernel

-- Recover the coordinate of the history certified by the successful run.
private theorem greedy_value : A140100 23427 = 36163 := by
  have ht := trace_result
  generalize he : run 23426 initial = v at ht
  cases v with
  | none => simp at ht
  | some q =>
    have hq : q.x = 36163 := by simpa using ht
    have hs := (run_spec 23426 0 initial q initial_spec he).2.2.2.2
    exact hs.symm.trans hq

private theorem floor_value :
    ∃ t : ℝ, 1 < t ∧ t ^ 3 = t ^ 2 + t + 1 ∧ A140098 t 23427 = 36164 := by
  let a : ℝ := 1839286755 / 1000000000
  let b : ℝ := 1839286756 / 1000000000
  let f : ℝ → ℝ := fun t => t ^ 3 - (t ^ 2 + t + 1)
  have hab : a ≤ b := by norm_num [a, b]
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f a) (f b) := by
    constructor <;> norm_num [f, a, b]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hc.continuousOn hz
  have ha : 1 < a := by norm_num [a]
  have ht1 : 1 < t := ha.trans_le ht.1
  have hp : 0 < t := by linarith
  refine ⟨t, ht1, sub_eq_zero.mp hft, ?_⟩
  rw [A140098, Int.floor_eq_iff]
  norm_num
  have hl : (12737 : ℝ) * b ≤ 23427 := by norm_num [b]
  have hh : (23427 : ℝ) < 12738 * a := by norm_num [a]
  have hlo : (12737 : ℝ) ≤ 23427 / t :=
    (le_div_iff₀ hp).2 ((mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hl)
  have hhi : (23427 : ℝ) / t < 12738 :=
    (div_lt_iff₀ hp).2 (hh.trans_le (mul_le_mul_of_nonneg_left ht.1 (by norm_num)))
  simp only [mul_add, mul_one, ← div_eq_mul_inv]
  constructor <;> linarith only [hlo, hhi]

end OMA.S_oeis_a276404

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276404.main) := by
  intro h
  obtain ⟨t, ht, hc, hf⟩ := OMA.S_oeis_a276404.floor_value
  have hw := h t ht hc 23427 (by decide)
  rw [OMA.S_oeis_a276404.greedy_value, hf] at hw
  norm_num at hw

