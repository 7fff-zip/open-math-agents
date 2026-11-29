import OMAStatements.S_oeis_a221589

/- Count distinct row-mask sequences using a color-normalized finite automaton.
The transitions follow from the king-neighbor degrees. Upper and lower state sets
certify equality with a deterministic language on 38 states. Its 21 counting
classes satisfy a checked vector recurrence, which propagates at every height. -/

namespace A221589Rows

open OMA.S_oeis_a221589

abbrev Row := Fin 4 → Fin 4

def side (j k : Fin 4) : Prop := j.val + 1 = k.val ∨ k.val + 1 = j.val

instance (j k : Fin 4) : Decidable (side j k) := by unfold side; infer_instance

def sameRow (r : Row) (j : Fin 4) : ℕ :=
  ∑ k : Fin 4, if side j k ∧ r k = r j then 1 else 0

def adjacentRow (r u : Row) (j : Fin 4) : ℕ :=
  ∑ k : Fin 4, if (j = k ∨ side j k) ∧ u k = r j then 1 else 0

def atRow {n : ℕ} (rows : Fin n → Row) (t : ℤ) : Option Row :=
  if h : 0 ≤ t ∧ t < n then some (rows ⟨t.toNat, by omega⟩) else none

def contribution (r : Row) (other : Option Row) (j : Fin 4) : ℕ :=
  other.elim 0 fun u => adjacentRow r u j

lemma indicators {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℕ) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (mt h.mpr hp)]

lemma sum_slice {n : ℕ} (rows : Fin n → Row) (r : Row) (j : Fin 4) (t : ℤ) :
    (∑ i : Fin n, if (i.val : ℤ) = t then adjacentRow r (rows i) j else 0) =
      contribution r (atRow rows t) j := by
  unfold atRow
  split_ifs with h
  · let i₀ : Fin n := ⟨t.toNat, by omega⟩
    have iff_i (i : Fin n) : (i.val : ℤ) = t ↔ i = i₀ := by
      change _ ↔ i = ⟨t.toNat, _⟩
      rw [Fin.ext_iff]
      simp only
      omega
    simp [iff_i, contribution, i₀]
  · have hn (i : Fin n) : (i.val : ℤ) ≠ t := by have := i.isLt; omega
    simp [hn, contribution]

theorem cell {n : ℕ} (rows : Fin n → Row) (i : Fin n) (j : Fin 4) :
    eqOneMap (fun p => rows p.1 p.2) (i,j) ↔
      sameRow (rows i) j + contribution (rows i) (atRow rows (i.val - 1 : ℤ)) j +
      contribution (rows i) (atRow rows (i.val + 1 : ℤ)) j = 1 := by
  classical
  let S : Finset (Fin n × Fin 4) := Finset.univ.filter
    (fun q => IsNbr (i,j) q ∧ rows q.1 q.2 = rows i j)
  have hS : {q | IsNbr (i,j) q ∧ rows q.1 q.2 = rows i j} = (S : Set _) := by
    ext p
    simp [S]
  change ({q | IsNbr (i,j) q ∧ rows q.1 q.2 = rows i j} : Set _).ncard = 1 ↔ _
  rw [hS, Set.ncard_coe_finset]
  have card : S.card = ∑ q : Fin n × Fin 4,
      if IsNbr (i,j) q ∧ rows q.1 q.2 = rows i j then 1 else 0 := by
    simp [S, Finset.sum_boole]
  rw [card, Fintype.sum_prod_type]
  have per (u : Fin n) :
      (∑ k : Fin 4, if IsNbr (i,j) (u,k) ∧ rows u k = rows i j then 1 else 0) =
      (if u = i then sameRow (rows i) j else 0) +
      (if (u.val : ℤ) = (i.val : ℤ) - 1 then adjacentRow (rows i) (rows u) j else 0) +
      (if (u.val : ℤ) = (i.val : ℤ) + 1 then adjacentRow (rows i) (rows u) j else 0) := by
    by_cases he : u = i
    · subst u
      have hb : (i.val : ℤ) ≠ (i.val : ℤ) - 1 := by omega
      have ha : (i.val : ℤ) ≠ (i.val : ℤ) + 1 := by omega
      simp only [if_neg hb, if_neg ha, Nat.add_zero, sameRow]
      apply Finset.sum_congr rfl
      intro k _
      apply indicators
      simp [IsNbr, side]
    · by_cases hb : (u.val : ℤ) = (i.val : ℤ) - 1
      · have e : u.val + 1 = i.val := by omega
        have f : (u.val : ℤ) ≠ (i.val : ℤ) + 1 := by omega
        simp only [if_neg he, if_pos hb, if_neg f, Nat.zero_add, Nat.add_zero, adjacentRow]
        apply Finset.sum_congr rfl
        intro k _
        apply indicators
        simp [IsNbr, side, Ne.symm he, e]
      · by_cases ha : (u.val : ℤ) = (i.val : ℤ) + 1
        · have e : i.val + 1 = u.val := by omega
          simp only [if_neg he, if_neg hb, if_pos ha, Nat.zero_add, adjacentRow]
          apply Finset.sum_congr rfl
          intro k _
          apply indicators
          simp [IsNbr, side, Ne.symm he, e]
        · have e : i.val + 1 ≠ u.val := by omega
          have f : u.val + 1 ≠ i.val := by omega
          simp [IsNbr, he, Ne.symm he, ha, hb, e, f]
  simp_rw [per, Finset.sum_add_distrib, sum_slice]
  simp

def output {n : ℕ} (rows : Fin n → Row) (i : Fin n) (j : Fin 4) : Bool :=
  decide (sameRow (rows i) j + contribution (rows i) (atRow rows (i.val - 1 : ℤ)) j +
      contribution (rows i) (atRow rows (i.val + 1 : ℤ)) j = 1)

def packMask (m : Fin 4 → Bool) : Fin 16 :=
  ⟨(m 0).toNat + 2 * (m 1).toNat + 4 * (m 2).toNat + 8 * (m 3).toNat, by
    have h (j : Fin 4) : (m j).toNat ≤ 1 := by cases m j <;> decide
    have := h 0; have := h 1; have := h 2; have := h 3
    omega⟩

def startDeg (r : Row) (j : Fin 4) : ℕ := min 2 (sameRow r j)

def nextDeg (r u : Row) (j : Fin 4) : ℕ := min 2 (sameRow u j + adjacentRow u r j)

def emit (r : Row) (d : Fin 4 → ℕ) (u : Row) : Fin 16 :=
  packMask fun j => decide (d j + adjacentRow r u j = 1)

def finish (d : Fin 4 → ℕ) : Fin 16 := packMask fun j => decide (d j = 1)

theorem count_outputs (n : ℕ) :
    a n = (Set.range (@output n)).ncard := by
  let encode (w : Fin n → Fin 4 → Bool) (p : Fin n × Fin 4) : Prop := w p.1 p.2 = true
  have hinj : Function.Injective encode := by
    intro u v h
    funext i j
    have e := congrFun h (i,j)
    change (u i j = true) = (v i j = true) at e
    simpa using e
  have equiv (r : Fin n → Row) : eqOneMap (fun p => r p.1 p.2) = encode (output r) := by
    funext p
    simp only [encode, output, decide_eq_true_eq]
    exact propext (cell r p.1 p.2)
  have images : Set.range (eqOneMap (n := n)) = encode '' (Set.range (@output n)) := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      let r : Fin n → Row := fun i j => b (i,j)
      exact ⟨output r, ⟨r, rfl⟩, (equiv r).symm⟩
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨fun p => r p.1 p.2, equiv r⟩
  unfold a
  rw [images, Set.ncard_image_of_injective _ hinj]

theorem unpack_pack : ∀ (m : Fin 4 → Bool) (j : Fin 4),
    (packMask m).val.testBit j.val = m j := by decide

def word {n : ℕ} (rows : Fin n → Row) (i : Fin n) : Fin 16 := packMask (output rows i)

theorem count_words (n : ℕ) : a n = (Set.range (@word n)).ncard := by
  let f (v : Fin n → Fin 4 → Bool) (i : Fin n) := packMask (v i)
  have hf : Function.Injective f := by
    intro u v e
    funext i j
    have h := congrArg (fun m : Fin 16 => m.val.testBit j.val) (congrFun e i)
    change (packMask (u i)).val.testBit j.val = (packMask (v i)).val.testBit j.val at h
    simpa only [unpack_pack] using h
  rw [count_outputs, ← Set.ncard_image_of_injective _ hf, ← Set.range_comp]
  rfl

end A221589Rows

namespace A221589Intervals

variable {σ δ ω α : Type}

def reaches (step : σ → α → σ → Prop) (terminal : σ → α → Prop)
    (s : σ) : List α → α → Prop
  | [], z => terminal s z
  | a :: rest, z => ∃ t, step s a t ∧ reaches step terminal t rest z

def accepts (next : δ → α → δ) (terminal : δ → α → Prop)
    (q : δ) : List α → α → Prop
  | [], z => terminal q z
  | a :: rest, z => accepts next terminal (next q a) rest z

theorem interval_certificate
    (step : σ → α → σ → Prop) (endS : σ → α → Prop)
    (next : δ → α → δ) (endQ : δ → α → Prop)
    (initS : σ → Prop) (initQ : δ) (start : ω)
    (tag : ω → δ) (advance : ω → α → ω)
    (upper : δ → σ → Prop) (lower : ω → σ → Prop)
    (tagStart : tag start = initQ)
    (initialUpper : ∀ s, initS s → upper initQ s)
    (initialLower : ∀ s, lower start s → initS s)
    (upperStep : ∀ q s a t, upper q s → step s a t → upper (next q a) t)
    (upperTerminal : ∀ q s z, upper q s → endS s z → endQ q z)
    (lowerTag : ∀ w a, tag (advance w a) = next (tag w) a)
    (lowerStep : ∀ w a t, lower (advance w a) t → ∃ s, lower w s ∧ step s a t)
    (lowerTerminal : ∀ w z, endQ (tag w) z → ∃ s, lower w s ∧ endS s z)
    (word : List α) (z : α) :
    (∃ s, initS s ∧ reaches step endS s word z) ↔ accepts next endQ initQ word z := by
  have up (xs : List α) (q : δ) (s : σ) (hs : upper q s)
      (h : reaches step endS s xs z) : accepts next endQ q xs z := by
    induction xs generalizing q s with
    | nil => exact upperTerminal q s z hs h
    | cons a xs ih =>
      obtain ⟨t, edge, tail⟩ := h
      exact ih (next q a) t (upperStep q s a t hs edge) tail
  have low (xs : List α) (w : ω) (h : accepts next endQ (tag w) xs z) :
      ∃ s, lower w s ∧ reaches step endS s xs z := by
    induction xs generalizing w with
    | nil => exact lowerTerminal w z h
    | cons a xs ih =>
      change accepts next endQ (next (tag w) a) xs z at h
      rw [← lowerTag] at h
      obtain ⟨t, ht, tail⟩ := ih (advance w a) h
      obtain ⟨s, hs, edge⟩ := lowerStep w a t ht
      exact ⟨s, hs, t, edge, tail⟩
  constructor
  · intro h
    obtain ⟨s, hs, h⟩ := h
    exact up word initQ s (initialUpper s hs) h
  · intro h
    rw [← tagStart] at h
    obtain ⟨s, hs, h⟩ := low word start h
    exact ⟨s, initialLower s hs, h⟩

end A221589Intervals

namespace A221589Rows

def localMask (above : Option Row) (r : Row) (below : Option Row) : Fin 16 :=
  packMask fun j => decide (sameRow r j + contribution r above j + contribution r below j = 1)

def scan (above : Option Row) : List Row → List (Fin 16)
  | [] => []
  | r :: rs => localMask above r rs.head? :: scan (some r) rs

lemma scan_length (above : Option Row) (xs : List Row) : (scan above xs).length = xs.length := by
  induction xs generalizing above with
  | nil => rfl
  | cons r rs ih => simp [scan, ih]

lemma scan_get (above : Option Row) (xs : List Row) (k : ℕ) (hk : k < xs.length) :
    (scan above xs)[k]'(by simpa [scan_length] using hk) =
    localMask (if k = 0 then above else xs[k-1]?) xs[k] xs[k+1]? := by
  induction xs generalizing k above with
  | nil => simp at hk
  | cons r rs ih =>
    cases k with
    | zero => simp [scan, List.head?_eq_getElem?]
    | succ k =>
      have h : k < rs.length := by simpa using hk
      rw [show (scan above (r :: rs))[k+1]'(by simpa [scan_length] using hk) = (scan (some r) rs)[k]'(by simpa [scan_length] using h) from rfl,
        ih (some r) k h]
      cases k <;> simp

lemma scan_ofFn {n : ℕ} (b : Fin n → Row) :
    scan none (List.ofFn b) = List.ofFn (word b) := by
  apply List.ext_getElem
  · simp [scan_length]
  intro k hk hk'
  have h : k < n := by simpa using hk'
  have atNat (t : ℕ) : (List.ofFn b)[t]? = atRow b (t : ℤ) := by
    simp [List.getElem?_ofFn, atRow]
  have prev : (if k = 0 then none else (List.ofFn b)[k-1]?) = atRow b ((k : ℤ) - 1) := by
    cases k with
    | zero => simp [atRow]
    | succ k => simpa using atNat k
  have nxt : (List.ofFn b)[k+1]? = atRow b ((k : ℤ) + 1) := by simpa using atNat (k+1)
  rw [scan_get none (List.ofFn b) k (by simpa using h), prev, nxt, List.getElem_ofFn, List.getElem_ofFn]
  rfl

def trace (r : Row) (d : Fin 4 → ℕ) : List Row → List (Fin 16)
  | [] => [finish d]
  | u :: us => emit r d u :: trace u (nextDeg r u) us

lemma cap_test (a b : ℕ) : min 2 a + b = 1 ↔ a + b = 1 := by
  by_cases h : a ≤ 2
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : 2 ≤ a)]
    omega

lemma trace_scan (above : Option Row) (r : Row) (rs : List Row) :
    trace r (fun j => min 2 (sameRow r j + contribution r above j)) rs =
      scan above (r :: rs) := by
  induction rs generalizing above r with
  | nil =>
    simp only [trace, scan, List.head?_nil, List.cons.injEq, and_true]
    unfold finish localMask
    congr 1
    funext j
    simp only [contribution, Option.elim, Nat.add_zero]
    congr 1
    apply propext
    omega
  | cons u us ih =>
    simp only [trace, scan, List.head?_cons, List.cons.injEq]
    constructor
    · unfold emit localMask
      congr 1
      funext j
      change decide (min 2 (sameRow r j + contribution r above j) + adjacentRow r u j = 1) =
        decide (sameRow r j + contribution r above j + adjacentRow r u j = 1)
      simp only [cap_test]
    · exact ih (some r) u

lemma trace_start (r : Row) (rs : List Row) :
    trace r (startDeg r) rs = scan none (r :: rs) := by
  change trace r (fun j => min 2 (sameRow r j)) rs = _
  simpa [contribution] using trace_scan none r rs

lemma trace_length (r : Row) (d : Fin 4 → ℕ) (rs : List Row) :
    (trace r d rs).length = rs.length + 1 := by
  induction rs generalizing r d with
  | nil => rfl
  | cons u us ih => simp [trace, ih]

theorem range_trace {k : ℕ} (w : Fin (k+1) → Fin 16) :
    w ∈ Set.range (@word (k+1)) ↔ ∃ r rs, trace r (startDeg r) rs = List.ofFn w := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b 0, List.ofFn (fun i : Fin k => b i.succ),
      (trace_start _ _).trans (by rw [← List.ofFn_succ, scan_ofFn])⟩
  · rintro ⟨r, rs, e⟩
    have len := congrArg List.length e
    simp only [trace_length, List.length_ofFn] at len
    let b (i : Fin (k+1)) : Row := (r :: rs)[i.val]'(by simp; omega)
    have hb : List.ofFn b = r :: rs := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi hj; rw [List.getElem_ofFn]
    refine ⟨b, ?_⟩
    apply List.ofFn_injective
    rw [← scan_ofFn, hb, ← trace_start, e]

end A221589Rows

namespace A221589Rows

abbrev ColorPerm := Equiv.Perm (Fin 4)

theorem same_perm (p : ColorPerm) (r : Row) (j : Fin 4) :
    sameRow (p ∘ r) j = sameRow r j := by simp [sameRow]

theorem adj_perm (p : ColorPerm) (r u : Row) (j : Fin 4) :
    adjacentRow (p ∘ r) (p ∘ u) j = adjacentRow r u j := by
  simp [adjacentRow]

lemma trace_perm (p : ColorPerm) (r : Row) (d : Fin 4 → ℕ) (us : List Row) :
    trace (p ∘ r) d (us.map (fun u => p ∘ u)) = trace r d us := by
  induction us generalizing r d with
  | nil => rfl
  | cons u us ih =>
    have hd : nextDeg (p ∘ r) (p ∘ u) = nextDeg r u := by
      funext j
      simp only [nextDeg, adj_perm, same_perm]
    simp only [List.map_cons, trace, emit, adj_perm, hd, ih]

def real (r : Row) (d : Fin 4 → ℕ) (xs : List (Fin 16)) (z : Fin 16) : Prop :=
  ∃ us, trace r d us = xs ++ [z]

theorem real_perm (p : ColorPerm) (r : Row) (d : Fin 4 → ℕ) (xs : List (Fin 16)) (z : Fin 16) :
    real (p ∘ r) d xs z ↔ real r d xs z := by
  constructor
  · rintro ⟨us, hu⟩
    refine ⟨us.map (fun u => p.symm ∘ u), ?_⟩
    have h := trace_perm p.symm (p ∘ r) d us
    have eq : (p.symm ∘ (p ∘ r)) = r := by funext j; simp
    rw [eq] at h
    exact h.trans hu
  · rintro ⟨us, hu⟩
    exact ⟨_, (trace_perm p r d us).trans hu⟩

theorem real_nil (r : Row) (d : Fin 4 → ℕ) (z : Fin 16) :
    real r d [] z ↔ finish d = z := by
  constructor
  · rintro ⟨us, h⟩
    have len := congrArg List.length h
    simp [trace_length] at len
    subst us
    simpa [trace] using h
  · rintro rfl
    exact ⟨[], rfl⟩

theorem real_cons (r : Row) (d : Fin 4 → ℕ) (x : Fin 16) (xs : List (Fin 16)) (z : Fin 16) :
    real r d (x::xs) z ↔ ∃ u, emit r d u = x ∧ real u (nextDeg r u) xs z := by
  constructor
  · rintro ⟨us, h⟩
    cases us with
    | nil => have e := congrArg List.length h; simp [trace] at e
    | cons u us =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      exact ⟨u, h₁, us, h₂⟩
  · rintro ⟨u, rfl, us, h⟩
    exact ⟨u::us, congrArg (List.cons _) h⟩

variable {σ : Type} (row : σ → Row) (deg : σ → Fin 4 → ℕ)
  (step : σ → Fin 16 → σ → Prop) (terminal : σ → Fin 16 → Prop)

def represents (s : σ) (u : Row) (d : Fin 4 → ℕ) : Prop :=
  (∃ p : ColorPerm, row s = p ∘ u) ∧ deg s = d

theorem finite_paths
    (sound : ∀ s x t, step s x t → ∃ u, emit (row s) (deg s) u = x ∧
      represents row deg t u (nextDeg (row s) u))
    (complete : ∀ s u, ∃ t, step s (emit (row s) (deg s) u) t ∧
      represents row deg t u (nextDeg (row s) u))
    (stop : ∀ s z, terminal s z ↔ finish (deg s) = z)
    (s : σ) (xs : List (Fin 16)) (z : Fin 16) :
    A221589Intervals.reaches step terminal s xs z ↔ real (row s) (deg s) xs z := by
  induction xs generalizing s with
  | nil => exact (stop s z).trans (real_nil _ _ _).symm
  | cons x xs ih =>
    rw [real_cons]
    constructor
    · rintro ⟨t, ht, tail⟩
      obtain ⟨u, ex, ⟨p, er⟩, ed⟩ := sound s x t ht
      have h := (ih t).mp tail
      rw [er, ed, real_perm] at h
      exact ⟨u, ex, h⟩
    · rintro ⟨u, rfl, rest⟩
      obtain ⟨t, ht, ⟨p, er⟩, ed⟩ := complete s u
      refine ⟨t, ht, (ih t).mpr ?_⟩
      rwa [er, ed, real_perm]

theorem from_start (init : σ → Prop)
    (sound : ∀ s, init s → ∃ r, represents row deg s r (startDeg r))
    (complete : ∀ r, ∃ s, init s ∧ represents row deg s r (startDeg r))
    (paths : ∀ s xs z, A221589Intervals.reaches step terminal s xs z ↔ real (row s) (deg s) xs z)
    {k : ℕ} (w : Fin (k+1) → Fin 16) :
    w ∈ Set.range (@word (k+1)) ↔ ∃ s, init s ∧ A221589Intervals.reaches step terminal s
      (List.ofFn (fun i : Fin k => w i.castSucc)) (w (Fin.last k)) := by
  rw [range_trace, List.ofFn_succ_last]
  constructor
  · rintro ⟨r, us, h⟩
    obtain ⟨s, hs, ⟨p, er⟩, ed⟩ := complete r
    refine ⟨s, hs, (paths _ _ _).mpr ?_⟩
    rw [er, ed, real_perm]
    exact ⟨us, h⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨r, ⟨p, er⟩, ed⟩ := sound s hs
    have H := (paths _ _ _).mp h
    rw [er, ed, real_perm] at H
    exact ⟨r, H⟩

end A221589Rows

namespace A221589Transfer

abbrev Vec := Fin 21 → Int

/-- Successor class for each of the 16 possible letters, grouped by destination. -/
def children (s : Fin 21) : List (Fin 21) :=
  match s.val with
  | 0 => [1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10]
  | 1 => [10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
  | 2 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 13]
  | 3 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 13, 14]
  | 4 => [10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 15]
  | 5 => [8, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 15, 16, 17, 18]
  | 6 => [8, 10, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 17, 17, 18, 18]
  | 7 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 18, 18, 19]
  | 8 => [8, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 15, 15]
  | 9 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 20]
  | 10 => [8, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 15, 15]
  | 11 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
  | 12 => [8, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 15, 15]
  | 13 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 20]
  | 14 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 17, 18]
  | 15 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 20]
  | 16 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 17, 20]
  | 17 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
  | 18 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
  | 19 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 17, 20]
  | 20 => [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 13, 20]
  | _ => []

def sumAt (v : Vec) : List (Fin 21) → Int
  | [] => 0
  | j :: js => v j + sumAt v js

def step (v : Vec) (s : Fin 21) : Int := sumAt v (children s)

/-- The first seven suffix-count vectors. The first row specifies final-letter counts. -/
def level (h : Nat) (s : Fin 21) : Int :=
  let data : List Int := match h with
    | 1 => [8, 14, 13, 13, 12, 10, 12, 10, 12, 9, 8, 16, 10, 8, 14, 10, 10, 15, 14, 11, 11]
    | 2 => [180, 248, 242, 240, 242, 229, 226, 227, 232, 231, 232, 256, 232, 231, 253, 231, 230, 256, 256, 230, 231]
    | 3 => [3760, 4072, 4047, 4044, 4047, 3997, 3996, 3997, 3998, 3998, 3998, 4096, 3998, 3998, 4096, 3998, 3998, 4096, 4096, 3998, 3998]
    | 4 => [64324, 65438, 65340, 65340, 65340, 65144, 65144, 65144, 65144, 65144, 65144, 65536, 65144, 65144, 65536, 65144, 65144, 65536, 65536, 65144, 65144]
    | 5 => [1043774, 1048184, 1047792, 1047792, 1047792, 1047008, 1047008, 1047008, 1047008, 1047008, 1047008, 1048576, 1047008, 1047008, 1048576, 1047008, 1047008, 1048576, 1048576, 1047008, 1047008]
    | 6 => [16758008, 16775648, 16774080, 16774080, 16774080, 16770944, 16770944, 16770944, 16770944, 16770944, 16770944, 16777216, 16770944, 16770944, 16777216, 16770944, 16770944, 16777216, 16777216, 16770944, 16770944]
    | 7 => [268358624, 268429184, 268422912, 268422912, 268422912, 268410368, 268410368, 268410368, 268410368, 268410368, 268410368, 268435456, 268410368, 268410368, 268435456, 268410368, 268410368, 268435456, 268435456, 268410368, 268410368]
    | _ => []
  data[s.val]?.getD 0

def count : Nat → Vec
  | 0 => fun _ => 0
  | 1 => level 1
  | n+2 => step (count (n+1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checkedTransitions : ∀ h : Fin 6, ∀ s : Fin 21,
    step (level (h.val+1)) s = level (h.val+2) s := by decide

theorem checkedLevel (n : Nat) (hn : n ≤ 6) : count (n+1) = level (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (count (n+1)) = level (n+2)
    rw [ih (by omega)]
    funext s
    exact checkedTransitions ⟨n, by omega⟩ s

theorem initialCounts :
    [count 1 0, count 2 0, count 3 0, count 4 0, count 5 0, count 6 0] =
      [8, 180, 3760, 64324, 1043774, 16758008] := by
  rw [checkedLevel 0 (by decide), checkedLevel 1 (by decide), checkedLevel 2 (by decide),
    checkedLevel 3 (by decide), checkedLevel 4 (by decide), checkedLevel 5 (by decide)]
  decide

theorem residual : ∀ s : Fin 21, level 7 s = 20 * level 6 s - 64 * level 5 s := by decide

theorem transferLinear (v w : Vec) (s : Fin 21) :
    step (fun j => 20 * v j - 64 * w j) s = 20 * step v s - 64 * step w s := by
  unfold step
  induction children s with
  | nil => rfl
  | cons j js ih => simp only [sumAt, ih]; omega

theorem recurrence (k : Nat) (s : Fin 21) :
    count (k+7) s = 20 * count (k+6) s - 64 * count (k+5) s := by
  induction k generalizing s with
  | zero =>
    rw [checkedLevel 6 (by decide), checkedLevel 5 (by decide), checkedLevel 4 (by decide)]
    exact residual s
  | succ k ih =>
    change step (count (k+7)) s = 20 * step (count (k+6)) s - 64 * step (count (k+5)) s
    exact (congrArg (fun v => step v s) (funext ih)).trans (transferLinear _ _ s)

end A221589Transfer

namespace A221589DFA

open A221589Transfer

def successors (s : Fin 38) : List (Fin 38) :=
  match s.val with
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14, 15]
  | 1 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15]
  | 2 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 18]
  | 3 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 17, 18]
  | 4 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 20, 15]
  | 5 => [16, 16, 16, 16, 16, 16, 16, 21, 16, 16, 16, 22, 16, 16, 16, 18]
  | 6 => [16, 16, 16, 16, 16, 16, 23, 24, 16, 16, 25, 26, 16, 16, 20, 15]
  | 7 => [16, 16, 16, 16, 16, 27, 23, 24, 16, 16, 25, 26, 16, 28, 29, 15]
  | 8 => [16, 16, 16, 16, 16, 16, 30, 21, 16, 16, 26, 31, 16, 16, 17, 18]
  | 9 => [16, 16, 16, 16, 16, 16, 16, 21, 16, 16, 16, 16, 16, 16, 16, 18]
  | 10 => [16, 16, 16, 16, 16, 16, 23, 32, 16, 16, 16, 16, 16, 16, 20, 15]
  | 11 => [16, 16, 16, 16, 16, 27, 23, 32, 16, 16, 16, 16, 16, 28, 29, 15]
  | 12 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 16, 17, 18]
  | 13 => [16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 16, 16, 16, 16, 15]
  | 14 => [16, 16, 16, 16, 16, 28, 34, 21, 16, 16, 16, 16, 16, 35, 17, 18]
  | 15 => [16, 16, 16, 16, 16, 16, 23, 32, 16, 16, 16, 16, 16, 16, 20, 15]
  | 16 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 17 => [16, 16, 16, 16, 16, 16, 23, 32, 16, 16, 16, 16, 16, 16, 20, 15]
  | 18 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 16, 17, 18]
  | 19 => [16, 16, 16, 16, 16, 16, 27, 16, 16, 16, 16, 16, 16, 16, 28, 16]
  | 20 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 16, 17, 18]
  | 21 => [16, 16, 16, 16, 16, 16, 23, 32, 16, 16, 16, 16, 16, 16, 20, 15]
  | 22 => [16, 16, 16, 16, 16, 16, 25, 26, 16, 16, 16, 16, 16, 16, 16, 16]
  | 23 => [16, 16, 16, 16, 16, 16, 23, 32, 16, 16, 16, 16, 16, 16, 20, 15]
  | 24 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 36, 16, 16, 17, 18]
  | 25 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 26 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 27 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 28 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 29 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 37, 17, 18]
  | 30 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 36, 16, 16, 17, 18]
  | 31 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 32 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 16, 17, 18]
  | 33 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 16, 17, 18]
  | 34 => [16, 16, 16, 16, 16, 16, 33, 21, 16, 16, 16, 16, 16, 37, 17, 18]
  | 35 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 36 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 37 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | _ => []

def next (s : Fin 38) (x : Fin 16) : Fin 38 := (successors s)[x.val]?.getD 0

def finalMasks (s : Fin 38) : Nat :=
  ([38505, 55295, 27647, 31231, 38655, 32223, 38511, 38783, 27039, 32727, 49003, 38777, 27542, 55165, 31127, 38505, 65535, 38777, 27030, 49147, 31127, 38511, 65391, 38783, 27039, 65407, 65439, 49151, 64447, 31127, 31135, 65391, 27039, 31135, 31135, 49147, 65519, 65531] : List Nat)[s.val]?.getD 0

def acceptsFinal (s : Fin 38) (x : Fin 16) : Bool := (finalMasks s).testBit x.val

def cls (s : Fin 38) : Fin 21 :=
  ([0, 1, 2, 3, 4, 3, 5, 6, 7, 2, 8, 5, 9, 4, 7, 10, 11, 12, 13, 14, 15, 12, 14, 8, 16, 17, 18, 17, 18, 16, 19, 18, 15, 20, 19, 18, 17, 17] : List (Fin 21))[s.val]?.getD 0

def letters : List (Fin 16) := List.finRange 16

def total {α : Type} (v : α → Int) : List α → Int
  | [] => 0
  | x :: xs => v x + total v xs

def tails : Nat → Fin 38 → Int
  | 0, s => (letters.filter (acceptsFinal s)).length
  | k+1, s => total (fun l => tails k (next s l)) letters

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem countFinal : ∀ s : Fin 38, tails 0 s = level 1 (cls s) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sameDestinations : ∀ s : Fin 38,
    (letters.map (fun l => cls (next s l))).Perm (children (cls s)) := by decide

theorem totalMap {α : Type} (f : α → Fin 21) (v : Vec) (xs : List α) :
    total (fun x => v (f x)) xs = sumAt v (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, List.map_cons, sumAt, ih]

theorem sumAtPerm (v : Vec) {xs ys : List (Fin 21)} (p : xs.Perm ys) :
    sumAt v xs = sumAt v ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumAt, ih]
  | swap => simp only [sumAt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tailCount (k : Nat) (s : Fin 38) : tails k s = count (k+1) (cls s) := by
  induction k generalizing s with
  | zero => exact countFinal s
  | succ k ih =>
    change total (fun l => tails k (next s l)) letters = sumAt (count (k+1)) (children (cls s))
    simp only [ih]
    exact (totalMap (fun l => cls (next s l)) _ letters).trans (sumAtPerm _ (sameDestinations s))

theorem initialClass : cls 0 = 0 := rfl

theorem recurrence (k : Nat) (s : Fin 38) :
    tails (k+6) s = 20 * tails (k+5) s - 64 * tails (k+4) s := by
  simp only [tailCount]
  exact A221589Transfer.recurrence k (cls s)

end A221589DFA

namespace A221589DFA

def wordOK (k : ℕ) (q : Fin 38) (w : Fin (k+1) → Fin 16) : Prop :=
  A221589Intervals.accepts next (fun s a => acceptsFinal s a = true) q
    (List.ofFn fun i : Fin k => w i.castSucc) (w (Fin.last k))

lemma word_zero (q : Fin 38) (w : Fin 1 → Fin 16) :
    wordOK 0 q w ↔ acceptsFinal q (w 0) = true := by
  simp [wordOK, A221589Intervals.accepts]

lemma word_cons (k : ℕ) (q : Fin 38) (w : Fin (k+2) → Fin 16) :
    wordOK (k+1) q w ↔ wordOK k (next q (w 0)) (Fin.tail w) := by
  simp only [wordOK, List.ofFn_succ, A221589Intervals.accepts]
  rfl

def firstEquiv (q : Fin 38) :
    {w // wordOK 0 q w} ≃ {l // acceptsFinal q l = true} where
  toFun w := ⟨w.val 0, (word_zero q w.val).mp w.property⟩
  invFun l := ⟨fun _ => l.val, (word_zero q _).mpr l.property⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    exact congrArg w.val (Subsingleton.elim (0 : Fin 1) i)
  right_inv _ := rfl

def unconsEquiv (k : ℕ) (q : Fin 38) :
    {w // wordOK (k+1) q w} ≃ (Σ l : Fin 16, {v // wordOK k (next q l) v}) where
  toFun w := ⟨w.val 0, Fin.tail w.val, (word_cons k q _).mp w.property⟩
  invFun u := ⟨Fin.cons u.1 u.2.val, (word_cons k q _).mpr (by simpa using u.2.property)⟩
  left_inv w := by
    apply Subtype.ext
    exact Fin.cons_self_tail _
  right_inv u := by
    obtain ⟨l, v, hv⟩ := u
    simp
    rfl

lemma total_list {α : Type} (v : α → Int) (xs : List α) :
    total v xs = (xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

lemma total_fin (v : Fin 16 → Int) : total v letters = ∑ l, v l := by
  rw [total_list, Fin.sum_univ_def]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma oneLetterCount : ∀ q : Fin 38,
    (Fintype.card {l : Fin 16 // acceptsFinal q l = true} : ℤ) = tails 0 q := by decide

theorem acceptedWordCount (k : ℕ) (q : Fin 38) :
    (({w | wordOK k q w} : Set (Fin (k+1) → Fin 16)).ncard : ℤ) = tails k q := by
  change (Nat.card {w // wordOK k q w} : ℤ) = tails k q
  induction k generalizing q with
  | zero =>
    rw [Nat.card_congr (firstEquiv q), Nat.card_eq_fintype_card]
    exact oneLetterCount q
  | succ k ih =>
    rw [Nat.card_congr (unconsEquiv k q), Nat.card_sigma, Nat.cast_sum]
    change _ = total (fun l => tails k (next q l)) letters
    rw [total_fin]
    exact Finset.sum_congr rfl fun l _ => ih (next q l)

end A221589DFA

namespace A221589Packed

def join1 (lo hi : Nat) : Nat := lo ||| (hi <<< 406)
def join2 (lo hi : Nat) : Nat := lo ||| (hi <<< 812)
def join4 (lo hi : Nat) : Nat := lo ||| (hi <<< 1624)
def join8 (lo hi : Nat) : Nat := lo ||| (hi <<< 3248)
def join16 (lo hi : Nat) : Nat := lo ||| (hi <<< 6496)
def piece0 : Nat := 0x3d4410410410817410410410
def piece1 : Nat := 0x410410410410410410410410
def piece2 : Nat := 0x491410410410561410410410
def piece3 : Nat := 0x8800008580000000002101c0001def
def piece4 : Nat := 0x208000000000000000000000000000000
def piece5 : Nat := 0x10c0000004000000000000000000000000
def piece6 : Nat := 0x10c0000014000000000000000000000000
def piece7 : Nat := 0x10c0000014000000000001e70000000000
def piece8 : Nat := 0x12c8000004000000000000000000000000
def piece9 : Nat := 0x1cf0000004000000000000000000000000
def piece10 : Nat := 0x1cf0000004000000000000210000000000
def piece11 : Nat := 0x1cf00000040000000000002100000001ef
def piece12 : Nat := 0x1cf330002f180000000000000000000000
def piece13 : Nat := 0x1cf3b8002f9d80000000002101c0000000
def piece14 : Nat := 0x1cf3b8002f9d80000000002101c0001def
def piece15 : Nat := 0xa8542a150a8542a150a8542a150a8542a15
def piece16 : Nat := 0xa8542a150a8542a150a8542a150a8542a17
def piece17 : Nat := 0xe8542a150a8542a150a85c2a150b8542a17
def piece18 : Nat := 0xe8542a180a8542a150a85c2a150a8542a17
def piece19 : Nat := 0xe8542a180a8602a150a85c2e150b8542a15
def piece20 : Nat := 0x1800000000000000000000000000000000000
def piece21 : Nat := 0x6600000000000000000000000000000000000000
def piece22 : Nat := 0x66020000000008000002000000000001c0000000
def piece23 : Nat := 0x66020000000008000002000001000001c0018000
def piece24 : Nat := 0x760000000000000000000000000000ec000c0000
def piece25 : Nat := 0x40006600000003304000000000000000000000000000
def piece26 : Nat := 0x40006600000003304000000000000000210000000000
def piece27 : Nat := 0x400066000000033040000000000000400000000c0000
def piece28 : Nat := 0x400066020000033040000000000000402100400c8000
def piece29 : Nat := 0x4000e601800000000000000000000000000000000000
def piece30 : Nat := 0x4000011801033a000000000000000000000000000000000
def piece31 : Nat := 0x4000013801037a000000000000000000000000000000000
def piece32 : Nat := 0x4000013891e37a0000000000000000000000013c0038000
def piece33 : Nat := 0x200417000000000000000000000000000047ff0000000000
def piece34 : Nat := 0x4038280000000000000000000000000000000001800d33ef
def piece35 : Nat := 0x2a9143c0000000000000034000000000000000000000000000
def piece36 : Nat := 0x2ab147d7000000000000034000000000000040000000000000
def piece37 : Nat := 0x2ab147d7000000000000034000000000000047ff0000000000
def piece38 : Nat := 0x55028000006600000c33300000000000000000000000000000
def piece39 : Nat := 0x5542b828006600000c333000000000000000000001800d0000
def piece40 : Nat := 0x5542b828006600000c333000000000000000000001800d33ef
def piece41 : Nat := 0x1000000000008001908000000000000000000000000000000000
def piece42 : Nat := 0x1000000040008001908000000000000000000000000000000000
def piece43 : Nat := 0x2000000000000000000000000040000000000000000000000000
def piece44 : Nat := 0x2000000000000000000000000040000000000010000000000000
def piece45 : Nat := 0x2000000000000000000000003000000000000000000000000000
def piece46 : Nat := 0x2000000000000000000000003000000000000200000000000000
def piece47 : Nat := 0x2000000000000000000000003040000000000000000000000000
def piece48 : Nat := 0x2000000000000000000000003040000000000210000000000000
def piece49 : Nat := 0x2000000000000000000208000040000000000010000000000000
def piece50 : Nat := 0x28000000000000000000000880000000000000000c60000000000
def piece51 : Nat := 0x28000000000000000000000880000000000000000e70000000000
def piece52 : Nat := 0x2800000000000000c000000880000000000000100c60180010000
def piece53 : Nat := 0x2800000000000000e000000880000000000000100e701c0018000
def piece54 : Nat := 0x2800000000000000e0010c0880004000000000100e701c0018000
def piece55 : Nat := 0x28000003000000000000000000000000000000000006c00000000
def piece56 : Nat := 0x28000003000000000000000000000000000000000006c000c0000
def piece57 : Nat := 0x28000003000000002000000000800000200000000006dc0000000
def piece58 : Nat := 0x28000003000000002000000000800000200000100006dc00d8000
def piece59 : Nat := 0x28000003000006602000000000800000200000100006dc00d8000
def piece60 : Nat := 0x50000000000000000000000000000000000000000000000000000
def piece61 : Nat := 0x50000000000000000000000000040000000000000000000000000
def piece62 : Nat := 0x50000000000000000000000000040000000000010000000000000
def piece63 : Nat := 0x50000000000000000000000440000000000000000000000000000
def piece64 : Nat := 0x50000000000000000000000440000000000000200000000000000
def piece65 : Nat := 0x500000000000000000010c0440004000000000200000000000000
def piece66 : Nat := 0x500000000400066c0000000000000000000000000000000000000
def piece67 : Nat := 0x52000000000000000000000003040000000000210000000000000
def piece68 : Nat := 0x100000000000008001900000000000000000000000000000000000
def piece69 : Nat := 0x800000000000000000000208000040000000000030000000000000
def piece70 : Nat := 0x800000000000000000000208000040000000000230000000000000
def piece71 : Nat := 0x1000000000000000000000008440000420000000000000000000000
def piece72 : Nat := 0x1000000000000000000000008440040424000000000000000000000
def piece73 : Nat := 0x2008400003000000000000000880000000000000000000180000000
def piece74 : Nat := 0x2008400003000000000000000880000000000000100000180010000
def piece75 : Nat := 0x20084000030000000020000008800000000000000000001c0000000
def piece76 : Nat := 0x20084000030000000020000008800000000000001000001c0018000
def piece77 : Nat := 0x4200000000000c00000000000000000000000000000000000000000
def piece78 : Nat := 0x4201000000000c08000108000000000000000000000000000000000
def piece79 : Nat := 0x4201000000000c08001908000000000000000000000000000000000
def piece80 : Nat := 0x898000000000000000000000000000000000000000000000000000000
def piece81 : Nat := 0x20000400000000000000000000104000000000000000000000000000000
def piece82 : Nat := 0x20000c00000000000000000000104000040000000000030000000000000
def piece83 : Nat := 0x20000c0000000000000000000030c000040000000000030000000000000
def piece84 : Nat := 0x20104700000000000010000100000000000000000000000000000000000
def piece85 : Nat := 0x20104700000000000010000100000000000000000000020000000000000
def piece86 : Nat := 0x20104700000000000018000108000000000000000000000000000000000
def piece87 : Nat := 0x20104700000000000018000108000000000000000000020000000000000
def piece88 : Nat := 0x20106700400000000010000100000000000000000000000000000000000
def piece89 : Nat := 0x20106700400000000010000100000000000000000000020000000000000
def piece90 : Nat := 0x20106700400000000018000108000000000000000000000000000000000
def piece91 : Nat := 0x20106700400000000018000108000000000000000000020000000000000
def piece92 : Nat := 0x20106708400003000010000100000880000000000000000000180000000
def piece93 : Nat := 0x20106708400003000010000100000880000000000000120000180010000
def piece94 : Nat := 0x201067084000030000180021080008800000000000000000001c0000000
def piece95 : Nat := 0x24004602000000000000000000000000040000020000000000000000000
def piece96 : Nat := 0x24004602000000000000000000000000040000020000030000000000000
def piece97 : Nat := 0x24004602000000000000000008000000040000020000000000000000000
def piece98 : Nat := 0x24004602000000000000000008000000040000020000030000000000000
def piece99 : Nat := 0x24006602400000000000000000000000040000020000000000000000000
def piece100 : Nat := 0x24006602400000000000000000000000040000020000030000000000000
def piece101 : Nat := 0x24006602400000000000000008000000040000020000000000000000000
def piece102 : Nat := 0x24006602400000000000000008000000040000020000030000000000000
def piece103 : Nat := 0x2400660a400003000000000000000880040000020000000000180000000
def piece104 : Nat := 0x2400660a400003000000000000000880040000020000130000180010000
def piece105 : Nat := 0x2400660a4000030000000020080008800400000200000000001c0000000
def piece106 : Nat := 0x400000000000000000000000000003300000180000000000000000000000
def piece107 : Nat := 0x400000000000000000006600000003300000000000000000000000000000
def piece108 : Nat := 0x4000000000000000000066000000033000000000000000000000000c0000
def piece109 : Nat := 0x40800010000000004000e600100003304000000000000000000000000000
def piece110 : Nat := 0x40800010000000004000e6001000033040000000000000400000000c0000
def piece111 : Nat := 0x40800010000000004000e6021000033040000000000000402100400c8000
def piece112 : Nat := 0x828000100055008040018400100812104000000000000000000000000000
def piece113 : Nat := 0x828000100055008040018400104812104000000000000080000000000000
def piece114 : Nat := 0x828002100055409868018400100812104000000000000040000180050000
def piece115 : Nat := 0x8280021000554098680184001048121040000000000000c0000180050000
def piece116 : Nat := 0x80000000000000000000000000001cf0000004000000000000000000000000
def piece117 : Nat := 0x80000000000000000000000000001cf0000004000000000000210000000000
def piece118 : Nat := 0x80000000000050000000000000000c30000000000000000000000000000000
def piece119 : Nat := 0x80820000000050000000000000000c30000000000000000000000000000000
def piece120 : Nat := 0x100000060000000000000000000000000000000000000000000000000000000
def piece121 : Nat := 0x200400004000000000000000000000003300000180000000000000000000000
def piece122 : Nat := 0x880000000002000000000000000001cf0000044000000000290000000000000
def piece123 : Nat := 0x880000000002000000000000000001cf00000440000000002d0210000000000
def piece124 : Nat := 0x880000000002000000000000000001cf00000440000000003d02100000d8000
def piece125 : Nat := 0xa0000000400200000000000000000007030004b180020000290000000000000
def piece126 : Nat := 0xa0000000400200000000000000000007030404b180820000290000000000000
def piece127 : Nat := 0xa0000000600200000000000000000007038004b9d80200002d00101c0000000
def piece128 : Nat := 0xa0000000600200000000000000000007038404b9d88200002d00101c0000000
def piece129 : Nat := 0x20001000000500000000000000c0000000440000000000000000000000000000
def piece130 : Nat := 0x20001000000500000000000000c0000000440000000000000280000000000000
def piece131 : Nat := 0x20001000000500000000400000c0000000444000000000000000000000000000
def piece132 : Nat := 0x20001000000500000000400000c00000004440000000000002c0000000000000
def piece133 : Nat := 0x20001000000500000000400000c0001cf04440040000000003c02100000d8000
def piece134 : Nat := 0x20001000000500000000400066c20000037440000000000002c02100400c8000
def piece135 : Nat := 0x20003100000500000000000000c1800000440000000000000000000000000000
def piece136 : Nat := 0x20003100000500000000000000c1800000440000000000000280000000000000
def piece137 : Nat := 0x20003100000500000000000000c1800000444000000800000000000000000000
def piece138 : Nat := 0x20003100000500000000000000c1808000444000000800000280000000000000
def piece139 : Nat := 0x20003180001500000000400080c1900000444000000000000000000000000000
def piece140 : Nat := 0x20003180001500000000400080c19000004440000000000002c0000000000000
def piece141 : Nat := 0x20003180001500000000400080c1900000444000000800000000000000000000
def piece142 : Nat := 0x20003180001500000000400080c19080004440000008000002c0000000000000
def piece143 : Nat := 0x200071800015000000004000e6c1900003744000000000000000000000000000
def piece144 : Nat := 0x200071800015000000004000e6c19000037440000000000002c00000000c0000
def piece145 : Nat := 0x200071800015000000004000e6c39080037440000008000002c02100400c8000
def piece146 : Nat := 0x2045180000000000000000000000000208000000000000000000000000000000
def piece147 : Nat := 0x20459a0000000000000000000000000208000000000000000000000000000000
def piece148 : Nat := 0x20c59a0000000050000000000000000e38000000000000000000000000000000
def piece149 : Nat := 0x2405180000000000000000000001800000000000000000000000000000000000
def piece150 : Nat := 0x2605180004000000000000000001800000000000000000000000000000000000
def piece151 : Nat := 0x2605580004000000000000000001800003300000180000000000000000000000
def piece152 : Nat := 0x30081000000500000000000000c0000208440000000000000000000000000000
def piece153 : Nat := 0x30081000000500000000000000c0004208440000000000000080000000000000
def piece154 : Nat := 0x30081000000500000000400000c0000208444000000000000000000000000000
def piece155 : Nat := 0x30081000000500000000400000c00042084440000000000000a0000000000000
def piece156 : Nat := 0x38081000000520000000000000c0000208440040000000000290000000000000
def piece157 : Nat := 0x38081000000520000000000000c0004208440040000000000290000000000000
def piece158 : Nat := 0x38081000000520000000400000c00002084440400000000002d0000000000000
def piece159 : Nat := 0x38081000000520000000400000c00042084440400000000002f0000000000000
def piece160 : Nat := 0x38881000000520000000000000c0001ef8440044000000000290000000000000
def piece161 : Nat := 0x38881000000520000000400000c0001ef84440440000000002d0210000000000
def piece162 : Nat := 0x38881000000520000000400000c0005ef84440440000000003f02100000d8000
def piece163 : Nat := 0x4002040000000000000000000000000000000000000000000000000000000000
def piece164 : Nat := 0x4100043460000000000000000000000000000000000000000000000000000000
def piece165 : Nat := 0x4100043461000000000000000000000000000000000000000000000000000000
def piece166 : Nat := 0x4100043670000000000000000000000000000000000000000000000000000000
def piece167 : Nat := 0x4100043671000000000000000000000000000000000000000000000000000000
def piece168 : Nat := 0x4100043ce0000000000000000000000000000000000000000000000000000000
def piece169 : Nat := 0x4100043ce1000000000000000000000000000000000000000000000000000000
def piece170 : Nat := 0x4100043cf8000000000000000000000000000000000000000000000000000000
def piece171 : Nat := 0x4100043cf9000000000000000000000000000000000000000000000000000000
def piece172 : Nat := 0x4100043ef0000000000000000000000000000000000000000000000000000000
def piece173 : Nat := 0x4100043ef1000000000000000000000000000000000000000000000000000000
def piece174 : Nat := 0x4100043ef8000000000000000000000000000000000000000000000000000000
def piece175 : Nat := 0x4112043040000000000000000000000000000000000000000000000000000000
def piece176 : Nat := 0x41120430c1000000000000000000000000000000000000000000000000000000
def piece177 : Nat := 0x4112043240000000000000000000000000000000000000000000000000000000
def piece178 : Nat := 0x41120432c1000000000000000000000000000000000000000000000000000000
def piece179 : Nat := 0x4112043850000000000000000000000000000000000000000000000000000000
def piece180 : Nat := 0x41120438d1000000000000000000000000000000000000000000000000000000
def piece181 : Nat := 0x41120438d8000000000000000000000000000000000000000000000000000000
def piece182 : Nat := 0x41120438d9000000000000000000000000000000000000000000000000000000
def piece183 : Nat := 0x4112043a50000000000000000000000000000000000000000000000000000000
def piece184 : Nat := 0x4112043ad1000000000000000000000000000000000000000000000000000000
def piece185 : Nat := 0x4112043ad8000000000000000000000000000000000000000000000000000000
def piece186 : Nat := 0x756dafb671110000000040018040900008044000000000000000000000000000
def piece187 : Nat := 0x7f7f2d32c5012000000000000040800008040040000020000290000000000000
def piece188 : Nat := 0xd0000000000000000000000e00001c80000000000000000000000000000000000
def piece189 : Nat := 0x200000000000000000000028000000000000000000000000000000000000041da3
def piece190 : Nat := 0x2000000000000000000000280000000000008800008580000000400101c0041da3
def piece191 : Nat := 0x19800000000000000005408000000400000002100000000000000000000000000000
def piece192 : Nat := 0x19a00000000000000005408028000400000002100000000000000000000000040000
def piece193 : Nat := 0x8000080400000000000000000028000000000000000000000000000000000000000000000000
def piece194 : Nat := 0x300003608000000000000000000000000000000000000000000008180000000001f01c0000000
def piece195 : Nat := 0x30000360800000000000000000000000000000000000000000000818000000007ff01c0000000
def piece196 : Nat := 0x300003608001000000000000000000000130000000000000000008180000000401f01c0000000
def piece197 : Nat := 0x380003e0c00000000000000000028000000000000000000000000818000000007ff01c0000000
def piece198 : Nat := 0x2c28f4c0f30000000000000000000020001700000000000000010000008040c040000000000000
def piece199 : Nat := 0x2fa8f4feff0000000000000000002820001700000000000000010081808040c047ff01c0000000
def piece200 : Nat := 0x3c7fffc1f30000000000000000000060003f0000000000000001000000804cc04000ed9b0d0000
def piece201 : Nat := 0x2000000000000020346d3902010500000000280000c18042084440008088000000c02100000cbfff
def piece202 : Nat := 0x40000000000000000000000000000000000000000000000008000000404000000000000000000000
def piece203 : Nat := 0x40000000000000000000000001000000000000000000000008000000404000000000000000000000
def piece204 : Nat := 0x24040000000000000000000000000000000000000000000030c000000604000000000000000000000
def piece205 : Nat := 0x58080000000000000000000000000000000000000000000007000000b010000000000000000000000
def piece206 : Nat := 0x5a080000000000000000000000000000000000000000000007000000b818000000000010000000000
def piece207 : Nat := 0x2058080000000000000080000000000200000000000000000007000004b010020000290000000000000
def piece208 : Nat := 0x205a080000000000000080000000000200000000000000000007000004b8180200002d0010000000000
def piece209 : Nat := 0x940000000000000000000000000000500000000400076c0000000000000000000000000000000000000
def piece210 : Nat := 0x100000000000000000004010002000000000000000000000000000000000000000000000000000000000
def piece211 : Nat := 0x100000000000000000004010002001000000000000000000000000000000000000000000000000000000
def piece212 : Nat := 0x100040000000000000004010002001000000000000000000000008000000404000000000000000000000
def piece213 : Nat := 0x140000000000000000000112041040000000000000000000000000000000000000000000000000000000
def piece214 : Nat := 0x1400000000000000000001120410c1000000000000000000000000000000000000000000000000000000
def piece215 : Nat := 0x140000000000000000000112041240000000000000000000000000000000000000000000000000000000
def piece216 : Nat := 0x1400000000000000000001120412c1000000000000000000000000000000000000000000000000000000
def piece217 : Nat := 0x140000000000000000000112041850000000000000000000000000000000000000000000000000000000
def piece218 : Nat := 0x1400000000000000000001120418d1000000000000000000000000000000000000000000000000000000
def piece219 : Nat := 0x140000000000000000000112041a50000000000000000000000000000000000000000000000000000000
def piece220 : Nat := 0x140000000000000000000112041ad1000000000000000000000000000000000000000000000000000000
def piece221 : Nat := 0x140000000000000000001f7f3d12c5042000000000000080800008400040000020000290000000000000
def piece222 : Nat := 0x140000000000000000004010042000000000000000000000000000000000000000000000000000000000
def piece223 : Nat := 0x140000000000000000004010042001000000000000000000000000000000000000000000000000000000
def piece224 : Nat := 0x840000000000000000000000003c40000000000000000000000000000000000000000000000000000000
def piece225 : Nat := 0x840000000000000000000000003e40000000000000000000000000000000000000000000000000000000
def piece226 : Nat := 0x10001000000000000000000040000000000000000000000000000208000000000000000000000000000000
def piece227 : Nat := 0x10001000000000000000004042040000000000000000000000000208000000000000000000000000000000
def piece228 : Nat := 0x10001040000000000000000040000000000000000000000000000008000000404000000000000000000000
def piece229 : Nat := 0x10001040000000000000000040000001000000000000000000000008000000404000000000000000000000
def piece230 : Nat := 0x10141040000000000000004050042001000000000000000000000008000000404000000000000000000000
def piece231 : Nat := 0x10291000000000000000003068210000010000000000000040000008040000000000000000000000000000
def piece232 : Nat := 0x1029104000000000000020346d39081103848000002b000041804208cc80004050000000b1c600000c3fff
def piece233 : Nat := 0x10295000000000000000003068218000010000000040000040000008044000000000000000000000000000
def piece234 : Nat := 0x10295000000000000000003068218000010055028040004440000c3a144000000000000000000000000000
def piece235 : Nat := 0x102b1000000000000000003868210000012000000000000040000008040040000020000290000000000000
def piece236 : Nat := 0x102b158080000000000000386821000001200000000000004000007804004b010020000290000000000000
def piece237 : Nat := 0x102b50000000000000000038682180000120000000400000400000080440400000200002d0000000000000
def piece238 : Nat := 0x102b500000000000000000386821800001205542b868004440000c3a1440400000200002d0000180050000
def piece239 : Nat := 0x102b55a080000000000000386821800001200000004000004000007804404b8180200002d0010000000000
def piece240 : Nat := 0x103f100000000000000000093a3518d1000000000000000000000000400040000020000290000000000000
def piece241 : Nat := 0x103f1000000000000000007878252001012000000000000040000008040040000020000290000000000000
def piece242 : Nat := 0x100000000000000000000010000001640000000000000000000c80000000000000000000000000000000000
def piece243 : Nat := 0x1000000000000000000019800000008000100005408040018400100002104000000000000000000000000000
def piece244 : Nat := 0x1000000000000000000019a00000008000100005408068018400100002104000000000000040000000040000
def piece245 : Nat := 0x2000000000000000000000004010003000000000000000000000000000000000000000000000000000000000
def piece246 : Nat := 0x2000000000000000000000004010003001000000000000000000000000000000000000000000000000000000
def piece247 : Nat := 0x2000000000000000000000004010003800000000000000000000000000000000000000000000000000000000
def piece248 : Nat := 0x2000000000000000000000004010003801000000000000000000000000000000000000000000000000000000
def piece249 : Nat := 0x2000140000000000000000000110040040000000000000000000000000000000000000000000000000000000
def piece250 : Nat := 0x2000140000000000000000000110040041000000000000000000000000000000000000000000000000000000
def piece251 : Nat := 0x2000140000000000000000000110040240000000000000000000000000000000000000000000000000000000
def piece252 : Nat := 0x2000140000000000000000000110040241000000000000000000000000000000000000000000000000000000
def piece253 : Nat := 0x2000140000000000000000000110040850000000000000000000000000000000000000000000000000000000
def piece254 : Nat := 0x2000140000000000000000000110040851000000000000000000000000000000000000000000000000000000
def piece255 : Nat := 0x2000140000000000000000000110040a50000000000000000000000000000000000000000000000000000000
def piece256 : Nat := 0x2000140000000000000000000110040a51000000000000000000000000000000000000000000000000000000
def piece257 : Nat := 0x2040000000000000000000004010003800000000000000000000000000000000000000000000000000000000
def piece258 : Nat := 0x2040000000000000000000004010003801000000000000000000000000000000000000000000000000000000
def piece259 : Nat := 0x2100000000000000000000000100001440000000000000000000000000000000000000000000000000000000
def piece260 : Nat := 0x2100000000000000000000000100001640000000000000000000000000000000000000000000000000000000
def piece261 : Nat := 0x2100000000000000000000004100042420000000000000000000000000000000000000000000000000000000
def piece262 : Nat := 0x2100000000000000000000004100042421000000000000000000000000000000000000000000000000000000
def piece263 : Nat := 0x2100000000000000000000004100042630000000000000000000000000000000000000000000000000000000
def piece264 : Nat := 0x2100000000000000000000004100042631000000000000000000000000000000000000000000000000000000
def piece265 : Nat := 0x2100000000000000000000004100042ca0000000000000000000000000000000000000000000000000000000
def piece266 : Nat := 0x2100000000000000000000004100042ca1000000000000000000000000000000000000000000000000000000
def piece267 : Nat := 0x2100000000000000000000004100042eb0000000000000000000000000000000000000000000000000000000
def piece268 : Nat := 0x2100000000000000000000004100042eb1000000000000000000000000000000000000000000000000000000
def piece269 : Nat := 0x210000000000000000000000556dbfa631140000000040018080900008404000000000000000000000000000
def piece270 : Nat := 0x2100040000000000000000004100040400000000000000000000000000000000000000000000000000000000
def piece271 : Nat := 0x2100040000000000000000004100040401000000000000000000000000000000000000000000000000000000
def piece272 : Nat := 0x2100040000000000000000004100040600000000000000000000000000000000000000000000000000000000
def piece273 : Nat := 0x2100040000000000000000004100040601000000000000000000000000000000000000000000000000000000
def piece274 : Nat := 0x2100040000000000000000004100040c80000000000000000000000000000000000000000000000000000000
def piece275 : Nat := 0x2100040000000000000000004100040c81000000000000000000000000000000000000000000000000000000
def piece276 : Nat := 0x2100040000000000000000004100040e80000000000000000000000000000000000000000000000000000000
def piece277 : Nat := 0x2100040000000000000000004100040e81000000000000000000000000000000000000000000000000000000
def piece278 : Nat := 0x210040400000000000001b80418044b7646000054a8040e06602001cf330472f180800000000000040000000
def piece279 : Nat := 0x210056cda080000000001b80419246f7647020554a8040e1f602109cf330576f998da0000000210040000000
def piece280 : Nat := 0x2144168d8080000000005b804392467d44702455408000017600181df633366f212520000000000000000000
def piece281 : Nat := 0x3180168d8080000000001b8041924675647020555a8180617600101cf733367f392520000000000000000000
def piece282 : Nat := 0x3180168d8080000000001b8041924675647020555a8180617600101df733363f392500000000000000000000
def piece283 : Nat := 0x3180168d8080000000001b8041924675647020555a8380617600101cf733167f392520000000000000000000
def piece284 : Nat := 0x3180168d8080000000001b8041924675647020555a8380e07600001cf733167f392520000000000000000000
def piece285 : Nat := 0x3180168d8080000000001b8041924675647020555a8380e17600101df733367f392520000000000000000000
def piece286 : Nat := 0x318056cda080000000001b80419246f7647020555a81c0e1f602109cf733777fb9ada0000000210040000000
def piece287 : Nat := 0x318056cda080000000001b80419246f7647020555a81c0e1f602109df733773fb9ad80000000210040000000
def piece288 : Nat := 0x318056cda080000000001b80419246f7647020555a81c0e1f602109df733777fb9ada00000002100400033ef
def piece289 : Nat := 0x318056cda080000000001b80419246f7647020555a83c0e1f602109cf733577fb9ada0000000210040000000
def piece290 : Nat := 0x318056cda080000000001b80419246f7647020555a83c0e1f602109df733777fb9ada0000000210040000000
def piece291 : Nat := 0x318056cda080000000001b8075ff7ff7647520555a83c0e1f6c3909dff77777fb9ada0000000210040003fb7
def piece292 : Nat := 0x31903f9d8080000000001b8075ff7f756477a0555a8380e176c1901dffff367f392520000001860000003fb7
def piece293 : Nat := 0x31d4169d8080000000005b804bd2467de77024555abba86d760c1b1fff33367f3925200003900001800d0000
def piece294 : Nat := 0x31d41f9d8080000000005b816bd75e7de7f524555abba86d76cddb1fff33367f3925200003b00001800d0000
def piece295 : Nat := 0x31d456dda080000000005b804bd246ffe77025555abbe8edf60e1b9fff33777fb9ada00003d02101c0058000
def piece296 : Nat := 0xc000000000000000000000000400000000000000000000000001800000000000000000000000000000000000
def piece297 : Nat := 0xc000000000000000000000000500000060000000000000000001800000000000000000000000000000000000
def piece298 : Nat := 0xc000000000000000000000010400000000000000000000000000c80000000000000000000000000000000000
def piece299 : Nat := 0xc000000000000000000000010400000200000000000000000000c80000000000000000000000000000000000
def piece300 : Nat := 0xe100000000000000000000010500001640000000000000000000c80000000000000000000000000000000000
def piece301 : Nat := 0xf1c41f8d8080000000005b816f92777de7f524555ab9a8ed76cddb1df777367f3925200003b00001800d0000
def piece302 : Nat := 0x13180940d8080000000009b804190c67d647024055a8380e166001018f333065f194020000000000000000000
def piece303 : Nat := 0x131c4968d808000000000db804392c67d647024555a8380e17600181df733367f396520000000000000000000
def piece304 : Nat := 0x1f180968d8080000000009b804592c6ff767024555a83c0e1f603901cf7bbfeffbdf7600000002101c0000000
def piece305 : Nat := 0x1000000000000000000000000000000000000000000000000000000000c0000014000000000200000000000000
def piece306 : Nat := 0x1000000000000000000000000000000000000000000000000000000000c0000054004000000200000000000000
def piece307 : Nat := 0x1000000000000000000000000000000000000000000000000000000010c0000014000000000200000000000000
def piece308 : Nat := 0x1000000000000000000000000000000000010000000000000000000000c8440054424000000200000000000000
def piece309 : Nat := 0x1000000000000000000000000008000000000000000000000000000000f330002b180000000280000000000000
def piece310 : Nat := 0x1000000000000000000000000008000000000000000000000000000000f3b8002b9d80000002c00101c0000000
def piece311 : Nat := 0x1000000000000000000000002008000000000000000000280000000000f3b8002b9d80000002c00101c0041da3
def piece312 : Nat := 0x10210056cda080000000001ba0499246f7657020554a8068e1f60210dcf330576f998da00003f02100400d8000
def piece313 : Nat := 0x180000140d80800000000000004992467041600055028002006600005df733002f212000000380000000010000
def piece314 : Nat := 0x183180140d8080000000001ba049924675657020555281ab016600105df733007f3920200003b00000000d0000
def piece315 : Nat := 0x183180144da080000000001ba0499246f7657020555281eb01e60210ddf733407fb9a8200003f02100400d8000
def piece316 : Nat := 0x183180168d8080000000001ba049924675657020555a81ab617600105df733367f3925200003b00000000d0000
def piece317 : Nat := 0x183180168d8080000000001ba049924675657020555a83ab617600105df733167f3925200003b00000000d0000
def piece318 : Nat := 0x183180168d8080000000001ba049924675657020555a83abe07600005df733167f3925200003b00000000d0000
def piece319 : Nat := 0x183180168d8080000000001ba049924675657020555a83abe17600105df733167f3925200003b00000000d1def
def piece320 : Nat := 0x183180168d8080000000001ba049924675657020555a83abe17600105df733367f3925200003b00000000d0000
def piece321 : Nat := 0x183180168d8080000000001ba07dff7f75657520555a83abe176c0905fff77367f3925200003b00000000d3fb7
def piece322 : Nat := 0x1831801f8d8080000000001ba049924675657520555a83abe176c0105df733367f3925200003b00000000d0000
def piece323 : Nat := 0x18318056cda080000000001ba0499246f7657020555a81ebe1f60210ddf733777fb9ada00003f02100400d8000
def piece324 : Nat := 0x18318056cda080000000001ba0499246f7657020555a83ebe1f60210ddf733577fb9ada00003f02100400d8000
def piece325 : Nat := 0x18318056cda080000000001ba0499246f7657020555a83ebe1f60210ddf733777fb9ada00003f02100400d8000
def piece326 : Nat := 0x1831903f9d8080000000001ba079ba77756577a0555a83abe176e0d05fffff367f3925200003b18600000d0000
def piece327 : Nat := 0x1831d45fdda080000000005ba04bd246ffe77525555abbebedf6ce1bdfff33777fb9ada00003f02101c00d8000
def piece328 : Nat := 0x19f180968d8080000000009ba04d92c6ff777024d55a83ebe1f603905df7bbfeffbdf7600003f00101c00d8000
def piece329 : Nat := 0x400400000000000000000000000000000000010000000000000000000000440000000000000000000000000000
def piece330 : Nat := 0x400400000000000000000000000000000000050000000000000000000000440000000000000000000000000000
def piece331 : Nat := 0x400400000000000000000000000000000800010000000000000000000000440000000000000000000000000000
def piece332 : Nat := 0x402400000000000000000000004010003800010000000000000000000000440000000000000000000000000000
def piece333 : Nat := 0x40358056cda080000000001b80419246f7647520555a83c0e1f602109df777777fb9ada0000000210040000000
def piece334 : Nat := 0x4035901f9dc080000000001b8071db77756477a0555ab380e176c1901fffff367f7b652000000186cd80007fff
def piece335 : Nat := 0x40cc00000000000000000000003428210000010000000000000040800000040000000000000000000000000000
def piece336 : Nat := 0x40cc0000002000000000000001346d390a800385000030000c80c1c8820804410080888000000021ec00003fff
def piece337 : Nat := 0x40dc00000000000000000000003428218000110000000040018040900000044000000000000000000000000000
def piece338 : Nat := 0x40dc00000000000000000019803428218000110005408040018440900002144000000000000000000000000000
def piece339 : Nat := 0x40f5801f8d8080000000001b81759a7f756477a0555ab380e176e1d81fffff367f39252000000186cd80007fff
def piece340 : Nat := 0x40fd00000000000000000000003528219640110000000040018040900000044000000000000000000000000000
def piece341 : Nat := 0x40fd0000000000000000000000512815aeb0000000000040018080100000004000000000000000000000000000
def piece342 : Nat := 0x40fd80168d8080000000001b8075ff7f756477a0555ab380e176c0901fff77367f39252000000000cc00003fb7
def piece343 : Nat := 0x40fd8056cda080000000001b8071ba77f76477a0555ab3c0e1f6c3909dff77777ffbada000000021cc40000000
def piece344 : Nat := 0x413590969dc080000000009b8071dad6ff767534555a83c0e1f6c2109fffffdefffdf7600000002101c0000000
def piece345 : Nat := 0x41f580968dc080000000009b806597deff767534555a83c0e1f603909efffffefffdf7600000002101c0000000
def piece346 : Nat := 0x500400000000000000000000000000000000010000000000000000000000440000000000000200000000000000
def piece347 : Nat := 0x500400000000000000000000000000000000050000000000000000000000440000000000000200000000000000
def piece348 : Nat := 0x5004000000000000000000000000000000000500000000000000000010c0440014000000000200000000000000
def piece349 : Nat := 0x500400000000000000000000000000000800010000000000000000000000440000000000000200000000000000
def piece350 : Nat := 0x502400000000000000000000004010003801010000000000000000000000440000000000000200000000000000
def piece351 : Nat := 0x50cc00000000000000000000003c28210000010000000000000040800000040000000000000280000000000000
def piece352 : Nat := 0x50cc00000000000000000000003c282100000100000000000000408000f334002b180000000280000000000000
def piece353 : Nat := 0x50dc00000000000000000000003c282180001100000000400180409000000440000000000002c0000000000000
def piece354 : Nat := 0x50dc00000000000000000000003c282180001100000000400180409000f3bc402b9d80000002c00101c0000000
def piece355 : Nat := 0x50dc00000000000000000019a03c282180001100054080680184409000021440000000000002c0000000040000
def piece356 : Nat := 0x59f580d6cda080000000009ba04d92c6ff777524d55a83ebe1f60390ddf7ffffffbdffe00003f02101c00d8000
def piece357 : Nat := 0x200000000000000300003648000000000000000000002004170000000000000000008180000000401f01c0000000
def piece358 : Nat := 0x200000000000000300003648001000000000000000002004170000000000000000008180000000401f01c0000000
def piece359 : Nat := 0x4700000000000000800008040000000000800000000a9143c0018000100000034000000000000000000000000000
def piece360 : Nat := 0x6700000000000000800008440000000000800000000ab147d7018000100000034000000000000040000000000000
def piece361 : Nat := 0x20570000000000000000000000044000000080000000009043c0018000100000034000000000000000000000000000
def piece362 : Nat := 0x20570000000000000000000000045000000080000000009043d3018000100000034000000000000040000000000000
def piece363 : Nat := 0x205700f100d44da080800008041fc06595deff7470305fdbc3c0e1ff0f909cf3bb4fff9dca2000000fffffc0003fff
def piece364 : Nat := 0x205700f100d44da08380003e0c1fc06597deff7670347fdbc3c0e1ff0f909cf3bb4fff9dca2000000e3fffc0007fff
def piece365 : Nat := 0x205741fd80d6cde08380003e0c9fc075ffffff7675347fdbc3c0e1ffcf909cffffffffffffe000000e3f13c0000000
def piece366 : Nat := 0x61570000000000000000000000044000000080000000009043c0018000100000034000000000000000000000000000
def piece367 : Nat := 0x61570000000000000000000000045000000080000000009043d3018000100000034000000000000040000000000000
def piece368 : Nat := 0x10400004000000000000000000000001008080210000000000000000020080000000000000000000000000000000000
def piece369 : Nat := 0x10400004000000000000000000000001208080310000000000000010020080000000000000000000000000000000000
def piece370 : Nat := 0x10400004000000000000000000000001808080210000000000000000020084000000000000000000000000000000000
def piece371 : Nat := 0x10400004000000000000000000000001a08080310000000000000010020084000000000000000000000000000000000
def piece372 : Nat := 0x104000061000000000000000000000051080c2630000000000000000020080000000000000000000000000000000000
def piece373 : Nat := 0x104000061000000000000000000000053080c2fb0000000000000010020080000000000000000000000000000000000
def piece374 : Nat := 0x104000061000000000000000000000059080c2631000000000000000020084000000000000000000000000000000000
def piece375 : Nat := 0x104000061045fcda080000000001b817fff7fffe77525554ab868edf6e3d89efb74576f998da00002d02101c00d8000
def piece376 : Nat := 0x1040000f1903f9d8080000000001b8175fa7f756473a0555a8380e17660d81dffbf367f392520000000c60000007fef
def piece377 : Nat := 0x2004700000000000000800008040000000000800000000a9143c0018000100000034000000000000000000000000000
def piece378 : Nat := 0x20047100000004000008000080400100880c2800010007f93c3d001e600107cf33340140000000002ee390000000000
def piece379 : Nat := 0x2006700000000000000800008440000000000800000000ab147d7018000100000034000000000000040000000000000
def piece380 : Nat := 0x200670000000000000380003e4c0010000000800000000ab147d70180001000000340008180000000401f01c0000000
def piece381 : Nat := 0x2205710f100144da08380003e0c1ff06d97defe7110007fd3c3fb01e603907cf3bb407f9dc8200003fe3f01c00dffff
def piece382 : Nat := 0x2205710f100d6c5a08380003e0c1ff06d97debf7570307fdbc3fbe1ff0f90fcf3bb5fff9dcfe00003fe3fffc00fffff
def piece383 : Nat := 0x22057593580144de08380003e0c1ff07dffffff7575247fd3c3fb01e6c390fcffffc07ffff8200003fe3f01c00d8000
def piece384 : Nat := 0xc9a88060000000000000000000000000000000200000000000000000000000000000000000000000000000000000000
def piece385 : Nat := 0xcdb88060000000000000000000000000000000200000000000000000000000000000000000000000000000000000000
def piece386 : Nat := 0xcfbdf0600000000000000000000044000000082000000009043c0018000100000034000000000000000000000000000
def piece387 : Nat := 0xd9e8846c4000000200300003608044134081802100510028540401180f1fb8000cc4080858000000007ff01c0007fef
def piece388 : Nat := 0xd9e8846f500d44da083000036081fc17598deff7475307fdfc3c0f1e6f3fb9efbff4fef9dca20000007ff01c0007fef
def piece389 : Nat := 0xe9a88060000000000000000000000000000000200000000000000000000000000000000000000000000000000000000
def piece390 : Nat := 0xedb88060000000000000000000000000000000200000000000000000000000000000000000000000000000000000000
def piece391 : Nat := 0xf9ecf56f5103d5de08380003e0c1ff17dfffffe7115005fd3c3fb01e6e1d8dcfbff407fdfc8200003f7ff01c00fffef
def piece392 : Nat := 0xf9ecf56f510ffd5e08380003e0c1ff17dffffbf7777b45fdff3fbf1fffffbfcfbff5fffdfcfe00003f7ffffc00fffef
def piece393 : Nat := 0xf9ecf56f53bfd704000800008041ff17dfdffbffd77b07fdff3f8f1e6f3fbfefbff7fd4c5ca000003fe396dc00dbfff
def piece394 : Nat := 0xfbedf56f53bfd70600380003e0c1ff17dfdffbef917805fd3f3fb01ffefd85efbff4914ddca800003ffffffc00fffff
def piece395 : Nat := 0xfbedf5ff5bbfd70600380003e0f9ff17dffffffff77fcdfdbf3fbe1efefd8dfffffffd4e7fa800003ffffdfc00fffff
def piece396 : Nat := 0x40000040fd903f9dc080000000031b8175ff7f756677e8555ab3806176e1d81fffff367f7b6520000001c6ed80007fff
def piece397 : Nat := 0x40000040fd903f9dc080000000031b8175ff7f756677e8555ab380e176e1d81effff367f7b6520000001c6ed80007fff
def piece398 : Nat := 0x40000050ed3b7d7de080000000001ba07dff7ffffd67a0554ab068e076c380defbfc777fdbc8200003f0216dc00dbfb7
def piece399 : Nat := 0x400000feef103d5da080000000001ba17dff7ffffd77805542b36a01f6e3d8dfffff403fb9a8000003e0e701c00dbfb7
def piece400 : Nat := 0x400000feef3b7ffde080000000031ba17dfb7fffff77e8554ab06be1f6e3d8defbfc576fdbcda00003f1e7cdc00dffef
def piece401 : Nat := 0x400000feffbb7d7de080000000031ba17dfb7fffff77e85552b1eb01e6e3d8dfffff417ffbe8a00003f1a7edc00dffef
def piece402 : Nat := 0x41040040ed3f6b7060000000000000017fed3dbfff77a5554ab8686df6e3d88e3adc4740c2c8a00002d021edc00dffff
def piece403 : Nat := 0x41040040fd907fdda080000000001b8175fa7ff76477a0555ab3c0e1f6e3d89effff777ffbada0000000e7cdc0007fef
def piece404 : Nat := 0x41040050cc3b697060000000000000213c6d398a990780000030680080e3c8c208cc4100c2c8800003f021cdc00dffff
def piece405 : Nat := 0x41040058fd903f9d8080000000001ba17dff7f756577a0555ab3abe176e1d85dffff367f3925200003b0c601800d7bef
def piece406 : Nat := 0x41040058fd907fdda080000000001ba17dba7ff76573a0555ab3ebe1f6e3d8dfffff577fb9ada00003f021edc00dfda3
def piece407 : Nat := 0x410400e6ff803f8d8080000000031b8175ba7f757e73e8555ab380e176e1d81fffff367f7b2520000000000180007fef
def piece408 : Nat := 0x410400fece103d1d80800000000000017dff7f7cf973805502b302006660c85dffbf002f392000000380c601800d01ef
def piece409 : Nat := 0x410400feff903d1d8080000000001ba17dff7f7cf977805552b3ab0076e1c85dffff002f392000000381c601800d3fb7
def piece410 : Nat := 0x410400feff903f9dc080000000001ba17dff7f757d77a0555ab3ab6176e1d85fffff167f7b65200003b1c6cd800d7fff
def piece411 : Nat := 0x410400feffbb3d3dc080000000031ba17dfb7f7dff77e85552b3ab0176e1d85fffff007f7b60200003b186ed800d7fff
def piece412 : Nat := 0x4dbedf46fd10fd5de08380003e0c1fc175ffffff7675345fdfc3c0f1f6f3fb9cfbff4fffdfca60000007ff01c0007fef
def piece413 : Nat := 0xe00000e0ce5ba912404000000000200d246d19089a0dce00003000ed00c1db030ccc80c0605060000001c6ed80003fff
def piece414 : Nat := 0xeddfa8e6ff5bfd52604380003e4c00017ffdffbfff7fff7fffffffffffffff8f3fffcfc0fdcae00003d7ffffc00fffef
def piece415 : Nat := 0x100615700108040400000800008041fce8280c2810430137dd0c3c0f3ff0e3f9cf233481400020000000fff13c0000000
def piece416 : Nat := 0x11dffff06f180d6cb20c380003e4c1fcfffdfdefff6f0377ffbffffffff6fff9effbb7fffbdcfe00002ffffffc00d7fff
def piece417 : Nat := 0x1edffdfe7ffdbfd52604080000804bfcffffdffbfffffff7fffffffffffffff9fffffffd4e5dae00003ffffffc00dbfff
def piece418 : Nat := 0x1edffffe7ffdbff5fe0c380003e4fffcd7fffffffffffff7fffffffffffffff9fffffffffe7fae00003f7ffffc00fffff
def piece419 : Nat := 0x1fdffffe7ffdbffdb60c380003e4c1fcd7ffffffffefbb77dfcffffffffffff9fffffffffffffe00003ffffffc00fffff
def piece420 : Nat := 0x30000000000000001000000000000000000001210081000000000000000000000000000000024000000000000000000000
def piece421 : Nat := 0x30000000000000001000000000000000000001218081000000000000000000000000000000024800000000000000000000
def piece422 : Nat := 0x30000000000000001000000000000000000001a14081000000000000000000000000000000024020000000000000000000
def piece423 : Nat := 0x30000000000000001000000000000000000001a1c081000000000000000000000000000000024820000000000000000000
def piece424 : Nat := 0x300000000000001410000000000000000001132510c1000000000000000000000000000000024000000000000000000000
def piece425 : Nat := 0x300000000000001410000000000000000001132592c1000000000000000000000000000000024800000000000000000000
def piece426 : Nat := 0x30000000000000141000000000000000000113a558d1000000000000000000000000000000024020000000000000000000
def piece427 : Nat := 0x3000000040fd90169dc080000000001b8075fb77756473a0555ab380e17640901dff37367f7b6520000000006c00007fef
def piece428 : Nat := 0x30000000593580141dc080000000001ba07dffffff777524d55281eb01e6c1905fffffc07ffff0200003f02101c00d8000
def piece429 : Nat := 0x30400000403dbb3fbdc080000000031b8071fb7775ee73e8555ab380e176e1d01fffff367f7b6520000000000180007fef
def piece430 : Nat := 0x3040000040ed3b69704000000000001b8075ff7dbffc63a0554ab040e06642801cfbbc772f5a4800000000216dc00001ef
def piece431 : Nat := 0x3040000040ed3b7ffde080000000001b8075ff7dbffc67a0554ab040e066c2801efbfc773fdbcd8000000021edc0003fb7
def piece432 : Nat := 0x3040000040fd907fdde080000000001b8075ff7ff76477a0555ab3c0e1f6c2909fffff777ffbeda0000000216dc0007def
def piece433 : Nat := 0x3040000040fdbb7ffde080000000001b8175ff7ff7ec77a0555ab1c0e1f6e3d89effff777ffbeda0000001a7edc0007fff
def piece434 : Nat := 0x3040000058fd903f9dc080000000001ba07dfb77756577a0555ab3ab6176e1d05fffff367f7b65200003b1866d800d7fef
def piece435 : Nat := 0x3040000058fd907fdde080000000001ba079fb77f76573a0555ab1ebe1f6c390dfffff777ffbeda00003f1e701c00dfba5
def piece436 : Nat := 0x30400000e6ef3b7ffde080000000031b8175fb7ffffe77e8554ab040e1f6e3d89efbfc777fdbcda0000001e7cdc0007fff
def piece437 : Nat := 0x30400000fece10295060000000000000213c6d398a9907800000306b0080e3c8c208cc4000c2c8000003f1a701c00dffff
def piece438 : Nat := 0x30400000ffde103d1040000000000000217d7ffffadb77a48000306b0180e1d852ffffc07ffff0200003f1e701c00dffff
def piece439 : Nat := 0x30410400407d903f9dc080000000001b8075fb7f756473a0555ab380e17660d81fffff367f7b6520000001c60180007fef
def piece440 : Nat := 0x3041040040cc3b69706000000000000001346d398a980780000030400080e3c88008cc4100c2c88000000021cdc0007fff
def piece441 : Nat := 0x3041040040fcbb7ffde080000000001b8175ff7fffdc77a05552b3c0c1f6e3d89fffff777ffbeda000000021edc0007fff
def piece442 : Nat := 0x3041040040fd803f9d8080000000001b8175fb7f756473a0555ab380e176e1d81dffbf367f7b652000000000ed80007fef
def piece443 : Nat := 0x30410400e6ce3b29304000000000030001346d39089a07c8000030000000e1c80208cc000042400000000186cd80007fff
def piece444 : Nat := 0x30410400e6ce3b7ffde080000000031b8175ff7ffade67e85542b04000f6e3c89efbfc577fdbcda0000001e7edc0007fff
def piece445 : Nat := 0x30410400e6ef3b6d7de080000000031b8175ed7f8f9e77c85542b04001e6e3d89efbfc413fdbc880000001e7edc0007fff
def piece446 : Nat := 0x30410400e6ef3b7ffde080000000031b8175ff7fdfde77e85542b04001f6e3d88effff576ffbeda0000001e7edc0007fff
def piece447 : Nat := 0x30410400e6febb3fbdc080000000031b8175ff7f79de77e8555ab1806176e1d81fffff367f7b6520000001c6ed80007fff
def piece448 : Nat := 0x30410400e6febb7ffde080000000031b8175ff7ffbde77e85552b1c0c1f6e3d89fffff777ffbeda0000001a7edc0007fff
def piece449 : Nat := 0x30410400e6ffbb2fbdc080000000031b8175ed7f7dfe77e8555ab380e176e1d81effff167f7b6520000001c6ed80007fff
def piece450 : Nat := 0x30410400e6ffbb7ffde080000000031b8175fb7ffffe73e8555ab3c0e1f6e3d89effff777ffbeda0000000e701c0007fef
def piece451 : Nat := 0x30410400e6ffbb7ffde080000000031b8175ff7ffffe77e8555ab1c061f6e3d89fffff577ffbeda0000001a7edc0007fff
def piece452 : Nat := 0x30410400e6ffbb7ffde080000000031b8175ff7ffffe77e8555ab3c0e1f6e3d89fffff577ffbeda0000001e7edc0007fef
def piece453 : Nat := 0x30410400fece10291040000000000000213c6d39089907800000302b0000e0c84208cc00004240000003b18601800d7fff
def piece454 : Nat := 0x30410400feee3b3d3dc080000000031ba13dfd7f48df67e85542b02b0076e1c85efbfc006f5b40200003b1c6ed800d7fff
def piece455 : Nat := 0x30410400feff902f9dc080000000001ba17dfd7f7dfd77a0555ab3abe176e1d85fffff367f5b45200003b1c601800d7fff
def piece456 : Nat := 0x30410400feffbb293dc080000000031ba17ded7f3dff77c85552b1ab0176e1d85efbff003f5b40000003b1c6ed800d7fff
def piece457 : Nat := 0x30410400feffbb2fbdc080000000031ba17ded7f7dff77e8555ab3abe176e1d85fffff167f5b45200003b1c6cd800d7fff
def piece458 : Nat := 0x30410400feffbb3d3dc080000000031ba17dfd7f6dff77e8555ab1ab6146e1d85efbff067f5b40200003b1c6ed800d7fff
def piece459 : Nat := 0x30410400feffbb3fbdc080000000031ba17dfb7f7dff73e8555ab3ab6176e1d85fffff367f7b65200003b0006d800d7fef
def piece460 : Nat := 0x30410400feffbb3fbdc080000000031ba17dff7f7dff77e8555ab1abe176e1d85effff167f7b65200003b1c6cd800d7fff
def piece461 : Nat := 0x30410400feffbb3fbdc080000000031ba17dff7f7dff77e8555ab1abe176e1d85fffff367f7b65200003b1c6ed800d7fef
def piece462 : Nat := 0x304dbedfe7de3bf970600380003e0f9fc175fdfbeafa17fc7fdff3c0f1fffffb9efbffcfd4dfdae000000fffffc0007fff
def piece463 : Nat := 0xe8c000000182150161d9480000b00001ba06bd75e7dc5f0205542b82a01760c1a5fff333e7f39273f8403b1c6edbb6d3fff
def piece464 : Nat := 0xe8c000000182150161d9490570b01001ba06bd75e7de7f0245542b82a01760c1a5fff333e7f39273f8c03b1c645bb6d7fff
def piece465 : Nat := 0xe8c0000001831d43f9d9490570b01005ba17fff7f7de7f524555abbab6d76ecdb5fff773e7f39273f8c03b00045bb6d0000
def piece466 : Nat := 0x1a0c00000010000000400100000b000000000a80408004002000000040007600009cf330766f180d35cc06d000003b0c0000
def piece467 : Nat := 0x1e8c0000001021045fcdb590570b01001ba17fff7fffe57524554ab8686df6e2d8defb74776f998db5cc07f02145fb0d8000
def piece468 : Nat := 0x1e8c000000102110165db590570b01001ba06bd75cbfe500205542b86801f60218defb30776f998db5cc07d02145fb0dffff
def piece469 : Nat := 0x1e8c0000001831d0165db590570b010019a06bd75efee5f0205552b9eb01f60e1bdfff337f7fb9afbfcc07f1e745fb7dffff
def piece470 : Nat := 0x12e8c100000180000028f9ec0000b000000000a80c24004c8208000000000760c0019f7303edf39476ebc2bb000edbb6d0000
def piece471 : Nat := 0x400000000200000000000213f7ff4f7fb00300000000002028000603c3f00090e00000088090085828a42c147ffffdfffffef
def piece472 : Nat := 0x53e8df26177f9dedfebdfffffffffffffffffbeedfbcb9ffffffff3ffffffffcffffffffffffffddffffeefffffffffffffff
def piece473 : Nat := 0x53e8dfffffffededfebdfffffffffffff1fffbfedfbcbfff7b6ffffffffffffffffffffff7feffdcff5fec7f7ffffdb0fffef
def piece474 : Nat := 0x1ac1720000000000300930541057000100002020413100818500004038280000c00202084400c0424075b112b000ed9b0d7fef
def piece475 : Nat := 0x1ac1720000001821701f3dd490570001001ba06bd3777dc5f5205542b82a0166cd9a5fff7736ef7b6575bd13b000ed9b0d7fef
def piece476 : Nat := 0x1acffe40000058ed703f3dd490570b01001ba17fff7f7de7f5245542b82a0176ecdb5fff7736ff7b6575b513b000ed9b0d7fef
def piece477 : Nat := 0x1acffe410400fecf7f2b3dd490570b010340217eef7d1ddf97ec5040382b0d76eddb5fffff3eff7b677fbd13b1c6edbb6d7fff
def piece478 : Nat := 0x1adb7e00000050ed301f7df590570b01001ba17fff7dbfe505205542b86801f6e2d8defb74776fdbcdb5c402f021eddb1dffef
def piece479 : Nat := 0x1adb7e00000058fdf01f7df590570b010019a17fff7ffee7f7a45552b9eb01f6eedbdfffff7ffffbeffff517f1e7eddb7dffef
def piece480 : Nat := 0x1adb7e000000feef701f7df580000b000000017fff7ffeddf7a000403b6a00f6cfdadfffff76effbed75fd17f0e701fb0dbfff
def piece481 : Nat := 0x1adffe000000feef701f7df590570b010000217fff7dbedd07a05040386b00f6cfc8defbfc7f7fdbcfbfc403d1e7edfb7dffff
def piece482 : Nat := 0x1adffe000000feef745ffdf590570b010340217fff7ffffff7ed00483b6becf6efdadfffff7f6ffbefbfc403f1a7edfb7dffff
def piece483 : Nat := 0x1beffef00000f8ef7fbfbfdec0000b0000602d7ffffffedffffe80403b6bedf6cfdbdffffffffffff7fffffbf1e7edfb6dbfff
def piece484 : Nat := 0x1fe172e00000f8ef7bbf304010570b4100002d7ffffffedfffeed040386be980cfdb5ffffffffffff7fffffbf1e7eddb7dffef
def piece485 : Nat := 0x1feffef00000f8ff7fbfbfd4d0570b4103fbad7ffffffffffffe854abb6bedf6efdbdffffffffffff7fffffbf1e7eddb7dffff
def piece486 : Nat := 0x1fefff1000001831f016bfded0570b410012ac6fd7fffdf7f834d552bbeb61f60d9bdfffbffffffff7fffeebf1e7edfb6d7fff
def piece487 : Nat := 0x1feffff00000f8ffffbfbfd4d0570b410012ad7ffffffdfffbb6d55abbebedf6efdbdfffffffdffff7eefffbf1e7edfb7dffff
def piece488 : Nat := 0x1ffb7eefdfeffede7beb70613fffffffff00317fefffcbff17a07ff3ffff01ffefd8defbff7f7fdfcfbfcec3ffffffffffffff
def piece489 : Nat := 0x1ffb7fffdfeffedffffbf2617fffffffff1ffffffdfbffffffffffffffffffffffffef3fffffc0ffcfffcec3f7ffffffffffef
def piece490 : Nat := 0x1ffb7fffdfefffdffbfbffffffffffffff003d7effffffdffffffaf17fffe989efdbdfffffffffffffffffffffffffdfffffef
def piece491 : Nat := 0x1ffffff26177f9defbebffffffffffffff1ffffeefffcb9fffb57ff3fffff1e6cffbfffffffffffffffffffff7ffeddb7dffef
def piece492 : Nat := 0x1ffffffffffffffffffff27f7fffffffffe47ffffffffffffffffff7ffffffffffffffffffffffffdffffffff7ffffdfffffff
def piece493 : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def piece494 : Nat := 0x200000000000af33bbbd304000000000039ba0757fbfffff77ecd55ab3ebe1e6e3d05fffffce44e5f2000003f1e76dc00dbfff
def piece495 : Nat := 0x200000000000e6ef6f56ada0800000000340017f7f3f7fff77ed00483868ece6cfd89fffff776ffbada00003d0e7edc00dbfff
def piece496 : Nat := 0x2000000104000071ff7ffda080000000005b817ffa7ffffff525555abbe8edf6efdb9fff37777fb9ada00003f02101c00d8000
def piece497 : Nat := 0x20000001040000e12f56eda080000000001b817fdf5efffc7024554ab8686df6e3d89efb30576f998da00002d02101c0050000
def piece498 : Nat := 0x20000001040000f1ff3fbd8080000000005b817ffa7f7dfff524555abba86d76eddb1fff37367f3925200003b00001800d0000
def piece499 : Nat := 0x200000010400a6e37f16bd8080000000035b817fdf5e7dfe706c554ab8286d76edd81fff33367f392520000390000180050000
def piece500 : Nat := 0x200000010400e6ef6f16ad8080000000035b817fba7f7dde73ec5540b000c176edd81df737366f392520000390006d800d0000
def piece501 : Nat := 0x20000040000050ed103d5da080000000001ba07d7f3dbef907805542b0680066e3c05efbfc402fdb88000003c02101c00dbfff
def piece502 : Nat := 0x20000041040050ed103d5da080000000001ba17dff7db66105005542806800f6e1c8dcfb74402f9988000003c02100000dbfb7
def piece503 : Nat := 0x200000410400e6ce7f29300000000000034001366d39099f87cc004038280d00e1db0208cc00404200200002b1c6cd800d7fff
def piece504 : Nat := 0x200000410400e6ce7f2b3000000000000340013eed39099f87ec504038280d00e1db0e38cc00404200200002b1c6ed800d7fff
def piece505 : Nat := 0x200000410400e6ce7f697020000000000340013eed398b9f87ed504038680d80efdb8e38cc4140c288a00003f1e7edc00dffff
def piece506 : Nat := 0x200000410400feff803f8d8080000000001ba17dba7f757d7120555a83abe17660d85df737367f3925200003b00000000d0000
def piece507 : Nat := 0x200000410400feff807fcda080000000001ba17dba6ff77d7120555a83ebe1f662d8ddf737777fb9ada00003f02100400d8000
def piece508 : Nat := 0x200000410400ffff903f9dc080000000001ba07dffffffff77b4d55ab1eb61f6e198dfffffd6df7975600003b186ed800d3fff
def piece509 : Nat := 0x2000004e9acfffffbbfffde080800008041ff17dffffffff77b4ffdff3fbf1f6f3fbffffffdffffdffe00003ffbfcdc00dbfb7
def piece510 : Nat := 0x200000e00000e7ffffbfbfc0c000000003fb8d7d7f3ffffffffe055abbe8ede6cfdb9ffffffeefe5f7600003f1e7edc00dbfff
def piece511 : Nat := 0x200001110400e777ff96bf80c000000003fb8d7fdfdefffffd7e555abbe8edf6efdb9fff77fedf3977600003f1e7edc00d0000
def piece512 : Nat := 0x200001b10400a1f3dfbf9f80c000000000fb8d7ffffffffffbfe555abbe8edf66fdb9ffffffeffbdf7600003f1e7edc00d8000
def piece513 : Nat := 0x200030000000a733bbbd3dc080000000039b8071f9f7fdfe73ec555a83c0e1e642101fffff4e5f5b4220000000e701c0000000
def piece514 : Nat := 0x200030000000a7f3bb943dc080000000039b8065d7fffdfe706c555a83c0e1f603901effffce7ffff2200000000101c0000000
def piece515 : Nat := 0x200030000000bf3390141dc080000000001ba06dd7fffdfd7024555281eb01e601905effffc07ffff0200003f00101c00d0000
def piece516 : Nat := 0x200030000000e7ff90969dc080000000009b8075fbf7fffe7534555a83c0e1f643909efffffefffff7600000002101c0000000
def piece517 : Nat := 0x200030000000ffff80969dc080000000009ba07dfbf7ffff7534d55a83ebe1f64390dffffffefffff7600003f02101c00d8000
def piece518 : Nat := 0x200030002057e73790fd5de080800008049fc071fbf7fffc77b45fdbc3c0e1ffce109fffff7fffdfca2000000fff13c0000000
def piece519 : Nat := 0x20003001040000f1ff16bdc080000000005b817fdf7f7dfff524555abba8ed76eddb1fff77367f7b65200003b00001800d7fef
def piece520 : Nat := 0x200030010400a7f390969dc080000000009b8175dffffffe7534555a83c0e1f6e3d89ffffffefffff7600000002101c0007fef
def piece521 : Nat := 0x2000300cbadf47fd90d6dde08380003e0c9fc071fbf7fffe75345fdbc3c0e1ffcf909cffffffffffffe000000fff13c0000000
def piece522 : Nat := 0x2000300dbedf46dc1029506003000036081fc1356dfbcafa179407dff3c0f1e6f3fb820bff4fc0dfcae0000007ffedc0007fef
def piece523 : Nat := 0x2000300dbedf46fd10bd5de08380003e0c1fc175fdfffefa17947fd3f3c001ffefd89efbff49ffdfcae000000fffffc0007fff
def piece524 : Nat := 0x2000300ebadf5ffd80d6dde08380003e0c9ff079fbf7ffff7534ffdbc3fbe1ffcf90ffffffffffffffe00003fe3f13c00f8000
def piece525 : Nat := 0x2000300ebadf5ffdabdffda08380003e0c9ff07dffffffff77b4ffdff3fbf1ffdfb3fcffffffffffffe00003fe3fffc00f8000
def piece526 : Nat := 0x200030400000403dbb7ffde080000000001b8071fb77f7ec7120555a83c0e1f642109dff37777ffbeda0000000210040000000
def piece527 : Nat := 0x20003040000040fdbf7ffda080000000001b817fff7ffffff7a55558b1c0edf6c3db9effff577fbbeda00002b1e7cdc0003fff
def piece528 : Nat := 0x20003040000050ed103d5de080000000001ba07dff7db6610500554280680066c2805efb74403fdbc8000002f02100400cbfb7
def piece529 : Nat := 0x200030400000583dbb7ffde080000000001ba079fb67f7ed7120555a83ebe1f64210ddff37777ffbeda00003f02100400d8000
def piece530 : Nat := 0x200030400000e7ce3ba9304000000000038000346dbb4a9a07dc000030400180e1d08208ccc0c0c7d060000001a7edc0007fff
def piece531 : Nat := 0x200030400000e7de3ba9304000000000038000346dfbca9a17dc000030400180e1d0820bfcc0c0dfd060000001e7edc0007fff
def piece532 : Nat := 0x200030400000ffce3ba93040000000000380203c6dfbca9b17dc8000306b0180e3d0c20bfcc8c0dfd2600003f1e7edc00dffff
def piece533 : Nat := 0x20003041040040cc3f697020000000000000013eed398b9f07a5504038680d80e3d88e38cc414082c8a00002d021edc00dffff
def piece534 : Nat := 0x20003041040040cd3f6b7060000000000000017eef3d9fdf97a5504038680df6e3db8e38cc4140c2c8a00002f1e7edc00dffff
def piece535 : Nat := 0x20003041040040ed3b7ffde080000000001b8175ff7ff7ec77a0054ab04061c4e1d89cfb74576fdbcda000000021ec00007fff
def piece536 : Nat := 0x20003041040040fdbf2f3040000000000000017fef3f3dfff7a450583ba86d00e1db0e38cf06404240200002b1c6cd800d7fff
def piece537 : Nat := 0x20003041040050cc10295060000000000000213c6d3982010500000000680080e1c8c208444000c2c8000002f02100000cffff
def piece538 : Nat := 0x20003041040058fdbb7ffde080000000001ba17dff7fffdd77a05552b3eb01f6e3d8dfffff577ffbeda00003f021cdc00dffff
def piece539 : Nat := 0x200030410400e6ce3b29304000000000030001346939089a03c8000030000000e1c80208cc0000424000000000000180007fef
def piece540 : Nat := 0x200030410400e6ce3b29304000000000030001346d39009a03c8000030000000e1c80208cc0000424000000000c66d80007fef
def piece541 : Nat := 0x200030410400e6ce3b29304000000000030001346d39009a07c8000030000000e1c80208cc000042400000000186ed80007fff
def piece542 : Nat := 0x200030410400e6ce3b29304000000000030001346d39009a07c8000030000000e1c80208cc0000424000000001c6cd80007fff
def piece543 : Nat := 0x200030410400e6ce3b29304000000000030001346d39089a07c8000030000000e1c80208cc0000424000000001c6ed80007fff
def piece544 : Nat := 0x200030410400e6ce3b29304000000000031981346d39089a07c80540b0000066e1c8020adc0000424000000001c6ed80007fff
def piece545 : Nat := 0x200030410400e6ce3b2935c080000000030001346d39089a07c8000030000000e1c812f8cc000f434000000001c6ed80007fff
def piece546 : Nat := 0x200030410400e6ce3b3d3dc08000000003000135ff7f58da67c85502b0000066e1c80affff002b636000000001c6ed80007fff
def piece547 : Nat := 0x200030410400e6ce3b69706000000000030001346d39829a07c8000030400000e3c88208cc4100c2c880000000e7cdc0007fff
def piece548 : Nat := 0x200030410400e6ce3b69706000000000030001346d39829a07c8000030400000e3c88208cc4100c2c880000001a7edc0007fff
def piece549 : Nat := 0x200030410400e6ce3b69706000000000030001346d398a9a07c8000030400080e3c88208cc4100c2c880000001e7edc0007fff
def piece550 : Nat := 0x200030410400e6ce3b7d7de08000000003000135ff7fdada67c85402304000e6e3c882ffff412be3e880000001e7edc0007fff
def piece551 : Nat := 0x200030410400e6cf7f2b3040000000000340017eef3d1ddf97ec504038280d76eddb0e38cc00404240200003b1c6ed800d7fff
def piece552 : Nat := 0x200030410400e6ee3b3fbdc080000000031b8175ff7f70de67e85542b0000076e1c81fffff366f7b6520000001c6ed80007fff
def piece553 : Nat := 0x200030410400e6ee3b6970600000000003000174fd79ba9a07e8000030400080e3c89efafc713fdac880000001e7edc0007fff
def piece554 : Nat := 0x200030410400e6ee3b7ffde080000000030001757f3dbada47e8000030400080e3c882f8cc572bc3cd80000001e7edc0007fff
def piece555 : Nat := 0x200030410400e6ef3b29304000000000031b8175ed7d2dbe67c8054ab0006044e1c81efafc062f5a4000000001c6ed80007fff
def piece556 : Nat := 0x200030410400e6ef3b7ffde080000000031b8175ff7fffde77e85542b34001f6e3d89afbfc777fdbcda0000001a7edc0007fff
def piece557 : Nat := 0x200030410400e6ef7f2f3040000000000340017fed3f3dfff7ec554ab8286d76eddb0e3adc06404240200003b1c6ed800d7fff
def piece558 : Nat := 0x200030410400e6ef7f3f3040000000000340017fff7d3ddfb7ec5542b828cd66eddb1efbfc006f5a40200003b1c6ed800d7fff
def piece559 : Nat := 0x200030410400e6ef7f3f3040000000000340017fff7f3ddff7ec5542b8280d76eddb0e3bfc00404240200003b1c6cd800d7fff
def piece560 : Nat := 0x200030410400e6ffbb2d3dc080000000031b8175ed7f35fe77c8555ab380e166e1d81efbff063f5b4000000001c6ed80007fff
def piece561 : Nat := 0x200030410400e6ffbb3fbdc080000000031b8175fb7f7dfe73e8555ab3806176e1d81fffff367f7b6520000001c66d80007fef
def piece562 : Nat := 0x200030410400e6ffbb3fbdc080000000031b8175fb7f7dfe73e8555ab380e176e1d81effff367f7b6520000000c6ed80007fef
def piece563 : Nat := 0x200030410400e6ffbb3fbdc080000000031b8175fd7f75fe77e8555ab3806176e1d81efbff167f5b4520000001c6ed80007fff
def piece564 : Nat := 0x200030410400e6ffbb3fbdc080000000031b8175ff7f75de77e85552b1800176e1d81effff367f7b6520000001c6ed80007fff
def piece565 : Nat := 0x200030410400e6ffbb3fbdc080000000031b8175ff7f7dfe77e85552b380c176e1d81fffff367f7b652000000186ed80007fff
def piece566 : Nat := 0x200030410400e6ffbb3fbdc080000000031b8175ff7f7dfe77e8555ab380e176e1d81fffff367f5b4520000001c6cd80007fff
def piece567 : Nat := 0x200030410400e6ffbb7ffde08000000003128175fd7fffde77e8005033c001d6e3d89afaff777fdbcda0000001a7edc0007fff
def piece568 : Nat := 0x200030410400e6ffbb7ffde080000000031b8175ff7fb7de77e85552b1c001e6e3d89efbff573fdbcd80000001e7edc0007fff
def piece569 : Nat := 0x200030410400e6ffbb7ffde080000000031b8175ff7ff7de77e85550b3c001f6e3d89effff777fe3eda0000001a7edc0007fff
def piece570 : Nat := 0x200030410400e6ffff6b7060000000000340017fef7ffffff7ed50583be86de6efdb9ffeff477ffae8a00003f1e7edc00dffff
def piece571 : Nat := 0x200030410400e7de3bb9304000000000038001757dfbeafa17fc000030400180e3d892cbfcc8d4dfd260000001e7edc0007fff
def piece572 : Nat := 0x200030410400e7fe103f904000000000000001757ffffafe77b4000030400180e1d8820ffff6c0fff560000001a7edc0007fff
def piece573 : Nat := 0x200030410400e7fe3bbd304000000000038001757ffffade77fc000030400180e3d892ffffc8fffff260000001e7edc0007fff
def piece574 : Nat := 0x200030410400e7ff3bbd30400000000003800175fdfffefa57fc5502b04001e6e3d89ffffcc8efdfd260000001e7edc0007fff
def piece575 : Nat := 0x200030410400e7ff3bbd30400000000003800175fdfffefe77fc000030400180e3d89efbfcc8ffdfd260000001a7edc0007fff
def piece576 : Nat := 0x200030410400fece3b293040000000000300213c6d39009b07c80000302b0000e1c84208cc00004240000003a1866d800d7fff
def piece577 : Nat := 0x200030410400fece3b293040000000000300213c6d39009b07c80000302b0000e1c84208cc00004240000003a1c6cd800d7fff
def piece578 : Nat := 0x200030410400fece3b293040000000000300213c6d39089b07c80000302b0000e1c84208cc00004240000003b1c6ed800d7fff
def piece579 : Nat := 0x200030410400fece3b2d3040000000000300213ced793cdb17c85502b32b0076e1c84a3bfc00004240000003b1c6ed800d7fff
def piece580 : Nat := 0x200030410400fece3b697060000000000300213c6d39829b07c80000306b0000e3c8c208cc4100c2c8800003e1a7cdc00dffff
def piece581 : Nat := 0x200030410400fece3b697060000000000300213c6d398a9b07c80000306b0080e3c8c208cc4100c2c8800003f1e7edc00dffff
def piece582 : Nat := 0x200030410400fece3b697060000000000300213c6d398a9b07c80000306b0080e3c8d2c8cc4114c2c8800003f1e7cdc00dffff
def piece583 : Nat := 0x200030410400fece3b697060000000000300213c6d398a9b07c80000306b00f6e3c8c208cc4100c2c8800003f1a7edc00dffff
def piece584 : Nat := 0x200030410400fece3b6d7060000000000300213ced79bedb07c85502b06b00f6e3c8ca3bfc4100c2c8800003f1a7edc00dffff
def piece585 : Nat := 0x200030410400fece3b7d7de0800000000300217d7f3dbadb07c80000306b0080e3c8c2f8cc412bc3c8800003f1e7edc00dffff
def piece586 : Nat := 0x200030410400fece7f697060000000000340213eed398b9f87ed5040386b0df6efdbce38cc4140c2c8a00003f1e7edc00dffff
def piece587 : Nat := 0x200030410400feee3b697060000000000300217cfd79ba9b07c80000306b0080e3c8defafc413fdac8800003f1e7cdc00dffff
def piece588 : Nat := 0x200030410400feee3b6d7960800000000012a17cfd79bed917a05542b36b00f6e3c8defbfc713fdbc8800003f1e7edc00dffff
def piece589 : Nat := 0x200030410400feef3b29304000000000031ba17ded7d2dbf67c8054ab02b6044e1c85efadc06265a40000003b1c6ed800d7fff
def piece590 : Nat := 0x200030410400feef3b69706000000000031ba17d6d3dbefb07c80542b06b00c4e3c8c20adc4100c2c8800003f1e7edc00dffff
def piece591 : Nat := 0x200030410400feff903d1dc080000000001ba17dff7f757d77a0555281ab0166e0d84effff006b6360200002b1c600000c7fff
def piece592 : Nat := 0x200030410400feff907fdde080000000001ba17dfd7ffffd77a0555ab1ebe1f6e3d8defbff777fdbcda00003f1a701c00dffff
def piece593 : Nat := 0x200030410400feffbb2d304000000000031ba17d6d3d3cfb37c80552b1ab0044e1c8420adf00004240000003b1c6ed800d7fff
def piece594 : Nat := 0x200030410400feffbb3d3dc080000000031ba17dfd7f7dff77e85552b3ab0176e1d85efaff307f5b40200003b1c6cd800d7fff
def piece595 : Nat := 0x200030410400feffbb3fb94080000000031ba17dfd7f7ddf77e85552b3ab0176e1d84afaff36544345200003b1c6cd800d7fff
def piece596 : Nat := 0x200030410400feffbb3fbdc080000000031ba17dfd7f74ff77e85552b1ab0076e1c85efbff166f5b45200003b1c6ed800d7fff
def piece597 : Nat := 0x200030410400feffbb3fbdc080000000031ba17dfd7f75ff77e8055ab3ab6176e1d85efbff365f5b45200003b1c6cd800d7fff
def piece598 : Nat := 0x200030410400feffbb7ffde080000000031ba17dff7ff7ff77e8555ab1ebe0e6e3c8dfffff572ffbed800003f1a7ec400dffff
def piece599 : Nat := 0x200030410400feffbb7ffde080000000031ba17dff7ff7ff77e8555ab1ebe0e6e3c8dfffff572ffbed800003f1e7cc400dffff
def piece600 : Nat := 0x200030410400ffce10291040000000000000203c6dfbca9b17848000306b0180e198420bfcc040dfd0200003f1e701c00dffff
def piece601 : Nat := 0x200030410400ffce3be97060000000000380213c6dfbca9b17dc8000306b0180e3d8d2cbfcc9d4dfdae00003f1e7edc00dffff
def piece602 : Nat := 0x200030410400ffde10391040000000000000217d7dfbeafb17b48000306b0180e1d8d2cbfcc0d4dfd0600003f1e7edc00dffff
def piece603 : Nat := 0x200030410400ffde3bbfb040000000000380217dfffffbff77fcd50ab06be1f6e3d8dafffffec4fff7600003f1e7edc00dffff
def piece604 : Nat := 0x2000304d9e88e7de3bfd7060030000360b844174fdbfea9a17fc2a9573c01180f3fb9ef8cfc9d4c7dae0000007ffcdc0007fff
def piece605 : Nat := 0x2000304dbedf46dc1029506003000036081fc1356dfbcafa179407dff3c0f1e6f3fb800bff4fc0dfcae0000007ffedc0007fef
def piece606 : Nat := 0x2000304dbedf46fd10bd5de08380003e0c1fc175fdfffefa17945fd3f3c001ffefd89cfbff49ffdfcae000000fffffc0007fff
def piece607 : Nat := 0x2000304dbedfe7fe3bfd70600380003e0f8441757ffffade77fc0a9573c01180f3fb92faffc9ffdfdae0000007ffedc0007fff
def piece608 : Nat := 0x2000304dbedfe7ff3bf970600300003608044175fdfffefa1794029573c01180f3fb9efbffc9ffdfdae0000007ffedc0007fff
def piece609 : Nat := 0x2000304e9acfffde103d50600380003e0c04717d7ffffadb17848a9173fb0180e3d8d2faffc07fdfd8200003f7ff01c00fffff
def piece610 : Nat := 0x2000304fbedf56fd10bd5de08380003e0c1ff17dfdfffefb17947fd3f3fb01ffefd8fefbff49ffdfcae00003fe3fffc00fffff
def piece611 : Nat := 0x2000304fbedfffff3bf97060030000360804717d7dfffefb1794829573fb1180f3fbf2fbffc9ffdfdae00003f7ffedc00fffff
def piece612 : Nat := 0x200030a10400e7de7fab32404000000003e00d7fefffcbff9ffe50403868ed80efdb8f3ffcc8c0ffd2600003f1e7edc00dffff
def piece613 : Nat := 0x200031100000a7f3ef9fbfc0c000000003fb8c6fd7fffffffd7e555883c0edf6cf9b9ffffffefffff7600003f1e7edc00d0000
def piece614 : Nat := 0x200031b00000e1ffdf969fc0c000000000fb8c7ffffffffffbfe555abbe8edf6cf9b9fffbffefffff7600003f1e7edc00d8000
def piece615 : Nat := 0x200e8c01040058ed6f1fad9480000b00005ba17fba7f7dfdf7a45542bb2ac176edda5df7773e7f39273f8403b000edbb6d0000
def piece616 : Nat := 0x3ac172410400feef7f2b3054105700010340213f6d791ddf97ec0040382b0d76eddb420bfc36c0424575bd13b186ed9b0d7fff
def piece617 : Nat := 0x3acfce01040018f1f43fbd9490570b01005ba17fba7f7dfff524555abbab6d76ecdb5fff773e7f39273f8403b000edbb6d0000
def piece618 : Nat := 0x3acffe01040050cc302b3dd4905700010000217eef3d099f87a45040382b0100eddb5ffccf36ef636575b113b1c6ed9b0d7fef
def piece619 : Nat := 0x3acffe01040050ed703f3dd490570b01001ba17fff7d3ddf87a45542b82b0176eddb5efbfc3e7f5b473f8c03b1c6edbb6d7fff
def piece620 : Nat := 0x3acffe41040050cc302b3dd4905700010000217eef3d099f87a45040382b0100ecdb5ffccf36ef636575b113b1c6ed9b0d7fef
def piece621 : Nat := 0x3acffe41040050ed703f3dd490570b01001ba17fff7d3ddf87a45542b82b0176ecdb5efbfc3e7f5b473f8403b1c6edbb6d7fff
def piece622 : Nat := 0x3acffe410400fecf7f3f3054105700010000217fff7d3ddf87a45542b82b0d76eddb4e3bfc36c0424575b113b1c6ed9b0d7fff
def piece623 : Nat := 0x3acffe410400feef7f2f305410570b010340217fed3f3dfff7ec5542b82b0d76eddb4a3adc36c0424575b513b1c6ed9b0d7fff
def piece624 : Nat := 0x3adb4e400000feffff7ffdf580000b00001ba17fff7ffffff7a5555ab9ebedf6cfdbdfffff77fffbedf5fd17f1a7cdfb0dbfb7
def piece625 : Nat := 0x3adb4e41040050ed3f6b707510570b010000217fed3dbfff07a55542b8680df6e3d8ca3adc7740c2cdb5c403f021eddb1dffff
def piece626 : Nat := 0x3adfce0104001871f47ffdb590570b01005ba17fba7ffffff525555abbebedf6efdbdfff777f7fb9afbfcc07f02145fb7d8000
def piece627 : Nat := 0x3adfce010400fe77f47ffdb590570b01005ba07fff7ffffff7a5555abbeb6df6eedbdfffff7fffb9affffd17f1e745fb7d8000
def piece628 : Nat := 0x3adffe41040050ed703f7df590570b01001ba17fff7dbfdf87a45542b86b01f6efdbdefbfc7f7fdbcfbfcc07f1e745fb7dffff
def piece629 : Nat := 0x3adffe410400fecf7f7f7075105700010000217fff3dbfdf87a55542b86b0df6efdbce3adc77c0c2cdf5f117f1e7eddb1dffff
def piece630 : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def piece631 : Nat := (join1 0xe0010c00000040000000001000001c0018000 0xc01ef)
def piece632 : Nat := (join1 0x8c000026a313d300001c0718000 0x3700000595cec2c000ec1b0c0000)
def piece633 : Nat := (join1 0x100000000000008000100000000000000000000000000000000000 piece20)
def piece634 : Nat := (join1 0x100000000340000000000000000000000000000000000000000000 piece20)
def piece635 : Nat := (join1 0x100000000340008000100000000000000000000000000000000000 piece20)
def piece636 : Nat := (join1 0x20000000000000000000000000000400c81ef 0xc0010c0000004000000000100000180010000)
def piece637 : Nat := (join1 0x40000000000000000000000003640000000000000000000000000000000000000000000000000000000 0xe0c00000000000000000000000000000000000)
def piece638 : Nat := (join1 0x40000000000000000000000003e40000000000000000000000000000000000000000000000000000000 0xe0d80000000000000000000000000000000000)
def piece639 : Nat := (join1 0 0xe1c00000000000000000000000000000000000)
def piece640 : Nat := (join1 0 0xe1d80000000000000000000000000000000000)
def piece641 : Nat := (join1 0x940000000000000000000000000000100000000400000c0000000000000000000000000000000000000 0x5600000000000000000000000000000000000000)
def piece642 : Nat := (join1 0x940000000000000000000000008000100000000400000c0000000000000000000000000000000000000 0x5600180000000000000000000000000000000000)
def piece643 : Nat := (join1 0xd4000000000000000000000003e400100000000400000c0000000000000000000000000000000000000 0x56e0d80000000000000000000000000000000000)
def piece644 : Nat := (join1 0x50000000000008000100000000000000000000000000000000000 piece21)
def piece645 : Nat := (join1 0x500000000400000c0000000000000000000000000000000000000 piece21)
def piece646 : Nat := (join1 piece51 0x6600000003300000000000000000000000000000)
def piece647 : Nat := (join1 piece53 0x66000000033000000000000000000000000c0000)
def piece648 : Nat := (join1 piece54 0x66000000033000000000000000000000000c01ef)
def piece649 : Nat := (join1 0x150000000340008000100000000000000000000000000000000000 0x6601800000000000000000000000000000000000)
def piece650 : Nat := (join1 0 0x7600000000000000000000000000000000000000)
def piece651 : Nat := (join1 0x940000000000000000000000000000500000000400000c0000000000000000000000000000000000000 0x7600000000000000000000000000000000000000)
def piece652 : Nat := (join1 0 0x7600180000000000000000000000000000000000)
def piece653 : Nat := (join1 0 0x76e1d80000000000000000000000000000000000)
def piece654 : Nat := (join1 piece208 0x4038280000000000000000000000000000000001800533a5)
def piece655 : Nat := (join1 piece233 0x55028000004400000c32100000000000000000000000000000)
def piece656 : Nat := (join1 piece237 0x5542b828004400000c32100000000000000000000180050000)
def piece657 : Nat := (join1 piece239 0x5542b828004400000c321000000000000000000001800533a5)
def piece658 : Nat := (join1 0x6600000003300000000000000000210000000000 piece50)
def piece659 : Nat := (join1 0x66020000033000000000000000002100400c8000 piece52)
def piece660 : Nat := (join1 0xe600000000000000000000000000000000000000 0x50000000000000000100000000000000000000000000000000000)
def piece661 : Nat := (join1 0x40006600000000000000000000000000000000000000 0x500000000000000c0000000000000000000000000000000000000)
def piece662 : Nat := (join1 0x8001800000000000000000000000000000000000 0x100000000000000000100000000000000000000000000000000000)
def piece663 : Nat := (join1 0x40000001800000000000000000000000000000000000 0x100000000300000000000000000000000000000000000000000000)
def piece664 : Nat := (join1 0x40008001800000000000000000000000000000000000 0x100000000300000000100000000000000000000000000000000000)
def piece665 : Nat := (join1 0x100000000000000000000000000001640000000000000000000000000000000000000000000000000000000 0x10000000000000000000000000000c80000000000000000000000000000000000)
def piece666 : Nat := (join1 piece198 0x10570b0100000000000000000000004000280000000000000000000000000c000000ed9b0d0000)
def piece667 : Nat := (join1 0x200000000000000000000000000000000000000000000000000000008080000000000100000033a5 piece205)
def piece668 : Nat := (join1 0x200000000000000000000000000000004038280000000000000000008080000000400101800533a5 piece207)
def piece669 : Nat := (join1 0x2000000000000000000e0c00000000000000000000000000000000000 0x40000000000000000000000003440000000000000000000000000000000000000000000000000000000)
def piece670 : Nat := (join1 0x2000000000000000000e0d80000000000000000000000000000000000 0x40000000000000000000000003c40000000000000000000000000000000000000000000000000000000)
def piece671 : Nat := (join1 0x4000000000000000000000000000000000000040005600000000000000000000000000000000000000 0x900000000000000000000000000000100000000000000c0000000000000000000000000000000000000)
def piece672 : Nat := (join1 0x4000000000000000000000000000000000000040007600000000000000000000000000000000000000 0x900000000000000000000000000000500000000000000c0000000000000000000000000000000000000)
def piece673 : Nat := (join1 0x4000000000000000000000000000000000000040005600180000000000000000000000000000000000 0x900000000000000000000000008000100000000000000c0000000000000000000000000000000000000)
def piece674 : Nat := (join1 0x40000000000000000000000002000000000000400056e0d80000000000000000000000000000000000 0xd0000000000000000000000003c400100000000000000c0000000000000000000000000000000000000)
def piece675 : Nat := (join1 0x4000000000000000000000008000000055028040004400000c32104000000000000000000000000000 piece231)
def piece676 : Nat := (join1 0x400000000000000000000000800000005542b868004400000c32104000000000000040000180050000 piece235)
def piece677 : Nat := (join1 0x402000000000000000000000800000005542b868004400000c321040008080000000400101800533a5 piece236)
def piece678 : Nat := (join1 0x10000000200000000000000000000c80000000000000000000000000000000000 0x100000000000000000000000000001440000000000000000000000000000000000000000000000000000000)
def piece679 : Nat := (join1 piece440 piece284)
def piece680 : Nat := (join1 piece549 piece285)
def piece681 : Nat := (join1 piece544 piece292)
def piece682 : Nat := (join1 piece545 piece292)
def piece683 : Nat := (join1 piece534 piece294)
def piece684 : Nat := (join1 piece534 piece301)
def piece685 : Nat := (join1 piece545 piece301)
def piece686 : Nat := (join1 piece537 piece318)
def piece687 : Nat := (join1 piece319 piece319)
def piece688 : Nat := (join1 piece408 piece319)
def piece689 : Nat := (join1 piece430 piece319)
def piece690 : Nat := (join1 piece502 piece319)
def piece691 : Nat := (join1 piece544 piece319)
def piece692 : Nat := (join1 piece545 piece319)
def piece693 : Nat := (join1 piece544 piece326)
def piece694 : Nat := (join1 piece288 piece342)
def piece695 : Nat := (join1 piece430 piece342)
def piece696 : Nat := (join1 piece535 piece342)
def piece697 : Nat := (join1 piece544 piece342)
def piece698 : Nat := (join1 piece545 piece342)
def piece699 : Nat := (join1 piece544 piece344)
def piece700 : Nat := (join1 piece544 piece345)
def piece701 : Nat := (join1 piece544 piece376)
def piece702 : Nat := 0x6fbf3800000000008000805000000000000000200000000400000000000000000000000000d900001492000a4000000000000041a0c00000000000000000110570b4100000008000000000000004000280000000000000037400005b5c6c2d0004591050000
def piece703 : Nat := (join1 piece502 piece515)
def piece704 : Nat := (join1 piece287 piece539)
def piece705 : Nat := (join1 piece288 piece544)
def piece706 : Nat := (join1 piece319 piece544)
def piece707 : Nat := (join1 piece326 piece544)
def piece708 : Nat := (join1 piece343 piece544)
def piece709 : Nat := (join1 piece430 piece544)
def piece710 : Nat := (join1 piece502 piece544)
def piece711 : Nat := (join1 piece544 piece544)
def piece712 : Nat := (join1 piece288 piece545)
def piece713 : Nat := (join1 piece319 piece545)
def piece714 : Nat := (join1 piece294 piece559)
def piece715 : Nat := (join1 piece502 piece591)
def piece716 : Nat := (join1 piece630 piece630)
def piece717 : Nat := (join2 (join1 0xc0000060313c30000000000000 0x3700000595cec2c0000000000000) (join1 0x80000020a0001000001c0718000 0xec1b0c0000))
def piece718 : Nat := (join2 (join1 0x80000020a0029000001c0718000 0x10000008042c04000ec1b0c0000) (join1 0xc0000060311430000000000000 0x36000005158c0280000000000000))
def piece719 : Nat := 0x415c000400000000000000000000010000a000000000000000000000000000000001164414000000e8c0000000000000000150000000000000008000000000000000000000000000000000037400005a4c002d000000000000010283000000000000000000000002d00000000200000000000000000000000000000000000dd000016d71b0b40000000000001bf142000000000020002000000000000000000000000001000000000000000000000000000000000000000000000000000000
def piece720 : Nat := (join2 (join1 piece198 0xb0000000000000000000000000000000000000000000000000000000c0000000000000000) (join1 0 0x10570001000000000000000000000040002800000000000000000000000000000000ed9b0d0000))
def piece721 : Nat := (join2 piece705 piece681)
def piece722 : Nat := (join2 (join1 piece288 piece536) piece684)
def piece723 : Nat := (join2 piece705 (join1 piece544 piece301))
def piece724 : Nat := (join2 (join1 piece319 piece602) piece686)
def piece725 : Nat := (join2 (join1 piece345 piece602) piece686)
def piece726 : Nat := (join2 piece706 piece691)
def piece727 : Nat := (join2 piece711 piece691)
def piece728 : Nat := (join2 piece706 piece692)
def piece729 : Nat := (join2 piece713 piece692)
def piece730 : Nat := (join2 piece716 (join1 piece586 piece327))
def piece731 : Nat := (join2 piece705 piece697)
def piece732 : Nat := (join2 piece711 piece697)
def piece733 : Nat := (join2 piece711 (join1 piece408 piece408))
def piece734 : Nat := (join2 piece706 (join1 piece502 piece408))
def piece735 : Nat := (join2 piece700 (join1 piece324 piece453))
def piece736 : Nat := (join2 (join1 piece602 piece345) (join1 piece324 piece453))
def piece737 : Nat := 0x283000000000000000000000002c00000000200000000000000000000000000000000000d9000014d6100a40000000000001ad142000000000020002000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000000000000000000415c010400000000000000000000010000a00000000000000004000002010b010001164414000012e8c0000000000000000150000000000000008000000000000000000000000000000000037400005a4c002d0000000000000
def piece738 : Nat := (join2 0x6f850800000000008000800000000000000000000000000400000000000000000000000000000000000000000000000000000041a0c00000000000000000000000b4000000008000000000000000000000000000000000037400005b5c6c2d0000000000000 (join1 0x1105700010000000000000000000000400028000000000000000100000080400040004591050000 0xe8c000000000000000014000000000000000800000000000000000000000000000000003640000524800290000000000000))
def piece739 : Nat := 0x6b050800000000008000800000000000000000000000000400000000000000000000000000000000000000000000000000000001a0c00000000000000000000000b00000000080000000000000000000000000000000000364000053584029000000000000004ba3000000000000000005000000000000000200000000000000000000000000000000000d900001492000a400000000000004000000000000000000000110570041000000000000000000000040002800000000000000010000008042c040004591050000
def piece740 : Nat := (join2 (join1 piece630 piece356) (join1 piece279 piece543))
def piece741 : Nat := (join2 piece697 piece705)
def piece742 : Nat := (join2 piece699 piece705)
def piece743 : Nat := (join2 piece711 piece705)
def piece744 : Nat := (join2 piece697 (join1 piece294 piece544))
def piece745 : Nat := (join2 piece711 (join1 piece301 piece544))
def piece746 : Nat := (join2 piece691 piece706)
def piece747 : Nat := (join2 piece711 piece706)
def piece748 : Nat := (join2 piece705 piece711)
def piece749 : Nat := (join2 piece706 piece711)
def piece750 : Nat := (join2 piece711 piece711)
def piece751 : Nat := (join2 piece697 piece712)
def piece752 : Nat := (join2 piece691 piece713)
def piece753 : Nat := (join2 (join1 piece553 piece344) (join1 piece294 piece557))
def piece754 : Nat := (join2 (join1 piece553 piece344) piece714)
def piece755 : Nat := (join2 piece711 (join1 piece319 piece591))
def piece756 : Nat := (join2 piece716 piece716)
def piece757 : Nat := (join4 (join2 piece699 piece714) (join2 (join1 piece288 piece571) piece679))
def piece758 : Nat := (join4 (join2 piece699 piece714) (join2 (join1 piece288 piece575) piece679))
def piece759 : Nat := (join4 piece753 (join2 (join1 piece344 piece575) piece679))
def piece760 : Nat := (join4 (join2 (join1 piece471 piece470) (join1 piece466 piece474)) (join2 (join1 piece378 piece232) (join1 piece201 piece313)))
def piece761 : Nat := (join4 (join2 piece706 (join1 piece408 piece408)) (join2 piece711 piece687))
def piece762 : Nat := (join4 (join2 piece687 (join1 piece319 piece408)) piece726)
def piece763 : Nat := (join4 piece746 piece726)
def piece764 : Nat := (join4 piece747 piece726)
def piece765 : Nat := (join4 piece749 piece727)
def piece766 : Nat := (join4 piece750 (join2 piece705 piece694))
def piece767 : Nat := (join4 piece743 piece731)
def piece768 : Nat := (join4 piece750 piece731)
def piece769 : Nat := (join4 piece750 piece732)
def piece770 : Nat := (join4 piece743 (join2 piece705 piece701))
def piece771 : Nat := (join4 piece741 (join2 piece712 (join1 piece545 piece376)))
def piece772 : Nat := (join4 piece750 (join2 (join1 piece345 piece544) (join1 piece535 piece427)))
def piece773 : Nat := (join4 piece750 (join2 (join1 piece363 piece544) (join1 piece535 piece427)))
def piece774 : Nat := (join4 piece744 (join2 piece705 (join1 piece553 piece427)))
def piece775 : Nat := (join4 (join2 (join1 piece319 piece579) piece684) piece735)
def piece776 : Nat := (join4 (join2 (join1 piece326 piece579) piece684) piece736)
def piece777 : Nat := (join4 (join2 (join1 piece343 piece536) piece684) (join2 (join1 piece575 piece344) piece704))
def piece778 : Nat := (join4 piece756 (join2 piece716 (join1 piece290 piece543)))
def piece779 : Nat := (join4 piece756 (join2 piece716 (join1 piece630 piece543)))
def piece780 : Nat := (join4 piece732 piece741)
def piece781 : Nat := (join4 piece750 piece743)
def piece782 : Nat := (join4 piece726 piece746)
def piece783 : Nat := (join4 piece727 piece746)
def piece784 : Nat := (join4 (join2 piece713 piece691) (join2 piece692 piece706))
def piece785 : Nat := (join4 piece726 piece747)
def piece786 : Nat := (join4 (join2 piece711 piece698) (join2 piece697 piece708))
def piece787 : Nat := (join4 piece748 piece750)
def piece788 : Nat := (join4 piece750 piece750)
def piece789 : Nat := (join4 piece756 (join2 piece716 (join1 piece325 piece578)))
def piece790 : Nat := (join4 piece756 (join2 piece716 (join1 piece630 piece578)))
def piece791 : Nat := (join4 (join2 piece711 (join1 piece430 piece408)) (join2 piece700 (join1 piece406 piece595)))
def piece792 : Nat := (join4 piece756 piece756)
def piece793 : Nat := (join8 piece789 (join4 piece756 (join2 (join1 piece630 piece571) piece680)))
def piece794 : Nat := (join8 piece789 (join4 (join2 piece716 (join1 piece630 piece551)) (join2 piece716 piece680)))
def piece795 : Nat := (join8 piece789 (join4 piece756 (join2 piece716 piece680)))
def piece796 : Nat := (join8 (join4 piece756 (join2 piece716 (join1 piece581 piece320))) piece778)
def piece797 : Nat := (join8 piece792 piece792)
def piece798 : Nat := (join16 (join8 piece776 (join4 piece753 (join2 (join1 piece344 piece573) piece679))) 0x6996)
def piece799 : Nat := (join16 (join8 (join4 piece729 piece736) piece759) 0x699f)
def piece800 : Nat := (join16 (join8 piece775 (join4 (join2 piece699 piece714) (join2 (join1 piece288 piece573) piece679))) 0x7997)
def piece801 : Nat := (join16 (join8 (join4 piece729 piece735) piece758) 0x799f)
def piece802 : Nat := (join16 (join8 (join4 (join2 (join1 piece579 piece326) piece714) piece725) piece777) 0x9669)
def piece803 : Nat := (join16 (join8 (join4 (join2 piece692 piece713) piece725) piece777) 0x966f)
def piece804 : Nat := (join16 (join8 (join4 (join2 piece693 piece714) piece724) (join4 piece722 (join2 piece699 piece704))) 0x9779)
def piece805 : Nat := (join16 (join8 piece783 (join4 (join2 piece697 (join1 piece301 piece544)) (join2 piece711 (join1 piece544 piece339)))) 0xffff)
def piece806 : Nat := (join16 (join8 piece783 piece767) 0xffff)
def piece807 : Nat := (join16 (join8 (join4 piece727 (join2 piece699 piece706)) piece767) 0xffff)
def piece808 : Nat := (join16 (join8 (join4 piece727 piece747) piece767) 0xffff)
def piece809 : Nat := (join16 (join8 piece783 (join4 piece745 piece731)) 0xffff)
def piece810 : Nat := (join16 (join8 (join4 piece749 piece747) piece768) 0xffff)
def piece811 : Nat := (join16 (join8 piece785 piece769) 0xffff)
def piece812 : Nat := (join16 (join8 (join4 piece749 piece747) piece769) 0xffff)
def piece813 : Nat := (join16 (join8 (join4 piece750 piece747) piece769) 0xffff)
def piece814 : Nat := (join16 (join8 (join4 piece749 piece750) piece769) 0xffff)
def piece815 : Nat := (join16 (join8 piece763 (join4 piece723 piece741)) 0xffff)
def piece816 : Nat := (join16 (join8 (join4 piece750 piece726) piece780) 0xffff)
def piece817 : Nat := (join16 (join8 (join4 piece747 piece727) piece780) 0xffff)
def piece818 : Nat := (join16 (join8 (join4 piece750 piece727) piece780) 0xffff)
def piece819 : Nat := (join16 (join8 piece763 (join4 piece750 piece741)) 0xffff)
def piece820 : Nat := (join16 (join8 (join4 (join2 piece692 piece706) piece726) (join4 piece731 piece742)) 0xffff)
def piece821 : Nat := (join16 (join8 piece764 (join4 piece731 piece743)) 0xffff)
def piece822 : Nat := (join16 (join8 (join4 piece749 piece726) piece781) 0xffff)
def piece823 : Nat := (join16 (join8 (join4 (join2 piece706 piece706) piece727) piece781) 0xffff)
def piece824 : Nat := (join16 (join8 (join4 piece750 piece727) piece781) 0xffff)
def piece825 : Nat := (join16 (join8 (join4 (join2 piece691 piece711) piece749) piece781) 0xffff)
def piece826 : Nat := (join16 (join8 piece785 (join4 piece750 piece748)) 0xffff)
def piece827 : Nat := (join16 (join8 (join4 piece749 piece747) (join4 piece750 piece748)) 0xffff)
def piece828 : Nat := (join16 (join8 (join4 piece747 piece727) piece787) 0xffff)
def piece829 : Nat := (join16 (join8 (join4 piece749 piece750) piece787) 0xffff)
def piece830 : Nat := (join16 (join8 (join4 (join2 piece687 piece711) piece750) piece788) 0xffff)
def piece831 : Nat := (join16 (join8 (join4 piece749 piece750) piece788) 0xffff)
def piece832 : Nat := (join16 (join8 piece788 piece788) 0xffff)


def rowGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (join16 (join8 (join1 0x13c4f38000 0xec3b0c0000) (join1 0xfff0000000000 0x3fff)) 0x200) else (join16 (join8 (join2 (join1 0x10000008042c04000ec5b1c8000 0x80000020a002900000180610000) (join1 0x36000005158c0680000000000000 0xc0000060311030000000000000)) (join4 (join2 (join1 0x210000000000 0x8000001000000001c60000000000) (join1 0x4000000800000000000000000000 0x104030000202000000000000000000000)) (join2 (join1 piece3 0x10c0000054004000000000000000000000) (join1 piece12 0x208440000420000000000000000000000)))) 0x1000)) else (if i < 3 then (join16 (join8 (join4 (join2 (join1 0x200417000000000000000000000000000047ff0000038000 0xc0000) (join1 0 piece34)) (join2 (join1 0x2a9143c0000000002000034000000000000000000000000000 0x4000000000000000000080000000000000) (join1 0 piece38))) (join4 (join2 (join1 0x2090e0400000000000000000000000013c0000000 0xc000000000000000000000000000000ec00000000) piece652) (join2 (join1 0x40000118010338000000000000000000000000000000000 0x80000e00000000000000600000000000000000000000000) piece639))) 8) else (join16 (join8 (join4 (join2 (join1 0x2800000000200000e000000000900000200000140e76dc00d8000 0xc000800000000000000001040036c00000000002b0000000000000) piece661) (join2 (join1 0x10c0000004000000000200000000000000 0x208000000000000000010000000000000) (join1 0x2100000c81ef 0x1cf0000004000000000100000000010000))) (join4 (join2 (join1 0x201100000340c08000128000034000000000000000000000000000 0x84e00000000080000000000008000000000000000000000000000) piece662) (join2 (join1 piece63 piece43) (join1 0x6602000003300000000000000000000040000000 0x28000003000000000000000880000000000000000000180000000)))) 0x40))) else (if i < 6 then (if i < 5 then (join16 (join8 (join4 (join2 (join1 0x20000004018280000000000000800008580000000402101c00d9121 0x880820000002000000000000000000870000044004000000390000000010000) (join1 piece126 0x2041100081000000000000000000000008040000420000000030000000000000)) (join2 (join1 piece113 0x3008100810010000000000000040000208440000000000000020000000000000) (join1 0x346d290201010000000000000040800008040000000000000000000000000000 piece175))) (join4 (join2 (join1 0x200408004100000000040008602180002304000000000000000000040000000 piece73) (join1 0x20003108800100000000000000c1808000040000000000000000000000000000 piece95)) (join2 (join1 0x2400180210000000000000008060c08000000000000000000000000000000000 piece84) (join1 piece164 piece80)))) 1) else (join16 (join8 (join4 (join1 0x300090e000000000000000000000041e713c0038000 piece24) (join1 0x10000000000000000000001000000000000000000000000000000e180000000000 0x2000000000000000000000280000000000000000000000000000000000000c3fff)) (join4 (join1 0x280000000000000001003c0118000338000034000000000000000000000000000 piece188) (join1 0x4400000000000000002814000000000000000000000000000000000000000000000 0x1b800000000000000005428000006600000003300000000000000000000000000000))) 0x20)) else (if i < 7 then (join16 (join8 (join4 (join2 (join1 0x20000000000000000000001402100400d81ef 0xc0010c0000004000000000110000180010000) (join1 0x1cf00000040000000002800000000c0000 piece70)) (join2 (join1 piece26 0x28080000000000000000000880000000000000000c60000000000) (join1 0x20001000000500000000000000c0000000440000000000000040000000000000 0x20000400000000002000000000104000000000000000000000000000000))) (join4 (join2 (join1 0xe6020000000008000002000000000001c0000000 0x20000000000000050000000000000000100000000040000000000000000000000000) (join1 0x28100003000000000000000000000000000000000006c00000000 0x40000000000000002400000000000000000000003000000000000000000000000000)) (join2 (join1 piece42 0x80000000000000100400000300000000000000000000000000000000000000000000) (join1 0x4200000000000c00000000000000100000000000000000000000000 0x300000000000002004800000000000000000000000000000000000000000000000000)))) 1) else (join16 (join8 piece720 (join4 (join2 (join1 piece193 0x2005180000000000000000000000000000000000000000000000000000000000) (join1 0 piece118)) (join2 (join1 piece195 piece106) (join1 0 0x7fef)))) 0x8000)))) else (if i < 12 then (if i < 10 then (if i < 9 then (join16 (join8 (join2 (join1 0x90000028a00014000edc07d8000 0xa0000000000000000000000000000000000000000000000000036c00005603002b0000000000000) (join1 0x100000000000000000000000000000000000000000000000000000000000040000000003b000000 0x14000000000000000000000000000000000000000000000000000000000015800000000000000000)) (join2 (join1 piece7 piece204) (join1 0x20000000000000000000000000000000000000000000000000000000808000000000210000003fff 0xd80800000000000000000000000000000000000000000001cf000002f010000000000000000000000))) 0x400) else (join16 (join8 (join4 (join2 (join1 0x2000000000000000000000000000000040382800000000000000000080800000014021018005b3a5 0x2058080000000000000080000000000200000000000000000007000004b0100200002b0000000000000) (join1 0x880000000002000000000000000001cf00000440000000002d00000000c0000 0x10001040000000000000000040000001000000000000000000000008000000404000000280000000000000)) (join2 (join1 0x4000000000000000000000008000000055028040004400000c32104000000000000020000000000000 piece231) (join1 piece153 piece223))) (join4 (join2 (join1 0x40000000000000000000000000000002000000400056021800000008000002000000000001c0000000 0x900000000000000000000000008000100000000000000c00000000000c0000060000000000000000000) (join1 0x284000030000c000000000000010000008000000000cc00000000 0x4028000000000000000000000000000402000000000000000000000001600000500000000000000000000)) (join2 (join1 0x2000010000000000180e0d08000000080000000000000000000000000 piece224) (join1 0x400000000000000000000000000104600000080000600000000000000600000000000000000000000000 0x2b002000000000000000000000000088000000000000000000000000000000000000000000000000000000)))) 1)) else (if i < 11 then (join16 (join8 (join4 (join2 (join1 0x2000000000000000000000280000020000008800008580000000400101c00c9da3 0x10000000000000000000000000000000000008000000000000000c0000c0000054004000000300000180010000) 0x60000000000000000000800211001010800800000c0000000000000000000000001000000000000000000000000008000000000000000000000000000080f330002b180000000280000000000000) (join2 (join1 0x40800010000000004000e600100003304000000000000040210000000000 0x28400000003000000000000888000001000000001860000000000) (join1 piece137 0x80000000000000000000000000000024000600000000000000000000004030000202000000000000000000000))) (join4 (join2 (join1 0x1000000000000000000019800000008000100005408040018400108002104000000000000000000000000000 0x400400000000000000000000000000000800010000000000010000130000440000000000000000000000000000) (join1 piece335 piece257)) (join2 (join1 0xc000000000000000000000010400000200000000000040000000c80000004000000000000000000000000000 0x11080000000000000000000000000000000300000100180000000000000030000000000000000000000000000) (join1 piece260 0xa60200000000000000000000000000000018000000000000000000000000000000000000000000000000000000)))) 1) else (join16 (join8 (join4 (join2 (join1 piece358 piece121) (join1 0 0x2000000000000000004038280000000000000000000000000000000001800d7da3)) (join2 (join1 piece377 piece149) (join1 0 0x880400000000055028000006600004833300000000000000080000000000000))) (join4 (join2 (join1 piece366 piece296) (join1 0 0x1b800200400104000005408000010600180002300000000000000000000000000000)) (join2 (join1 piece384 piece120) (join1 0 0x1040000c000000000000000000000013408180000000000000000000060c80000000000000000000000000000000000)))) 8))) else (if i < 14 then (if i < 13 then (join16 (join8 (join4 (join2 (join1 0x2800000000300000e000000000900000280000141e7edc00d8000 0x100000080000008200400000000000000000000000c000000000000000000000040036c02005600002b0000000000000) piece672) (join2 (join1 piece307 piece203) (join1 0x20000000000000200000000000000000000028000000000000000000808000000040010000043fb7 0x100000000d808000000000000008000000000000000000000000000000f000002b010000000280000000000000))) (join4 (join2 0x280000280092e000000000000000000000000002020000000000000000000000000000000000000000000000000000000000010000000000804000000000000000000c00000000002010001003c0618000138000034000000000000000000000000000 piece678) (join2 (join1 piece330 piece210) (join1 0x400000000000001b800000008000000005428040004400000002104000000000000000000000000000 0x400000400c00290000000000000000003028210000010000000000000040000000040000000000000000000000000000)))) 0x40) else (join16 (join8 piece739 (join4 (join2 (join1 piece119 piece226) (join1 piece146 piece163)) (join2 (join1 0x200000000000000000000000000000000000000000000000008800008580000000002101c0007ba5 0xd8080000000000000008082400000000000000000000000087000004f014020000000000000000000) (join1 0x80408000000000000000000000001cf230402f180800000000000000000000 0x30000000000010001040000000000000002041310000000000000000000000000008040000424000000000000000000000)))) 0x1000)) else (if i < 15 then (join16 (join8 (join4 (join2 (join1 0x20000000000000200000000002000000402828000000000000800000858000000040010140056880 0x100000020900800000000000000800804000000000000000000000000000000040014020000290000000000000) (join1 0x100000000000000000000000000a004080040020000000000000000000a2000062180820000290000000000000 piece420)) (join2 (join1 0x400000000000000000088082800010005402004001c000104022004000000000000000000000000000 0x10291000000000000000000028310811000000000000000000000000400000000000000000000000000000) (join1 0x146d390201040000000000000080800008400000000000000000000000000000 piece213))) (join4 (join2 (join1 0x1000004000000000000012800200008100000000400040018000180000004000000000000000000000000000 0x400000000c00210000000000000000000028110890000000000000000000000000000000000000000000000000000000) (join1 0x40cc00000000000000000000001028110a80000000000000000080000000000000000000000000000000000000 piece249)) (join2 (join1 piece368 piece270) (join1 piece261 piece493)))) 1) else (join16 0xfffffffffbfff 1)))))

def rowGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then (join16 (join1 0x210000000000000000000000000000000000000000000010c000091480828a400141e7edfb7dbfff 0xfdec00000000000000000000000000000000000000000001ffc0036ef614575b002b0000000000000) 1) else (join16 (join2 0x10c088895485d28a42e941e7eddb7d9def 0x1fff7776ef7a2d75bd16b0000000000000) 1)) else (if i < 19 then (join16 (join2 (join1 piece199 0xb0000000020055800000000000000000000000000033000001800000c0000000000000000) (join1 0 0x105700010000000080000000000050400028000000000c3000000000000000000000ed9b0d7fef)) 8) else (join16 0x6b05c80000000000c000c10000000000000001810cd4000400000000000000000000002010000109000000000000000000000001a0c00000000000000000000000b0000000028c5588000000000000000000000001efa30766f180d3584029000000000000004ba300000000000400076520000000000000023020900000000000000000000000029e000d93c051492000a4000000000000040000000000000000000021105700410000000080820000000050400028000000000c3088010085808042c0402145d1057ba5 1))) else (if i < 22 then (if i < 21 then (join16 (join4 0x603c3f0e7f0e1c0000000000000000000047ffffc00fb3ef 0x7f9fc3c0f1e6f1f3ec33334600000000000080000000000000) 1) else (join16 (join4 (join1 0x2810000300000e602001cf00008040002000003c0216dc00d81ef 0x6000000000000085240000000000000c1012c8003044000000000330000180010000) (join1 0x2000100004251000000040c0e6c1908003744100000000000040210000000000 0x38000000002000252cc80000302000000000104880000000000000000c60000000000)) 1)) else (if i < 23 then (join16 (join4 (join1 0x402000000000000000088000000002a6004038680c5602181cf00009448082800003d021cdc00db3a5 0x140b95c08000000000000008400008014120000000000000c00000780016cb4145600002b0000000000000) (join1 0x4040000000000000000030081083046510550a804061c4e0d0ce3a5446800000000000a0000000000000 0x3bbd3000000000000000007078253cc9010000000000000040000008040000000000000000000000000000)) 1) else (join16 (join4 (join2 0xeadf80000342c8800e12810403ffc00002000003f0e76dc00d8000 0x15000000004000e6c1900000000000000000000000000000000000) (join2 0x520000000000000000012c8440044000000000210000000000000 0x28000003000006602001cf3b800040000000001002101c00d81ef)) 0x40)))) else (if i < 28 then (if i < 26 then (if i < 25 then (join16 (join4 (join1 0x280000000000000001003c311890e338000034000000000000041e713c0038000 0xd0000000000000000000000e07601c8000000000000000000000000ec000c0000) (join1 0x450000000000000000281401000000000000000000000000000000e180000000000 0x1ba000000000000000054280280066000000033000000000000000000000000c3fff)) 0x20) else (join16 (join4 (join2 0x2c00002a0092e02080100000000000000000000202300000000000000000000001000db00801580000ac0000000000000000010000000000804000000000000000000c00000000002290001003c361800e138000034900000280000141e7edc00d8000 (join1 0x4000000000000000010000000200000000000040007600c80000000000000000000000000000000000 0x1000900000000000000000000000014400500000000000000c0000000000000000000000000000000000000)) (join2 (join1 piece348 piece212) (join1 0x402000000000001ba00000008000000005428068004400000002104000808000000040010000043fb7 0x400000500c00290d808000000000000038282100000100000000000000400000f004002b010000000280000000000000))) 0x40)) else (if i < 27 then (join16 (join4 (join2 0xa80c2800610a400403868008602180872b8404485c0000003d02101c00d9121 0x2a413348856120000000000000c180807834404b5a08200002b0000000000000) (join2 0x34089a8b14710055008040018460d0ca1a5440000000000000a0000000000000 0x757f2d3ef9010000000000000040800008040000000000000000000000000000)) 1) else (join16 (join4 (join2 (join1 0x1000000000000000000019a000000080001000054080680184021080029840008580000000400101c00c9da3 0x50040000000000000000000000000000080009000000000001000c1300c0440054004000000300000180010000) 0x810000000000000000000001004000e0060000000000000000000800211001010800800000c00000000000000000000000050cc00000000000000000000003c282100000100000000000000408080f334002b180000000280000000000000) (join2 (join1 0xc00000000000000000000001040040820010000000004000e600d80003304000000000000040210000000000 0x110800000000000000000000000000000003284001001830000000000008b8000001000000001860000000000) (join1 0x21000000000000000000000021003116400500000000000000c1800000444000000800000000000000000000 0xae0200000000000000000000000000024018600000000000000000000004030000202000000000000000000000))) 1))) else (if i < 30 then (if i < 29 then (join16 (join4 (join2 0x3000000000000000000000000180100001000000000000000000600000cc0000060000000000000000000000000000006177000000000000030000364804500000008000000000b047d70180001000000340008180000000401f01c0000000 (join1 0 0x1ba0020040010400000540b8280106001800023000000000000000000001800d7da3)) (join2 0x9414600180000000000000000006000000000000000000000000000000000000000000e9acf06000000000000800008040000000000820000000a9143c0018000100000034000000000000000000000000000 (join1 0 0x1040000c000000000000000000000013c88580000000055028000006660c84833300000000000000080000000000000))) 8) else (join16 0x8000000000000000005000000000000000000004481041000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000556d3d2621040000000000000080800008400000000000000000000000000000000000000000008440b440000000000000000104a0d43044000000000000000000000001000000000000000000000000000000000000104000040000040000000000000000018888a821010005402004001c0201840220040000000000000000000000000000000c00000000080005040000000000000000004449403040000000000000000000000000000000900000000000000000000000000000000050cc00000000000000000000001a28518a840020000000000000800000a20000621808200002900000000000000000010000004030008c24020000000000000020a2452240000000000000000000000000000100050080000a4000000000000000000000000001000004020000000000012a00200008102000000402868018000180000804000858000000040010140056880 1)) else (if i < 31 then (join16 (join8 0x30000000000000000000003b007f0e00000000000000000000004fffffc00fbfff 0x1fcf8000000000000007d3c3c0f1e601fb8003334000000000000000000000000000) 1) else (join16 (join8 (join1 0x2800000004200660e0010c0000904000200000340e76dc00d81ef 0xc500800000000000c0001ffc0036c40000000003b0000000010000) (join1 0x251100000340c0e603928003774000000000000000000040000000 0x1aee00003000080000100000888040000000000000000180000000)) 1)))))

def rowGroup2 (i : Nat) : Nat := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then (join16 (join8 0x400000600000263f030000000000000020000000071400000000000003000003f000dbad851580000ac00000000000000000000000010000000402000000000000020000000000002800000006b00760e0010c0000914808280000341e7edc00dbfb7 0x3800003803d2ee4000000000000000001c0e084f1200400000000000001000000001000000000000000000000000000000000100000040048040400000000000001b8d00000082002510055283c061c400db8002574000000000000000000000000000) 1) else (join16 (join8 (join2 0x2808000004000660e0010c3b84004000000000150e701c00d81ef 0x2000120000c500000000020000c0001ffc4400440000000002f00000000c0000) (join2 0xa000000000000015140000034000e6039080000008400002000000000001c0000000 0x34000000000000622ed00003000c00000000000003100000000000000006c00000000)) 1)) else (if i < 35 then (join16 (join8 (join2 (join1 0x2ab147d7000000002000034000000000000047ff0000038000 0x40000000000000000000800000000c0000) (join1 0 piece40)) (join2 (join1 0x4000013891e3780000000000000000000000013c0000000 0x80000ec000000000000060000000000000000ec00000000) piece653)) 8) else (join16 (join8 (join2 (join1 0x402000000000000000000000800000005542b868004400000c3210400080800000016021018005b3a5 0x102b158080000000000000386821000001200000000000004000007804004b0100200002b0000000000000) (join1 0x38881000000520000000000000c0005ef84400440000000002d00000000c0000 0x10141040000000000000004050042001000000000000000000000008000000404000000280000000000000)) (join2 (join1 0x400000000000000000000000020000120000004001d6e2d880000008800002000000000001c0000000 0x8d0000000000000000000000003c400100000000000000c00000000000c0000060000000000000000000) (join1 0x4000000000000000000000000001046284000830006c000000000000070000008000000000cc00000000 0x2f02a000000000000000000000000088402000000000000000000000001600000500000000000000000000))) 1))) else (if i < 38 then (if i < 37 then (join16 (join8 (join2 0x1000000000000000000000002000004080001a840000006b00e60e1000c3b8c05485d000000341a701c00d9da3 0x180000000000000000000000002800334001e500000000000000c18280ff77406b7a28200002b0000000000000) (join2 0x41d480000000000000000019810400008a003100055081c0018400db8002574000000000000000000000000000 0xe6ef40000000000000000000007538213e58010000000000000040800000040000000000000000000000000000)) 1) else (join16 (join8 (join2 (join1 0x8280021000554098680184001048121840008580000000c02101c00d9121 0x3888920810012000000000000040000a784400440040000003b0000000010000) (join1 0x3e6d29020501200000000000004080007834404b180820000290000000000000 0x61531430c1000000000000000000000008040000420000000030000000000000)) (join2 (join1 0x2600588214100000000040008662d88002304000000000000000000040000000 piece92) (join1 0x6100353ce00100000000000000c1808000040000000000000000000000000000 0x2489c602000000000000000000000000040000020000000000000000000))) 1)) else (if i < 39 then (join16 (join8 (join2 (join1 piece380 piece151) (join1 0 0x20088040000000005542b8280066000048333000000000000000800001800d7da3)) (join2 (join1 piece386 piece297) (join1 0 0x1040000c00000000000000000001b813608580104000005408000010660d80002300000000000000000000000000000))) 8) else (join16 (join8 (join2 (join1 0x402000000000000020088082800210005442286801c000104022804000858000000040010140056880 0x1000102b1900800000000000000828b14811000000000000000000000000400040014020000290000000000000) (join1 0x100000000000000000000000001e6d7982050420000000000000808000aa400062180820000290000000000000 piece424)) 0x8000000000000080005000000000000000000004401001000000000000000000000000000000000000000000000000000000000000000000040ed00000000000000000000005128152ea000000000000000008000000000000000000000000000000000000000000100000000b4009400000000000000000104a054324000000000000000000000000000000000000000000000000000000000000010400005000004000000000000012801208088310000000400040018020180000004000000000000000000000000000) 1)))) else (if i < 44 then (if i < 42 then (if i < 41 then (join16 (join8 piece200 (join4 0x8000080400002085180000000078000000000000000c30000000000000000000000000000000 0x30000360800000000400000000000000000000000000003300000998000000007ff01c0007fef)) 0x1000) else (join16 (join8 (join1 0x3700000595cec6c000ec5b1c8000 0x8c000026a313930000180610000) (join4 (join1 0x4000000800000000210000000000 0x104038000203000000001c60000000000) (join1 piece14 0x12c8440054424000000000000000000000))) 0x1000)) else (if i < 43 then (join16 (join8 piece702 (join4 (join1 piece148 piece227) (join1 0x20000000000000000080408000000000000000000000001cf2b8402f9d88000000002101c0007ba5 0x30000000000010001dc08000000000000020c1b3400000000000000000000000087804004f434020000000000000000000))) 0x1000) else (join16 (join8 (join2 0xa000000000000000000000000000000000000000000000000003fc00007ea3003f000edc07d8000 0x15000000000000000000000000000000000000000000000000000000000015c0000000003b000000) (join2 0x2404000000000000000000000000000000000000000000013cc000014604000000001e70000000000 0xda0800000000000000000000000000000000000000000001cf000002f818000000000210000003fff)) 0x400))) else (if i < 46 then (if i < 45 then (join16 (join8 (join2 0x52e8c0000000000000000151057004100000008000000000000004000280000000000000037400005a4c2c2d0004591050000 0x1adb4e00000000002000200000000b000000000800000001000000000000000000000000003640000535840290000000000000) (join4 (join2 0x100010000000000000000000c0820000000050000000000000000e38000000000000000000000000000000 0x60471c0000000000000000000000000208000000000000000000000000000000) (join2 0xda080000000000000008082400000000000000000000000087088004f85c0200000002101c0007ba5 0x300000000000100010400000000000000020c1718000000000000000000000001cfa34402f5a4800000000000000000000))) 0x1000) else (join16 (join8 (join4 0x20000000000000030000364800300200400004000000603c3f0000000000033000009980000000401f01c00d7da3 0x20047000000000000008000080400002c8558800000005f93c3c001e601904833334000000000000080000000000000) (join4 0x615700c00000000000000000001fc00600408104000005d0c3c0018601980002334000000000000000000000000000 0xd9e8806c000000000000000000000013508180260000000000000000060c80000000000000000000000000000000000)) 1)) else (if i < 47 then (join16 (join8 (join4 (join1 0xa0000000600200040182800000000007038404b9d88200002d02101c00d9121 0x28c19200810020000000000000000008780400444240000003b0000000010000) (join1 0x346dab820111005500804001844090481a144000000000000080000000000000 0x711a143850010000000000000040000208440000000000000020000000000000)) (join4 (join1 0x22007188841100000000400086c3988002344000000000000000000040000000 piece103) (join1 0x65001c3670000000000000008060c08000000000000000000000000000000000 0x2099c700000000000010000100000000000000000000000000000000000))) 1) else (join16 (join8 (join4 0x400000000000000000000000000000000006200000000000000030080321100151090080000cc0000600040000000000000001000000000000000000000002008000000000000000000280000020080f3b8002b9d80000002c00101c00c9da3 (join1 0x200071800015000000004000e6c1900003744000000800000040210000000000 0x800000000000000000000000000000240006284000000030000000000048b8000203000000001860000000000)) (join4 (join1 0x40dc00000000000000000019803428218000110005408040018440908002144000000000000000000000000000 0x402440000000000000000000004010003800010000000000010000130000440000000000000000000000000000) (join1 0xe100000000000000000000010500001640000000000040000000c80000004000000000000000000000000000 0xa71280000000000000000000000000000018300000100180000000000000030000000000000000000000000000))) 1)))))

def rowGroup3 (i : Nat) : Nat := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then (join16 (join8 (join4 0xc00000004000000864020000000000000020068502040000000000000000000000000001000d0080000a4000000000000000000000000100000000020000000000000200a004080060020004028280000000000a28000629d88200002d0010140056880 (join1 0x4000000000000000001cedbb820114005402004001c08090402a404000000000000000000000000000 0x103d100000000000000000013a351851000000000000000000000000400000000000000000000000000000)) (join4 (join1 0x40dc00004000000000000012801228118b80000000400040018080180000004000000000000000000000000000 0x400000002c003500000000000000000001381508d0000000000000000000000000000000000000000000000000000000) (join1 piece372 0x200000000000002100040000000000000000004100040400000000000000000000000000000000000000000000000000000000))) 1) else (join16 (join8 (join4 (join2 0x205a080000000000000080000000000200040382800000000007000004b8180200003f021018005b3a5 0x100010400000000000000008c0000001002000000000000000001cf80000444040000002d00000000c0000) (join2 0x10295000000000000000003068218000010055028040004440000c3a144000000000000020000000000000 0x1400000000000000000070181420010500000000000000c0004208440000000000000080000000000000)) (join4 (join2 0x940000000000000000000000008000102000000400056c21800000008c00002600000000001c0000000 0x402800000000000000000000000000042a4000030000c000000000000170000058000000000cc00000000) (join2 0x840000000000000000000000003e400010000000000180e0d08000000080000000000000000000000000 0x2b40200000000000000000000000018c600000080000600000000000000600000000000000000000000000))) 1)) else (if i < 51 then (join16 (join8 (join4 (join2 0x100000080000008200400000000000000000000000c2800000000300000e000004003fc02007e00003f1e7edc00d8000 piece209) (join2 0x1000000000400000000000000000000000010000000000000000000010c8000014404000000200000000000000 0x100000000da08000000000002008000000000000000000280000000000f000002b8180000002c0010000043fb7)) (join4 (join2 0x1a00000a002cbc000000000000000000c00000008082010001003c0618000138000034000000000000000000000000000 piece242) (join2 0x400400100000000000000000004010002000050000000000000000000000440000000000000000000000000000 0x400000400c0029400000000000001b803028218000010005428040004440000002144000000000000000000000000000))) 0x40) else (join16 (join8 (join4 (join2 0x10000002092080000000000020080080400200000040282800000000000080004085c0200002d0010140056880 0x30000000100000001000000000000000000a016180850020000000000000000000a20000621a4820000290000000000000) (join2 0x102950000000000000000008a8b3881110005402004001c000104022404000000000000000000000000000 0x14000000000000000000157f3d1241040000000000000080800008400000000000000000000000000000)) (join4 (join2 0x400000001c00214000000000000012800228118990000000400040018000180000004000000000000000000000000000 0x40ec00140000000000000000001138150ac0000000000000000080000000000000000000000000000000000000) (join2 0x104000061000400000000000000000051080c0610000000000000000020080000000000000000000000000000000000 0x200000000000002100000000000000000000004100042420000000000000000000000000000000000000000000000000000000))) 1))) else (if i < 54 then (if i < 53 then (join16 (join1 0xfffc00000000000000000000000000000000000000000001ffc0037efe1c5f5f002f0210000000000 0x10c000081400020a000101e7edfb7dbfff) 2) else (join16 (join2 (join1 0x30c47c0c0627860313c30000000000000 0x1cf3b8372f9d8595cec2c02101c0000000) (join1 0x10c000081400020a000101e701c0718000 0xec1b0c1def)) 8)) else (if i < 55 then (join16 0x3fffffffff0000208558000000007860003f000000000c333001009980804cc047ffeddb0d7fef 1) else (join16 0x3a300000000000400076520000000000000023000000000000000000000000000029e000d93c041492000a4000000000000000000000000000000000021105700010000000080000000000050400028000000000c30000100808080400040214591057ba56f85c80000000000c000c10000000000000001810edd000400000000000000000000002010010109008000000000000000000041a0c00000000000000000000000b4000000028c5da8000000000000000000000001efab8776f9d8db5c6c2d02101c0000000 4)))) else (if i < 60 then (if i < 58 then (if i < 57 then (join16 (join2 (join1 0x10c000885400520a002901e701c0718000 0x88010085808042c04021eddb0c1def) (join1 0x30c4740c0622860311430000000000000 0x1cf330362f1805158c0280000000000000)) 2) else (join16 0x283000000000000000000000002c00000000a315600000000000000000000000007be8c0d9bc6014d6100a40000000000001ad172000000000030003040000000000000006043358001000000000000000000000008044000424800000000000000000000100000000000000000000000415c010400000002020800000001410000a00000000030c22004021602010b010085174415ee9412e8c000000000010001db58000000000000008c0824000000000000000000000000a7800374f81c5a4c002d0210000000000 2)) else (if i < 59 then (join16 (join4 0x7fffffffffe6f1ffec333346000000000000c00001800d0000 0x7f0e000000000000000000000007ffffc00fb3ef) 0x10) else (join16 (join4 (join1 0x3e0000000020002d2cd8000034200800e100104880140000000000170e701c0018000 0x2000100004251000000040c0e6c19080037440000000000002c00000000c0000) (join1 0x520000000000000000012c8003044000000000210000000000000 0x28000003000006602001cf0000804000200000100216dc00d81ef)) 0x20))) else (if i < 62 then (if i < 61 then (join16 (join4 (join1 0x4040000000000000000038081083046536554ab8686dc4e0d8ce3a5446c00000000002f0000180050000 0x3fbf3000000000000000007878253cc9012000000000000040000008040040000020000290000000000000) (join1 0x4020000000000000000080000000028000003040005602001cf000090480828000014021cdc00db3a5 0x100b95c08000000000000000400000004120000000000000c00000780016cb4145600002b0000000000000)) 0x10) else (join16 (join1 0xdfef800030400880c2101ffc88b7c40000000003f02101c0018000 0x279000000342c0e60f9290c3774804000200000340e76dc00d81ef) 2)) else (if i < 63 then (join16 0x1fff8000000000000007d3c3fbf1ff0ffb800333400000000000004fffffc00fbfff 1) else (join16 0x3c00003e03d2ee63f0300000000000001e0e084f1271400000000000003000003f010dbad851580000ac00000000000000000100000050048040402000000000001bad00000082002790055283eb61f60edb90c2574914808280000341e7edc00dbfb7 1)))))

def rowGroup4 (i : Nat) : Nat := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then (join16 (join4 (join2 (join1 0x38081209167124000000400180401082084440400000000002f0000000000000 0x26009a8216100055409868018460d848121040000000000000c0000180050000) (join1 0x4112043ad9000000000000000000000000000000000000000000000000000000 0x7f6d2d3ce5012000000000000040800008040040000020000290000000000000)) (join2 (join1 0x808200020084000030000000020008708800440040000001002101c0018000 0x4080001000000000400086001000023840008580000000400101c00c1121) (join1 0x2041124004602000000000000000008008044040420820000030000000000000 0x20003100000100000000000000c180007034000b180000000280000000000000))) 0x20) else (join16 (join4 (join2 (join1 0x110800000000000000000000000000000003a84001001c301800e1380008bc000001000000141a701c0018000 0xc00000000000000000000001040040820010000000004000e600d800033040000000000000400000000c0000) 0x8400000000000000000000008400c45100140000000000000306000001100000000000000a0000000000000000000000000ae0240000000000000000000000000024a18e00000000000000000028004034040202820000030000000000000) (join2 0x40000000000000000000668000000200004000150201a006100040000a61000216000000010004070010768c000000000005004000000000000000000000000000008000100000000000000000000c0440054004000000200000000000000 (join1 0x2000000000000000000000004010003001000000000000000000000008440000420000000000000000000000 piece352))) 0x20)) else (if i < 67 then (join16 (join4 (join2 0x9c14600190000000000000000006000000000000000000000000000000000000000000edbef06000000000000800008440000000000820000000ab147d7018000100000034000000000000040000000000000 (join1 0 0x1040000c000000000000000000000013e8858010400005542b828016660d848333000000000000000800001800d0000)) (join2 0x3000000000000000000000000100100000000000000000000000600000cc00000600000000000000000000000000000020570000000000000300003608045000000080000000009043d30180001000000340008180000000401f01c0000000 (join1 0 0x1ba000004000000000054080280006000000023000000000000000000000000c7da3))) 0x80) else (join16 0xc00000000080005040000000000000000004449401040000000000000000000000000000000900000000000000000000000000000000050cc000000000000000000000018285182000000000000000000800000a20000221808000000800000000000000000010000004030008424020000000000000020a245204000000000000000000000000000000005008000020000000000000000000000000001000004020000000000012a0000000800000000040004801800010000080400085800000004001014000688080000000000000000050000000000000000000044810430400000000000000000000000000000000000000000000000000000000000000000002100000000000000000000005f6d3d2ea5042000000000000080800008400040000020000290000000000000000000000000008440bc40000000000000000124a0d43244000000000000000000000001000100000080000a4000000000000000000010400004000004000000000000000001a888a831210005442286801c020184022004000000000000040000100050000 0x10))) else (if i < 70 then (if i < 69 then (join16 (join4 (join1 0x140bd5e08000000000000008400008014120000000400000c00000780017cbc1c5e00002f0010000000000 0x88000000002a6004038280c5602181cf00008440002000003d021cdc00db3a5) (join1 0x3bfd700000000000000000707825bec9010000000040000040000008044000000000000000000000000000 0x30081001046510550a804061c4e0d0ce3a5446800000000000a0000000000000)) 2) else (join16 (join4 (join2 (join1 0x2041924087602400000000000000008008044040424820000030000000000000 0x2a003188861120000000400080c19000703c404b9d80200002d00101c0000000) (join1 0x88000000200a4000030000000020008708800440000000003d02101c0018000 0x2004000040000004018280006001800023000000000000000000001800d1121)) (join2 (join1 piece185 piece186) (join1 0x3008120104710000000040018040108208444000000000000020000000000000 0x2400180000000055008000000460c04812100000000000000080000000000000))) 8)) else (if i < 71 then (join16 (join4 0x617700c00000000003000036481ff00600408104000005f0ffff0186019800033340009980000000401f01c00d7da3 0xf9ecf06c000000000008000080400013d8d58826000005f93c3c001e661d84833334000000000000080000000000000) 1) else (join16 (join4 (join2 0x810000000000000000000001004000e0062000000000000000000800211001010900800000c00000000000000000000000050dc00000000000000000000003c282180001100000000400180409080f3bc402b9d80000002c00101c0000000 (join1 0x19a000000000000000054080280084020080021000000000000000000000400c9da3 0x50040000000000000000000000000000000001000000000001000c1300c0440014000000000300000180010000)) (join2 (join1 0x21000000000000000000000021003196401500000000400080c1900000444000000800000000000000000000 0xaf0200000000000000000000000000024018600400000000000000000004038000203000000000000000000000) (join1 0xc000000000000000000000010400400000000000000040006600c80003304000000000000040210000000000 0x10800000000000000000000000000000003280001001830000000000008b0000000000000001860000000000))) 4)))) else (if i < 76 then (if i < 74 then (if i < 73 then (join16 (join4 (join2 0xc00000000080005040000000000000000004469523440000000000000000000000000000000900800000000000000000000000000000050dc00000000000000000000001a28518a860020000000400180801000a28040629d88200002d0010140000000 (join1 0x4020000000000012a00200008100000000402828010000080000004000008000000040000100056880 0x400000100c00230900800000000000000828110880000000000000000000000000000040010020000290000000000000)) (join2 (join1 piece269 0x200000000000000000140000000000000000000112041850000000000000000000000000000000000000000000000000000000) 0x8440b440000000000000000104a0d4100400000000000000000000000100000000000000000000000000000000000010400004000004000000000000000001888088200000054020000004020084022004000000000000000000000000000)) 4) else (join16 (join4 (join2 (join1 0xc84f8000000008000000010400b7c00000000002f0000000000000 0x229000000342c0800e128000034800000200000140e76dc00d8000) (join1 0x1500000000400080c0100000000000000000000000000000000000 0x6601800000000000000000000000000000000000)) (join2 (join1 piece49 piece65) (join1 0x28000003000000002001cf08800040000000001002101c0018000 0x66000000033000000000000000000000000c01ef))) 0x80)) else (if i < 75 then (join16 (join4 0x4000000000000000000000001d803200000000000000000000000000000000000000000000000001000940000000000000000000000016400500000000400000c00000000000000000000000000000000000000000040000000002000000000000000000003000000000008a4000400f0d8600384e00000d20000008000005079fb70036000000000b00000a8024bc08200400000000000000000000808c000000000000000000000040037c02005e00002f0000000000000 (join2 (join1 piece212 piece348) 0x6e8000000000000000150a00a001100000000840000000000000000000000010fedc00000400000500c00294da08000000000000038282180000100000000400000400000f004402b8180000002c0010000000000)) 0x80) else (join16 (join4 (join2 (join1 0x88082000200a4000030000000020008708800440040000003d02101c0018000 0x2004080061000004018680086001800023840008580000000400101c00d1121) (join1 0x2041124085602000000000000000008008044040420820000030000000000000 0x2a003108840120000000000000c180007034004b180020000290000000000000)) (join2 (join1 0x3008120914710000000040018040108208444000000000000020000000000000 0x24009a8210100055008040018460d04812104000000000000080000000000000) (join1 piece185 0x756d2d3461010000000000000040800008040000000000000000000000000000))) 2))) else (if i < 78 then (if i < 77 then (join16 (join4 (join2 0x400000000000000000004a80080002040800000100a1a006000060000201000216000000010004050015a20000000400000100c0023492080000000000000082891c89000000000000000000000000000404001c0200002d0000000000000 0x14330000000000000000000000068a1442210008000000000000200000288000188600080000a40000000000000000300000000020001410000000000000000001112582c1000000000000000000000000000000024800000000000000000000) 0x84000000000000000000000155b4f49084100000000000000202000021000000000000000000000000000002000000000000000001400000000000000000001120412400000000000000000000000000000000000000000000000000000000000000410000100000000000000000000000062222a0840400150080100070080610088010000000000000000000000000000000000000000021102d5000000000000000004128358e11000000000000000000000000404000000000000000000000000000) 2) else (join16 (join8 (join1 0xc500800000400000c0001ffc0037c40000000003f0210000018000 0x2800000000200660e0010c0000804000200000340e76dc00d81ef) (join1 0x1aef000030000880021000008880400000000000000001c0000000 0x251000000340c0e601928003774000000000000000000000000000)) 2)) else (if i < 79 then (join16 (join8 (join2 (join1 0x20000c0008000000200000000030c000040000000000270000000000000 piece133) piece648) (join2 (join1 0x3e0000000000002006d00000000000000000000003140000000000000000000000000 0x4229000003000c08002108000000800000200000000006dc0000000) piece649)) 8) else (join16 (join8 0x7ff3ffff006600006c333340000000000000c7ff01800fb3ef 0xc0000ffffffff800000060000000000000000ffc0000000) 1)))))

def rowGroup5 (i : Nat) : Nat := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then (join16 (join8 (join2 (join1 piece162 0x101410400000000000000040500420010000000000000000000000080000004040000002b0000000000000) piece677) (join2 (join1 0x4000000000000000000000000001046296000830006d8002108000000f8000028000000000cdc0000000 0x2f82a0000000000000000000000008884020000000000000000000000016c0000560000000000000000000) piece674)) 4) else (join16 (join8 (join2 0x8000010200004000000001a003980040000ee1000216000000010004070030768c000000000001000000000000000000000000000000000000a840000000300000e0000c0888054005000000341a701c0018000 (join1 0x80000000000000000000000000000024001e0000000000000000002800c474040622820000030000000000000 0x1000000000000000000000000028003100000500000000000000c18000f374002b180000000280000000000000)) (join2 (join1 0x4114800000000000000000000000000008003100001001c0018000138000474000000000000000000000000000 0xd000000000000000000019810400008200100005408040018400d80002104000000000000000000000000000) (join1 0xa62240000000000000000000004010003a18000000000000000000000000000000000000000000000000000000 0x40ed00000000000000000000003528211440010000000000000040800000040000000000000000000000000000))) 2)) else (if i < 83 then (join16 (join8 (join2 (join1 0x3888920810012000000040000040000a784440440040000003f0210000018000 0x8280021000554098680184001048121840008580000000c00101c00d1121) (join1 0x61531432c1000000000000000000000008044000420800000030000000000000 0x3e6d29000501200000000000004080007834004b180020000290000000000000)) (join2 (join1 piece94 0x2600588214100000000040008660d80002304000000000000000000000000000) (join1 0x2489c602000000000000000008000000040000020000000000000000000 0x6100353ce00100000000000000c1800000040000000000000000000000000000))) 2) else (join16 (join8 piece200 0x380003e0c00002085580000000078000000000000000c33300000998000000007ff01c0007fef) 0x100))) else (if i < 86 then (if i < 85 then (join16 (join8 piece632 (join1 0x13cc47c054627800000001e70000000000 piece14)) 0x200) else (join16 (join8 piece702 (join1 0x200000000000000020c5da8000000050000000000000001efab8402f9d88000000002101c0007ba5 0x30000000000010001dc08000000000000060c3b74000000000000000000000000a7804004f434020000000000000000000)) 0x100)) else (if i < 87 then (join16 (join8 (join1 0x1f0000000000000000000000000000000000000000000000000037c00005f5f002f0000000000000 0x80000020a00010000edfb7d8000) (join1 0xfe0c00000000000000000000000000000000000000000001ffc00002fe1c000000000210000000000 0x10c0000014000000000001e70000003fff)) 0x200) else (join16 (join8 0xffffff8000 0xfff0000003fff) 0x100)))) else (if i < 92 then (if i < 90 then (if i < 89 then (join16 (join8 (join1 0x100000000000000000000000000000000000000000000000000090000028a40014000edfb7d8000 0x1e0000000000000000000000000000000000000000000000000036c0000575b002b0000000000000) (join1 0x200000000000000000000000000000000000000000000010c0000014808000000001e70000003fff 0xfc0c00000000000000000000000000000000000000000001ffc00002f614000000000000000000000)) 0x100) else (join16 (join8 piece737 (join2 (join1 0x10001da08000000000000000c0824000000000000000000000000a7800004f81c020000000210000000000 0x80820000000050000000000000000c308800008580000000002101c0007ba5) 0x8315600000000000000000000000007be8c000bc60000000000000000000000000030000000000010001040000000000000006043358000000000000000000000000008044000424800000000000000000000)) 0x200)) else (if i < 91 then (join16 (join8 piece718 (join2 (join1 0x10c0008054005000000001e70000000000 piece3) (join1 0x30c474000622800000000000000000000 piece12))) 0x200) else (join16 (join8 piece720 (join2 (join1 piece197 0x2005580000000000000000000000000003300000180000000000000000000000) (join1 0 0x80000000000050000000000000000c30000000000000000000000000007fef))) 0x800))) else (if i < 94 then (if i < 93 then (join16 (join8 piece739 (join2 (join1 0x20000000000000000080820000000050000000000000000c308800008580000000002101c0007ba5 0x10001d808000000000000000c0824000000000000000000000000a7800004f014020000000000000000000) (join1 0x20c5588000000000000000000000001efa30402f180800000000000000000000 0x30000000000010001040000000000000006043350000000000000000000000000008040000424000000000000000000000))) 0x100) else (join16 (join8 (join4 (join1 0x28c19200810020000000000000000008780440444248000003f0210000018000 0xa0000000600200040182800000000007038004b9d80200002d00101c00d1121) (join1 0x711a143a50010000000040000040000208444000000000000020000000000000 0x346dab800111005500804001844090481a144000000000000080000000000000)) (join4 (join1 piece105 0x22007188841100000000400086c1980002344000000000000000000000000000) (join1 0x2099c700000000000018000108000000000000000000000000000000000 0x65001c3670000000000000000060c00000000000000000000000000000000000))) 2)) else (if i < 95 then (join16 (join8 (join4 (join2 (join1 0x100010400000000000000000400000010000000000000000000000080000004040000002f0000000000000 piece124) piece654) (join2 (join1 piece223 piece155) piece655)) (join4 (join2 (join1 0x40280000000000000000000000000004020000000000000000000000017c00005e0000000000000000000 0x286000030000c000200000000080000020000000000cdc0000000) piece642) (join2 (join1 0x2bc02000000000000000000000000888000000000000000000000000000000000000000000000000000000 0x104601000080000618000108000000680000000000000000000000000) piece637))) 8) else (join16 (join8 (join4 0x603c3f000000000000000000000000000047ff01800fb3ef 0x7f93c3c0006600006c33334000000000000080000000000000) (join4 0xe7f0e1c000000000000000000000000ffc0000000 0xc0000f180f1f38000000600000000000000000000000000)) 1)))))

def rowGroup6 (i : Nat) : Nat := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then (join16 (join8 (join4 (join2 (join1 0x1cf00000040000000003c02100000d8000 piece70) piece636) (join2 (join1 0x20001000000500000000400000c0000000444000000000000040000000000000 0x20000400080000002000000000104000000000000000000000000000000) piece658)) (join4 (join2 (join1 0x28100003000000002000000000800000200000000006dc0000000 0x60000000000000002400000000000000000000003040000000000000000000000000) piece660) (join2 (join1 0x4201000000000c08000108000000100000000000000000000000000 0x380000000000002004c00000000000000000000000000000000000000000000000000) piece663))) 4) else (join16 (join8 (join4 (join2 (join1 piece124 0x100010400000000000000000400000010000000000000000000000080000004040000002b0000000000000) piece668) (join2 (join1 piece155 piece223) piece675)) (join4 (join2 (join1 0x286000030000c000200000000090000028000000000cdc0000000 0x40280000000000000000000000000004020000000000000000000000016c0000560000000000000000000) piece673) (join2 (join1 0x400000000000000000000000000104601000080000618000108000000680000000000000000000000000 0x2b802000000000000000000000000888000000000000000000000000000000000000000000000000000000) piece669))) 4)) else (if i < 99 then (join16 (join8 (join4 (join2 0xa000000000c0000380000000020000008000005079fb70036000000000100000080000008200400000000000000000000000c000000000000000000000040037c02005e00002f0000000000000 piece651) (join2 (join1 piece203 piece307) 0x8000000000000000000000a000000000000000000000000000000000000010fedc00000000000100000000da08000000000000008000000000000000000000000000000f000002b8180000002c0010000000000)) (join4 (join2 0x4000000000200000000000000000000300000000000804000400f018600004e00000d000000000000000000000000000000000a00000a0024bc00000000000000000000000000808000000000000000000000000000000000000000000000000000000 piece665) (join2 (join1 piece210 piece330) 0x6e0000000000000000150a000001100000000840000000000000000000000000000000000400000400c00294000000000000000003028218000010000000040000040000000044000000000000000000000000000))) 0x80) else (join16 (join8 (join4 (join2 (join1 0xc000800000000000000001040037c00000000002f0000000000000 0x2800000000200000e000000000800000200000140e76dc00d8000) piece645) (join2 (join1 0x208000000000000000010000000000000 0x10c0000004000000000200000000000000) (join1 0x1cf0000004000000000100210000018000 0xc01ef))) (join4 (join2 (join1 0x84f00000000080000000000008000000000000000000000000000 0x201000000340c08000128000034000000000000000000000000000) piece633) (join2 (join1 piece43 piece63) (join1 0x280000030000000020000008800000000000000000001c0000000 0x6600000003300000000000000000000000000000)))) 0x80))) else (if i < 102 then (if i < 101 then (join16 (join8 (join4 (join2 0x80000000000800000100a0a000000000000200000216000000010004050015a2000000000000010000002092080000000000000080080400000000000000000000000000000004001c0200002d0000000000000 (join1 piece421 0x100000000000000000000000000a004000040020000000000000000000a2000062180020000290000000000000)) (join2 (join1 0x10295000000000000000000028318811000000000000000000000000404000000000000000000000000000 0x88082800010005402004001c000104022004000000000000000000000000000) (join1 piece215 0x146d390001040000000000000080800008400000000000000000000000000000))) (join4 (join2 0x400000000000000000004a00080002040000000100010006000060000001000000000000000000000000000000000400000000c00214000000000000000000028118890000000000000000000000000004000000000000000000000000000 (join1 piece251 0x40cc00000000000000000000001028110880000000000000000080000000000000000000000000000000000000)) (join2 (join1 piece272 piece368) (join1 piece493 piece261)))) 2) else (join16 (join8 (join4 (join2 (join1 0x8808200000020000000000000000008700000440040000003d0210000018000 0x20000004018280000000000000800008580000000400101c00d1121) (join1 0x2041100081000000000000000000000008044000420800000030000000000000 piece125)) (join2 (join1 0x3008100810010000000040000040000208444000000000000020000000000000 piece113) (join1 piece177 0x346d290001010000000000000040800008040000000000000000000000000000))) (join4 (join2 (join1 piece75 0x200408004100000000040008600180002304000000000000000000000000000) (join1 piece97 0x20003108800100000000000000c1800000040000000000000000000000000000)) (join2 (join1 piece86 0x2400180210000000000000000060c00000000000000000000000000000000000) (join1 piece80 piece164)))) 2)) else (if i < 103 then (join16 (join8 0x4000000000000000000000008000000000000a00000000ac01d838004300002050000800000d079fb70036fedc0000010000018000009cfe0c00000000000000800000001c500000000400000c00000fc0037ebe1c5e00002f0010000000000 0x400000100120000000000000000006e3400000000009440154a0f018710036e00095d000000000000000000000000000000000e00000e00f4bf9400000000000000000703821be48010000000040000040000000044000000000000000000000000000) 2) else (join16 (join8 (join2 (join1 0x80000000000000000000000000000024001e8040000000000000002800c47c040627820000030000000000000 0x1000000000000000000000000028003180001500000000400080c19000f3fc402b9d80000002c00101c0000000) 0x8000010000000000000000a001980000000cc0000000000000000000000030768c0000000000010000000000000000000000000000000000002800000000300000e0000c0880014000000000341a701c0018000) (join2 (join1 0xa72240000000000000000000004010003a18000000000000000000000000000000000000000000000000000000 piece340) (join1 0x4014800000000000000000000000000000003100001001c0018000138000474000000000000000000000000000 0xc000000000000000000019810400000000000005408000000400c80002100000000000000000000000000000))) 8)))) else (if i < 108 then (if i < 106 then (if i < 105 then (join16 (join8 0x200670000000000000380003e4c00302e8558800400005ff3ffff01e6019048333340009980000000c01f01c00d7da3 0xdffdf06c00000000000000000001fc13708588364000005d0c3c0018661d80002334000000000000000000000000000) 1) else (join16 (join8 (join2 (join1 0x3e6dab82071120000000400180409000783c404b9d88200002d00101c0000000 0x61539638d1000000000000000000000008040040424000000030000000000000) (join1 0x554098680004000048121040000000000000c02101800d9121 0x3888100000012000000000000040000a784400440000000003b0000000010000)) (join2 (join1 0x610035bef01100000000400080c1908000044000000000000000000000000000 0x2489e602400000000000000000000000040000020000000000000000000) (join1 0x2600580004000000000000008662d88002300000000000000000000040000000 piece92))) 4)) else (if i < 107 then (join16 (join8 (join2 (join1 0x100000000000000000000000001e6dfb82071420000000400180809000aac040629d88200002d0010140000000 piece426) (join1 0x4020000000000000200880008000000054422828004000004022004000008000000040000100056880 0x1000102b1900800000000000000828310001000000000000000000000000400040010020000290000000000000)) (join2 (join1 piece341 0x200000000000002000140000000000000000000110040850000000000000000000000000000000000000000000000000000000) 0x100000000b4009400000000000000000104a054320000000000000000000000000000000000000000000000000000000000000010400004000004000000000000012801208088300000000400000010020080000004000000000000000000000000000)) 4) else (join16 (join8 (join2 (join1 0x2808000000000000e0010c0880004000000000110e701c0018000 0x400066000000033040000000000001402100000d81ef) (join1 0x20000c0000000000200000000030c000040000000000270000000000000 0x20001000000500000000000000c0001cf04400040000000002800000000c0000)) (join2 (join1 0xa0000000000000150400000340008000100000000040000000000000000000000000 0x100000000000e6039080000008000002000000000001c0000000) (join1 0x340000000000002006d00000000000000000000003100000000000000000000000000 0x4228000003000c00000000000000000000000000000006c00000000))) 2))) else (if i < 110 then (if i < 109 then (join16 (join8 (join2 (join1 0x102b55a080000000000000386821800001200000004000004000007804404b8180200002f0010000000000 0x5542b868004400000c3210400000000000016021018005b3a5) (join1 0x101410400000000000000040500420010000000000000000000000080000004040000002c0000000000000 0x38881000000520000000000000c0005ef84400440000000002900000000c0000)) (join2 (join1 0x8d4000000000000000000000003e400100000000400000c00000000000c0000060000000000000000000 0x120000000001d6e2d880000008800002000000000001c0000000) (join1 0x2f42a000000000000000000000000088402000000000000000000000001700000580000000000000000000 0x1046284000830006c000000000000060000000000000000cc00000000))) 2) else (join16 (join8 (join2 0x8022020a000840015108a1a007000041008a01000216000000010004050015a200000000000001000102b5920800000000000000828b1c81100000000000000000000000040404001c0200002d0000000000000 (join1 piece425 0x100000000000000000000000001e6d7900050420000000000000808000aa400062180020000290000000000000)) 0x103b4000000000000000000000144a054b2800000000000000002000000000000000000000000000000000000020000000000000200014000000000000000000011004024000000000000000000000000000000000000000000000000000000000000004100001400000000000000000004a004820220c4000000100010006008060000001000000000000000000000000000000000400000002d00254000000000000000004128158e90000000000000000000000000004000000000000000000000000000) 2)) else (if i < 111 then (join16 (join8 (join4 0x20067000000000000008000084400002e8558800400005ff3ffff01e6019048333340000000000000c00001800d0000 0x3000036080030000040000000000000003b0000000000033000009980000000401f01c00c7da3) (join4 0xddf8806c000000000000000000000013708180364000000000000010060d80000000000000000000000000000000000 0x205700c00000000000000000001fc00400408000000005d0c3c0018601900002334000000000000000000000000000)) 0x10) else (join16 (join8 (join4 (join1 0x80000000000000000000000000000024000ea840000000300000e0280048bc040203820000171a701c0018000 piece144) (join1 piece308 piece311)) (join4 (join1 0xa712c0000000000000000000000000000a183000001001c0018000138000034000000000000000000000000000 piece300) (join1 piece332 piece338))) 0x20)))))

def rowGroup7 (i : Nat) : Nat := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then (join16 (join8 (join4 (join1 0x3e6dab820711205540986801844090481a1440400000200002d0000180050000 0x791a1438d10120000000000000400002084400400000000002b0000000000000) (join1 0x7038400b9d88000002c02101c00c9121 0x20c1920000000000000000000000000878040044424000000130000000010000)) (join4 (join1 0x67001c3ef4000000000000008060d88000000000000000000000000000000000 0x2099e700400000000010000100000000000000000000000000000000000) (join1 0x20007180001100000000400086c3908002344000000000000000000040000000 piece103))) 0x10) else (join16 (join8 (join4 (join1 0x4000000000000000001eedbb820714205442286801c08090402a4040400000200002d0000100050000 piece240) 0xc00000004000000064020000000000000020068500040000000000000000000000000000000d0080000200000000000000000000000001000000000200000000000002008004080000000000000080000000000a28000229d88000000c0010140006880) (join4 (join1 piece373 0x200000000000002100040000000000000000004100040c80000000000000000000000000000000000000000000000000000000) (join1 0x40dc00004000000000000012801028118200000000400040018080100000004000000000000000000000000000 0x400000002c00350000000000000000000138150850000000000000000000000000000000000000000000000000000000))) 0x10)) else (if i < 115 then (join16 (join8 (join4 (join2 (join1 piece237 0x5542b868004400000c32104000000000000060000180050000) (join1 piece223 piece157)) (join2 (join1 0x5a080000000000000000000000000000000000000000000007000000b818000000030010000000000 0x10021000001b3a5) (join1 0x100010400000000000000000400000000000000000000000000000080000004040000002c0000000000000 0x80000000000000000000000000001cf00000040000000000000000000c0000))) (join4 (join2 (join1 piece225 0x12000000000180e0d88000000080000000000000000000000000) (join1 0x2f402000000000000000000000000088000000000000000000000000000000000000000000000000000000 0x1046004000800006c0000000000000600000000000000000000000000)) (join2 (join1 0x940000000000000000000000000000100000000400000c00000000000c0000060000000000000000000 0x56020000000008000002000000000001c0000000) (join1 0x28000000000000000000000000000402000000000000000000000001700000580000000000000000000 0x2800000300000000000000000000000000000000000cc00000000)))) 0x20) else (join16 (join8 (join4 (join2 (join1 0x2808000000000000e000000880000000000000100e701c0018000 piece27) (join1 0x20000c00000000002000000000104000040000000000070000000000000 piece130)) (join2 (join1 0x10c0000004000000000010000000000000 0x1002100000181ef) (join1 0x208000000000000000200000000000000 0x1cf00000040000000000000000000c0000))) (join4 (join2 (join1 0xa0000000000000100400000340008000100000000000000000000000000000000000 piece41) (join1 0x340000000000002004d00000000000000000000000100000000000000000000000000 piece77)) (join2 (join1 piece61 piece22) (join1 piece45 piece55)))) 0x20))) else (if i < 118 then (if i < 117 then (join16 (join8 (join4 (join2 (join1 0x2ab147d7000000002000034000000000000040000000000000 0x4000000000000000000080000000000000) (join1 0 piece39)) (join2 (join1 0x7ff0000038000 0xc0000) (join1 0 0x33ef))) (join4 (join2 (join1 0x40000138010378000000000000000000000000000000000 0x80000ec0000000000000600000000000000000000000000) piece640) (join2 (join1 0x90e0000000000000000000000000013c0000000 0xec00000000) piece650))) 0x80) else (join16 (join8 (join4 (join2 (join1 0x400000000000000000000000800000005542b868004400000c32104000000000000060000180050000 piece235) (join1 piece157 piece223)) (join2 (join1 0x2000000000000000000000000000000000000000000000000000000080800000010021000001b3a5 0x58080000000000000000000000000000000000000000000007000000b010000000030000000000000) (join1 0x80000000000000000000000000001cf00000040000000000400000000c0000 0x10001040000000000000000040000000000000000000000000000008000000404000000280000000000000))) (join4 (join2 (join1 0x2000012000000000180e0d88000000080000000000000000000000000 piece224) (join1 0x4000000000000000000000000001046004000800006c0000000000000600000000000000000000000000 0x2f002000000000000000000000000088000000000000000000000000000000000000000000000000000000)) (join2 (join1 0x40000000000000000000000000000000000000400056020000000008000002000000000001c0000000 0x900000000000000000000000000000100000000000000c00000000000c0000060000000000000000000) (join1 0x2800000300000000000000000010000008000000000cc00000000 0x28000000000000000000000000000402000000000000000000000001600000500000000000000000000)))) 0x10)) else (if i < 119 then (join16 (join8 (join4 (join2 (join1 0x102b50000000000000000008283188110000000000000000000000004040400000200002d0000000000000 0x88082800210005442286801c000104022004000000000000040000100050000) (join1 piece216 0x1e6d390005042000000000000080800008400040000020000290000000000000)) (join2 0x80000000000000000000002000000000000200000216000000010004050001a2000000000000010000000092080000000000000080080400000000000000000000000000000000001c0200000c0000000000000 0x40000000000000000000000000200100000000000000000000000000028800008860000000020000000000000000030000000000000001000000000000000000001218001000000000000000000000000000000024800000000000000000000)) (join4 (join2 (join1 piece276 piece369) (join1 piece493 piece265)) (join2 0x400000000000000000004a00000002000000000100010006000040000001000000000000000000000000000000000400000000c00214000000000000000000028118810000000000000000000000000004000000000000000000000000000 (join1 piece251 0x40cc00000000000000000000001028110000000000000000000080000000000000000000000000000000000000)))) 0x20) else (join16 (join8 (join4 (join2 (join1 0xa840000000300000e000000888000001000000141a701c0018000 piece110) (join1 0x80000000000000000000000000000024000e00000000000000000028004034040202820000030000000000000 piece136)) (join2 (join1 piece306 piece190) (join1 piece71 piece309))) (join4 (join2 (join1 0x110800000000000000000000000000000003000001001c0018000138000034000000000000000000000000000 piece299) (join1 0xa60240000000000000000000000000000a18000000000000000000000000000000000000000000000000000000 piece259)) (join2 (join1 piece331 piece243) (join1 piece245 piece335)))) 0x20)))) else (if i < 124 then (if i < 122 then (if i < 121 then (join16 (join8 (join4 (join2 (join1 piece115 0x38081008100120000000000000400002084400400000000002b0000000000000) (join1 0x3e6d290205012000000000000040800008040040000020000290000000000000 piece176)) (join2 (join1 0x800008580000000402101c00c9121 0x80820000000000000000000000000870000044004000000100000000010000) (join1 0x7030400b180800000280000000000000 0x2041100000000000000000000000000008040000420000000030000000000000))) (join4 (join2 (join1 0x2600180214000000000000008060d88000000000000000000000000000000000 piece88) (join1 piece168 piece80)) (join2 (join1 0x408000100000000040008602100002304000000000000000000040000000 piece73) (join1 0x20003100000100000000000000c1808000040000000000000000000000000000 piece95)))) 0x10) else (join16 (join8 (join4 (join2 (join1 piece379 piece150) (join1 0 0x88040000000005542b8280066000048333000000000000000800001800d0000)) (join2 (join1 piece196 piece106) (join1 0 0x2000000000000000000000280000000000000000000000000000000000000c7da3))) (join4 (join2 (join1 piece385 piece120) (join1 0 0x1040000c000000000000000000000013608180104000000000000010060d80000000000000000000000000000000000)) (join2 (join1 piece361 piece296) (join1 0 0x1b800000400000000005408000000600000002300000000000000000000000000000)))) 0x80)) else (if i < 123 then (join16 (join8 0x102830000000000000000000415c2d0400000020000000000000010000a000000000000000dd000016d71b0b40011644140001bffce0000000000200020150000000000000008000000010000000000000000000000000037400005a4c002d0000000000000 (join4 (join1 piece227 piece148) 0x2010000000000000000000000000073cae000be76000000000084070001ee9400030000000000010001de08000000000000020c1b3c00000000000000000000000087804404fc3c820000000210000000000)) 0x2000) else (join16 (join8 piece719 (join4 (join2 (join1 piece163 piece147) (join1 piece226 piece118)) (join2 0x2010000000000000000000000000073cae000be76000000000084070000000000030000000000010001040000000000000002041b3c000000000000000000000000008044040424820000000000000000000 (join1 0xda080000000000000008000000000000000000000000000087000000f818000000000210000000000 0x7ba5)))) 0x8000))) else (if i < 126 then (if i < 125 then (join16 (join8 (join2 (join1 0x3700000595cec6c0000000000000 0xc0000060313830000000000000) (join1 0xec5b1c8000 0x80000020a000100000180610000)) (join4 (join2 (join1 0x4000000800000000000000000000 0x104038000203000000000000000000000) (join1 0x210000000000 0x1c60000000000)) (join2 (join1 piece13 0x208440040424000000000000000000000) (join1 0x1def piece6)))) 0x4000) else (join16 (join8 piece738 (join4 (join2 (join1 piece147 piece163) (join1 piece118 piece226)) (join2 (join1 0x80408000000000000000000000001cf2b8402f9d88000000002101c0000000 0x30000000000010001040000000000000002041b34000000000000000000000000008040040424020000000000000000000) (join1 0x20000000000000000000000000000000000000000000000000000000808000000000210000007ba5 0xd8080000000000000008000000000000000000000000000087000000f010000000000000000000000)))) 0x4000)) else (if i < 127 then (join16 (join8 (join2 (join1 0xa0000000000000000000000000000000000000000000000000037c00005e03002f0000000000000 0x80000020a00010000edc07d8000) (join1 0x15000000000000000000000000000000000000000000000000000000000015c00000000000000000 0x3b000000)) (join2 (join1 piece204 piece7) (join1 0xda0800000000000000000000000000000000000000000001cf000002f818000000000210000000000 0x3fff))) 0x800) else (join16 (join8 piece737 (join4 (join2 (join1 piece226 piece119) (join1 piece163 piece146)) (join2 (join1 0xda080000000000000008082400000000000000000000000087000004f81c020000000210000000000 0x8800008580000000002101c0007ba5) 0x2010000000000000000000000000073c8c000bc60000000000000000000000000030000000000010001040000000000000002041318000000000000000000000000008044000424800000000000000000000))) 0x2000)))))

def rowGroup8 (i : Nat) : Nat := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then (join16 (join8 (join4 0x40000000000000000000000080280100001800800100a0a000000000028a00018a760080000b4004050015a20000030000000100000021920800000000000000801a1c08100000000000000000000000000004003c8200002d0000000000000 (join1 0x103d500000000000000000013a359a51000000000000000000000000404000000000000000000000000000 0x1cedbb800114005402004001c08090402a404000000000000000000000000000)) (join4 0x103700000000000000000004a0048a046260000000100010006020060000001000000000000000000000000000000000400000002c00354000000000000000000138158ad0000000000000000000000000004000000000000000000000000000 (join1 0x200000000000002100040000000000000000004100040600000000000000000000000000000000000000000000000000000000 piece372))) 2) else (join16 (join8 (join4 (join2 (join1 piece423 0x100000000000000000000000000a004000060020000000000000000000a28000629d80200002d0010140000000) 0x80000000000000000100a0a000000000000000000000000000000000040015a200000000000001000000209208000000000000008000000000000000000000000000000000000400180200002d0000000000000) (join2 (join1 piece219 0x146dbb8001140000000040018080900008404000000000000000000000000000) (join1 0x10295000000000000000000028318001000000000000000000000000404000000000000000000000000000 0x880000000000054020000004000004022000000000000000000000000000000))) (join4 (join2 (join1 piece255 0x40dc00000000000000000000001028118880000000000040018080100000004000000000000000000000000000) 0x4a00080000040000000100000004000020000000000000000000000000000000000000000400000000c00214000000000000000000028118880000000000000000000000000004000000000000000000000000000) (join2 (join1 piece493 piece263) (join1 piece272 0x10400004000000000000000000000001008080000000000000000000020080000000000000000000000000000000000)))) 8)) else (if i < 131 then (join16 (join8 (join4 (join2 (join1 piece128 0x2041920081000000000000000000000008040040424000000030000000000000) (join1 0x4018280000000000000000000000000000402101800d9121 0x880000000002000000000000000000870000044000000000390000000010000)) (join2 (join1 0x346dab8201110000000040018040900008044000000000000000000000000000 piece179) (join1 0x55008040000400004812104000000000000080000000000000 0x3008100000010000000000000040000208440000000000000020000000000000))) (join4 (join2 (join1 0x20003188801100000000400080c1908000044000000000000000000000000000 piece99) (join1 0x200400004000000000000000602180002300000000000000000000040000000 piece73)) (join2 (join1 piece166 piece80) (join1 0x2400180000000000000000008060c08000000000000000000000000000000000 piece84)))) 4) else (join16 (join8 (join4 (join2 0x62000000000000000000800211001010900800000c0000000000000000000000001000000000000000000000000008000000000000000000000000000080f3b8002b9d80000002c00101c0000000 (join1 0x2000000000000000000000280000020000000000000000000000000000400c9da3 0x10000000000000000000000000000000000000000000000000000c0000c0000014000000000300000180010000)) (join2 (join1 piece141 0x80000000000000000000000000000024000600400000000000000000004038000203000000000000000000000) (join1 0x400000000000000000006600000003300000000000000040210000000000 0x28000000003000000000000880000000000000001860000000000))) (join4 (join2 (join1 piece337 piece257) (join1 0x19800000000000000005408000008400008002100000000000000000000000000000 0x400400000000000000000000000000000000010000000000010000130000440000000000000000000000000000)) (join2 (join1 piece260 0xa70200000000000000000000000000000018000000000000000000000000000000000000000000000000000000) (join1 0xc000000000000000000000010400000000000000000040000000c80000004000000000000000000000000000 0x1080000000000000000000000000000000300000100180000000000000030000000000000000000000000000)))) 4))) else (if i < 134 then (if i < 133 then (join16 (join8 (join4 (join2 (join1 0x205a080000000000000080000000000200000000000000000007000004b8180200002f0010000000000 0x40382800000000000000000000000000014021018005b3a5) (join1 0x100010400000000000000000400000010000000000000000000000080000004040000002c0000000000000 0x880000000002000000000000000001cf00000440000000002900000000c0000)) (join2 (join1 piece233 0x55028040004400000c32104000000000000020000000000000) (join1 piece223 piece153))) (join4 (join2 (join1 0x940000000000000000000000008000100000000400000c00000000000c0000060000000000000000000 0x2000000000056021800000008000002000000000001c0000000) (join1 0x4028000000000000000000000000000402000000000000000000000001700000580000000000000000000 0x284000030000c000000000000000000000000000000cc00000000)) (join2 (join1 piece225 0x10000000000180e0d08000000080000000000000000000000000) (join1 0x2b402000000000000000000000000088000000000000000000000000000000000000000000000000000000 0x104600000080000600000000000000600000000000000000000000000)))) 2) else (join16 (join2 0x1ffffff7effffdf5fffef02101c0000000 0x10c000081400020a000101e7eddb7d9def) 4)) else (if i < 135 then (join16 (join1 piece199 0x10570b010000002085580000000050400028000000000c333000001800000c000000ed9b0d7fef) 2) else (join16 (join8 (join4 0xc0000ff80f1ffe000000600000000000080000000000000 0x7f0e00000000000000000000000000ffc00f8000) (join4 0x7ff3ffff006600000c333340000000000000400001800d0000 0x7ff00000033ef)) 0x1000)))) else (if i < 140 then (if i < 138 then (if i < 137 then (join16 (join8 (join4 (join1 0x4201100000040c08001908000000100000000000040000000000000 0x3e0000000000002104c80000302000000100000000000000000000000000000000000) (join1 piece59 piece67)) (join4 (join1 piece134 0x20000c2800000000000000c000104880040000000000130c60180010000) (join1 piece11 piece8))) 0x1000) else (join16 (join8 (join4 (join1 0x4000000000000000000000000003046016000800006d80e0d8c0000006800000000000a0000000000000 0x2f842000000000000000000000003cc9000000000000000000000000000000000000000000000000000000) (join1 0x400000000000000000000000000002800000304000560200000000090000028000014000cdc00d8000 0xb80000000000000000000000000004120000000000000c00000000016c00005600002b0000000000000)) (join4 (join1 0x400000000000000000380810800005205542b8680044c0000e3a5440400000000002d0000180050000 piece241) (join1 0x20000000000000000080000000000000000000000000001cf00000048080000000002100000033a5 0x100015c080000000000000004000000000000000000000000000007800000b414000000000000000000000))) 0x1000)) else (if i < 139 then (join16 (join8 0x3fff80003342c8e603928003ffc0400000000003500001c00d8000 0xc780000000400066ce001ffc003fc40002000003f0e76dc00d81ef) 0x100) else (join16 (join8 (join1 0x45280000000000000029143d3118000338000034000000000000040000000000000 0x1bad0000000000000005428028e06601c800033000000000000000000000000c0000) (join1 0x90e00000000000000000000000fff13c0038000 0x760000000000000000000000000000ec000c3fff)) 0x200))) else (if i < 142 then (if i < 141 then (join16 (join8 0x3800003e03d2ee4000000000000000001e0e084f124040000000000000100000000100000000000000a000000000000000000100000050048040400000000000001bad00000082002510055283eb61c400db8002574000000000000240000000040000 (join1 0x402000000000000000000000000002800000004000760e0010c0000914808280000141e7edc00dbfb7 0x100000000000098fc0c00000000000000000000000c500000000000000c00000fc0036eb6145600002b0000000000000)) 0x100) else (join16 (join8 (join4 (join2 0x26001a0316700400000000018060d8c0000000000000000000a0000000000000 piece171) (join2 0x408002108400003040008602100002b840000000000001400001c00d8000 0x20003340046120000000000000c18080000400400000200002b0000000000000)) (join4 (join2 0x3808928812112055409868018440100a1a5440400000000002d0000180050000 piece187) (join2 0x8082000000000000000000000000087008004485c0000000002101c0001121 0x204110000000000000000000000000007834400b5a0800000000000000000000))) 0x1000)) else (if i < 143 then (join16 (join8 (join4 (join2 (join1 0xc000000000000000000000010400000200000000000040008000c88000004000000000000040000000000000 0x11080000000000000000000000000000000300000100183010000130000030000000000000000000000000000) (join1 piece260 0xae0240000000000000000000000000000818000000000000000000000000000000000000000000000000000000)) (join2 (join1 piece244 piece349) (join1 piece351 piece246))) (join4 (join2 (join1 piece111 0xa840000000000000c000000888000001000000101860180010000) (join1 piece138 0x24000e00000000000000000020004030040202020000030000000000000)) (join2 (join1 0x8800008580000000000101c0001da3 0xc0000054004000000000000000000000) (join1 0xf330002b180000000000000000000000 0x8440000420000000000000000000000)))) 0x1000) else (join16 (join8 (join4 (join2 (join1 piece390 piece120) (join1 0 0x1040000c000000000000000000000013e08180104000000000000010060d84000000000000000000080000000000000)) (join2 (join1 piece362 piece296) (join1 0 0x1ba000004000000000054080280006000000023000000000000000000000000c0000))) (join4 (join2 (join1 piece360 piece150) (join1 0 0x8040000000005542b8280066000008333000000000000000000001800d0000)) (join2 (join1 piece194 piece106) (join1 0 0x7da3)))) 0x8000)))))

def rowGroup9 (i : Nat) : Nat := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then (join16 (join8 (join4 (join2 (join1 piece371 piece275) (join1 piece266 piece493)) (join2 (join1 0x1000004000000000000012a00000008000000000400048018000100000004000000000000040000000000000 0x400000100c00210000000000000000000828110810000000000000000000000000000000000000000080000000000000) (join1 0x50cc00000000000000000000001828110200000000000000000080000000000000000000000080000000000000 piece250))) (join4 (join2 (join1 0x400000000000000000008082800210005442286801c000100022004000000000000040000100050000 0x102b1000000000000000000828310810000000000000000000000000400040000020000290000000000000) (join1 0x1e6d390204042000000000000080800008400040000020000290000000000000 piece214)) (join2 (join1 0x20000000000000000000000000000000000000000000000000800000858000000000010140006880 0x900800000000000000000804000000000000000000000000000000000014020000000000000000000) (join1 0x4080000000000000000000000000a2000022180800000000000000000000 0x30000000000000001000000000000000000001210000000000000000000000000000000000024000000000000000000000)))) 0x1000) else (join16 (join8 (join4 0xe7f0e1c000000000000000000000000ffc00f8000 0xc0000f180f1f3e000000600000000000080000000000000) (join4 0x603c3f000000000000000000000000000047ff01800d33ef 0x7f93c3c0006600000c33334000000000000000000000000000)) 0x100)) else (if i < 147 then (join16 (join8 (join4 (join1 0x40000000000000000000000000000286000030400c560218000000090000028000014000cdc00d8000 0x40b80000000000000000000000008004120000000000000c00000000016c00005600002b0000000000000) (join1 0x4000000000000000000000000003046010000800006180e0d0c0000006800000000000a0000000000000 0x2b842000000000000000000000003cc9000000000000000000000000000000000000000000000000000000)) (join4 (join1 0x20000000000000000880000000002000403828000000001cf00000448080000002d02101800533a5 0x100215c080000000000000084000000100200000000000000000007800004b414020000290000000000000) (join1 0x40000000000000000030081080000500550280400044c0000e3a544000000000000000000000000000 0x103d1000000000000000007078252000010000000000000040000008040000000000000000000000000000))) 0x100) else (join16 (join8 (join4 (join1 0x2810000300000e602000000000800000200000100006dc00d8000 0x60000000000000052400000000000000100000003040000000000210000000000000) (join1 0x4201000000040c08001908000000100000000000040000000000000 0x380000000000002104c80000302000000000000000000000000000000000000000000)) (join4 (join1 0x2001cf00000040000000002c02100400c81ef 0x80000000000000000c0012c8000044000000000130000180010000) (join1 0x20001000000500000000400066c0000003744000000000000000210000000000 0x20000428000000000000000000104880000000000000000c60000000000))) 0x100))) else (if i < 150 then (if i < 149 then (join16 (join8 (join4 (join2 0x200033c8867124000000400080c19080000440400000200002f0000000000000 0x200400006008400003000000602180002b800000000000001000001c00d8000) (join2 0x4100043ef9000000000000000000000000000000000000000000000000000000 0x24001a0104700000000000018060d0c0000000000000000000a0000000000000)) (join4 (join2 0x2a419200870020000000000000000000783c404bdfc8200002d00101c0000000 0x8800000000020004018280000000008700000440000000002d0210180051121) (join2 0x757fafba50110000000040018040900008044000000000000000000000000000 0x3008100000010055008040000440000a1a544000000000000000000000000000))) 0x400) else (join16 (join8 (join4 (join1 piece367 0xc00000000000000000001ba006004001040000054080280106019800023000000000000000000000000c0000) (join1 piece389 0x1040000c000000000000000000000013d08180060000000000000000060c84000000000000000000080000000000000)) (join4 (join1 piece357 0x2004000040000004038280000000000033000001800000000000001800d7da3) (join1 piece359 0x2485580000000055028000006601800833300000000000000000000000000000))) 0x200)) else (if i < 151 then (join16 (join8 (join4 (join2 (join1 piece353 piece258) (join1 0x19a00000000000000005408028008400008002100000000000000000000000040000 0x500400000000000000000000000000000000010000000000010000130000440000000000000200000000000000)) (join2 (join1 piece260 0xaf0200000000000000000000000000000018000000000000000000000000000000000000000000000000000000) (join1 0xc000000000000000000000010400000000000000000040000000c80000004000000000000040000000000000 0x1080000000000000000000000000000000300000100183000000000000030000000000000000000000000000))) (join4 (join2 (join1 0x80f3b8002b9d80000002c00101c0000000 0x880000000000000000020008440040424020000030000000000000) (join1 0x20000000000000000000000000000400c9da3 0xc0000c0000014000000000100000180010000)) (join2 (join1 piece141 0x24000600400000000000000000004038000203000000000000000000000) (join1 0x400000000000000000006600000003300000000000000000210000000000 0x28000000000000000000000880000000000000001860000000000)))) 0x400) else (join16 (join8 (join4 (join2 (join1 0x50dc00000000000000000000001828118a800000000000400180801000000040000000000000c0000000000000 piece254) (join1 0x4000000000000012a00200008100000000400008010000080000004000000000000040000000000000 0x400000100c00210000000000000000000828110880000000000000000000000000000000000000000080000000000000)) (join2 (join1 piece264 piece493) (join1 0x10400004000000000000000000000001808080200000000000000000020084000000000000000000000000000000000 piece271))) (join4 (join2 (join1 0xa004080060020000000000000000000a28000629d88200002d0010140000000 piece422) (join1 0x20000000000000000000000000000000402828000000000000000000008000000040000100056880 0x20900800000000000000800000000000000000000000000000000000040010020000290000000000000)) (join2 (join1 0x146dbb8200140000000040018080900008404000000000000000000000000000 piece217) (join1 0x4000000000000000000080008000000054020000004000000022004000000000000000000000000000 0x10291000000000000000000028310000000000000000000000000000400000000000000000000000000000)))) 0x400)))) else (if i < 156 then (if i < 154 then (if i < 153 then (join16 (join8 (join4 (join2 0x285f80000342c8800012800003c000000000000040000000000000 piece68) (join2 0x52000000000000000000000440040000000000210000000000000 0x28000003000006602000003b800000000000001000001c00d8000)) (join4 (join2 0xc2800000000000000e000104003fc00002000003f0e76dc00d8000 piece66) (join2 piece8 piece11))) 0x4000) else (join16 (join8 (join4 (join2 0x2800002a0092e000000000000000000000000002020000000000000000000000000000000000000000000000000000000000010000000000804000000000000000000c00000000002010001003c3618000138000034000000000000040000000000000 piece678) (join2 (join1 piece347 piece211) (join1 0x400000000000001ba00000008000000005428068004400000002104000000000000040000000040000 0x400000500c00290000000000000000003828210000010000000000000040000000040000000000000280000000000000))) (join4 (join2 (join1 0x2800000000000000e000000000900000280000141e7edc00d8000 0x100000000000008200400000000000000000000000c000000000000000000000040036c02005600002b0000000000000) piece672) (join2 (join1 piece6 piece202) (join1 0x20000000000000000000000000000000000000000000000000000000808000000000010000003fb7 0xd808000000000000000000000000000000000000000000000f000002b010000000000000000000000)))) 0x4000)) else (if i < 155 then (join16 (join8 (join4 (join1 0x280000000000000001003c3118000338000034000000000000040000000000000 piece188) (join1 0x4500000000000000002814010000000000000000000000000000000000000000000 0x1ba000000000000000054280280066000000033000000000000000000000000c0000)) (join4 (join1 0x90e000000000000000000000001e713c0038000 piece24) (join1 0xe180000000000 0x3fff))) 0x2000) else (join16 (join8 (join4 (join2 0x200408006108400003040008602180002b840000000000001400001c00d8000 0x20003348846120000000000000c18080000400400000200002b0000000000000) (join2 0x24001a0314700000000000018060d0c0000000000000000000a0000000000000 piece171)) (join4 (join2 0x88082000200200040182800000000087008004485c0000002d02101c0051121 0x2a4110008500200000000000000000007834404b5a0820000290000000000000) (join2 0x3008928810110055008040018440100a1a544000000000000000000000000000 0x757f2d3240010000000000000040800008040000000000000000000000000000))) 0x100))) else (if i < 158 then (if i < 157 then (join16 (join8 (join4 (join2 (join1 0x1000004000000000000012a00200008100000000400048018000180000004000000000000040000000000000 0x400000100c00210000000000000000000828110890000000000000000000000000000000000000000080000000000000) (join1 0x50cc00000000000000000000001828110a80000000000000000080000000000000000000000080000000000000 piece250)) (join2 (join1 piece370 piece271) (join1 piece262 piece493))) (join4 (join2 (join1 0x20000000000000000000000002000000402828000000000000800000858000000040010140056880 0x20900800000000000000800804000000000000000000000000000000040014020000290000000000000) (join1 0xa004080040020000000000000000000a2000062180820000290000000000000 piece420)) (join2 (join1 0x400000000000000000008082800010005402004001c000100022004000000000000000000000000000 0x10291000000000000000000028310810000000000000000000000000400000000000000000000000000000) (join1 0x146d390200040000000000000080800008400000000000000000000000000000 piece213)))) 0x100) else (join16 (join8 (join4 (join2 (join1 0x1000000000000000000019a00000008000100005408068018400108002104000000000000040000000040000 0x500400000000000000000000000000000800010000000000010000130000440000000000000200000000000000) (join1 piece351 piece258)) (join2 (join1 0xc000000000000000000000010400000200000000000040000000c80000004000000000000040000000000000 0x11080000000000000000000000000000000300000100183000000000000030000000000000000000000000000) (join1 piece260 0xae0200000000000000000000000000000018000000000000000000000000000000000000000000000000000000))) (join4 (join2 (join1 0x20000008800008580000000400101c00c9da3 0x8000000000000000c0000c0000054004000000100000180010000) (join1 0x80f330002b180000000280000000000000 0x800000000000000000020008440040420020000030000000000000)) (join2 (join1 0x40800010000000004000e600100003304000000000000000210000000000 0x28400000000000000000000888000001000000001860000000000) (join1 piece137 0x24000600000000000000000000004030000202000000000000000000000)))) 0x100)) else (if i < 159 then (join16 (join8 (join4 (join2 (join1 piece367 piece296) (join1 0 0x1ba002004001040000054080280106001800023000000000000000000000000c0000)) (join2 (join1 piece389 piece120) (join1 0 0x1040000c000000000000000000000013c08180000000000000000000060c84000000000000000000080000000000000))) (join4 (join2 (join1 piece357 piece121) (join1 0 0x4038280000000000000000000000000000000001800d7da3)) (join2 (join1 piece359 piece149) (join1 0 0x80400000000055028000006600000833300000000000000000000000000000)))) 0x800) else (join16 (join8 0x1fff8000000000000007d3c3fbf1e601fb80033340000000000000400000000c0000 0x7f0e00000000000000000000000fffffc00fbfff) 0x100)))))

def rowGroup10 (i : Nat) : Nat := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then (join16 (join8 (join1 0x251100000342c0e6039280037740000000000002400000400c8000 0x1aee80003000080000100000888040000000000110000180010000) (join1 0x2800000004000660e0010c0000904000200000140e76dc00d81ef 0xc500000000000000c0001ffc0036c40000000002b0000000000000)) 0x100) else (join16 (join8 (join2 0x3e000000000000622fd80003002c08002108000003940000200000350006dc00d8000 0x15000000034000e601900000000000000000000000000000000000) (join2 0x2000120000c500000000400000c0001ffc4440440000000002f0210000000000 0x2800000000000660e0010c3b80004000000000100e701c00d81ef)) 0x400)) else (if i < 163 then (join16 (join8 (join1 piece32 0x80000ec76e1d8400000060000000000008000ec000c0000) (join1 piece37 piece40)) 0x200) else (join16 (join8 (join2 (join1 0x4000000000000000000000000001046296000830006d800210c000000f800002800001e000cdc00d8000 0x2f82a0000000000000000000000008894020000000000000000000000016c00005600002b0000000000000) piece674) (join2 (join1 piece161 piece230) piece677)) 0x400))) else (if i < 166 then (if i < 165 then (join16 (join8 (join2 0x51d480000000000000000019a10400008a003100055081eb018400db8002574000000000000240000000040000 0xfeef40000000000000000000007d38213e59010000000000000040800000040000000000000280000000000000) (join2 0x4080001a840000004000e60e1000c3b8c05485d000000141a701c00d9da3 0x2000334000e500000000000000c18280ff77406b7a28200002b0000000000000)) 0x100) else (join16 (join8 (join2 (join1 0x2600588214100000000040008662d8c0023040000000000000c00000400c8000 piece93) (join1 0x6100353ce10100000000000000c1808000040000000000000280000000000000 0x2489c602000000000000000000000000040000020000030000000000000)) (join2 (join1 0x8280021000554098680184001008121840008580000000402101c0051121 0x3888920810012000000000000040000a78440044004000000290000000000000) (join1 0x3e6d29020401200000000000004080007834404b180820000290000000000000 0x61531430c1000000000000000000000008040000420000000000000000000000))) 0x100)) else (if i < 167 then (join16 (join8 (join2 (join1 0xefbdf0600000000000000000000045000000082000000009043d3018000100000034000000000000040000000000000 piece297) (join1 0 0x1040000c00000000000000000001ba13e08580104000005408028010660d840023000000000000000800000000c0000)) (join2 (join1 0x670000000000000380003e4c0000000000800000000ab147d70180001000000340008180000000401f01c0000000 piece151) (join1 0 0x8040000000005542b8280066000008333000000000000000000001800d7da3))) 0x800) else (join16 (join8 0x8000000000000080005000000000000000000004401001040000000000000000000000000000000000000000000000000000000000000000050ed00000000000000000000005928152ea100000000000000008000000000000000000000008000000000000000000100000040b4009400000000000000000124a054324400000000000000000000000000000000000000020000000000000000000010400005000004000000000000012a01a08088310000000400048018020184000004000000000000040000000000000 (join2 (join1 0x402000000000000000008082800210005442286801c000100022804000858000000040010140056880 0x102b1900800000000000000828b14810000000000000000000000000400040014020000290000000000000) (join1 0x1e6d7982040420000000000000808000aa400062180820000290000000000000 piece424))) 0x100)))) else (if i < 172 then (if i < 170 then (if i < 169 then (join16 (join1 0x1cf3b8772f9d8d95cec6c021eddb1c9def 0x13cc4788d462726a313931c60180610000) 1) else (join16 0x6fbff80000000000c000f75200000000000001a30edd00040000000000000000000029e010d93d0d1492000a4000000000000041a0c00000000000000002110570b4100000028c5da8000000050400028000000001efab8776f9d8db5c6c2d02145d1057ba5 1)) else (if i < 171 then (join16 0xfffc00000000000000000000000000000000000000000001ffc003fffe1c7fff003f1e7edfb7dbfff 1) else (join16 (join1 0xfff13c4f38000 0xec3b0c3fff) 2))) else (if i < 174 then (if i < 173 then (join16 (join2 0x52e8c000000000010001db59057004100000008c0824000000050400028000000000e7888374f85c5a4c2c2d02145d1057ba5 0x1adb7e00000000003000304000000b0000000068c77d8001000000000000000000001efa34766f5a4d35840290000000000000) 1) else (join16 (join2 (join1 0x88010085808042c04021eddb1c9def 0x10c000885400520a002901c60180610000) (join1 0x1cf330762f180d158c0680000000000000 0x30c4700c0622060311030000000000000)) 1)) else (if i < 175 then (join16 (join8 (join4 0x615700c00000000000000000001ff00600408104000005d0c3fb0186019800023340000000000000400000000c0000 0xf9e8806c000000000000000000000013d08180260000000000000000060c84000000000000000000080000000000000) (join4 0x20000000000000030000364800000200400004000000603c3f0000000000033000009980000000401f01c00d7da3 0x4700000000000000800008040000248558800000005f93c3c001e601900833334000000000000000000000000000)) 0x100) else (join16 (join8 (join4 (join1 0x22007188841100000000400086c39880023440000000000002c00000400c8000 piece104) (join1 0x65001c3671000000000000008060c0c000000000000000000080000000000000 0x2099c700000000000010000100000000000000000000020000000000000)) (join4 (join1 0xa0000000600200040182800000000007038404b9d88200002d02101c0051121 0x28c1920081002000000000000000000878040044424000000290000000000000) (join1 0x346dab820011005500804001844090081a144000000000000000000000000000 0x711a143850010000000000000040000208440000000000000000000000000000))) 0x100)))))

def rowGroup11 (i : Nat) : Nat := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then (join16 (join8 (join4 (join1 0x50dc00000000000000000019a03c282180001100054080680184409080021440000000000002c0000000040000 0x502440000000000000000000004010003801010000000000010000130000440000000000000200000000000000) (join1 0xe100000000000000000000010500001640000000000040000000c80000004000000000000040000000000000 0xaf1280000000000000000000000000000018300000100183000000000000030000000000000000000000000000)) (join4 (join1 0x20080f3b8002b9d80000002c00101c00c9da3 0x88000000000000000c0200c8440054424020000130000180010000) (join1 0x200071800015000000004000e6c1900003744000000800000000210000000000 0x240006284000000000000000000048b8000203000000001860000000000))) 0x100) else (join16 (join8 (join4 (join1 0x50dc00004000000000000012a01a28118b800000004000480180801800000040000000000000c0000000000000 0x400000102c003500000000000000000009381508d1000000000000000000000000000000000000000080000000000000) (join1 piece374 0x200000000000002100040000000000000000004100040401000000000000000000000000000000000000000000000000000000)) (join4 (join1 0x20000000000000000a004080060020004028280000000000a28000629d88200002d0010140056880 0x30000000000000021900800000000000000801a14081000000000000000000000000000040034020000290000000000000) (join1 0x40000000000000000014edbb820014005402004001c08090002a404000000000000000000000000000 0x103d100000000000000000013a351850000000000000000000000000400000000000000000000000000000))) 0x100)) else (if i < 179 then (join16 (join8 (join4 (join2 0x402800000000000000000000000000042a6000030000c0002000000001fc00007e00003f000cdc00d8000 0x940000000000000000000000008000100000000400056c0180000000000000000000000000000000000) (join2 0x2bc0200000000000000000000000098d60100008000061800010c0000006800000000000a0000000000000 0x400000000000000000000000036400000000000000000e0c00000000000000000000000000000000000)) (join4 (join2 0x100010400000000000000008c0000001002000000000000000001cf80000444040000002d0210000000000 0x205a080000000000000080000000000200040382800000000007000004b8180200002d00101800533a5) (join2 0x1400000000000000000070181420000500000000400000c0000208444000000000000000000000000000 piece234))) 0x400) else (join16 (join8 (join4 (join1 0x2090e0400000000000000000000000013c0038000 0xc760018000000000000000000000000ec000c0000) (join1 piece30 0x80000e000e1c04000000600000000000080000000000000)) (join4 (join1 piece33 piece34) (join1 piece35 piece38))) 0x200))) else (if i < 182 then (if i < 181 then (join16 (join8 (join4 (join2 (join1 0x28100003000000002000000000800000200000100006dc00d8000 0x60000000000000002400000000000000000000003040000000000210000000000000) piece660) (join2 (join1 0x4201000000000c08000108000000100000000000040000000000000 0x380000000000002004c80000002000000000000000000000000000000000000000000) piece663)) (join4 (join2 (join1 0x1cf00000040000000002c0210000000000 piece69) piece636) (join2 (join1 piece131 piece81) piece658))) 0x400) else (join16 (join8 (join4 (join2 (join1 0x286000030000c000200000000090000028000014000cdc00d8000 0x40280000000000000000000000000004020000000000000000000000016c00005600002b0000000000000) piece673) (join2 (join1 0x40000000000000000000000000010460100008000061800010c0000006800000000000a0000000000000 0x2b802000000000000000000000000889000000000000000000000000000000000000000000000000000000) piece669)) (join4 (join2 (join1 piece123 piece229) piece668) (join2 (join1 piece154 piece222) piece675))) 0x400)) else (if i < 183 then (join16 (join8 (join4 (join2 0x1a00000a802cbc000000000000000000c00000008082010001003c3618000138000034000000000000040000000000000 piece242) (join2 0x500400100000000000000000004010002001050000000000000000000000440000000000000200000000000000 0x400000500c0029400000000000001ba038282180000100054280680044400000021440000000000002c0000000040000)) (join4 (join2 0x100000000000008200400000000000000000000000c2800000000000000e000004003fc02007e00003f1e7edc00d8000 piece209) (join2 0x400000000000000000000000000000000000000000000010c8000014404000000000000000000000 0xda08000000000000000000000000000000000000000000000f000002b818000000000010000003fb7))) 0x4000) else (join16 (join8 (join4 (join2 (join1 0x201100000342c08000128000034000000000000040000000000000 0x84e80000000080000000000008000000000000000000000000000) piece662) (join2 (join1 piece64 piece44) (join1 0x66020000033000000000000000000000400c8000 0x28000003000000000000000880000000000000100000180010000))) (join4 (join2 (join1 0x2800000000000000e000000000900000200000140e76dc00d8000 0xc000000000000000000001040036c00000000002b0000000000000) piece661) (join2 (join1 piece5 piece4) (join1 0x2100000001ef piece9)))) 0x4000)))) else (if i < 188 then (if i < 186 then (if i < 185 then (join16 (join8 (join4 (join2 0x400000101c00214000000000000012a00a281189900000004000480180001800000040000000000000c0000000000000 0x50ec00140000000000000000001938150ac1000000000000000080000000000000000000000080000000000000) (join2 0x104000061000400000000000000000059080c0611000000000000000020084000000000000000000000000000000000 0x200000000000002100000000000000000000004100042421000000000000000000000000000000000000000000000000000000)) (join4 (join2 0x2092080000000000000080080400200000040282800000000000080004085c0200002d0010140056880 0x30000000000000001000000000000000000a016180850020000000000000000000a20000621a4820000290000000000000) (join2 0x102950000000000000000000a8b3881010005402004001c000100022404000000000000000000000000000 0x14000000000000000000157f3d1240040000000000000080800008400000000000000000000000000000))) 0x100) else (join16 (join8 (join4 (join2 (join1 0x2004080041000000000400086021800023040000000000000400000400c8000 piece74) (join1 0x20003108800100000000000000c1808000040000000000000280000000000000 piece96)) (join2 (join1 0x2400180210000000000000008060c0c000000000000000000080000000000000 piece85) (join1 piece165 piece80))) (join4 (join2 (join1 0x20000004018280000000000000800008580000000402101c0051121 0x880820000002000000000000000000870000044004000000290000000000000) (join1 piece126 0x2041100081000000000000000000000008040000420000000000000000000000)) (join2 (join1 piece112 0x3008100810010000000000000040000208440000000000000000000000000000) (join1 0x346d290200010000000000000040800008040000000000000000000000000000 piece175)))) 0x100)) else (if i < 187 then (join16 (join8 (join2 0x18000000000000000000000000280033c001fd04000000400080c19280ffffc06bfff8200002f00101c0000000 0x10000000000000000000000020000040000002800000002b00660e0000c3b80014000000000341a701c00d9da3) (join2 0xe7ff4000000000000000000000753821be58110000000040018040900000044000000000000000000000000000 0x40d4800000000000000000198104000000003100055081c0018400db8002574000000000000000000000000000)) 4) else (join16 (join8 (join1 piece380 0x202e8558000400005542b8280066018048333000001800000000800001800d7da3) (join1 piece386 0x1040000c00000000000000000001b813708580164000005408000010661d80002300000000000000000000000000000)) 2))) else (if i < 190 then (if i < 189 then (join16 (join8 (join4 (join1 piece145 0x80000000000000000000000000000024000ea840000000300000c0200048b8040203020000131860180010000) (join1 piece311 piece308)) (join4 (join1 0xe100000000000000000000010500001640000000000040008000c88000004000000000000000000000000000 0xa712c0000000000000000000000000000818300000100180010000130000030000000000000000000000000000) (join1 piece338 piece332))) 0x10) else (join16 (join8 0x10000018000009cfe0c00000000000200800000001c7800000006b0076ce0010fc003fffe1c7e00003f1e7edc00dbfb7 0x1e00000e00fcbf9400000000000001b8d703821be482510055283c061c440db8002574000000000000000000000000000) 1)) else (if i < 191 then (join16 (join8 (join1 0x10000000000000000000001300090e00000000000000000000004fff13c0038000 0x20000000000000000000002800760000000000000000000000000000ec000c3fff) (join1 0x44280000000000000029143c0118000338000034000000000000000000000000000 0x1b8d0000000000000005428000e06601c80003300000000000000000000000000000)) 2) else (join16 (join8 (join4 (join2 0x102b500000000000000000386821800001205542b868004440000c3a1440400000200002f0000180050000 0x1400000000000000000078181420010520000000000000c0004208440040000000000290000000000000) (join2 0x5a080000000000000000000000000000000000000000000007000000b81800000013021000001b3a5 0x100010400000000000000000c0000000000000000000000000001cf80000044040000002c00000000c0000)) (join4 (join2 0x840000000000000000000000003e400012000000000180e0d88000000080000000000000000000000000 0x2f40200000000000000000000000018c6004000800006c0000000000000600000000000000000000000000) (join2 0x940000000000000000000000000000100000000400056c20000000008c00002600000000001c0000000 0x2800000000000000000000000000042a00000300000000000000000170000058000000000cc00000000))) 0x10)))))

def rowGroup12 (i : Nat) : Nat := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then (join16 (join8 (join4 (join2 (join1 piece28 0x2808000000000000c000000880000000000000100c60180010000) (join1 0x20001000000500000000000000c00000004400000000000002c0000000000000 0x20000c00000000002000000000104000040000000000030000000000000)) (join2 (join1 0x1002100000181ef 0x10c0000004000000000010000000000000) (join1 0x1cf00000040000000000000000000c0000 0x208000000000000000200000000000000))) (join4 (join2 (join1 piece42 0xa0000000000000100400000300000000100000000000000000000000000000000000) (join1 0x4200100000000c00000000000000100000000000000000000000000 0x340000000000002004c00000000000000000000000000000000000000000000000000)) (join2 (join1 piece22 piece61) (join1 piece55 piece45)))) 0x10) else (join16 (join8 (join4 (join2 0x102b50000000000000000008a8b3881310005442286801c0001040224040400000200002d0000100050000 piece221) (join2 0x10000000092080000000000020080080400000000000000800000000000080000085c0200000c0010140006880 0x300000001000000010000000000000000008016180010000000000000000000000a20000221a4800000080000000000000)) (join4 (join2 0x104000061000400000000000000000053080c0f90000000000000010020080000000000000000000000000000000000 0x200000000000002100000000000000000000004100042ca0000000000000000000000000000000000000000000000000000000) (join2 0x400000001c00214000000000000012800028118810000000400040018000100000004000000000000000000000000000 0x40ec00140000000000000000001138150240000000000000000080000000000000000000000000000000000000))) 0x10)) else (if i < 195 then (join16 (join8 (join4 (join2 (join1 piece111 0xa840000000300000c000000888000001000000101860180010000) (join1 piece138 0x80000000000000000000000000000024000e00000000000000000020004030040202020000030000000000000)) (join2 (join1 piece190 piece306) (join1 piece309 piece71))) (join4 (join2 (join1 0xc000000000000000000000010400000200000000000040008000c88000004000000000000000000000000000 0x11080000000000000000000000000000000300000100180010000130000030000000000000000000000000000) (join1 piece260 0xa60240000000000000000000000000000818000000000000000000000000000000000000000000000000000000)) (join2 (join1 piece243 piece331) (join1 piece335 piece245)))) 0x10) else (join16 (join8 (join2 0x1ffb4e00000000002000200000000b4000000008000000010000000000000000000000000037400005b5c6c2d0000000000000 0xe8c0000000000000000151057000100000008000000000000004000280000000000000037400005a4c002d0004591050000) (join4 (join2 0x60479e0000000000000000000000000208000000000000000000000000000000 0x100010000000000000000000c0000000000050000000000000000e38000000000000000000000000000000) (join2 0x300000000000100010400000000000000020c1f3c000000000000000000000001cfabc406fdfc8200000002101c0000000 0xda080000000000000008000000000000000000000000000087000000f818000000000210000007ba5))) 0x4000))) else (if i < 198 then (if i < 197 then (join16 (join8 piece666 (join4 (join1 piece193 0x2085180000000050000000000000000c30000000000000000000000000000000) (join1 piece195 0x400000000000000000000000000003300000180000000000000000007fef))) 0x2000) else (join16 (join8 (join4 (join2 0x30000000100000001000000000000000000a01e1c0870020000000000000000000a28000629fc8200002d0010140000000 0x1000000209208000000000002008000000000000004028280000000000000000400180200002d0000100056880) (join2 0x14000000000000000000157fbf9a51140000000040018080900008404000000000000000000000000000 0x102950000000000000000008a8318001000054020000004000004022404000000000000000000000000000)) (join4 (join2 0x40fc00140000000000000000001138158ad0000000000040018080100000004000000000000000000000000000 0x400000000c00214000000000000012800228118980000000400000010000080000004000000000000000000000000000) (join2 0x200000000000002100000000000000000000004100042630000000000000000000000000000000000000000000000000000000 0x104000061000400000000000000000051080c0600000000000000000020080000000000000000000000000000000000))) 4)) else (if i < 199 then (join16 (join8 (join4 (join1 piece358 0x2002004000040000004038280000000000033000001800000000000001800d7da3) (join1 piece377 0x2c85580000000055028000006601804833300000000000000080000000000000)) (join4 (join1 piece366 0xc00000000000000000001b800600400104000005408000010601980002300000000000000000000000000000) (join1 piece384 0x1040000c000000000000000000000013508180060000000000000000060c80000000000000000000000000000000000))) 2) else (join16 (join1 0x13cc47c8d4627a6a313d31e701c0718000 0x1cf3b8372f9d8595cec2c021eddb0c1def) 2)))) else (if i < 204 then (if i < 202 then (if i < 201 then (join16 (join8 0xc0000ffffffffe00000060000000000008000ffc00f8000 0x7ff3ffff006600000c33334000000000000047ff01800d33ef) 0x100) else (join16 (join8 (join2 (join1 0x3e0000000000002006d80000002000000000000003140000000000250000000000000 0x4229000003000c08002108000000800000200000100006dc00d8000) piece649) (join2 (join1 piece83 0x20001000000500000000400000c0001cf04440040000000002c0210000000000) piece648)) 0x800)) else (if i < 203 then (join16 (join8 (join1 0x1aef800030000880021000008880400000000001100001c0018000 0x251000000342c0e6019280037740000000000002400000000c0000) (join1 0xc500000000400000c0001ffc0037c40000000002f0210000000000 0x2800000000000660e0010c0000804000200000100e76dc00d81ef)) 0x200) else (join16 (join8 (join2 (join1 0x201067084000030000180021080008800000000000001200001c0018000 0x2600588214100000000040008660d840023040000000000000c00000000c0000) (join1 0x2489c602000000000000000008000000040000020000030000000000000 0x6100353ce10100000000000000c1800000040000000000000280000000000000)) (join2 (join1 0x3888920810012000000040000040000a784440440040000002d0210000000000 0x8280021000554098680184001008121840008580000000400101c0051121) (join1 0x61531432c1000000000000000000000008044000420800000000000000000000 0x3e6d29000401200000000000004080007834004b180020000290000000000000))) 0x200))) else (if i < 206 then (if i < 205 then (join16 (join8 (join2 (join1 0x5114800000000000000000000000000008003100001001c3018000138000474000000000000240000000000000 0xd000000000000000000019a10400008200100005408068018400d80002104000000000000040000000040000) (join1 0xae2240000000000000000000004010003a19000000000000000000000000000000000000000000000000000000 0x50ed00000000000000000000003d28211440010000000000000040800000040000000000000280000000000000)) (join2 (join1 0xa840000000000000e0000c0888054005000000101a701c0018000 0x40800010000000004000e600100003b840008580000000400101c00c1da3) (join1 0x24000e0000000000000000002800c474040622820000030000000000000 0x20003100000500000000000000c18000f374002b180000000280000000000000))) 0x200) else (join16 (join8 (join4 (join2 (join1 0x40280000000000000000000000000004020000000000000000000000017c00005e00002f0000000000000 0x286000030000c000200000000080000020000010000cdc00d8000) piece642) (join2 (join1 0x2bc02000000000000000000000000889000000000000000000000000000000000000000000000000000000 0x10460100008000061800010c0000006800000000000a0000000000000) piece637)) (join4 (join2 (join1 piece229 piece123) piece654) (join2 (join1 piece222 piece154) piece655))) 0x800)) else (if i < 207 then (join16 (join8 (join4 (join1 0x2400660a4000030000000020080008800400000200001300001c0018000 0x22007188841100000000400086c19800023440000000000002c00000000c0000) (join1 0x2099c700000000000018000108000000000000000000020000000000000 0x65001c3671000000000000000060c04000000000000000000080000000000000)) (join4 (join1 0x28c19200810020000000000000000008780440444248000002d0210000000000 0xa0000000600200040182800000000007038004b9d80200002d00101c0051121) (join1 0x711a143a50010000000040000040000208444000000000000000000000000000 0x346dab800011005500804001844090081a144000000000000000000000000000))) 0x200) else (join16 (join8 (join4 (join2 (join1 0x84f80000000080000000000008000000000000000000000000000 0x201000000342c08000128000034000000000000040000000000000) piece633) (join2 (join1 piece44 piece64) (join1 0x280000030000000020000008800000000000001000001c0018000 0x66000000033000000000000000000000000c0000))) (join4 (join2 (join1 0xc000000000000000000001040037c00000000002f0000000000000 0x2800000000000000e000000000800000200000100e76dc00d8000) piece645) (join2 (join1 piece4 piece5) (join1 piece10 0x1ef)))) 0x8000)))))

def rowGroup13 (i : Nat) : Nat := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then (join16 (join8 (join4 (join2 0x4000000000200000000000000000000300000000000804000400f0d8600004e00000d000000000000010000000000000000000a00000a8024bc00000000000000000000000000808000000000000000000000000000000000000000000000000000000 piece665) (join2 (join1 piece211 piece347) 0x6e8000000000000000150a00a001100000000840000000000000000000000010000000000400000500c002940000000000000000038282180000100000000400000400000000440000000000002c0000000000000)) (join4 (join2 0xa00000000000000380000000020000008000004079fb70036000000000100000000000008200400000000000000000000000c000000000000000000000040037c02005e00002f0000000000000 piece651) (join2 (join1 piece202 piece6) (join1 0xda08000000000000000000000000000000000000000000000f000002b818000000000010000000000 0x3fb7)))) 0x8000) else (join16 (join8 (join4 (join2 (join1 piece76 0x2004080041000000000400086001800023040000000000000400000000c0000) (join1 piece98 0x20003108800100000000000000c1800000040000000000000280000000000000)) (join2 (join1 piece87 0x2400180210000000000000000060c04000000000000000000080000000000000) (join1 piece80 piece165))) (join4 (join2 (join1 0x8808200000020000000000000000008700000440040000002d0210000000000 0x20000004018280000000000000800008580000000400101c0051121) (join1 0x2041100081000000000000000000000008044000420800000000000000000000 piece125)) (join2 (join1 0x3008100810010000000040000040000208444000000000000000000000000000 piece112) (join1 piece177 0x346d290000010000000000000040800008040000000000000000000000000000)))) 0x200)) else (if i < 211 then (join16 (join8 (join4 (join2 0x400000000000000000004a80080002040000000100012006000060000001000000000000010000000000000000000400000100c002140000000000000000008281188900000000000000000000000000040000000000000c0000000000000 (join1 piece252 0x50cc00000000000000000000001828110880000000000000000080000000000000000000000080000000000000)) (join2 (join1 piece273 piece370) (join1 piece493 piece262))) (join4 (join2 (join1 0x2092080000000000000080080400000000000000000000000000000004001c0200002d0000000000000 0x2000000402828000000000000800000858000000040010140056880) (join1 piece421 0xa004000040020000000000000000000a2000062180020000290000000000000)) (join2 (join1 0x10295000000000000000000028318810000000000000000000000000404000000000000000000000000000 0x8082800010005402004001c000100022004000000000000000000000000000) (join1 piece215 0x146d390000040000000000000080800008400000000000000000000000000000)))) 0x200) else (join16 (join8 (join4 (join1 0x3e0000000000002104d80000342008000100000000100000000000040000000000000 piece79) (join1 piece67 piece59)) (join4 (join1 0x20000c2800000000000000e000104880040000000000130e701c0018000 0x20001000000500000000400066c00000037440000000000002c00000000c0000) (join1 piece8 piece11))) 0x2000))) else (if i < 214 then (if i < 213 then (join16 (join8 (join4 (join2 (join1 0x110800000000000000000000000000000003000001001c3018000138000034000000000000040000000000000 piece299) (join1 0xae0240000000000000000000000000000a18000000000000000000000000000000000000000000000000000000 piece259)) (join2 (join1 piece349 piece244) (join1 piece246 piece351))) (join4 (join2 (join1 0xa840000000000000e000000888000001000000101a701c0018000 piece110) (join1 0x24000e00000000000000000028004034040202820000030000000000000 piece136)) (join2 (join1 0xc0000054004000000000000000000000 0x8800008580000000000101c0001da3) (join1 0x8440000420000000000000000000000 0xf330002b180000000000000000000000)))) 0x2000) else (join16 (join8 (join4 (join2 (join1 piece91 0x2600180214000000000000000060d84000000000000000000080000000000000) (join1 piece80 piece169)) (join2 (join1 piece76 0x4080001000000000400086001000023040000000000000400000000c0000) (join1 piece98 0x20003100000100000000000000c1800000040000000000000280000000000000))) (join4 (join2 (join1 0x38081008100120000000400000400002084440400000000002d0000000000000 piece114) (join1 piece178 0x3e6d290004012000000000000040800008040040000020000290000000000000)) (join2 (join1 0x80820000000000000000000000000870000044004000000000210000000000 0x800008580000000000101c0001121) (join1 0x2041100000000000000000000000000008044000420800000000000000000000 0x7030000b180000000000000000000000)))) 0x2000)) else (if i < 215 then (join16 (join8 (join4 (join2 (join1 piece102 0x20003188801100000000400080c19000000440000000000002c0000000000000) (join1 piece76 0x2004000040000000000000006001800023000000000000000000000000c0000)) (join2 (join1 piece80 piece167) (join1 piece87 0x2400180000000000000000000060c04000000000000000000080000000000000))) (join4 (join2 (join1 0x2041920081000000000000000000000008044040424800000000000000000000 piece127) (join1 0x8800000000020000000000000000008700000440000000002d0210000000000 0x401828000000000000000000000000000000000180051121)) (join2 (join1 piece183 0x346dab8000110000000040018040900008044000000000000000000000000000) (join1 0x3008100000010000000040000040000208444000000000000000000000000000 0x55008000000400000812100000000000000000000000000000)))) 0x800) else (join16 (join8 (join4 (join1 0x40bc0000000000000000000000008004120000000400000c00000000017c00005e00002f0000000000000 0x286000030000c560218000000080000020000010000cdc00d8000) (join1 0x2bc42000000000000000000000003ec9000000000000000000000000000000000000000000000000000000 0x1046010000800006180e0d0c0000006800000000000a0000000000000)) (join4 (join1 0x100215e080000000000000084000000100200000000000000000007800004bc1c0200002d0010000000000 0x880000000002000403828000000001cf00000440000000002d02101800533a5) (join1 0x103d500000000000000000707825a000010000000040000040000008044000000000000000000000000000 0x30081000000500550280400044c0000e3a544000000000000000000000000000))) 0x200)))) else (if i < 220 then (if i < 218 then (if i < 217 then (join16 0x415c000400000002000000000001410000a00000000030c000000000000000000001164415ee9400e8c000000000010001db58000000000000008c0000000000000000000000000000a7800374f8185a4c002d021000000000010283000000000000000000000002d00000000a317680000000000000000000000007beae0ddbe7616d71b0b40840700000001bf172000000000030003040000000000000006043b7c001000000000000000000000008044040424820000000000000000000 8) else (join16 (join8 (join4 (join2 (join1 0x3e0000000000002004d80000002000000000000000100000000000040000000000000 piece78) piece635) (join2 (join1 piece48 piece58) (join1 piece60 piece21))) (join4 (join2 (join1 piece82 piece132) piece647) (join2 (join1 piece4 piece10) (join1 piece5 0x1ef)))) 0x8000)) else (if i < 219 then (join16 (join8 (join4 (join2 (join1 0x4000000000000000000000000001046016000800006d800010c0000006800000000000a0000000000000 0x2f802000000000000000000000000889000000000000000000000000000000000000000000000000000000) piece670) (join2 (join1 0x2800000300000000200000000090000028000014000cdc00d8000 0x280000000000000000000000000004020000000000000000000000016c00005600002b0000000000000) piece671)) (join4 (join2 (join1 piece158 piece223) piece676) (join2 (join1 piece117 piece228) piece667))) 0x4000) else (join16 (join8 (join4 (join2 (join1 piece80 piece173) (join1 piece91 0x2600180004000000000000000060d84000000000000000000080000000000000)) (join2 (join1 piece102 0x20003180001100000000400080c19000000440000000000002c0000000000000) (join1 0x80000030000000020000008800000000000001000001c0018000 0x4000000000000000000006000000023000000000000000000000000c0000))) (join4 (join2 (join1 piece184 0x3e6dab80061120000000400180409000080440400000200002d0000000000000) (join1 0x38081000000120000000400000400002084440400000000002d0000000000000 0x55409828000400000812100000000000000000000180050000)) (join2 (join1 0x2041920000000000000000000000000008044040424800000000000000000000 0x7038000b9d80000000000101c0000000) (join1 0x80000000000000000000000000000870000004000000000000210000000000 0x1121)))) 0x8000))) else (if i < 222 then (if i < 221 then (join16 (join8 (join4 (join2 (join1 0xaf0240000000000000000000000000000a18000000000000000000000000000000000000000000000000000000 piece260) (join1 0x10800000000000000000000000000000003000001001c3018000138000034000000000000040000000000000 piece298)) (join2 (join1 piece248 piece353) (join1 piece346 piece192))) (join4 (join2 (join1 0x24000e8040000000000000002800403c040203820000030000000000000 piece140) (join1 0x2800000000000000e000000880000000000000101a701c0018000 piece108)) (join2 (join1 0x8440040424000000000000000000000 0xf3b8002b9d80000000000101c0000000) (join1 0xc0000014000000000000000000000000 0x1da3)))) 0x8000) else (join16 (join8 (join4 (join1 piece390 0x1040000c000000000000000000000013f08180164000000000000010060d84000000000000000000080000000000000) (join1 piece362 0xc00000000000000000001ba004004000000000054080280006018000023000000000000000000000000c0000)) (join4 (join1 piece360 0x268558000400005542b8280066018008333000000000000000000001800d0000) (join1 piece194 0x400000000000000000000000000003300000180000000000000000007da3))) 0x2000)) else (if i < 223 then (join16 (join8 (join4 (join2 (join1 piece268 piece493) (join1 0x10400004000000000000000000000001a08080300000000000000010020084000000000000000000000000000000000 piece275)) (join2 (join1 0x50dc000000000000000000000018281182000000000000400180801000000040000000000000c0000000000000 piece254) (join1 0x4000000000000012a00000008000000000400008000000000000004000000000000040000000000000 0x400000100c00210000000000000000000828110000000000000000000000000000000000000000000080000000000000))) (join4 (join2 (join1 0x1e6dbb82061420000000400180809000084040400000200002d0000000000000 piece218) (join1 0x4000000000000000000080008000000054422828004000000022004000000000000040000100050000 0x102b1000000000000000000828310000000000000000000000000000400040000020000290000000000000)) (join2 (join1 0x4080000000000000000000000000a28000229d8800000000010140000000 0x30000000000000001000000000000000000001a14000000000000000000000000000000000024020000000000000000000) (join1 0x20000000000000000000000000000000000000000000000000000000008000000000000000006880 0x900800000000000000000000000000000000000000000000000000000010000000000000000000000)))) 0x4000) else (join16 (join8 (join4 (join2 (join1 0x2fc02000000000000000000000000889000000000000000000000000000000000000000000000000000000 0x1046016000800006d800010c0000006800000000000a0000000000000) piece638) (join2 (join1 0x280000000000000000000000000004020000000000000000000000017c00005e00002f0000000000000 0x2800000300000000200000000080000020000010000cdc00d8000) piece641)) (join4 (join2 (join1 piece223 piece158) piece656) (join2 (join1 piece228 piece117) (join1 piece206 0x33a5)))) 0x8000)))))

def rowGroup14 (i : Nat) : Nat := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then (join16 (join8 (join4 (join2 (join1 0x4201100000000c08000108000000100000000000040000000000000 0x3e0000000000002004c80000002000000000000000000000000000000000000000000) piece664) (join2 (join1 piece58 piece48) (join1 piece21 piece60))) (join4 (join2 (join1 piece132 piece82) piece659) (join2 (join1 piece10 piece4) (join1 0x1ef piece5)))) 0x4000) else (join16 (join8 (join4 0xfdf8806c000000000000000000000013f08180364000000000000010060d84000000000000000000080000000000000 0x205700c00000000000000000001ff00400408000000005d0c3fb0186019000023340000000000000400000000c0000) (join4 0x6700000000000000800008440000268558800400005ff3ffff01e6019008333340000000000000400001800d0000 0x300003608000000004000000000000000000000000000033000009980000000001f01c0007da3)) 0x1000)) else (if i < 227 then (join16 (join8 (join4 (join2 (join1 piece260 0xaf0240000000000000000000000000000818000000000000000000000000000000000000000000000000000000) (join1 0xc000000000000000000000010400000000000000000040008000c88000004000000000000040000000000000 0x1080000000000000000000000000000000300000100183010000130000030000000000000000000000000000)) (join2 (join1 piece353 piece248) (join1 piece192 piece346))) (join4 (join2 (join1 piece142 0x24000e80400000000000000020004038040203020000030000000000000) (join1 0x4000000000000000000066020000033000000000000000002100400c8000 0x2800000000000000c000000880000000000000101860180010000)) (join2 (join1 0xf3b8002b9d80000000000101c0000000 0x8440040424000000000000000000000) (join1 0x1da3 0xc0000014000000000000000000000000)))) 0x4000) else (join16 (join8 0x400000140120000000000000000006eb400000000009440154a0fad8710036e00095d000000000000090000000010000000000e00000f80f4bf9400000000000000000783821be490100000000400000400000000440000000000002c0000000000000 0xa000000000001d8380043000020500008000004079fb70036fedc0000010000000000009cfe0c00000000000000000000000c500000000400000c00000fc0037ebe1c5e00002f0010000000000) 0x200))) else (if i < 230 then (if i < 229 then (join16 (join8 (join4 (join2 (join1 piece277 piece371) (join1 piece493 piece266)) (join2 0x400000000000000000004a80000002000000000100012006000040000001000000000000010000000000000000000400000100c002140000000000000000008281188100000000000000000000000000040000000000000c0000000000000 (join1 piece252 0x50cc00000000000000000000001828110000000000000000000080000000000000000000000080000000000000))) (join4 (join2 (join1 0x102b50000000000000000008283188100000000000000000000000004040400000200002d0000000000000 0x8082800210005442286801c000100022004000000000000040000100050000) (join1 piece216 0x1e6d390004042000000000000080800008400040000020000290000000000000)) (join2 (join1 0x92080000000000000000080400000000000000000000000000000000001c020000000000000000000 0x800000858000000000010140006880) 0x100000000000000000000000000028800008860000000000000000000000000030000000000000001000000000000000000001218000000000000000000000000000000000024800000000000000000000))) 0x2000) else (join16 (join8 (join4 (join2 (join1 piece256 0x50dc000000000000000000000018281188800000000000400180801000000040000000000000c0000000000000) 0x4a80080000040000000100002004000020000000000000000000000000000000000000000400000100c002140000000000000000008281188800000000000000000000000000040000000000000c0000000000000) (join2 (join1 piece493 piece264) (join1 piece273 0x10400004000000000000000000000001808080000000000000000000020084000000000000000000000000000000000))) (join4 (join2 (join1 piece423 0xa004000060020000000000000000000a28000629d80200002d0010140000000) (join1 0x209208000000000000008000000000000000000000000000000000000400180200002d0000000000000 0x402828000000000000000000000000000000000100056880)) (join2 (join1 piece219 0x146dbb8000140000000040018080900008404000000000000000000000000000) (join1 0x10295000000000000000000028318000000000000000000000000000404000000000000000000000000000 0x80000000000054020000004000000022000000000000000000000000000000)))) 0x800)) else (if i < 231 then (join16 (join8 (join4 (join2 (join1 0x20000c00080000002000000000104000040000000000070000000000000 piece132) piece647) (join2 (join1 0x208000000000000000210000000000000 0x1cf00000040000000001002100000d8000) (join1 piece5 0x1ef))) (join4 (join2 (join1 0x3e0000000000002004d00000000000000000000000100000000000000000000000000 piece78) piece635) (join2 (join1 piece47 piece57) (join1 piece60 piece21)))) 0x80) else (join16 (join8 (join4 0x7ff3ffff006600006c333340000000000000c00001800d0000 0x7ff00000fb3ef) (join4 0xc0000ff80f1ff8000000600000000000000000000000000 0x7f0e00000000000000000000000000ffc0000000)) 0x10)))) else (if i < 236 then (if i < 234 then (if i < 233 then (join16 (join8 (join4 (join2 (join1 piece159 piece223) piece676) (join2 (join1 0x80000000000000000000000000001cf00000040000000001402100000d8000 0x100010400000000000000000400000000000000000000000000000080000004040000002b0000000000000) piece667)) (join4 (join2 (join1 0x4000000000000000000000000001046016000800006d8000108000000680000000000000000000000000 0x2f802000000000000000000000000888000000000000000000000000000000000000000000000000000000) piece670) (join2 (join1 0x2800000300000000200000000090000028000000000cdc0000000 0x280000000000000000000000000004020000000000000000000000016c0000560000000000000000000) piece671))) 0x40) else (join16 (join8 (join4 (join2 (join1 0x80000000000000000000000000000024000e8040000000000000002800403c040203820000030000000000000 piece140) (join1 0x2800000000300000e000000880000000000000141a701c0018000 piece108)) (join2 (join1 piece72 piece310) (join1 piece305 piece189))) (join4 (join2 (join1 0xa70240000000000000000000000000000a18000000000000000000000000000000000000000000000000000000 piece260) (join1 0x10800000000000000000000000000000003000001001c0018000138000034000000000000000000000000000 piece298)) (join2 (join1 piece247 piece337) (join1 piece329 piece191)))) 0x80)) else (if i < 235 then (join16 (join8 (join4 (join2 (join1 piece184 0x3e6dab80071120000000400180409000080440400000200002d0000000000000) (join1 0x38081000000120000000400000400002084440400000000002f0000000000000 0x55409828000400004812100000000000000080000180050000)) (join2 (join1 0x2041920000000000000000000000000008044040424800000030000000000000 0x7038000b9d80000002c00101c0000000) (join1 0x80000000000000000000000000000870000004000000000100210000018000 0xc1121))) (join4 (join2 (join1 piece80 piece172) (join1 piece90 0x2600180004000000000000000060d80000000000000000000000000000000000)) (join2 (join1 piece101 0x20003180001100000000400080c1900000044000000000000000000000000000) (join1 0x80000030000000020000008800000000000000000001c0000000 0x400000000000000000000600000002300000000000000000000000000000)))) 0x80) else (join16 (join8 (join4 (join1 piece379 0x2e8558000400005542b8280066018048333000000000000000800001800d0000) (join1 piece196 0x2000004000000000000000280000000000033000001800000000000000000c7da3)) (join4 (join1 piece385 0x1040000c000000000000000000000013708180164000000000000010060d80000000000000000000000000000000000) (join1 piece361 0xc00000000000000000001b800400400000000005408000000601800002300000000000000000000000000000))) 0x20))) else (if i < 238 then (if i < 237 then (join16 (join8 (join4 (join2 (join1 0x1e6dbb82071420000000400180809000084040400000200002d0000000000000 piece218) (join1 0x4000000000000000000880008000000054422828004000004022004000000000000040000100050000 0x102b1000000000000000000828310001000000000000000000000000400040000020000290000000000000)) (join2 0xc0000000000000004000000000000000000006850004000000000000000000000000000000090080000000000000000000000000000001000000000000000000000000008004080000000000000000000000000a28000229d88000000c0010140000000 (join1 0x20000000000000200000000000000000000008000000000000000000008000000040000000006880 0x100000000900800000000000000800000000000000000000000000000000000000010000000080000000000000))) (join4 (join2 (join1 piece267 piece493) (join1 0x10400004000000000000000000000001208080300000000000000010020080000000000000000000000000000000000 piece274)) (join2 (join1 0x40dc00000000000000000000001028118200000000000040018080100000004000000000000000000000000000 piece253) (join1 0x4000000000000012800000008000000000400000000000000000004000000000000000000000000000 0x400000000c00210000000000000000000028110000000000000000000000000000000000000000000000000000000000)))) 0x40) else (join16 (join8 (join4 (join2 (join1 0x38081008100120000000400000400002084440400000000002f0000000000000 piece115) (join1 piece178 0x3e6d290005012000000000000040800008040040000020000290000000000000)) (join2 (join1 0x80820000000000000000000000000870000044004000000100210000018000 0x800008580000000400101c00c1121) (join1 0x2041100000000000000000000000000008044000420800000030000000000000 0x7030000b180000000280000000000000))) (join4 (join2 (join1 piece90 0x2600180214000000000000000060d80000000000000000000000000000000000) (join1 piece80 piece168)) (join2 (join1 piece75 0x408000100000000040008600100002304000000000000000000000000000) (join1 piece97 0x20003100000100000000000000c1800000040000000000000000000000000000)))) 0x20)) else (if i < 239 then (join16 (join8 (join4 (join2 (join1 0x400000000000000000088082800210005442286801c000104022004000000000000040000100050000 0x102b1000000000000000000828310811000000000000000000000000400040000020000290000000000000) (join1 0x1e6d390205042000000000000080800008400040000020000290000000000000 piece214)) (join2 (join1 0x20000000000000200000000000000000000008000000000000800000858000000040010140006880 0x100000000900800000000000000800804000000000000000000000000000000000014020000080000000000000) 0xc0000000000000004000000000000000000004840004000000000000000000000000000000090000000000000000000000000000000001000000000000000000000000008004080000000000000000000000000a2000022180800000080000000000000)) (join4 (join2 (join1 piece369 piece274) (join1 piece265 piece493)) (join2 (join1 0x1000004000000000000012800000008000000000400040018000100000004000000000000000000000000000 0x400000000c00210000000000000000000028110810000000000000000000000000000000000000000000000000000000) (join1 0x40cc00000000000000000000001028110200000000000000000080000000000000000000000000000000000000 piece249)))) 0x10) else (join16 (join8 piece717 (join2 (join1 0x30c47c040627800000000000000000000 piece13) (join1 piece7 0x1def))) 0x800)))))

def rowGroup15 (i : Nat) : Nat := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then (join16 (join8 piece738 (join2 (join1 0x20c5da8000000000000000000000001efab8402f9d88000000002101c0000000 0x30000000000010001040000000000000006043b74000000000000000000000000008040040424020000000000000000000) (join1 0x20000000000000000080000000000050000000000000000c30000000808000000000210000007ba5 0x10001d808000000000000000c0000000000000000000000000000a7800000f010000000000000000000000))) 0x400) else (join16 (join8 piece719 (join2 0x8317680000000000000000000000007beae000be76000000000084070000000000030000000000010001040000000000000006043b7c000000000000000000000000008044040424820000000000000000000 (join1 0x10001da08000000000000000c0000000000000000000000000000a7800000f818000000000210000000000 0x80000000000050000000000000000c30000000000000000000000000007ba5))) 0x800)) else (if i < 243 then (join16 (join8 piece666 (join1 piece197 0x2085580000000050000000000000000c33300000180000000000000000007fef)) 0x200) else (join16 (join8 (join4 (join2 (join1 piece142 0x80000000000000000000000000000024000e80400000000000000020004038040203020000030000000000000) (join1 0x4000000000000000000066020000033000000000000000402100400c8000 0x2800000000300000c000000880000000000000101860180010000)) (join2 (join1 piece310 piece72) (join1 piece189 piece305))) (join4 (join2 (join1 piece260 0xa70240000000000000000000000000000818000000000000000000000000000000000000000000000000000000) (join1 0xc000000000000000000000010400000000000000000040008000c88000004000000000000000000000000000 0x1080000000000000000000000000000000300000100180010000130000030000000000000000000000000000)) (join2 (join1 piece337 piece247) (join1 piece191 piece329)))) 0x40))) else (if i < 246 then (if i < 245 then (join16 (join8 (join4 (join2 (join1 piece223 piece159) piece656) (join2 (join1 0x100010400000000000000000400000000000000000000000000000080000004040000002f0000000000000 0x80000000000000000000000000001cf00000040000000001002100000d8000) (join1 piece206 0x33a5))) (join4 (join2 (join1 0x2fc02000000000000000000000000888000000000000000000000000000000000000000000000000000000 0x1046016000800006d8000108000000680000000000000000000000000) piece638) (join2 (join1 0x280000000000000000000000000004020000000000000000000000017c00005e0000000000000000000 0x2800000300000000200000000080000020000000000cdc0000000) piece641))) 0x80) else (join16 (join8 (join4 (join2 (join1 piece132 0x20000c00080000002000000000104000040000000000030000000000000) piece659) (join2 (join1 0x1cf00000040000000001002100000d8000 0x208000000000000000210000000000000) (join1 0x1ef piece5))) (join4 (join2 (join1 0x4201100000000c08000108000000100000000000000000000000000 0x3e0000000000002004c00000000000000000000000000000000000000000000000000) piece664) (join2 (join1 piece57 piece47) (join1 piece21 piece60)))) 0x40)) else (if i < 247 then (join16 (join8 (join4 (join2 (join1 0x2041920081000000000000000000000008044040424800000030000000000000 piece127) (join1 0x8800000000020000000000000000008700000440000000003d0210000018000 0x4018280000000000000000000000000000000001800d1121)) (join2 (join1 piece183 0x346dab8001110000000040018040900008044000000000000000000000000000) (join1 0x3008100000010000000040000040000208444000000000000020000000000000 0x55008000000400004812100000000000000080000000000000))) (join4 (join2 (join1 piece101 0x20003188801100000000400080c1900000044000000000000000000000000000) (join1 piece75 0x200400004000000000000000600180002300000000000000000000000000000)) (join2 (join1 piece80 piece166) (join1 piece86 0x2400180000000000000000000060c00000000000000000000000000000000000)))) 8) else (join16 (join8 (join4 (join2 (join1 0x100000000000000000000000000a004080060020000000000000000000a28000629d88200002d0010140000000 piece422) (join1 0x20000000000000200000000000000000402828000000000000000000008000000040000100056880 0x100000020900800000000000000800000000000000000000000000000000000040010020000290000000000000)) (join2 (join1 0x146dbb8201140000000040018080900008404000000000000000000000000000 piece217) (join1 0x4000000000000000000880008000000054020000004000004022004000000000000000000000000000 0x10291000000000000000000028310001000000000000000000000000400000000000000000000000000000))) (join4 (join2 (join1 0x40dc00000000000000000000001028118a80000000000040018080100000004000000000000000000000000000 piece253) (join1 0x4000000000000012800200008100000000400000010000080000004000000000000000000000000000 0x400000000c00210000000000000000000028110880000000000000000000000000000000000000000000000000000000)) (join2 (join1 piece263 piece493) (join1 0x10400004000000000000000000000001008080200000000000000000020080000000000000000000000000000000000 piece270)))) 4)))) else (if i < 252 then (if i < 250 then (if i < 249 then (join16 (join8 (join4 (join2 (join1 piece173 piece80) (join1 0x2600180004000000000000008060d8c000000000000000000080000000000000 piece89)) (join2 (join1 0x20003180001100000000400080c19080000440000000000002c0000000000000 piece100) (join1 0x4000000000000000000006020000023000000000000000000000400c8000 0x8000003000000000000000880000000000000100000180010000))) (join4 (join2 (join1 0x3e6dab82061120000000400180409000080440400000200002d0000000000000 piece180) (join1 0x55409868000400000812104000000000000040000180050000 0x3808100000012000000000000040000208440040000000000290000000000000)) (join2 (join1 0x7038400b9d88000000000101c0000000 0x2041920000000000000000000000000008040040424000000000000000000000) (join1 0x210000001121 0x80000000000000000000000000000870000004000000000000000000000000)))) 0x4000) else (join16 (join8 (join4 (join1 piece31 0x80000ec00e1d84000000600000000000080000000000000) (join1 0x90e0000000000000000000000000013c0038000 piece24)) (join4 (join1 piece36 piece39) (join1 0x7ff0000000000 0x33ef))) 0x2000)) else (if i < 251 then (join16 (join8 (join4 (join2 (join1 0x2600180214000000000000008060d8c000000000000000000080000000000000 piece89) (join1 piece169 piece80)) (join2 (join1 0x4080001000000000400086021000023040000000000000400000400c8000 piece74) (join1 0x20003100000100000000000000c1808000040000000000000280000000000000 piece96))) (join4 (join2 (join1 piece114 0x3808100810012000000000000040000208440040000000000290000000000000) (join1 0x3e6d290204012000000000000040800008040040000020000290000000000000 piece176)) (join2 (join1 0x800008580000000002101c0001121 0x80820000000000000000000000000870000044004000000000000000000000) (join1 0x7030400b180800000000000000000000 0x2041100000000000000000000000000008040000420000000000000000000000)))) 0x1000) else (join16 (join2 (join1 0x1cf3b8772f9d8d95cec6c02101c0000000 0x30c4780c0627060313830000000000000) (join1 0x21ec5b1c9def 0x10c000081400020a000101c60180610000)) 4))) else (if i < 254 then (if i < 253 then (join16 (join8 (join4 (join2 (join1 0x20003188801100000000400080c19080000440000000000002c0000000000000 piece100) (join1 0x2004000040000000000000006021800023000000000000000000000400c8000 piece74)) (join2 (join1 piece167 piece80) (join1 0x2400180000000000000000008060c0c000000000000000000080000000000000 piece85))) (join4 (join2 (join1 piece128 0x2041920081000000000000000000000008040040424000000000000000000000) (join1 0x401828000000000000000000000000000040210180051121 0x880000000002000000000000000000870000044000000000290000000000000)) (join2 (join1 0x346dab8200110000000040018040900008044000000000000000000000000000 piece179) (join1 0x55008040000400000812104000000000000000000000000000 0x3008100000010000000000000040000208440000000000000000000000000000)))) 0x400) else (join16 (join8 (join4 (join2 (join1 0x3e6dab82071120000000400180409000080440400000200002d0000000000000 piece180) (join1 0x554098680004000048121040000000000000c0000180050000 0x38081000000120000000000000400002084400400000000002b0000000000000)) (join2 (join1 0x7038400b9d88000002c00101c0000000 0x2041920000000000000000000000000008040040424000000030000000000000) (join1 0x2100000c9121 0x80000000000000000000000000000870000004000000000100000000010000))) (join4 (join2 (join1 piece172 piece80) (join1 0x2600180004000000000000008060d88000000000000000000000000000000000 piece88)) (join2 (join1 0x20003180001100000000400080c1908000044000000000000000000000000000 piece99) (join1 0x400000000000000000000602000002300000000000000000000040000000 0x8000003000000000000000880000000000000000000180000000)))) 0x40)) else (if i < 255 then (join16 (join8 (join4 (join2 (join1 piece220 0x1e6dbb80071420000000400180809000084040400000200002d0000000000000) (join1 0x102b50000000000000000008283180010000000000000000000000004040400000200002d0000000000000 0x880000000000054422828004000004022000000000000000000000100050000)) (join2 0x40000000000000000000000000200100000000000000000000000000028a00008a76000000030004050000000000030000000000000001000000000000000000001a1c001000000000000000000000000000000024820000000000000000000 0x80000000000000000000002000000000000000000000000000000000000001a200000000000001000000009208000000000000008000000000000000000000000000000000000000180000000c0000000000000)) (join4 (join2 (join1 piece493 piece267) (join1 piece276 0x10400004000000000000000000000001208080100000000000000010020080000000000000000000000000000000000)) (join2 (join1 piece255 0x40dc00000000000000000000001028118000000000000040018080100000004000000000000000000000000000) 0x4a00000000000000000100000000000000000000000000000000000000000000000000000400000000c00214000000000000000000028118000000000000000000000000000004000000000000000000000000000))) 0x80) else (join16 (join8 (join2 0x2d7f80000342c8800012800047c040000000000250000000000000 0x12800000300000e603900003b800000000000001000001c00d8000) (join2 0xc2800000000000000e0013cc003fc40002000003f0e76dc00d8000 0x500000000400066c0001cf00000040000000000002100000001ef)) 0x400)))))

def rowGroup16 (i : Nat) : Nat := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then (join16 (join8 (join2 0x2800002a0092e40000000000000000001004000a024000000000000000000000000000000000000000000000000000000000010000005004804000000000000000000c00000000002510001003c3618000138000474000000000000240000000000000 (join1 0x400000000000001ba10000008200000005428068004400c80002104000000000000040000000040000 0x400000500d00290000000000000000003828211440010000000000000040000000040000000000000280000000000000)) (join2 (join1 0x2800000000000000e0010c0000914000280000141e7edc00d8000 0x100000000000008240400000000000000000000000c0000000000000000000000c0036c06045600002b0000000000000) (join1 0x4020000000000000000000000000000000000040007600000000000000808000000000010000003fb7 0x90d808000000000000000000000000500000000000000c00000f000002b010000000000000000000000))) 0x400) else (join16 (join8 (join2 0xa000000000000015148000034000e6039080000008400002000001100001c0018000 0x34000000000000622ed00003002c00000000000003100000000000240006c000c0000) (join2 0x2800000004000660e0010c3b84004000000000140e701c00d81ef 0x2000120000c500000000000000c0001ffc4400440000000002b0000000000000)) 0x100)) else (if i < 259 then (join16 (join8 (join2 (join1 piece32 0x80000ec000000400000060000000000008000ec000c0000) piece653) (join2 piece37 (join1 0 piece40))) 0x800) else (join16 (join8 (join2 (join1 0x400000000000000000000000020000120000004001d6e2d880000008800002000001200001c0018000 0x8d0000000000000000000000003c400100000000000000c00000000000c0000060000030000000000000) (join1 0x4000000000000000000000000001046284000830006c00000040000007000000800000c000cc000c0000 0x2f02a000000000000000000000000089402000000000000000000000001600000500000280000000000000)) (join2 (join1 0x402000000000000000000000800000005542b868004400000c321040008080000000402101800533a5 piece236) (join1 piece160 piece230))) 0x100))) else (if i < 262 then (if i < 261 then (join16 (join2 0x24a4000000000000000000000000000000000000000000013cc003fd46047ea3003f1e7edc07d8000 0xdb5800000000000000000000000000000000000000000001cf000002f818015c0000021003b003fff) 4) else (join16 (join2 (join1 0x10c000091400028a000141e7edc07d8000 0x24a40000000000000000000000000000000000000000000030c0036c06045603002b0000000000000) (join1 0x2100000000000000000000000000000000000000000000000000000080800040000021003b003fff 0xd94800000000000000000000000000000000000000000001cf000002f010015800000000000000000)) 4)) else (if i < 263 then (join16 (join8 (join4 (join2 0x940000000000000000000000008000102000000400056c21800000008c00002600001300001c0018000 0x402800000000000000000000000000042a4000030000c00000000000017000005800002c000cc000c0000) (join2 0x840000000000000000000000003e400010000000000180e0d08000000080000000000020000000000000 0x2b40200000000000000000000000018d600000080000600000004000000600000000000080000000000000)) (join4 (join2 0x205a080000000000000080000000000200040382800000000007000004b8180200002d02101800533a5 0x100010400000000000000008c0000001002000000000000000001cf8000044404000000290000000000000) (join2 piece234 0x1400000000000000000070181420000500000000000000c0000208440000000000000000000000000000))) 0x100) else (join16 (join8 (join4 (join2 (join1 0x2090e0400000000000000000000000013c0038000 0xc000000000000000000000000000000ec000c0000) piece652) (join2 (join1 piece30 0x80000e00000004000000600000000000080000000000000) piece639)) (join4 (join2 piece33 (join1 0 piece34)) (join2 piece35 (join1 0 piece38)))) 0x800)))) else (if i < 268 then (if i < 266 then (if i < 265 then (join16 (join8 (join4 (join2 (join1 0xe6020000000008000002000001000001c0018000 0x20000000000000050000000000000000100000000040000000000010000000000000) (join1 0x28100003000000000000000000000000000000000006c000c0000 0x40000000000000002400000000000000000000003000000000000200000000000000)) (join2 (join1 piece42 0x80000000000000100480000300000000000000000000000000000000000000000000) (join1 0x4200000000000c00000000000000100000000000040000000000000 0x300000000000002004800000002000000000000000000000000000000000000000000))) (join4 (join2 (join1 0x20000000000000000000000402100400c81ef 0xc0010c0000004000000000100000180010000) (join1 0x1cf0000004000000000280000000000000 piece69)) (join2 (join1 piece26 piece50) (join1 piece129 piece81)))) 0x100) else (join16 (join8 (join4 (join2 (join1 0x40000000000000000000000000000002000000400056021800000008000002000001000001c0018000 0x900000000000000000000000008000100000000000000c00000000000c0000060000030000000000000) (join1 0x284000030000c000000000000010000008000004000cc000c0000 0x4028000000000000000000000000000402000000000000000000000001600000500000280000000000000)) (join2 (join1 0x2000010000000000180e0d08000000080000000000020000000000000 piece224) (join1 0x400000000000000000000000000104600000080000600000004000000600000000000080000000000000 0x2b002000000000000000000000000089000000000000000000000000000000000000000000000000000000))) (join4 (join2 (join1 0x200000000000000000000000000000004038280000000000000000008080000000402101800533a5 piece207) (join1 piece122 piece229)) (join2 piece675 (join1 piece152 piece222)))) 0x100)) else (if i < 267 then (join16 (join8 (join2 0x100000180000008240400000000000000000000001c2800000000300000e0010cc003fd46047e00003f1e7edc00d8000 0x100000094da08000000000002008000000000500000000680076c00000f000002b8180000002c0010000043fb7) (join2 0x1a00000e006cbd000000000000000000c40100028082510001003c0618000138000474000000000000000000000000000 0x400000400d0029400000000000001b813028219640010005428040004440c80002144000000000000000000000000000)) 4) else (join16 (join8 (join2 (join1 0x2800000000200000e0010c0000904000200000340e76dc00d8000 0xc0008000000000000000030c0036c00000000002b0000000000000) (join1 0x400066000000000000000000000000002100000c81ef 0x500000000000000c0001cf0000004000000000100000000010000)) (join2 (join1 0x251100000340c08000128000474000000000000000000000000000 0x86e00000000080000000000008040000000000000000000000000) (join1 0xe603800003300000000000000000000040000000 0x128000003000000000100000880000000000000000000180000000))) 4))) else (if i < 270 then (if i < 269 then (join16 (join8 (join2 0x40000020000002090100000000000000000000000700000000000000000000003000db01811580000ac00000000000000000000000010000000000000000000000000000000000002800000000300000e0010c0000914000280000341e7edc00d8000 (join1 0x4020000000000000200000000000000000000068007600000000000000808000000040010000043fb7 0x100000090d808000000000000008000000000500000000000000c00000f000002b010000000280000000000000)) (join2 0x280000280092e40000000000000000001004000a020000000000000000000000000000000000000000000000000000000000010000004004804000000000000000000c00000000002510001003c0618000138000474000000000000000000000000000 (join1 0x400000000000001b810000008200000005428040004400c80002104000000000000000000000000000 0x400000400d00290000000000000000003028211440010000000000000040000000040000000000000000000000000000))) 4) else (join16 (join8 (join1 0x3e0000000000002156d80000342008000100000003140000000000250000000000000 0x4229000003000c0e603908000000800000200000100006dc00d8000) (join1 0x20000c2800000000000000e0013cc880044000000000130e701c0018000 0x20001000000500000000400066c0001cf37440040000000002c02100000c01ef)) 0x200)) else (if i < 271 then (join16 (join8 (join1 0x4040000000000000000000000003046296000830406dd6e2d8c000000f800002800001e000cdc00d8000 0x2f8fa000000000000000000000003cc94120000000000000c00000000016c00005600002b0000000000000) (join1 0x402000000000000000388810800005205542b8680044c0001efa5440448080000002d02101800533a5 0x103f15c080000000000000787825200101200000000000004000007804004b414020000290000000000000)) 0x100) else (join16 (join8 0x40000000000000000000000080a001c600005400000001a0039b064003cff100ae760000000b0004070030768c00000000000180000000000000000000000000000024001ea840000000300000e0280cccfc054627820000371a701c0018000 (join1 0xe736c0000000000000000000004010003a183100001001c0018000138000474000000000000000000000000000 0x40fd00000000000000000019813528219640110005408040018440d80002144000000000000000000000000000)) 2)))))

def rowGroup17 (i : Nat) : Nat := (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then (join16 (join8 (join1 0x3e6dab820711205540986801844090487a3c404b9d88200002d02101c00d9121 0x79db9638d1012000000000000040000a784400444240000003b0000000010000) (join1 0x67007dbef41100000000400086e3d88002344000000000000000000040000000 0x2499e70a400003000010000100000880040000020000000000180000000)) 1) else (join16 (join8 0xc0000000400040fc64020000000000000024eed563440000000000000000000000010001000d0080000a4000000000000000000000000100000004020000000000000201eedfb820714205442286801c0809040aac040629d88200002d0010140056880 0x80000100000000b400d400000000000000000104e05433400000000000000000000000000000000000000000000000000000000000001040040fd000040000000000000128053281dafb00000004000400180a0180000004000000000000000000000000000) 1)) else (if i < 275 then (join16 (join8 (join2 0x37c00005f5fffef0000000000000 0x80000020a00010000eddb7d8000) (join2 0x1fffffc06ffff8000000002101c0000000 0x10c0000014000000000001e70000001def)) 0x400) else (join16 (join8 (join2 0x90000028a42e94000eddb7d8000 0x36c0000575bd16b0000000000000) (join2 0x10c088805485d000000001e701c0001def 0x1fff77402f7a2800000000000000000000)) 0x100))) else (if i < 278 then (if i < 277 then (join16 (join8 (join1 0x20001000000500000000400066c2001cf37440040000000003c02100400d81ef 0x20000c2808000000200000c0013cc880044000000000330c60180010000) (join1 0x4229100003040c0e603908000000900000200000000006dc0000000 0x3e0000000000002156c00000300000000100000003040000000000000000000000000)) 1) else (join16 (join8 (join1 0x402000000000000000388810800005205542b8680044c0005efa5440448080000003f02101800db3a5 0x103f15c080000000000000787825200101200000000000004000007804004b4140200002b0000000000000) (join1 0x4040000000000000000000000003046296000830406dd6e2d88000000f8000028000000000cdc0000000 0x2f8fa000000000000000000000003cc84120000000000000c00000000016c0000560000000000000000000)) 1)) else (if i < 279 then (join16 (join8 0xc780800000420066ce001ffc003fc40002000003f0e76dc00d81ef 0x3fff00003340c8e603928003ffc0400000000000000001c0000000) 1) else (join16 (join8 (join2 0x3888928812112055409868018440104a7a5c404485c0000003f02101c00d9121 0x7f7f3d32c501200000000000004080007834404b5a08200002b0000000000000) (join2 0x26005a8316708400003040018662d88002b840000000000000000001c0000000 0x6100377cfc6120000000000000c1808000040040000020000000000000000000)) 1)))) else (if i < 284 then (if i < 282 then (if i < 281 then (join16 (join8 (join2 (join1 0x20000040800010000000006800e602100003b840008580000000402101c00c9da3 0x1000000000000000000000000000000000000a840000000300000c0000c0888054005000000301860180010000) (join1 0x1000000000000000000000000028003100000500000000000000c18080f374402b180800000280000000000000 0x80000000000000000000000000000024001e0000000000000000002000c470040622020000030000000000000)) (join2 (join1 0xd000000000000000000019810400008200100005408040018400d88002104000000000000000000000000000 0x411480000000000000000000000000000800310000100180010000130000470000000000000000000000000000) (join1 0x40ed00000000000000000000003528211640010000000000000040800000040000000000000000000000000000 0xa62240000000000000000000004010003818000000000000000000000000000000000000000000000000000000))) 1) else (join16 (join8 (join4 (join1 0x20000000000000000880000000002000403828000000001cf00000448080000003d02101800db3a5 0x100215c080000000000000084000000100200000000000000000007800004b4140200002b0000000000000) (join1 0x40000000000000000030081080000500550280400044c0004e3a5440000000000000a0000000000000 0x103d1000000000000000007078252001010000000000000040000008040000000000000000000000000000)) (join4 (join1 0x40000000000000000000000000000286000030400c560218000000090000028000000000cdc0000000 0x40b80000000000000000000000008004120000000000000c00000000016c0000560000000000000000000) (join1 0x4000000000000000000000000003046010000800006180e0d08000000680000000000000000000000000 0x2b842000000000000000000000003cc8000000000000000000000000000000000000000000000000000000))) 1)) else (if i < 283 then (join16 (join8 (join4 (join1 0x2001cf00000040000000003c02100400d81ef 0x80000000000000000c0012c8000044000000000330000180010000) (join1 0x20001000000500000000400066c0000003744000000000000040210000000000 0x20000428080000002000000000104880000000000000000c60000000000)) (join4 (join1 0x2810000300000e602000000000800000200000000006dc0000000 0x60000000000000052400000000000000100000003040000000000000000000000000) (join1 0x4201000000040c08001908000000100000000000000000000000000 0x380000000000002104c00000300000000000000000000000000000000000000000000))) 1) else (join16 (join8 (join4 (join2 0x2a419200870020000000000000000000783c404bdfc8200002f00101c0000000 0x8800000000020004018280000000008700000440000000003d02101800d9121) (join2 0x757fafba51110000000040018040900008044000000000000000000000000000 0x3008100000010055008040000440004a1a5440000000000000a0000000000000)) (join4 (join2 0x200033c8867124000000400080c1908000044040000020000000000000000000 0x200400006008400003000000602180002b800000000000000000001c0000000) (join2 piece174 0x24001a0104700000000000018060d08000000000000000000000000000000000))) 4))) else (if i < 286 then (if i < 285 then (join16 (join8 (join4 (join2 0xc2808000000200000e000104003fc00002000003f0e76dc00d8000 piece66) (join2 0x12c8000004000000000210000000000000 0x1cf00000040000000001002100000d81ef)) (join4 (join2 0x285f00000340c8800012800003c000000000000000000000000000 piece68) (join2 0x52000000000000000000000440040000000000000000000000000 0x28000003000006602000003b800000000000000000001c0000000))) 0x40) else (join16 (join8 (join4 (join2 0x88082000200200040182800000000087008004485c0000003d02101c00d9121 0x2a4110008500200000000000000000007834404b5a08200002b0000000000000) (join2 0x3008928810110055008040018440104a1a5440000000000000a0000000000000 0x757f2d3241010000000000000040800008040000000000000000000000000000)) (join4 (join2 0x200408006108400003040008602180002b840000000000000000001c0000000 0x20003348846120000000000000c1808000040040000020000000000000000000) (join2 0x24001a0314700000000000018060d08000000000000000000000000000000000 piece170))) 1)) else (if i < 287 then (join16 (join1 0x279100000342c0e60f9290c3774904000200000340e76dc00d81ef 0xdfee800030000800c0101ffc88b6c40000000003b0000180010000) 1) else (join16 (join4 (join2 0x3e0002000120006e55d80000042c080c01081044441400000000002f0000000000000 0x12800000034000e60f900003b80000000000000100e701c00d8000) (join2 0x2a000003000000002001ef8003844000200000310216dc00d8000 0x500000000000066000010c00000040000000000000000000001ef)) 0x40)))))

def rowGroup18 (i : Nat) : Nat := (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then (join16 (join4 (join1 0x2ab547d713801037a000034000000000000040000000000000 0x554ab828ec66e1d84c333006000000000000800001800d0000) (join1 0x90e000000000000000000000007ff13c0038000 0x760000000000000000000000000000ec000c33ef)) 0x20) else (join16 (join4 (join2 (join1 0x4000000000000000000038081001046536000800406d80c010c2084446c00000000002f0000000000000 0x2f942000000000000000004010042889000000000000000000000000000000000000000000000000000000) (join1 0x400000000000000000000000820000005542b8680044e0d80c32104000000000000040000180050000 0x102f1000000000000000003868213c40012000000000000040000008040040000020000290000000000000)) (join2 (join1 0x80000000028000003000000002001cf000090400028000014021cdc00d8000 0x100290400000000000000000400000004020000000000000000000080016c04045600002b0000000000000) (join1 0x40200000000000000000000000000000000000400056000000000000008080000000000100000033a5 0x905808000000000000000000000000100000000000000c000007000000b010000000000000000000000))) 0x40)) else (if i < 291 then (join16 (join4 (join2 0x1d0800000000000000000000104004082003a84001001c301e60edb8003bbc000001000000141a701c00d8000 0xae2340000000000000000000002100335e58e500000000000000c18280044740402028200002b0000000000000) (join2 0x501400000000000000000019a000000088001100054080680184001000c2dc405485c0000002400101c0041da3 0x50ec00000000000000000000007c382130010100000000000000408000fb74002b5a0000000280000000000000)) 0x10) else (join16 (join4 (join2 (join1 0x26009a8216100055409868018460d8c8121040000000000000c0000180050000 0x38081209167124000000000100401002084400400000000002b0000000000000) (join1 0x7f6d2d3ee5012000000000000040800008040040000020000290000000000000 piece182)) (join2 (join1 0x4080001000000000400086021000023840008580000000402101c00c9121 0x80820002008400003000000000000870880044004000000100000180010000) (join1 0x20003100000100000000000000c180807034400b180800000280000000000000 0x2041124004602000000000000000000008040040420020000030000000000000))) 0x10))) else (if i < 294 then (if i < 293 then (join16 (join4 (join1 0x2a007188861120004018680086c39880723c404b9d88200002d02101c00d9121 0x28c192408760a4000030000000000008788c00444240200003b0000180010000) (join1 0x756dbfb671110055008040018460d0c81a144000000000000080000000000000 0x711a1639dc710000000000010040100208440000000000000020000000000000)) 1) else (join16 (join4 (join1 0x50dc00000000000000000019a03c282180001100054080680184429080f3bc402b9d80000002c00101c00c9da3 0x50244000000000000000000000401000380189000000000001000c1300c8440054424020000330000180010000) (join1 0xe10000000000000000000001250071964015000000004000e6c1d80003744000000800000040210000000000 0xaf12800000000000000000000000000240187284001001830000000000048b8000203000000001860000000000)) 1)) else (if i < 295 then (join16 (join4 0xc100000040b000dc64020000000000000024e6d523440000000000000000000000000001000d0080000a400000000000000000000000050dc00004020000000000012a01a28518b860020004028680180801800a28040629d88200002d0010140056880 0x800000000000008440f440000000000000000104e8d4714400000000000000000000000100000000000000000000000000000000000010400006100004000000000000000005dedbfa63114005402004001c0a098402a404000000000000000000000000000) 1) else (join16 (join4 (join2 0x140290400000000000000008c000000142a6000030000c0002001cf8001fc44047e00003f021cdc00d8000 0xb45a08000000000000008000008000120004038680056c018007000004b8180200002d00101800533a5) (join2 0x2bd4200000000000000000701814298d6510000800406180c010c2084446800000000000a0000000000000 0x102d500000000000000000306821b6400100550280400044e0c00c3a144000000000000000000000000000)) 4)))) else (if i < 300 then (if i < 298 then (if i < 297 then (join16 (join4 (join1 0x20041702090e040000000000000000000047ff13c0038000 0x4038280c760018000000000000000000000000ed800d33ef) (join1 0x2a9543c011801033a000034000000000000000000000000000 0x550a8000e066e1c04c33300600000000000080000000000000)) 2) else (join16 (join4 (join2 (join1 0x28100003000000002001cf00008040002000003c0216dc00d8000 0x60000000000000802400000000000000000208003040000000000230000000000000) (join1 0xe6020000000000000000000000000000400c81ef 0x5000000000000000c1010c0000004000000000100000180010000)) (join2 (join1 0x2000100004251000000040c080c0108000444100000000000040000000000000 0x380000000020002404c80000002000000000104000000000000000000000000000000) (join1 0x40006601800003300000000000000000210000000000 0x128000000300000000000000880000000000000000c60000000000))) 4)) else (if i < 299 then (join16 (join4 (join2 (join1 0x88000000002a6000030000c0002001cf00009440002800003d021cdc00d8000 0x140290400000000000000000400000014020000000000000000000080016c04045600002b0000000000000) (join1 0x40200000000000000000000000000000004038680056001800000000008080000000400101800533a5 0xb05808000000000000008000008000120000000000000c000007000004b010020000290000000000000)) (join2 (join1 0x4000000000000000000030081001046510000800406180c010c2084446800000000000a0000000000000 0x2b942000000000000000004010042889000000000000000000000000000000000000000000000000000000) (join1 0x40000000000000000000000082000000550280400044e0c00c32104000000000000000000000000000 0x102d1000000000000000003068213440010000000000000040000008040000000000000000000000000000))) 4) else (join16 (join4 (join2 0x1b00000a802cbc082004000000000000c0000000808e290001003c361800e138004037fc02007e00003f1e7edc00d8000 0x1000940000000000000000100000016400500000000400076c0c80000000000000000000000000000000000) (join2 0x5004001000400000000000000040100020010500000000000000000010c8440014404000000200000000000000 0x400000500c00294da080000000001ba038282180000100054280680044400000f214402b8180000002c0010000043fb7)) 0x40))) else (if i < 302 then (if i < 301 then (join16 (join4 (join2 (join1 0x229100000342c0800e128000034900000200000140e76dc00d8000 0xc84e8000000008000000010400b6c00000000002b0000000000000) (join1 piece29 0x1500000000000000c0100000000000000000000000000000000000)) (join2 (join1 piece65 piece49) (join1 0x66020000033000000000000000002100400c81ef 0x28000003000000000001cf0880004000000000100000180010000))) 0x40) else (join16 (join4 (join2 0x400000101c00234920800000000012a00a2891c99200000040286801800018000080404085c0200002d0010140056880 0x3000000050ec00141000000000000000001b39758ac50020000000000000800000a20000621a4820000290000000000000) (join2 0x104000061102d50000000000000000059a8bf8e1110005402004001c020184022404000000000000000000000000000 0x20000000000000210014000000000000000000557f3d3661040000000000000080800008400000000000000000000000000000)) 1)) else (if i < 303 then (join16 (join4 (join2 (join1 0x2004080061000004018680086021800023840008580000000402101c00d9121 0x88082000200a400003000000000000870880044004000000390000180010000) (join1 0x2a003108840120000000000000c180807034404b180820000290000000000000 0x2041124085602000000000000000000008040040420020000030000000000000)) (join2 (join1 0x24009a8210100055008040018460d0c812104000000000000080000000000000 0x3008120914710000000000010040100208440000000000000020000000000000) (join1 0x756d2d3661010000000000000040800008040000000000000000000000000000 piece181))) 1) else (join16 (join8 (join4 (join2 0x8000000000000000000000000200033c000fd04000000400080c192800447c0402038200002f0000000000000 0x40000002800000000300660e000003b80000000000000141a701c00d8000) (join2 0x1000000000000000000000000008000000010000000000000000000000fbfc006bdfc0000002c00101c0000000 0x1000000000000000000000002000000000000000000000280000000000c0000014000000000200000000041da3)) (join4 (join2 0xa72340000000000000000000000100001e58000000000000000000000000000000000000000000000000000000 0xd0800000000000000000000104000000003000001001c0018000db8000034000000000000000000000000000) (join2 0x40fc0000000000000000000000743821b800110000000040018040900000044000000000000000000000000000 0x400400000000000000000019800000000000010005408000000400000002540000000000000000000000000000))) 0x40)))))

def rowGroup19 (i : Nat) : Nat := (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then (join16 (join8 (join4 (join2 0x2808000004000660e000003b84000000000000140e701c00d8000 0x2000120000c500000000020000c00001044400400000000002f0000000000000) (join2 0x10c00000040000000001102100000181ef 0x1ef80000040000000002000000000c0000)) (join4 (join2 0xa0000000000000101400000340008001908000000000000000000000000000000000 0x340000000000006204d00000000c00000000000000100000000000000000000000000) (join2 0x500000000000066020000000008400002000000000001c0000000 0x2a000003000000000000000003000000000000000006c00000000))) 0x10) else (join16 (join8 (join4 (join2 0x4080001a840000004300e60e100003b8c000001000000141a701c00d8000 0x80000000000000000000000002000334000e500000000000000c18280044740402028200002b0000000000000) (join2 0x1000000000000000000000002000000000000000000000280000000000c088005485c0000002400101c0041da3 0x1000000000000000000000000008000000010000000000000000000000fb74002b5a0000000280000000000000)) (join4 (join2 0x1d0800000000000000000000104000002003000001001c0018000db8000034000000000000000000000000000 0xa62340000000000000000000000100001e58000000000000000000000000000000000000000000000000000000) (join2 0x401400000000000000000019800000008800110005408040018400100002544000000000000000000000000000 0x40ec00000000000000000000007438213000010000000000000040800000040000000000000000000000000000))) 0x10)) else (if i < 307 then (join16 (join8 0x600000000000000000000000000000090007aa100000000c0000300803333e015189c080000cc61806000400000000000000010000000000000000000000020280071800015000000006800e6c39080f3fc402b9d88000002c02101c00c9da3 (join1 0x40fd00000000000000000019813528219640110005408040018440d88002144000000000000000000000000000 0xe736c0000000000000000000004010003818310000100180010000130000470000000000000000000000000000)) 1) else (join16 (join8 (join2 0x102b55a080000000000000386821800001205542b868004440000c7a14404b8180200003f021018005b3a5 0x101410400000000000000078d81420010520000000000000c0005ef84400444040000002d00000000c0000) (join2 0x8d4000000000000000000000003e4001120000004001d6e2d880000008c00002600000000001c0000000 0x2f42a00000000000000000000000018c62a4000830006c000000000000170000058000000000cc00000000)) 1))) else (if i < 310 then (if i < 309 then (join16 (join8 (join2 (join1 0x400066020000033040000000000001402100400d81ef 0x2808000000000000c0010c0880004000000000110c60180010000) (join1 0x20001000000500000000000000c0001cf04400040000000002c00000000c0000 0x20000c0000000000200000000030c000040000000000230000000000000)) (join2 (join1 0x100000004000e6039080000008000002000000000001c0000000 0xa0000000000000150400000300000000100000000040000000000000000000000000) (join1 0x4228100003000c00000000000000100000000000000006c00000000 0x340000000000002006c00000000000000000000003000000000000000000000000000))) 1) else (join16 (join8 (join2 0x1000102b59208000000000002008a8b3c81310005442286801c000104022c0404085c0200002d0010140056880 0x30000000100000141000000000000000001f7f7d92c50420000000000000808000aa4000621a4820000290000000000000) (join2 0x410400007d002540000000000000128053281d8f90000000400040018020180000004000000000000000000000000000 0x20000000000040ed00140000000000000000005138152ee0000000000000000080000000000000000000000000000000000000)) 1)) else (if i < 311 then (join16 (join8 piece632 (join4 0x10403c000203800000001e70000000000 (join1 0x12c8440054424000000000000000000000 piece14))) 0x2000) else (join16 (join8 piece718 (join4 (join2 0x8000001000000001e70000000000 0x104034000202800000000000000000000) (join2 (join1 0x10c0000054004000000000000000000000 piece3) (join1 0x208440000420000000000000000000000 piece12)))) 0x2000)))) else (if i < 316 then (if i < 314 then (if i < 313 then (join16 (join4 0xf80000000000000001003c3f1ff0ffb8000034000000000000041e7ffc00f8000 0x1ff00000000000000007c3c03800660000000330000000000000000e1800000c3fff) 0x10) else (join16 (join4 (join1 0xdd4f800000400880c010010400b7c00000000002f0000000000000 0x229000000342c0e60f928000034800000200000140e76dc00d8000) (join1 0x2a000003000000002001ef88800440000000001102101c0018000 0x500000000000066000010c37400040000000002000000000c01ef)) 0x20)) else (if i < 315 then (join16 (join4 0x2c00002a00d2e26080100000000000000000000712314000000000000030000001000db00801580000ac0000000000000000010000000000804040000000000000000d00000002002290001003c361f60edb8000034900000280000141e7edc00d8000 (join1 0x50040000402000000000001ba000000080000500054280680044000010c2544014808000000240010000043fb7 0x400000500c00390dc08000000000000078382120010100000000000000400000f804002b414000000280000000000000)) 0x10) else (join16 (join4 (join1 0x6000000000000085250000000000800e1012c80030440000000003300001c0018000 0x28000003000006602001cf00008040002000003c0216dc00d81ef) (join1 0x38000000002000252cc80000342000000000104880100000000000040e70000000000 0x2000100004251000000040c0e6c1908003744000000000000000000000000000)) 2))) else (if i < 318 then (if i < 317 then (join16 (join4 (join2 0x40000000000000000000668000000200004000150201a006100040000a61000216000000010004070030768c0000000000050040000000000000000000000000000080009000000000001800e1380c04400540040000003000001c0018000 (join1 0x2040000000000000000000004010003801800000000000000000028008440040420020000030000000000000 piece352)) (join2 (join1 0x110800000000000000000000000000000003284001001c30000000000008bc000001000000041a70000000000 0xc00000000000000000000001040040820010000000004000e600d80003304000000000000000000000000000) 0x8400000000000000000000008400c4510014000000000000030600000110000000000000000000000000000000000000000ae0200000000000000000000000000024218600000000000000000000004034000202800000000000000000000)) 2) else (join16 (join8 (join4 0x3007f0e000000000000000000000041e7ffc00f8000 0x30000000000000000000003800000000000000000000000000000e1800000c3fff) (join4 0xf80000000000000001003c0f18001fb8000034000000000000000000000000000 0x1fc00000000000000007c3c000006600000003300000000000000000000000000000)) 0x10)) else (if i < 319 then (join16 (join8 (join4 0xa000000000c01d8380000000020000008000005079fb7003600000000010000008000009c200400000000000000000000000c500000000400000c00000040037c02005e00002f0000000000000 0x4000000000000000000000008000000000000000000000a000000000430000005000000000080000000010fedc00000000000100000000de08000000000000008000000010000000000000000000000f800002bc1c0000002c0010000000000) (join4 0x4000000000200000000000000000000340000000000804000400f018600036e00000d000000000000000000000000000000000a00000a0034bc00000000000000000000000001e48000000000000000000000000000000000000000000000000000000 0x100100000000000000000006e0000000000001400150a000001100000000950000000000000000000000000000000000400000400c0039400000000000000000703821a000010000000040000040000000044000000000000000000000000000)) 0x20) else (join16 (join8 (join4 (join1 0x2800000004200660e000000000900000200000140e76dc00d8000 0xc500800000000000c00001040036c00000000002b0000000000000) (join1 0x10c00000040000000002002100000c81ef 0x1ef8000004000000000110000000010000)) (join4 (join1 0x201100000340c08001928000034000000000000000000000000000 0x184e00000000080000100000008000000000000000000000000000) (join1 0x50000000000006602000003740000000000000000000040000000 0x2a000003000000000000000880040000000000000000180000000))) 0x10)))))

def rowGroup20 (i : Nat) : Nat := (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then (join16 (join8 (join4 (join1 0x400000000000000000000000000002800000004300760e000000000900000280000141e7edc00d8000 0x100000080000098200400000000000000000000000c500000000000000c00000040036c02005600002b0000000000000) 0x4000000037020000000000000020000000040000000000000000000003e00000ad050000000a00000000000000000000000001000000000200000000000002000000000000000000000280000000010c0000014808000000240010000043fb7) (join4 0x2800002800d2e000000000000000000000000007120000000000000000000000000000000000000000000000000000000000010000000000804000000000000000000d00000002002010001003c0618000db8000034000000000000000000000000000 (join1 0x40040000400000000000001b800000008000050005428040004400000002544000000000000000000000000000 0x400000400c00390000000000000000007038212000010000000000000040000000040000000000000000000000000000))) 0x10) else (join16 (join8 (join4 0x4000000000000000000000008020000000000000000000a00000000003cee000ae760000000b0004070030768c0000000000010000000000000000000000000000000000188000000000000000e0280c84400544240200003300001c0018000 (join1 0x800000000000000000000000000000240006284000000030000000000048bc000203800000041a70000000000 piece143)) (join4 (join1 0x402440000000000000000000004010003800010000000000018000138000440000000000000000000000000000 piece338) (join1 0xa712800000000000000000000000000002183000001001c0000000000000034000000000000000000000000000 piece300))) 2)) else (if i < 323 then (join16 (join8 (join4 (join2 (join1 0xe0010c00000040000000001100001c0018000 0x1402100000d81ef) (join1 piece70 0x1cf00000040000000002800000000c0000)) (join2 (join1 0x28080000000000000000000880000000000000000e70000000000 piece25) (join1 0x20000400000000002000000000104000000000000000040000000000000 piece129))) (join4 (join2 (join1 0x20000000000000050000000000008000100000000040000000000000000000000000 piece22) (join1 0x40000000000000002500000000000000000000003000000000000000000000000000 piece55)) (join2 (join1 0x80000000000000100400000340000000000000000000000000000000000000000000 piece41) (join1 0x300000000000002004800000000000000000000000100000000000000000000000000 piece77)))) 2) else (join16 (join8 (join4 (join2 0x8000000000000000000000a000000000000220000216000000010004070030768c0000000000010000000000000000000000000000000000008000000000000000e0000c00000540040000003000001c0018000 (join1 0x1800000000000000000028008440040420020000030000000000000 piece309)) (join2 (join1 0x28400000003000000000000888000001000000041a70000000000 piece109) (join1 0x80000000000000000000000000000024000600000000000000000000004034000202800000000000000000000 piece135))) (join4 (join2 (join1 0x400400000000000000000000000000000800010000000000018000138000440000000000000000000000000000 piece243) (join1 piece257 piece335)) (join2 (join1 0x110800000000000000000000000000000003000001001c0000000000000034000000000000000000000000000 piece299) (join1 0xa60200000000000000000000000000000218000000000000000000000000000000000000000000000000000000 piece259)))) 2))) else (if i < 326 then (if i < 325 then (join16 (join8 piece717 (join4 (join2 0x10403c000203800000000000000000000 0x1e70000000000) (join2 (join1 0x208440040424000000000000000000000 piece13) (join1 piece6 0x1def)))) 0x8000) else (join16 (join8 (join2 (join1 0x6153963ad1000000000000000000000008044040424800000030000000000000 0x3e6dab80071120000000400180409000783c404b9d80200002d00101c0000000) (join1 0x3888100000012000000040000040000a784440440000000003f0210000018000 0x554098280004000048121000000000000000800001800d1121)) (join2 (join1 0x2489e602400000000000000008000000040000020000000000000000000 0x610035bef01100000000400080c1900000044000000000000000000000000000) (join1 piece94 0x2600580004000000000000000660d80002300000000000000000000000000000))) 8)) else (if i < 327 then (join16 (join8 (join4 0xf80000000000000001003c3f18001fb8000034000000000000040000000000000 0x1ff00000000000000007c3c0380066000000033000000000000000000000000c0000) (join4 0x7f0e000000000000000000000001e7ffc00f8000 0xe180000003fff)) 0x1000) else (join16 (join8 (join4 (join1 0x184f80000000088000100000008000000000000000000000000000 0x201000000342c08001928000034000000000000040000000000000) (join1 0x2a0000030000000020000008800400000000001100001c0018000 0x500000000000066000000037400000000000002000000000c0000)) (join4 (join1 0xc500000000400000c00001040037c00000000002f0000000000000 0x2800000000000660e000000000800000200000100e76dc00d8000) (join1 0x1ef8000004000000000000210000000000 0x10c00000040000000000000000000001ef))) 0x2000)))) else (if i < 332 then (if i < 330 then (if i < 329 then (join16 (join8 (join4 0x2800002a00d2e000000000000000000000000007120000000000000000000000000000000000000000000000000000000000010000000000804000000000000000000d00000002002010001003c3618000db8000034000000000000040000000000000 (join1 0x50040000400000000000001ba00000008000050005428068004400000002544000000000000240000000040000 0x400000500c00390000000000000000007838212001010000000000000040000000040000000000000280000000000000)) (join4 (join1 0x400000000000000000000000000002800000004000760e000000000900000280000141e7edc00d8000 0x100000000000098200400000000000000000000000c500000000000000c00000040036c02005600002b0000000000000) (join1 0x200000000000000000000000000000000000000000000010c0000014808000000000010000003fb7 0xdc08000000000000000000000000000000000000000000000f800002b414000000000000000000000))) 0x1000) else (join16 (join8 (join4 (join2 (join1 0x60000000000000002500000000000000000000003040000000000210000000000000 piece58) piece644) (join2 (join1 0x380000000000002004c80000002000000000000000100000000000040000000000000 piece78) piece634)) (join4 (join2 (join1 piece69 0x1cf00000040000000002c0210000000000) piece631) (join2 (join1 piece81 piece131) piece646))) 0x800)) else (if i < 331 then (join16 (join8 (join4 (join2 (join1 piece258 piece353) (join1 0x500400000000000000000000000000000000010000000000018000138000440000000000000200000000000000 piece192)) (join2 (join1 0xaf0200000000000000000000000000000218000000000000000000000000000000000000000000000000000000 piece260) (join1 0x10800000000000000000000000000000003000001001c3000000000000034000000000000040000000000000 piece298))) (join4 (join2 (join1 0x880000000000000000028008440040424020000030000000000000 0xf3b8002b9d80000002c00101c0000000) (join1 0xe0000c00000140000000001000001c0018000 0xc1da3)) (join2 (join1 0x2400060040000000000000000000403c000203800000000000000000000 piece139) (join1 0x28000000000000000000000880000000000000001a70000000000 piece107)))) 0x800) else (join16 (join8 (join4 (join2 (join1 0x500400000000000000000000000000000800010000000000018000138000440000000000000200000000000000 piece244) (join1 piece258 piece351)) (join2 (join1 0x110800000000000000000000000000000003000001001c3000000000000034000000000000040000000000000 piece299) (join1 0xae0200000000000000000000000000000218000000000000000000000000000000000000000000000000000000 piece259))) (join4 (join2 (join1 0x8000000000000000e0000c00000540040000001000001c0018000 0x8800008580000000400101c00c1da3) (join1 0x800000000000000000028008440040420020000030000000000000 0xf330002b180000000280000000000000)) (join2 (join1 0x28400000000000000000000888000001000000001a70000000000 piece109) (join1 0x24000600000000000000000000004034000202800000000000000000000 piece135)))) 0x200))) else (if i < 334 then (if i < 333 then (join16 (join8 (join4 0x4000000000200000000000000000000340000000000804000400f0d8600036e00000d000000000000010000000000000000000a00000a8034bc00000000000000000000000001e48000000000000000000000000000000000000000000000000000000 0x140100000000000000000006e8000000000001400150a00a001100000000950000000000000080000000010000000000400000500c0039400000000000000000783821a0010100000000400000400000000440000000000002c0000000000000) (join4 0xa000000000001d8380000000020000008000004079fb7003600000000010000000000009c200400000000000000000000000c500000000400000c00000040037c02005e00002f0000000000000 (join1 0xde08000000000000000000000000000000000000000000000f800002bc1c000000000010000000000 0x10c0000014000000000000000000003fb7))) 0x2000) else (join16 (join8 (join4 (join1 0x201100000342c08001928000034000000000000040000000000000 0x184e80000000080000100000008000000000000000000000000000) (join1 0x500000000000066020000037400000000000002000000400c8000 0x2a000003000000000000000880040000000000110000180010000)) (join4 (join1 0x2800000004000660e000000000900000200000140e76dc00d8000 0xc500000000000000c00001040036c00000000002b0000000000000) (join1 0x10c00000040000000000002100000001ef 0x1ef8000004000000000000000000000000))) 0x1000)) else (if i < 335 then (join16 (join8 0xfffdf06c00000000000000000001ff13f08588364000005d0c3fb018661d840023340000000000000c00000000c0000 0x670000000000000380003e4c0000268558800400005ff3ffff01e6019008333340009980000000401f01c00d7da3) 0x100) else (join16 (join8 (join2 (join1 0xaf2240000000000000000000004010003a19000000000000000000000000000000000000000000000000000000 0x50fd00000000000000000000003d282196401100000000400180409000000440000000000002c0000000000000) (join1 0x5014800000000000000000000000000000003100001001c3018000138000474000000000000240000000000000 0xc000000000000000000019a10400000000000005408028000400c80002100000000000000000000000040000)) (join2 (join1 0x24000e8040000000000000002800c47c040627820000030000000000000 0x20003180001500000000400080c19000f3fc402b9d80000002c00101c0000000) (join1 0x2800000000000000e0000c0880014000000000101a701c0018000 0x4000000000000000000066000000033000000000000000000000000c1da3))) 0x800)))))

def rowGroup21 (i : Nat) : Nat := (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then (join16 (join8 (join2 (join1 0x610035bef11100000000400080c19080000440000000000002c0000000000000 0x2489e602400000000000000000000000040000020000030000000000000) (join1 0x2600580004000000000000008662d8c0023000000000000000800000400c8000 piece93)) (join2 (join1 0x3e6dab82061120000000400180409000783c404b9d88200002d00101c0000000 0x61539638d1000000000000000000000008040040424000000000000000000000) (join1 0x55409868000400000812104000000000000040210180051121 0x3888100000012000000000000040000a78440044000000000290000000000000))) 0x400) else (join16 (join8 0x100000040b4009400000000000000000124a054320400000000000000000000000000000000000000020000000000000000000010400004000004000000000000012a01a080883000000004000080100200840000040000000000000400000000000008000000000000080005000000000000000000004401021440000000000000000000000000000000000000000000000000000000000000000050fd0000000000000000000000592815aeb10000000000400180801000000040000000000000c0000000000000 (join2 (join1 0x1e6dfb82061420000000400180809000aac040629d88200002d0010140000000 piece426) (join1 0x4020000000000000000080008000000054422828004000000022004000008000000040000100056880 0x102b1900800000000000000828310000000000000000000000000000400040010020000290000000000000))) 0x400)) else (if i < 339 then (join16 (join8 (join2 (join1 0x2fc2a0000000000000000000000008894020000000000000000000000017c00005e00002f0000000000000 0x1046296000830006d800210c000000e800002000001a000cdc00d8000) piece643) (join2 (join1 piece230 piece161) piece657)) 0x800) else (join16 (join8 0x143b4000000000000000000000164a054b2840000000000000002000000000000000000000002000000000000020000000000000200014000000000000000000011004024100000000000000000000000000000000000000000000000000000000000004100001400000000000000000004a806820220c4000000100012006008061000001000000000000010000000000000000000400000102d00254000000000000000004928158e910000000000000000000000000040000000000000c0000000000000 (join2 (join1 0x102b5920800000000000000828b1c81000000000000000000000000040404001c0200002d0000000000000 0x8082800210005442286801c000100022804000858000000040010140056880) (join1 piece425 0x1e6d7900040420000000000000808000aa400062180020000290000000000000))) 0x200))) else (if i < 342 then (if i < 341 then (join16 (join8 (join4 (join2 (join1 0x1880000000000000000028008440040424020000030000000000000 piece310) 0x8000000000000000000000a000000000000000000000000000000000000030768c0000000000010000000000000000000000000000000000000000000000000000e0000c00000140000000003000001c0018000) (join2 (join1 0x8000000000000000000000000000002400060040000000000000000000403c000203800000000000000000000 piece139) (join1 0x28000000003000000000000880000000000000041a70000000000 piece107))) (join4 (join2 (join1 piece257 piece337) (join1 0x400400000000000000000000000000000000010000000000018000138000440000000000000000000000000000 piece191)) (join2 (join1 0xa70200000000000000000000000000000218000000000000000000000000000000000000000000000000000000 piece260) (join1 0x10800000000000000000000000000000003000001001c0000000000000034000000000000000000000000000 piece298)))) 8) else (join16 (join8 (join2 0x4000000000000000000000000079b7ee001c5080000001000602024002ab01018a760080000b4004050000000000030000000000000141000000000000000000113a5dad1000000000000000000000000000000024820000000000000000000 0x80220000000000015108a0a001000001008800000000000000000000040015a200000000000001000102b59208000000000000008283180010000000000000000000000004040400180200002d0000000000000) (join2 (join1 0x200000000000002000140000000000000000000110040a50000000000000000000000000000000000000000000000000000000 piece341) 0x4100001000000000000000000004a00482020040000000100000004008020000000000000000000000000000000000000000400000002d00254000000000000000004128158e80000000000000000000000000004000000000000000000000000000)) 8)) else (if i < 343 then (join16 (join8 (join4 (join1 0x2fc42000000000000000000000003ec9000000000000000000000000000000000000000000000000000000 0x1046016000800006d80e0d8c0000006800000000000a0000000000000) (join1 0xbc0000000000000000000000000004120000000400000c00000000017c00005e00002f0000000000000 0x2800000300000560200000000080000020000010000cdc00d8000)) (join4 (join1 0x103f500000000000000000787825a0010120000000400000400000080440400000200002d0000000000000 0x380810000005205542b8680044c0000e3a5440400000000002d0000180050000) (join1 0x100015e080000000000000004000000000000000000000000000007800000bc1c000000000010000000000 0x80000000000000000000000000001cf00000040000000000002100000033a5))) 0x2000) else (join16 (join8 (join2 (join1 0x86f80000000080000000000008040000000000010000000000000 0x251000000342c08000128000474000000000000240000000000000) (join1 0x1280000030000080021000008800000000000001000001c0018000 0x66018000033000000000000000000000000c0000)) (join2 (join1 0xc0000000000000000000030c0037c00000000002f0000000000000 0x2800000000000000e0010c0000804000200000100e76dc00d8000) (join1 0x500000000400000c0001cf0000004000000000000210000000000 0x66000000000000000000000000000000000001ef))) 0x800)))) else (if i < 348 then (if i < 346 then (if i < 345 then (join16 (join8 0x6e8400000000000000150a00a001100320000840000000000000000000000010000000000400000500d002940000000000000000038282196400100000000400000400000000440000000000002c0000000000000000004000001401200000000000000000000300000000000944000400f0d8600004e00011d000000000000090000000000000000000a00000a8024bd00000000000000000004010002809000000000000000000000000000000000000000000000000000000 (join2 0xa00000000000000380043000020500008000004079fb70036000000000100000000000008240400000000000000000000000c0000000000000000000000c0037c06045e00002f0000000000000 (join1 0x94da08000000000000000000000000500000000400000c00000f000002b818000000000010000000000 0x7600000000000000000000000000000000003fb7))) 0x800) else (join16 (join8 (join4 (join1 0x791a143ad10120000000400000400002084440400000000002f0000000000000 0x3e6dab800711205540986801844090481a1440400000200002d0000180050000) (join1 0x20c1920000000000000000000000000878044044424800000130210000018000 0x7038000b9d80000002c00101c00c1121)) (join4 (join1 0x2099e700400000000018000108000000000000000000000000000000000 0x67001c3ef4000000000000000060d80000000000000000000000000000000000) (join1 piece105 0x20007180001100000000400086c1900002344000000000000000000000000000))) 0x20)) else (if i < 347 then (join16 (join8 (join2 0x4000000000000000000000000000000000000a000000000c000038004300002050000800000d079fb70036000000000100000080000008240400000000000000000000001c0000000000000000000000c0037c06045e00002f0000000000000 0x8000000000000000000000a001d80000000000000000000000000000000010fedc00000000000100000094da08000000000000008000000000500000000400000c00000f000002b8180000002c0010000000000) 0x6e0400000000000000150a000001100320000840000000000000000000000000000000000400000400d00294000000000000000003028219640010000000040000040000000044000000000000000000000000000000004000001001200000000000000000000300000000000944000400f018600004e00011d000000000000000000000000000000000a00000a0024bd00000000000000000004010002808000000000000000000000000000000000000000000000000000000) 8) else (join16 (join8 (join2 (join1 0xc0008000000000000000030c0037c00000000002f0000000000000 0x2800000000200000e0010c0000804000200000340e76dc00d8000) (join1 0x500000000400000c0001cf0000004000000000100210000018000 0x66000000000000000000000000000000000c01ef)) (join2 (join1 0x86f00000000080000000000008040000000000000000000000000 0x251000000340c08000128000474000000000000000000000000000) (join1 0x1280000030000080021000008800000000000000000001c0000000 0x6601800003300000000000000000000000000000))) 8))) else (if i < 350 then (if i < 349 then (join16 (join8 (join4 (join2 (join1 0xa0000000000000100480000340008000100000000000000000000000000000000000 piece41) (join1 0x340000000000002004d00000002000000000000000100000000000040000000000000 piece77)) (join2 (join1 piece62 piece23) (join1 piece46 piece56))) (join4 (join2 (join1 piece53 piece27) (join1 piece82 piece130)) (join2 (join1 piece5 0x2100000001ef) (join1 piece4 piece9)))) 0x2000) else (join16 (join8 (join4 (join2 (join1 piece225 0x12000000000180e0d88000000080000000000020000000000000) (join1 0x2f402000000000000000000000000089000000000000000000000000000000000000000000000000000000 0x1046004000800006c0000004000000600000000000080000000000000)) (join2 (join1 0x940000000000000000000000000000100000000400000c00000000000c0000060000030000000000000 0x56020000000008000002000001000001c0018000) (join1 0x280000000000000000000000000004020000000000000000000000017000005800002c0000000000000 0x2800000300000000000000000000000000000000000cc000c0000))) (join4 (join2 (join1 piece237 0x5542b868004400000c32104000000000000040000180050000) (join1 piece223 piece156)) (join2 (join1 piece206 0x2100000033a5) (join1 piece228 piece116)))) 0x2000)) else (if i < 351 then (join16 (join8 (join4 (join2 (join1 piece31 0x80000ec0000004000000600000000000080000000000000) piece640) (join2 (join1 0x90e0000000000000000000000000013c0038000 0xec000c0000) piece650)) (join4 (join2 piece36 (join1 0 piece39)) (join2 0x7ff0000000000 (join1 0 0x33ef)))) 0x8000) else (join16 (join8 (join4 (join2 (join1 0x2000012000000000180e0d88000000080000000000020000000000000 piece224) (join1 0x4000000000000000000000000001046004000800006c0000004000000600000000000080000000000000 0x2f002000000000000000000000000089000000000000000000000000000000000000000000000000000000)) (join2 (join1 0x40000000000000000000000000000000000000400056020000000008000002000001000001c0018000 0x900000000000000000000000000000100000000000000c00000000000c0000060000030000000000000) (join1 0x2800000300000000000000000010000008000004000cc000c0000 0x28000000000000000000000000000402000000000000000000000001600000500000280000000000000))) (join4 (join2 piece676 (join1 piece156 piece223)) (join2 (join1 0x200000000000000000000000000000000000000000000000000000008080000000002100000033a5 piece205) (join1 piece116 piece228)))) 0x1000)))))

def rowGroup22 (i : Nat) : Nat := (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then (join16 (join8 (join4 (join1 0xaf12c0000000000000000000000000000a183000001001c3018000138000034000000000000040000000000000 piece300) (join1 piece350 piece355)) (join4 (join1 0x24000ea840000000000000e0280048bc040203820000131a701c0018000 piece144) (join1 0xc8440054424000000000000000000000 0xf3b8002b9d80000000000101c0001da3))) 0x2000) else (join16 (join8 (join4 (join1 0x67001c3ef5000000000000008060d8c000000000000000000080000000000000 0x2099e700400000000010000100000000000000000000020000000000000) (join1 0x20007180001100000000400086c39080023440000000000002c00000400c8000 piece104)) (join4 (join1 0x3e6dab820611205540986801844090081a1440400000200002d0000180050000 0x791a1438d1012000000000000040000208440040000000000290000000000000) (join1 0x7038400b9d88000000002101c0001121 0x20c1920000000000000000000000000878040044424000000000000000000000))) 0x1000)) else (if i < 355 then (join16 (join8 (join4 0x80000000000000840010000000000000000001040010320400000000000000000000000000000000000000000000000000000000000010400006100000000000000000000005b080c2fb1000000000000010020084000000000000000000000000000000000 (join1 0x50dc00004000000000000012a018281182000000004000480180801000000040000000000000c0000000000000 0x400000102c00350000000000000000000938150851000000000000000000000000000000000000000080000000000000)) (join4 (join1 0x4000000000000000001eedbb820614205442286801c08090002a4040400000200002d0000100050000 piece240) (join1 0x200000000000000000004080000000000000000000000000a28000229d8800000000010140006880 0x30000000000000001900800000000000000001a14000000000000000000000000000000000034020000000000000000000))) 0x1000) else (join16 0x102830000000000000000000415c2d04000000a3176800000001410000a0000000007beae0ddbe7616d71b0b4085174415ee95bfffe000000000030003df58000000000000068c3b7c001000000000000000000000a7804774fc3cda4c002d0210000000000 2))) else (if i < 358 then (if i < 357 then (join16 (join2 (join1 0x24a40000000000000000000000000000000000000000000030c0037c06045e03002f0000000000000 0x10c000081400020a000101e7edc07d8000) (join1 0xdb5800000000000000000000000000000000000000000001cf000002f818015c00000210000000000 0x3b003fff)) 8) else (join16 (join8 (join4 0x143700000000000000000004a8068a046260000000100012006020060000001000000000000030000000000000000000400000102c00354000000000000000000938158ad10000000000000000000000000040000000000000c0000000000000 (join1 0x200000000000002100040000000000000000004100040601000000000000000000000000000000000000000000000000000000 piece374)) (join4 0x280100001800800100a0a000000000028a00018a760080000b4004050015a20000030000000000000021920800000000000000801a1c08100000000000000000000000000004003c8200002d0000000000000 (join1 0x103d500000000000000000013a359a50000000000000000000000000404000000000000000000000000000 0x14edbb800014005402004001c08090002a404000000000000000000000000000))) 0x200)) else (if i < 359 then (join16 (join8 (join4 (join2 (join1 0x940000000000000000000000008000100000000400000c00000000000c0000060000030000000000000 0x2000000000056021800000008000002000001000001c0018000) (join1 0x40280000000000000000000000000004020000000000000000000000017000005800002c0000000000000 0x284000030000c000000000000000000000000000000cc000c0000)) (join2 (join1 piece225 0x10000000000180e0d08000000080000000000020000000000000) (join1 0x2b402000000000000000000000000089000000000000000000000000000000000000000000000000000000 0x104600000080000600000004000000600000000000080000000000000))) (join4 (join2 (join1 piece208 0x4038280000000000000000000000000000402101800533a5) (join1 piece229 piece122)) (join2 (join1 piece233 0x55028040004400000c32104000000000000000000000000000) (join1 piece222 piece152)))) 0x200) else (join16 (join8 (join4 (join1 0x103f500000000000000000093a359ad10000000000000000000000004040400000200002d0000000000000 0x1eedbb800714205442286801c08090402a4040400000200002d0000100050000) 0x40000000000000000000000080200100000000000000002000000000028a00008a76000000030004050001a20000030000000100000001920800000000000000801a1c00100000000000000000000000000000003c8200000c0000000000000) (join4 (join1 0x200000000000002100040000000000000000004100040e80000000000000000000000000000000000000000000000000000000 piece373) 0x103700000000000000000004a0040a046000000000100010006020040000001000000000000000000000000000000000400000002c00354000000000000000000138158a50000000000000000000000000004000000000000000000000000000)) 0x20)))) else (if i < 364 then (if i < 362 then (if i < 361 then (join16 (join8 (join4 (join1 piece134 0x20000c2808000000200000c000104880040000000000130c60180010000) (join1 0x1cf00000040000000001002100000d81ef 0x12c8000004000000000210000000000000)) (join4 (join1 0x4201100000040c08001908000000100000000000000000000000000 0x3e0000000000002104c00000300000000100000000000000000000000000000000000) (join1 0x28000003000006602000000000800000200000000006dc0000000 0x52000000000000000000000003040000000000000000000000000))) 0x10) else (join16 (join8 (join4 (join1 0x400000000000000000380810800005205542b8680044c0004e3a5440400000000002f0000180050000 piece241) (join1 0x20000000000000000080000000000000000000000000001cf00000048080000001402100000db3a5 0x100015c080000000000000004000000000000000000000000000007800000b4140000002b0000000000000)) (join4 (join1 0x4000000000000000000000000003046016000800006d80e0d88000000680000000000000000000000000 0x2f842000000000000000000000003cc8000000000000000000000000000000000000000000000000000000) (join1 0x400000000000000000000000000002800000304000560200000000090000028000000000cdc0000000 0xb80000000000000000000000000004120000000000000c00000000016c0000560000000000000000000))) 0x10)) else (if i < 363 then (join16 (join8 (join4 (join2 0x3808928812112055409868018440104a1a5440400000000002f0000180050000 piece187) (join2 0x8082000000000000000000000000087008004485c0000001402101c00d9121 0x204110000000000000000000000000007834400b5a08000002b0000000000000)) (join4 (join2 0x26001a0316700400000000018060d88000000000000000000000000000000000 piece170) (join2 0x408002108400003040008602100002b840000000000000000001c0000000 0x20003340046120000000000000c1808000040040000020000000000000000000))) 0x10) else (join16 (join8 (join4 (join2 0x7f7fafbad71120000000400180409000080440400000200002d0000000000000 0x3808100000012055409868000440004a1a5440400000000002f0000180050000) (join2 0x20419200000000000000000000000000783c404bdfc8000002f00101c0000000 0x800000000000000000000000000008700000040000000001002100000d9121)) (join4 (join2 piece174 0x26001a0106700400000000018060d88000000000000000000000000000000000) (join2 0x200033c0067124000000400080c1908000044040000020000000000000000000 0x400000008000003000000602000002b800000000000000000001c0000000))) 0x40))) else (if i < 366 then (if i < 365 then (join16 (join8 (join2 0xc2808000000200000e0013cc003fc40002000003f0e76dc00d8000 0x500000000400066c0001cf00000040000000001002100000d81ef) (join2 0x2d7f00000340c8800012800047c040000000000000000000000000 0x12800000300000e603900003b800000000000000000001c0000000)) 4) else (join16 (join8 (join4 (join2 0x3e0000000000006205d80000002c08000108000000100000000000040000000000000 0x100000000340008001900000000000000000000000000000000000) (join2 0x2a000003000000002000000003840000200000310006dc00d8000 0x50000000000006600000000000000000000000000000000000000)) (join4 (join2 0x2000120000c500000000400000c00001044440400000000002f0000000000000 0x2800000000000660e000003b80000000000000100e701c00d8000) (join2 0x1ef8000004000000000000210000000000 0x10c00000040000000000000000000001ef))) 0x4000)) else (if i < 367 then (join16 (join8 (join4 (join2 0x1d0800000000000000000000104000002003000001001c3018000db8000034000000000000040000000000000 0xae2340000000000000000000000100001e58000000000000000000000000000000000000000000000000000000) (join2 0x501400000000000000000019a00000008800110005408068018400100002544000000000000240000000040000 0x50ec00000000000000000000007c38213001010000000000000040800000040000000000000280000000000000)) (join4 (join2 0x4080001a840000004000e60e100003b8c000001000000141a701c00d8000 0x2000334000e500000000000000c18280044740402028200002b0000000000000) (join2 0xc088005485c0000000000101c0001da3 0xfb74002b5a0000000000000000000000))) 0x1000) else (join16 (join8 (join4 (join1 0xe100000000000000000000010500001640000000000040008000c88000004000000000000040000000000000 0xaf12c0000000000000000000000000000818300000100183010000130000030000000000000000000000000000) (join1 piece355 piece350)) (join4 (join1 piece145 0x24000ea840000000000000c0200048b8040203020000131860180010000) (join1 0xf3b8002b9d80000000000101c0001da3 0xc8440054424000000000000000000000))) 0x1000)))))

def rowGroup23 (i : Nat) : Nat := (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then (join16 (join8 (join4 (join2 0x2fc0200000000000000000000000098d6016000800006d800010c0000006800000000000a0000000000000 0x40000000000000000000000003e400000000000000000e0d80000000000000000000000000000000000) (join2 0x2800000000000000000000000000042a000003000000002000000001fc00007e00003f000cdc00d8000 0x940000000000000000000000000000100000000400056c0000000000000000000000000000000000000)) (join4 (join2 0x1400000000000000000078181420010520000000400000c00002084440400000000002d0000000000000 piece238) (join2 0x100010400000000000000000c0000000000000000000000000001cf8000004404000000000210000000000 0x5a080000000000000000000000000000000000000000000007000000b8180000000000100000033a5))) 0x4000) else (join16 (join8 (join2 0x1a00000f806cbd000000000000000000c40100028092510001003c3618000138000474000000000000240000000000000 0x400000500d0029400000000000001ba13828219640010005428068004440c800021440000000000002c0000000040000) (join2 0x100000000000008240400000000000000000000000c2800000000000000e0010cc003fd46047e00003f1e7edc00d8000 0x94da08000000000000000000000000500000000400076c00000f000002b818000000000010000003fb7)) 0x400)) else (if i < 371 then (join16 (join8 (join2 (join1 0x251100000342c08000128000474000000000000240000000000000 0x86e80000000080000000000008040000000000010000000000000) (join1 0xe6038000033000000000000000000000400c8000 0x128000003000000000100000880000000000000100000180010000)) (join2 (join1 0x2800000000000000e0010c0000904000200000140e76dc00d8000 0xc0000000000000000000030c0036c00000000002b0000000000000) (join1 0x400066000000000000000000000000002100000001ef 0x500000000000000c0001cf0000004000000000000000000000000))) 0x400) else (join16 (join8 (join4 (join2 0x10400006100040000000000000000005b080c0f91000000000000010020084000000000000000000000000000000000 0x200000000000002100000000000000000000004100042ca1000000000000000000000000000000000000000000000000000000) (join2 0x400000101c00214000000000000012a008281188100000004000480180001000000040000000000000c0000000000000 0x50ec00140000000000000000001938150241000000000000000080000000000000000000000080000000000000)) (join4 (join2 0x102b50000000000000000008a8b3881210005442286801c0001000224040400000200002d0000100050000 piece221) (join2 0x92080000000000000000080400000000000000000000000000080000085c020000000010140006880 0x300000000000000010000000000000000000016180000000000000000000000000a20000221a4800000000000000000000))) 0x1000))) else (if i < 374 then (if i < 373 then (join16 (join8 (join4 (join2 0xaf2340000000000000000000000100001e58000000000000000000000000000000000000000000000000000000 0xd0800000000000000000000104000000003000001001c3018000db8000034000000000000040000000000000) (join2 0x50fc00000000000000000000007c3821b8011100000000400180409000000440000000000002c0000000000000 0x500400000000000000000019a00000000000010005408028000400000002540000000000000200000000040000)) (join4 (join2 0x200033c000fd04000000400080c192800447c0402038200002f0000000000000 0x40000002800000000000660e000003b80000000000000101a701c00d8000) (join2 0xfbfc006bdfc0000000000101c0000000 0xc0000014000000000000000000001da3))) 0x4000) else (join16 (join8 (join4 (join2 0xa0000000000000101480000340008001908000000000000000000000000000000000 0x340000000000006204d00000002c00000000000000100000000000040000000000000) (join2 0x500000000000066020000000008400002000001100001c0018000 0x2a000003000000000000000003000000000000200006c000c0000)) (join4 (join2 0x2800000004000660e000003b84000000000000140e701c00d8000 0x2000120000c500000000000000c00001044400400000000002b0000000000000) (join2 0x10c00000040000000000002100000001ef 0x1ef8000004000000000000000000000000))) 0x1000)) else (if i < 375 then (join16 (join8 0x1e00000f80fcbf9400000000000001bad783821be492510055283eb61c440db80025740000000000002c0000000040000 0x10000000000009cfe0c00000000000000000000000c780000000400076ce0010fc003fffe1c7e00003f1e7edc00dbfb7) 0x100) else (join16 (join8 (join4 (join2 0x840000000000000000000000003e400012000000000180e0d88000000080000000000020000000000000 0x2f40200000000000000000000000018d6004000800006c0000004000000600000000000080000000000000) (join2 0x940000000000000000000000000000100000000400056c20000000008c00002600001300001c0018000 0x2800000000000000000000000000042a0000030000000000000000017000005800002c000cc000c0000)) (join4 (join2 piece238 0x1400000000000000000078181420010520000000000000c0000208440040000000000290000000000000) (join2 0x5a080000000000000000000000000000000000000000000007000000b8180000000002100000033a5 0x100010400000000000000000c0000000000000000000000000001cf8000004404000000000000000000000))) 0x1000)))) else (if i < 380 then (if i < 378 then (if i < 377 then (join16 (join8 (join4 (join2 (join1 piece42 0xa0000000000000100480000300000000100000000000000000000000000000000000) (join1 0x4200100000000c00000000000000100000000000040000000000000 0x340000000000002004c00000002000000000000000000000000000000000000000000)) (join2 (join1 piece23 piece62) (join1 piece56 piece46))) (join4 (join2 (join1 piece28 piece52) (join1 piece130 piece82)) (join2 (join1 0x2100000001ef piece5) (join1 piece9 piece4)))) 0x1000) else (join16 (join2 0x1ffb7e00000000003000304000000b4000000068c7ffc001000000000000000000001efabc776fdfcdb5c6c2d02101c0000000 0xe8c000000000010001db59057000100000008c0000000000050400028000000000e7800374f8185a4c002d0214591057ba5) 4)) else (if i < 379 then (join16 (join8 (join4 (join2 0x50fc00140000000000000000001938158ad10000000000400180801000000040000000000000c0000000000000 0x400000100c00214000000000000012a00a281189800000004000080100000800000040000000000000c0000000000000) (join2 0x200000000000002100000000000000000000004100042631000000000000000000000000000000000000000000000000000000 0x104000061000400000000000000000059080c0601000000000000000020084000000000000000000000000000000000)) (join4 (join2 0x30000000000000001000000000000000000a01e1c0870020000000000000000000a28000629fc8200002d0010140000000 0x209208000000000000008000000000000004028280000000000000000400180200002d0000100056880) (join2 0x14000000000000000000157fbf9a50140000000040018080900008404000000000000000000000000000 0x102950000000000000000000a8318000000054020000004000000022404000000000000000000000000000))) 0x400) else (join16 (join8 (join4 (join2 0x140000000000000000001f7fbf9ad71420000000400180809000084040400000200002d0000000000000 0x102b50000000000000000008a83180010000544228280040000040224040400000200002d0000100050000) (join2 0x30000000100000001000000000000000000801e1c0010000000000000000000000a28000229fc8200000c0010140000000 0x1000000009208000000000002008000000000000000000080000000000000000000180000000c0000000006880)) (join4 (join2 0x200000000000002100000000000000000000004100042eb0000000000000000000000000000000000000000000000000000000 0x104000061000400000000000000000053080c0f80000000000000010020080000000000000000000000000000000000) (join2 0x40fc00140000000000000000001138158a50000000000040018080100000004000000000000000000000000000 0x400000000c00214000000000000012800028118000000000400000000000000000004000000000000000000000000000))) 0x40))) else (if i < 382 then (if i < 381 then (join16 (join8 (join4 (join1 0x60000000000000052500000000008000100000003040000000000210000000000000 piece59) (join1 0x380000000000002104c80000342000000000000000100000000000040000000000000 piece79)) (join4 (join1 0x80000000000000000e0012c80000440000000001300001c0018000 0x1cf00000040000000002c02100000c01ef) (join1 0x20000428000000000000000000104880000000000000000e70000000000 0x20001000000500000000400066c0000003744000000000000000000000000000))) 0x200) else (join16 (join8 (join4 (join1 0x502440000000000000000000004010003801010000000000018000138000440000000000000200000000000000 piece355) (join1 0xaf12800000000000000000000000000002183000001001c3000000000000034000000000000040000000000000 piece300)) (join4 (join1 0x88000000000000000e0280c84400544240200001300001c0018000 0xf3b8002b9d80000002c00101c00c1da3) (join1 0x240006284000000000000000000048bc000203800000001a70000000000 piece143))) 0x200)) else (if i < 383 then (join16 (join8 (join4 (join2 (join1 0x20000000000000050000000000008000100000000040000000000010000000000000 piece23) (join1 0x40000000000000002500000000000000000000003000000000000200000000000000 piece56)) (join2 (join1 0x80000000000000100480000340000000000000000000000000000000000000000000 piece41) (join1 0x300000000000002004800000002000000000000000100000000000040000000000000 piece77))) (join4 (join2 (join1 0xe0010c00000040000000001000001c0018000 0x402100000c01ef) (join1 piece69 0x1cf0000004000000000280000000000000)) (join2 (join1 piece51 piece25) (join1 piece81 piece129)))) 0x200) else (join16 (join8 (join2 (join1 0x8d4000000000000000000000003e400100000000400000c00000000000c0000060000030000000000000 0x120000000001d6e2d880000008800002000001200001c0018000) (join1 0x2f42a0000000000000000000000000894020000000000000000000000017000005800002c0000000000000 0x1046284000830006c000000400000060000000000008000cc000c0000)) (join2 (join1 piece239 0x5542b868004400000c321040000000000000402101800533a5) (join1 piece230 piece160))) 0x200)))))

def rowGroup24 (i : Nat) : Nat := (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then (join16 (join8 (join2 (join1 0xa0000000000000150480000340008000100000000040000000000010000000000000 0x100000000000e6039080000008000002000001000001c0018000) (join1 0x340000000000002006d00000002000000000000003100000000000240000000000000 0x4228000003000c00000000000000000000000000000006c000c0000)) (join2 (join1 piece54 0x400066000000033040000000000000402100000c01ef) (join1 piece83 0x20001000000500000000000000c0001cf0440004000000000280000000000000))) 0x200) else (join16 (join8 (join2 (join1 0x101410400000000000000040500420010000000000000000000000080000004040000002f0000000000000 piece162) piece657) (join2 (join1 0x2fc2a0000000000000000000000008884020000000000000000000000017c00005e0000000000000000000 0x1046296000830006d8002108000000e8000020000000000cdc0000000) piece643)) 8)) else (if i < 387 then (join16 (join8 (join2 (join1 piece133 0x20000c0008000000200000000030c000040000000000230000000000000) (join1 0x66020000033000000000000000002100400c81ef 0x2800000000000000c0010c0880004000000000100c60180010000)) (join2 (join1 0x4229100003000c08002108000000900000200000000006dc0000000 0x3e0000000000002006c00000000000000000000003040000000000000000000000000) (join1 piece29 0x150000000300000000100000000000000000000000000000000000))) 4) else (join16 (join8 (join2 (join1 0x1000000000000000000000000028003180001500000000400080c19080f3fc402b9d88000002c00101c0000000 0x80000000000000000000000000000024001e8040000000000000002000c478040627020000030000000000000) (join1 0x2000004000000000000000280066020000033000000000000000402100400c9da3 0x10000000000000000000000000000000000002800000000300000c0000c0880014000000000301860180010000)) (join2 (join1 piece340 0xa72240000000000000000000004010003818000000000000000000000000000000000000000000000000000000) (join1 0xc000000000000000000019810400000000000005408040008400c88002104000000000000000000000000000 0x401480000000000000000000000000000000310000100180010000130000470000000000000000000000000000))) 4))) else (if i < 390 then (if i < 389 then (join16 (join8 (join4 (join1 0xc500800000400000c00001040037c00000000002f0000000000000 0x2800000000200660e000000000800000200000140e76dc00d8000) (join1 0x1ef8000004000000000110210000018000 0x10c00000040000000002000000000c01ef)) (join4 (join1 0x184f00000000088000100000008000000000000000000000000000 0x201000000340c08001928000034000000000000000000000000000) (join1 0x2a0000030000000020000008800400000000000000001c0000000 0x50000000000006600000003740000000000000000000000000000))) 0x20) else (join16 (join8 (join4 (join2 (join1 piece70 0x1cf00000040000000003c02100000d8000) piece631) (join2 (join1 0x20000400080000002000000000104000000000000000040000000000000 piece131) piece646)) (join4 (join2 (join1 0x60000000000000002500000000000000000000003040000000000000000000000000 piece57) piece644) (join2 (join1 0x380000000000002004c00000000000000000000000100000000000000000000000000 piece78) piece634))) 8)) else (if i < 391 then (join16 (join4 0x40000000002000000000000000000003400000000008a4000400f0d87d83b6e00000d20000008000005079fb70036000000000b00000a8034bc9c200400000000000000000001e48c500000000400000c00000040037c02005e00002f0000000000000 0x140100000000000000000006e8000000000001400150a00a001100000430950005000000000080000000010fedc00000400000500c00394de080000000000000783821a0010100000000400000400000f804402bc1c0000002c0010000000000) 0x20) else (join16 (join4 (join1 0x229100000342c0e60f928000034900000200000140e76dc00d8000 0xdd4e800000000800c010010400b6c00000000002b0000000000000) (join1 0x500000000000066020010c37400040000000002002100400c81ef 0x2a000003000000000001ef8880044000000000110000180010000)) 0x10)))) else (if i < 396 then (if i < 394 then (if i < 393 then (join16 (join4 (join2 (join1 0x2040000000000000000000004010003801880000000000000000028008440040424020000030000000000000 piece354) 0x668000000000000000150200a000100000000840000000000000000000000030768c0000000000050040000000000000000000000000000000001000000000001800e1380c04400140000000003000001c0018000) (join2 0x8400000000000000000000008400c6590054000000010002030640000111000000000000000000000000000000000000000af020000000000000000000000000002421860040000000000000000000403c000203800000000000000000000 (join1 0x10800000000000000000000000000000003280001001c30000000000008b4000000000000041a70000000000 0xc000000000000000000000010400400000000000000000006600c80003300000000000000000000000000000))) 8) else (join16 (join4 (join2 (join1 0x2a003188861120000000400080c19080703c404b9d88200002d00101c0000000 0x2041924087602400000000000000000008040040424020000030000000000000) (join1 0x2004000040000004018280006021800023000000000000000402101c00d9121 0x88000000200a400003000000000000870880044000000000390000180010000)) (join2 (join1 piece186 piece181) (join1 0x2400180000000055008040008460c0c812104000000000000080000000000000 0x3008120104710000000000010040100208440000000000000020000000000000))) 4)) else (if i < 395 then (join16 (join4 (join2 (join1 0x60000000000000802500000000000000000208003040000000000230000000000000 0x28000003000000002001cf00008040002000003c0216dc00d8000) (join1 0x5000000000000800e1010c00000040000000001000001c0018000 0x66000000000000000000000000000000000c01ef)) (join2 (join1 0x380000000020002404c80000002000000000104000100000000000040000000000000 0x2000100004251000000040c080c0108000444000000000000000000000000000) (join1 0x128000000340000000000000880000000000000000e70000000000 0x6601800003300000000000000000000000000000))) 8) else (join16 (join4 (join2 (join1 0x140290400000000000000000400000014020000000000000000000080017c04045e00002f0000000000000 0x88000000002a6000030000c0002001cf00008440002000003d021cdc00d8000) (join1 0xb45a08000000000000008000008000120000000400000c000007000004b8180200002d0010000000000 0x4038280056001800000000000000000000000001800533a5)) (join2 (join1 0x2bd42000000000000000004010042889000000000000000000000000000000000000000000000000000000 0x30081001046510000800406180c010c2084446800000000000a0000000000000) (join1 0x102d500000000000000000306821b640010000000040000040000008044000000000000000000000000000 0x550280000044e0c00c32100000000000000000000000000000))) 8))) else (if i < 398 then (if i < 397 then (join16 (join4 0xfdfef06c000000000008000084400013f8d58836400005ff3ffff01e661d848333340000000000000c00001800d0000 0x205700c00000000003000036081ff00400408000000005d0c3fb0186019000033340009980000000401f01c00c7da3) 0x10) else (join16 (join4 (join2 0x8400000000000000000000008400c65900540000000100020306400001110000000000000b0000000000000000000000000af0240000000000000000000000000024a18e8040000000000000002800403c040203820000030000000000000 (join1 0x10800000000000000000000000000000003280001001c301800e1380008b4000000000000141a701c0018000 0xc000000000000000000000010400400000000000000000006600c800033000000000000000000000000c0000)) (join2 (join1 0x2000000000000000000000004010003801000000000000000000000008440040424000000000000000000000 piece354) 0x668000000000000000150200a000100000000840000000000000000000000010768c000000000005004000000000000000000000000000000000100000000000000000000c0440014000000000200000000000000)) 0x80)) else (if i < 399 then (join16 (join4 (join2 (join1 0x7f6dafbef71120000000400180409000080440400000200002d0000000000000 piece182) (join1 0x2600180004000055409868008460d8c8121040000000000000c0000180050000 0x38081201067124000000000100401002084400400000000002b0000000000000)) (join2 (join1 0x20003180001100000000400080c19080703c400b9d88000002c00101c0000000 0x2041924006602400000000000000000008040040424020000030000000000000) (join1 0x4000000000000000000006020000023000000000000000002100400c9121 0x80000000008000003000000000000870880004000000000100000180010000))) 0x40) else (join16 (join4 0x8440bc40000000000000000124a0d43204000000000000000000000001000100000080000a4000000000000000000010400004000004000000000000000001a8808830000005442282801402008402200400000000000004000010005000080000000000000000050000000000000000000044810634400000000000000000000000000000000000000000000000000000000000000000002100000000000000000000005f6dbfaeb71420000000400180809000084040400000200002d0000000000000 (join2 0xc00000000080005040000000000000000004469521440000000000000000000000000000000900800000000000000000000000000000050dc000000000000000000000018285182000000000000400180801000a28040229d88000000c0010140000000 (join1 0x4020000000000012a00000008000000000400008000000000000004000008000000040000000006880 0x400000100c00210900800000000000000828110000000000000000000000000000000000010000000080000000000000))) 0x40)))))

def rowGroup25 (i : Nat) : Nat := (if i < 404 then (if i < 402 then (if i < 401 then (join16 0x400000140120000000000000000006eb400000000009e40154a0fad87d83b6e43095d2050000800000d079fb70036fedc00000f00000f80f4bf9cfe0c0000000000000783821be49c500000000400000c00000fc0477ebe1c5e00002f0010000000000 2) else (join16 (join4 (join2 (join1 0x2fd42000000000000000004010042889000000000000000000000000000000000000000000000000000000 0x38081001046536000800406d80c010c2084446c00000000002f0000000000000) (join1 0x102f500000000000000000386821be400120000000400000400000080440400000200002d0000000000000 0x5542b8280044e0d80c32100000000000000000000180050000)) (join2 (join1 0x100290400000000000000000400000004020000000000000000000080017c04045e00002f0000000000000 0x80000000028000003000000002001cf000080400020000010021cdc00d8000) (join1 0x945a08000000000000000000000000100000000400000c000007000000b818000000000010000000000 0x56000000000000000000000000000000000033a5))) 0x80)) else (if i < 403 then (join16 (join4 (join2 (join1 0x3e0000000020002c04d80000002000000000104000140000000000070000000000000 0x2000100004251000000040c080c01080004440000000000002c0000000000000) (join1 0x12800000034000800e100000880000000000000100e701c0018000 0x66018000033000000000000000000000000c0000)) (join2 (join1 0x2000000000000000000208003040000000000210000000000000 0x28000003000000002001cf0000804000200000100216dc00d8000) (join1 0x500000000000000000010c0000004000000000000000000000000 0x66000000000000000000000000000000000001ef))) 0x80) else (join16 (join4 0x8400000000000000000000017db4f4b294108000000000000202000021000100000080000a40000000000002000000000000000001400000000000000000001120412c1000000000000000000000000000000000000000000000000000000000000041000010000000000000000000000006a222a0c4840015108a1a0070080610088010000000000000100000400140000000000000000021102f5000000000000000004928358e910000000000000000000000004040400000200002d0000000000000 (join2 0x400000000000000000004a80000002000000000100012006000040000201000216000000010004050001a20000000400000100c0021492080000000000000082891c81000000000000000000000000000400001c0200000c0000000000000 0x14330000000000000000000000060a144000000000000000000020000028800008860000000020000000000000000030000000002000141000000000000000000111258241000000000000000000000000000000024800000000000000000000)) 0x20))) else (if i < 405 then (join16 (join4 0x4a80080000040000000100a0a004000020000000000000000000000000040015a20000000400000100c002349208000000000000008281188800000000000000000000000000040400180200002d00000000000000000000000014370000000000000000000000068a146221800800000010006020040028a01018a760080000b4004050000000000030000000002000141000000000000000000111a5cad1000000000000000000000000000000024820000000000000000000 (join2 (join1 0x200000000000000000140000000000000000000112041a50000000000000000000000000000000000000000000000000000000 piece269) (join1 0x21102d5000000000000000004128358601000000000000000000000000404000000000000000000000000000 0x10400004000000000000000000000001888080000000054020000004020084022000000000000000000000000000000))) 8) else (join16 (join8 (join4 (join2 (join1 piece493 piece268) (join1 piece277 0x10400004000000000000000000000001a08080100000000000000010020084000000000000000000000000000000000)) (join2 (join1 piece256 0x50dc000000000000000000000018281180000000000000400180801000000040000000000000c0000000000000) 0x4a80000000000000000100002000000000000000000000000000000000000000000000000400000100c002140000000000000000008281180000000000000000000000000000040000000000000c0000000000000)) (join4 (join2 (join1 piece220 0x1e6dbb80061420000000400180809000084040400000200002d0000000000000) (join1 0x102b50000000000000000008283180000000000000000000000000004040400000200002d0000000000000 0x80000000000054422828004000000022000000000000000000000100050000)) (join2 0x100000000000000000000000000028a00008a76000000000004050000000000030000000000000001000000000000000000001a1c000000000000000000000000000000000024820000000000000000000 (join1 0x920800000000000000000000000000000000000000000000000000000018000000000000000000000 0x6880)))) 0x8000)))

def row (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then rowGroup0 i else rowGroup1 i) else (if i < 48 then rowGroup2 i else rowGroup3 i)) else (if i < 96 then (if i < 80 then rowGroup4 i else rowGroup5 i) else (if i < 112 then rowGroup6 i else rowGroup7 i))) else (if i < 192 then (if i < 160 then (if i < 144 then rowGroup8 i else rowGroup9 i) else (if i < 176 then rowGroup10 i else rowGroup11 i)) else (if i < 224 then (if i < 208 then rowGroup12 i else rowGroup13 i) else (if i < 240 then rowGroup14 i else rowGroup15 i)))) else (if i < 384 then (if i < 320 then (if i < 288 then (if i < 272 then rowGroup16 i else rowGroup17 i) else (if i < 304 then rowGroup18 i else rowGroup19 i)) else (if i < 352 then (if i < 336 then rowGroup20 i else rowGroup21 i) else (if i < 368 then rowGroup22 i else rowGroup23 i))) else (if i < 400 then rowGroup24 i else rowGroup25 i)))

def upperGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x7fff else piece471) else (if i < 3 then piece470 else piece466)) else (if i < 6 then (if i < 5 then piece474 else piece378) else (if i < 7 then piece232 else piece201))) else (if i < 12 then (if i < 10 then (if i < 9 then piece313 else piece415) else (if i < 11 then piece413 else piece336)) else (if i < 14 then (if i < 13 then piece303 else piece387) else (if i < 15 then piece278 else piece543))))

def upperGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then piece630 else piece549) else (if i < 19 then piece285 else piece530)) else (if i < 22 then (if i < 21 then piece290 else piece578) else (if i < 23 then piece503 else piece581))) else (if i < 28 then (if i < 26 then (if i < 25 then piece314 else piece586) else (if i < 27 then piece327 else piece601)) else (if i < 30 then (if i < 29 then piece356 else piece279) else (if i < 31 then piece315 else piece504))))

def upperGroup2 (i : Nat) : Nat := (if i < 36 then (if i < 34 then (if i < 33 then piece320 else piece325) else (if i < 35 then piece312 else piece531)) else (if i < 37 then piece551 else piece571))

def upper (i : Nat) : Nat := (if i < 32 then (if i < 16 then upperGroup0 i else upperGroup1 i) else upperGroup2 i)

def lowerGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x7fff else piece471) else (if i < 3 then piece470 else piece466)) else (if i < 6 then (if i < 5 then piece474 else piece378) else (if i < 7 then piece232 else piece201))) else (if i < 12 then (if i < 10 then (if i < 9 then piece313 else piece415) else (if i < 11 then piece413 else piece336)) else (if i < 14 then (if i < 13 then piece280 else piece302) else (if i < 15 then piece387 else piece278))))

def lowerGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then piece539 else piece540) else (if i < 19 then piece443 else piece542)) else (if i < 22 then (if i < 21 then piece541 else piece544) else (if i < 23 then piece545 else piece319))) else (if i < 28 then (if i < 26 then (if i < 25 then piece288 else piece408) else (if i < 27 then piece430 else piece502)) else (if i < 30 then (if i < 29 then piece528 else piece342) else (if i < 31 then piece292 else piece326))))

def lowerGroup2 (i : Nat) : Nat := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then piece343 else piece579) else (if i < 35 then piece376 else piece553)) else (if i < 38 then (if i < 37 then piece427 else piece344) else (if i < 39 then piece301 else piece321))) else (if i < 44 then (if i < 42 then (if i < 41 then piece291 else piece501) else (if i < 43 then piece294 else piece345)) else (if i < 46 then (if i < 45 then piece555 else piece546) else (if i < 47 then piece526 else piece506))))

def lowerGroup3 (i : Nat) : Nat := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then piece497 else piece515) else (if i < 51 then piece554 else piece593)) else (if i < 54 then (if i < 53 then piece536 else piece572) else (if i < 55 then piece339 else piece334))) else (if i < 60 then (if i < 58 then (if i < 57 then piece500 else piece513) else (if i < 59 then piece499 else piece428)) else (if i < 62 then (if i < 61 then piece514 else piece375) else (if i < 63 then piece602 else piece534))))

def lowerGroup4 (i : Nat) : Nat := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then piece439 else piece442) else (if i < 67 then piece584 else piece587)) else (if i < 70 then (if i < 69 then piece585 else piece590) else (if i < 71 then piece589 else piece550))) else (if i < 76 then (if i < 74 then (if i < 73 then piece409 else piece431) else (if i < 75 then piece438 else piece402)) else (if i < 78 then (if i < 77 then piece407 else piece429) else (if i < 79 then piece516 else piece498))))

def lowerGroup5 (i : Nat) : Nat := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then piece591 else piece535) else (if i < 83 then piece529 else piece507)) else (if i < 86 then (if i < 85 then piece575 else piece559) else (if i < 87 then piece557 else piece573))) else (if i < 92 then (if i < 90 then (if i < 89 then piece397 else piece396) else (if i < 91 then piece468 else piece381)) else (if i < 94 then (if i < 93 then piece445 else piece454) else (if i < 95 then piece560 else piece552))))

def lowerGroup6 (i : Nat) : Nat := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then piece363 else piece463) else (if i < 99 then piece405 else piece432)) else (if i < 102 then (if i < 101 then piece399 else piece398) else (if i < 103 then piece574 else piece558))) else (if i < 108 then (if i < 106 then (if i < 105 then piece434 else piece403) else (if i < 107 then piece464 else piece364)) else (if i < 110 then (if i < 109 then piece444 else piece456) else (if i < 111 then piece564 else piece563))))

def lowerGroup7 (i : Nat) : Nat := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then piece519 else piece588) else (if i < 115 then piece520 else piece496)) else (if i < 118 then (if i < 117 then piece517 else piece447) else (if i < 119 then piece449 else piece562))) else (if i < 124 then (if i < 122 then (if i < 121 then piece561 else piece595) else (if i < 123 then piece567 else piece383)) else (if i < 126 then (if i < 125 then piece467 else piece565) else (if i < 127 then piece406 else piece435))))

def lowerGroup8 (i : Nat) : Nat := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then piece566 else piece455) else (if i < 131 then piece441 else piece475)) else (if i < 134 then (if i < 133 then piece388 else piece618) else (if i < 135 then piece620 else piece605))) else (if i < 140 then (if i < 138 then (if i < 137 then piece522 else piece433) else (if i < 139 then piece410 else piece518)) else (if i < 142 then (if i < 141 then piece604 else piece615) else (if i < 143 then piece616 else piece411))))

def lowerGroup9 (i : Nat) : Nat := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then piece436 else piece458) else (if i < 147 then piece556 else piece446)) else (if i < 150 then (if i < 149 then piece594 else piece568) else (if i < 151 then piece596 else piece494))) else (if i < 156 then (if i < 154 then (if i < 153 then piece495 else piece612) else (if i < 155 then piece465 else piece365)) else (if i < 158 then (if i < 157 then piece597 else piece569) else (if i < 159 then piece450 else piece459))))

def lowerGroup10 (i : Nat) : Nat := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then piece448 else piece457) else (if i < 163 then piece609 else piece625)) else (if i < 166 then (if i < 165 then piece508 else piece527) else (if i < 167 then piece451 else piece460))) else (if i < 172 then (if i < 170 then (if i < 169 then piece461 else piece452) else (if i < 171 then piece592 else piece401)) else (if i < 174 then (if i < 173 then piece538 else piece400) else (if i < 175 then piece608 else piece622))))

def lowerGroup11 (i : Nat) : Nat := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then piece478 else piece391) else (if i < 179 then piece469 else piece382)) else (if i < 182 then (if i < 181 then piece570 else piece603) else (if i < 183 then piece511 else piece613))) else (if i < 188 then (if i < 186 then (if i < 185 then piece521 else piece617) else (if i < 187 then piece623 else piece607)) else (if i < 190 then (if i < 189 then piece598 else piece599) else (if i < 191 then piece476 else piece412))))

def lowerGroup12 (i : Nat) : Nat := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then piece614 else piece512) else (if i < 195 then piece621 else piece606)) else (if i < 198 then (if i < 197 then piece480 else piece393) else (if i < 199 then piece619 else piece523))) else (if i < 204 then (if i < 202 then (if i < 201 then piece394 else piece481) else (if i < 203 then piece629 else piece611)) else (if i < 206 then (if i < 205 then piece510 else piece626) else (if i < 207 then piece524 else piece462))))

def lowerGroup13 (i : Nat) : Nat := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then piece477 else piece628) else (if i < 211 then piece610 else piece479)) else (if i < 214 then (if i < 213 then piece392 else piece414) else (if i < 215 then piece484 else piece627))) else (if i < 220 then (if i < 218 then (if i < 217 then piece525 else piece486) else (if i < 219 then piece416 else piece395)) else (if i < 222 then (if i < 221 then piece482 else piece509) else (if i < 223 then piece624 else piece483))))

def lowerGroup14 (i : Nat) : Nat := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then piece417 else piece487) else (if i < 227 then piece419 else piece418)) else (if i < 230 then (if i < 229 then piece485 else piece488) else (if i < 231 then piece473 else piece491))) else (if i < 236 then (if i < 234 then (if i < 233 then piece472 else piece490) else (if i < 235 then piece489 else piece492)) else (if i < 238 then (if i < 237 then piece440 else piece547) else (if i < 239 then piece548 else piece284))))

def lowerGroup15 (i : Nat) : Nat := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then piece282 else piece283) else (if i < 243 then piece281 else piece530)) else (if i < 246 then (if i < 245 then piece287 else piece289) else (if i < 247 then piece286 else piece453))) else (if i < 252 then (if i < 250 then (if i < 249 then piece576 else piece577) else (if i < 251 then piece503 else piece537)) else (if i < 254 then (if i < 253 then piece437 else piece404) else (if i < 255 then piece580 else piece314))))

def lowerGroup16 (i : Nat) : Nat := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then piece533 else piece583) else (if i < 259 then piece505 else piece322)) else (if i < 262 then (if i < 261 then piece293 else piece295) else (if i < 263 then piece600 else piece582))) else (if i < 268 then (if i < 266 then (if i < 265 then piece532 else piece333) else (if i < 267 then piece304 else piece328)) else (if i < 270 then (if i < 269 then piece279 else piece315) else (if i < 271 then piece504 else piece318))))

def lowerGroup17 (i : Nat) : Nat := (if i < 276 then (if i < 274 then (if i < 273 then piece317 else piece316) else (if i < 275 then piece324 else piece323)) else (if i < 278 then (if i < 277 then piece312 else piece531) else (if i < 279 then piece551 else piece571)))

def lower (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then lowerGroup0 i else lowerGroup1 i) else (if i < 48 then lowerGroup2 i else lowerGroup3 i)) else (if i < 96 then (if i < 80 then lowerGroup4 i else lowerGroup5 i) else (if i < 112 then lowerGroup6 i else lowerGroup7 i))) else (if i < 192 then (if i < 160 then (if i < 144 then lowerGroup8 i else lowerGroup9 i) else (if i < 176 then lowerGroup10 i else lowerGroup11 i)) else (if i < 224 then (if i < 208 then lowerGroup12 i else lowerGroup13 i) else (if i < 240 then lowerGroup14 i else lowerGroup15 i)))) else (if i < 272 then lowerGroup16 i else lowerGroup17 i))

def endSetGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x9669 else 0xd7ff) else (if i < 3 then 0x6bff else 0x79ff)) else (if i < 6 then (if i < 5 then 0x96ff else 0x7ddf) else (if i < 7 then 0x966f else 0x977f))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x699f else 0x7fd7) else (if i < 11 then 0xbf6b else 0x9779)) else (if i < 14 then (if i < 13 then 0x6b96 else 0xd77d) else (if i < 15 then 0x7997 else 0x9669))))

def endSetGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xffff else 0x9779) else (if i < 19 then 0x6996 else 0xbffb)) else (if i < 22 then (if i < 21 then 0x7997 else 0x966f) else (if i < 23 then 0xff6f else 0x977f))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x699f else 0xff7f) else (if i < 27 then 0xff9f else 0xbfff)) else (if i < 30 then (if i < 29 then 0xfbbf else 0x7997) else (if i < 31 then 0x799f else 0xff6f))))

def endSetGroup2 (i : Nat) : Nat := (if i < 36 then (if i < 34 then (if i < 33 then 0x699f else 0x799f) else (if i < 35 then 0x799f else 0xbffb)) else (if i < 37 then 0xffef else 0xfffb))

def endSet (i : Nat) : Nat := (if i < 32 then (if i < 16 then endSetGroup0 i else endSetGroup1 i) else endSetGroup2 i)

def tagGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0 else 1) else (if i < 3 then 2 else 3)) else (if i < 6 then (if i < 5 then 4 else 5) else (if i < 7 then 6 else 7))) else (if i < 12 then (if i < 10 then (if i < 9 then 8 else 9) else (if i < 11 then 0xa else 0xb)) else (if i < 14 then (if i < 13 then 0xc else 0xc) else (if i < 15 then 0xd else 0xe))))

def tagGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xf else 0xf) else (if i < 19 then 0xf else 0xf)) else (if i < 22 then (if i < 21 then 0xf else 0x10) else (if i < 23 then 0x10 else 0x10))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x10 else 0x10) else (if i < 27 then 0x10 else 0x10)) else (if i < 30 then (if i < 29 then 0x10 else 0x10) else (if i < 31 then 0x10 else 0x10))))

def tagGroup2 (i : Nat) : Nat := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x10 else 0x10) else (if i < 35 then 0x10 else 0x10)) else (if i < 38 then (if i < 37 then 0x10 else 0x10) else (if i < 39 then 0x10 else 0x10))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x10 else 0x10) else (if i < 43 then 0x10 else 0x10)) else (if i < 46 then (if i < 45 then 0x10 else 0x10) else (if i < 47 then 0x10 else 0x10))))

def tagGroup3 (i : Nat) : Nat := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x10 else 0x10) else (if i < 51 then 0x10 else 0x10)) else (if i < 54 then (if i < 53 then 0x10 else 0x10) else (if i < 55 then 0x10 else 0x10))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x10 else 0x10) else (if i < 59 then 0x10 else 0x10)) else (if i < 62 then (if i < 61 then 0x10 else 0x10) else (if i < 63 then 0x10 else 0x10))))

def tagGroup4 (i : Nat) : Nat := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x10 else 0x10) else (if i < 67 then 0x10 else 0x10)) else (if i < 70 then (if i < 69 then 0x10 else 0x10) else (if i < 71 then 0x10 else 0x10))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x10 else 0x10) else (if i < 75 then 0x10 else 0x10)) else (if i < 78 then (if i < 77 then 0x10 else 0x10) else (if i < 79 then 0x10 else 0x10))))

def tagGroup5 (i : Nat) : Nat := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x10 else 0x10) else (if i < 83 then 0x10 else 0x10)) else (if i < 86 then (if i < 85 then 0x10 else 0x10) else (if i < 87 then 0x10 else 0x10))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x10 else 0x10) else (if i < 91 then 0x10 else 0x10)) else (if i < 94 then (if i < 93 then 0x10 else 0x10) else (if i < 95 then 0x10 else 0x10))))

def tagGroup6 (i : Nat) : Nat := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x10 else 0x10) else (if i < 99 then 0x10 else 0x10)) else (if i < 102 then (if i < 101 then 0x10 else 0x10) else (if i < 103 then 0x10 else 0x10))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x10 else 0x10) else (if i < 107 then 0x10 else 0x10)) else (if i < 110 then (if i < 109 then 0x10 else 0x10) else (if i < 111 then 0x10 else 0x10))))

def tagGroup7 (i : Nat) : Nat := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x10 else 0x10) else (if i < 115 then 0x10 else 0x10)) else (if i < 118 then (if i < 117 then 0x10 else 0x10) else (if i < 119 then 0x10 else 0x10))) else (if i < 124 then (if i < 122 then (if i < 121 then 0x10 else 0x10) else (if i < 123 then 0x10 else 0x10)) else (if i < 126 then (if i < 125 then 0x10 else 0x10) else (if i < 127 then 0x10 else 0x10))))

def tagGroup8 (i : Nat) : Nat := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0x10 else 0x10) else (if i < 131 then 0x10 else 0x10)) else (if i < 134 then (if i < 133 then 0x10 else 0x10) else (if i < 135 then 0x10 else 0x10))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x10 else 0x10) else (if i < 139 then 0x10 else 0x10)) else (if i < 142 then (if i < 141 then 0x10 else 0x10) else (if i < 143 then 0x10 else 0x10))))

def tagGroup9 (i : Nat) : Nat := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0x10 else 0x10) else (if i < 147 then 0x10 else 0x10)) else (if i < 150 then (if i < 149 then 0x10 else 0x10) else (if i < 151 then 0x10 else 0x10))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x10 else 0x10) else (if i < 155 then 0x10 else 0x10)) else (if i < 158 then (if i < 157 then 0x10 else 0x10) else (if i < 159 then 0x10 else 0x10))))

def tagGroup10 (i : Nat) : Nat := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0x10 else 0x10) else (if i < 163 then 0x10 else 0x10)) else (if i < 166 then (if i < 165 then 0x10 else 0x10) else (if i < 167 then 0x10 else 0x10))) else (if i < 172 then (if i < 170 then (if i < 169 then 0x10 else 0x10) else (if i < 171 then 0x10 else 0x10)) else (if i < 174 then (if i < 173 then 0x10 else 0x10) else (if i < 175 then 0x10 else 0x10))))

def tagGroup11 (i : Nat) : Nat := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0x10 else 0x10) else (if i < 179 then 0x10 else 0x10)) else (if i < 182 then (if i < 181 then 0x10 else 0x10) else (if i < 183 then 0x10 else 0x10))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x10 else 0x10) else (if i < 187 then 0x10 else 0x10)) else (if i < 190 then (if i < 189 then 0x10 else 0x10) else (if i < 191 then 0x10 else 0x10))))

def tagGroup12 (i : Nat) : Nat := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0x10 else 0x10) else (if i < 195 then 0x10 else 0x10)) else (if i < 198 then (if i < 197 then 0x10 else 0x10) else (if i < 199 then 0x10 else 0x10))) else (if i < 204 then (if i < 202 then (if i < 201 then 0x10 else 0x10) else (if i < 203 then 0x10 else 0x10)) else (if i < 206 then (if i < 205 then 0x10 else 0x10) else (if i < 207 then 0x10 else 0x10))))

def tagGroup13 (i : Nat) : Nat := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x10 else 0x10) else (if i < 211 then 0x10 else 0x10)) else (if i < 214 then (if i < 213 then 0x10 else 0x10) else (if i < 215 then 0x10 else 0x10))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x10 else 0x10) else (if i < 219 then 0x10 else 0x10)) else (if i < 222 then (if i < 221 then 0x10 else 0x10) else (if i < 223 then 0x10 else 0x10))))

def tagGroup14 (i : Nat) : Nat := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x10 else 0x10) else (if i < 227 then 0x10 else 0x10)) else (if i < 230 then (if i < 229 then 0x10 else 0x10) else (if i < 231 then 0x10 else 0x10))) else (if i < 236 then (if i < 234 then (if i < 233 then 0x10 else 0x10) else (if i < 235 then 0x10 else 0x10)) else (if i < 238 then (if i < 237 then 0x11 else 0x11) else (if i < 239 then 0x11 else 0x12))))

def tagGroup15 (i : Nat) : Nat := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0x12 else 0x12) else (if i < 243 then 0x12 else 0x13)) else (if i < 246 then (if i < 245 then 0x14 else 0x14) else (if i < 247 then 0x14 else 0x15))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x15 else 0x15) else (if i < 251 then 0x16 else 0x17)) else (if i < 254 then (if i < 253 then 0x17 else 0x17) else (if i < 255 then 0x17 else 0x18))))

def tagGroup16 (i : Nat) : Nat := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0x19 else 0x19) else (if i < 259 then 0x19 else 0x1a)) else (if i < 262 then (if i < 261 then 0x1a else 0x1a) else (if i < 263 then 0x1b else 0x1b))) else (if i < 268 then (if i < 266 then (if i < 265 then 0x1b else 0x1c) else (if i < 267 then 0x1c else 0x1c)) else (if i < 270 then (if i < 269 then 0x1d else 0x1e) else (if i < 271 then 0x1f else 0x20))))

def tagGroup17 (i : Nat) : Nat := (if i < 276 then (if i < 274 then (if i < 273 then 0x20 else 0x20) else (if i < 275 then 0x21 else 0x21)) else (if i < 278 then (if i < 277 then 0x22 else 0x23) else (if i < 279 then 0x24 else 0x25)))

def tag (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then tagGroup0 i else tagGroup1 i) else (if i < 48 then tagGroup2 i else tagGroup3 i)) else (if i < 96 then (if i < 80 then tagGroup4 i else tagGroup5 i) else (if i < 112 then tagGroup6 i else tagGroup7 i))) else (if i < 192 then (if i < 160 then (if i < 144 then tagGroup8 i else tagGroup9 i) else (if i < 176 then tagGroup10 i else tagGroup11 i)) else (if i < 224 then (if i < 208 then tagGroup12 i else tagGroup13 i) else (if i < 240 then tagGroup14 i else tagGroup15 i)))) else (if i < 272 then tagGroup16 i else tagGroup17 i))

def nextCodeGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3ce30d30b289207185103081 else 0x3d0410410410410410410410) else (if i < 3 then 0x491410410410410410410410 else 0x4914d0410410410410410410)) else (if i < 6 then (if i < 5 then 0x3d4410410410410410410410 else 0x490410590410550410410410) else (if i < 7 then 0x3d4410699410617410410410 else 0x3dd7106994106176d0410410))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x4914107da41055e410410410 else 0x490410410410550410410410) else (if i < 11 then piece0 else 0x3dd7104104108176d0410410)) else (if i < 14 then (if i < 13 then piece2 else 0x3d0410410410810410410410) else (if i < 15 then 0x4918d0410410562710410410 else piece0))))

def nextCodeGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then piece1 else piece0) else (if i < 19 then piece2 else 0x41c41041041041b410410410)) else (if i < 22 then (if i < 21 then piece2 else piece0) else (if i < 23 then 0x410410410410699410410410 else piece0))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x491410910410561410410410 else piece1) else (if i < 27 then piece1 else piece1)) else (if i < 30 then (if i < 29 then piece1 else 0x491950410410561410410410) else (if i < 31 then 0x491410910410561410410410 else piece1))))

def nextCodeGroup2 (i : Nat) : Nat := (if i < 36 then (if i < 34 then (if i < 33 then piece2 else piece2) else (if i < 35 then 0x491950410410561410410410 else piece1)) else (if i < 37 then piece1 else piece1))

def nextCode (i : Nat) : Nat := (if i < 32 then (if i < 16 then nextCodeGroup0 i else nextCodeGroup1 i) else nextCodeGroup2 i)

def advanceCodeGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x803c1a0e0602c14090401c0c050200c0401 else 0x886872841c26198e00c8a52ec541b11bee8) else (if i < 3 then 0x77bb4cc8b1a0c03ae3281902edb6334c2ed0 else 0x78bb1e6601a0c16cd52806d48c8612c1c2e6)) else (if i < 6 then (if i < 5 then 0x9bd44a8c1d0d0682524140a0dd5f3458cd3 else 0x791446ac37d2956ee27b87062b130b25ace7) else (if i < 7 then 0x93d89cae824086a207fbf0947b42ac8c2e9 else 0x943214878240132da7fbee0c5b43169b2e5))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x77bb0a8b88741580237bc3476a2352150ab2 else 0x781446ac7338603a187c19462d446b71c8cf) else (if i < 11 then 0x93d04aae130fc2a1887bf87c31578c02e17 else 0x943214882792c6860883f610b3579f03eea)) else (if i < 14 then (if i < 13 then 0x783b0a8252b1cc3a167cc4876a24d3282a1f else 0x77bb8ae9b2a8f43a167bc4ce8cb1328c2a20) else (if i < 15 then 0xa12478bf131446ac7889446ad2473784ad4 else 0x783b22a6b2a8f582887bc5216875ca8c42b3))))

def advanceCodeGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x8bd056bb150fca82087bf07cce5d3343ea2 else 0x8bd04a54130fc682087bf07c2b2a8a83e21) else (if i < 19 then 0x83d04a54130fc682087bec7c2b2a8a83eeb else 0x83d04a54130fc682087bec7c2b2a8a83e21)) else (if i < 22 then (if i < 21 then 0x83d04a54130fc682087bec7c2b2a8a83e21 else 0xa8604a15130542a200b8542a170a85c2e15) else (if i < 23 then 0xa8604a15130582c180b8582c170b0603e16 else 0x260542a250a8603a150b05c2e3e0b8582c17))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x268542a180b0603a150b05c2e15130fc2c17 else 0x2c2803a2b0a8602a1540aac2a1b2e8602e19) else (if i < 27 then 0x2ca082a5c0e8542a1850ab42e171506c2a1a else 0xea982a600a8c03a18282f0621b0a86c2e1a)) else (if i < 30 then (if i < 29 then 0xe9442a150a8c03a1853af4621b3086c2e19 else 0xe8542a180a8602a150a85c2e160b8542c1f) else (if i < 31 then 0xe8542a180a8602a150a85c2e150b8542a1f else 0xe8542a180a8984a150a85c2e150b8542a17))))

def advanceCodeGroup2 (i : Nat) : Nat := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0xe8542c180a8604a150a85c4a150b8542c17 else 0xa8603a15130542a200b8542a170a85c2e15) else (if i < 35 then 0xe8542a180a8602a150a85c2e150b8542a17 else 0xa8604a150e8542c180b8582c170b05c3e15)) else (if i < 38 then (if i < 37 then 0xe8542a180a8602a150a85c2e160b8542c17 else 0xe8542a180a8983a150a8b82e150b8542a17) else (if i < 39 then 0xf0582c180b0603a150a8bc4a150b8542a17 else 0xe8542a180a8603a150a85c2e160b8542c17))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xe8542a180a8603a150a85c2e150b8542c17 else 0xe8603a510e8542a180b8a42a1b2806c2e15) else (if i < 43 then 0xf0582a180a8603a150a87c56150b8542a17 else 0xe8582a180a8a83a150a8802e150b8582a17)) else (if i < 46 then (if i < 45 then 0xa8604a150e8542a180b8542a170a85c2e16 else 0xa8603a15130542a180b8542a170a85c2e15) else (if i < 47 then 0x1b0542a150a8983a150a85c2e150b8542a15 else 0x1b8542a180a8603a160a85c4a150a8542a15))))

def advanceCodeGroup3 (i : Nat) : Nat := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x201702a180b0603a153c9f856150c8682a15 else 0x209e82a1a0a8a83a152e9fc2e190b8582a15) else (if i < 51 then 0xb0603a150e8582a18310582a150a8602e15 else 0xa98c3a150f0542a180b8542a170a8542e15)) else (if i < 54 then (if i < 53 then 0xa8604a150f0542a180f8542a200a85c2a15 else 0xa8803a15130582a150b8582a170a87c2e15) else (if i < 55 then 0xa8542a180a8603a150a85c2a150b8542a17 else 0xa8542a180a8543a150a85c2e150b8542a17))) else (if i < 60 then (if i < 58 then (if i < 57 then 0xf1b02a180a8602a154e05c4a150a8642a15 else 0xea742a150a8982a15368602e190b8542a15) else (if i < 59 then 0x110542a180a8603a153c9f856150c8682a15 else 0xea482a1a0a8982a15488602e1c0b8542a17)) else (if i < 62 then (if i < 61 then 0x121e82a1a0a8a83a150a9fc2e190b8582a15 else 0xea4c2a180b0602a154a05c4a150c86c2a17) else (if i < 63 then 0xa8803a150e8582a150b8582a170b05c2e15 else 0xb0603c150f0542a180f8542a170a85c2a15))))

def advanceCodeGroup4 (i : Nat) : Nat := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then piece17 else piece18) else (if i < 67 then 0xa8603a15130542a180b8542a170a85c2e15 else 0xa8604a150e8542c180b8582c170b05c2e15)) else (if i < 70 then (if i < 69 then 0xb0603a15130582a18310582a170a85c2e15 else 0xa98c4a150f0542a180b8542a170a85c2e15) else (if i < 71 then 0xa8604a150e8542a180b8542a170a85c2e16 else 0xa8603a15130582a180b8542a170a8602e15))) else (if i < 76 then (if i < 74 then (if i < 73 then 0xea982a2b0a8602a150a868621b0a8542e19 else 0xe8542a150a8c02a18538642e151506c2a1a) else (if i < 75 then 0xa8603a150e8582a150b90c2a17429682e19 else 0xa8603c870f0542a180b9082a5b0a85c2a1a)) else (if i < 78 then (if i < 77 then piece18 else piece17) else (if i < 79 then 0xe8542a180a8982a150a85c2e150b8542a15 else 0xe8542a180a8602a150a85c4a150b8542a15))))

def advanceCodeGroup5 (i : Nat) : Nat := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x3e8602a150f0542a15540542e1c0b8542a17 else 0x402a43a180a8602a150b8542a150a86c2a17) else (if i < 83 then 0x1b0542a150a8983a150a85c2e150b8542a15 else 0x1b8542a180a8603a150a85c4a150a8542a15)) else (if i < 86 then (if i < 85 then 0xa8603a150e8542a150b8542a170a85c2e15 else 0xa8603a150f0542a180b8542a170a85c2a15) else (if i < 87 then 0xa8603c150f0542a180b8542a170a85c2a15 else 0xa8603a150e8582a150b8582a170a8602e15))) else (if i < 92 then (if i < 90 then (if i < 89 then 0xa8542a180a8542a150a85c2a150b8542a17 else 0xa8542a180a8542a150a85c2a150b8542a17) else (if i < 91 then 0x111702a250a8c02a182806c2a153086c2a1a else 0x121442a600a8542a152e870621b130582e19)) else (if i < 94 then (if i < 93 then 0xa8602a150a8542a180b8542a170a85c2a17 else 0xa8602a150a8542a150b8542a170a85c2e17) else (if i < 95 then 0xa8602a150a8542a180b8542a170a85c2a15 else 0xa8602a150a8542a150b8542a170a85c2e15))))

def advanceCodeGroup6 (i : Nat) : Nat := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x121442a2b0a8542a150a8602e1b0b8582a17 else 0x110542a180a8602a152805c2a151506c2a17) else (if i < 99 then piece18 else piece17)) else (if i < 102 then (if i < 101 then 0xe9442a2b0a8602a152806c2e1b0c86c2a17 else 0xe9442a1a0a8602a152806c2e1b1506c2a17) else (if i < 103 then 0xa8603a150a8542a150b8542a170a85c2e15 else 0xa8602a150e8542a180b8542a170a85c2a15))) else (if i < 108 then (if i < 106 then (if i < 105 then piece17 else piece18) else (if i < 107 then 0x110542a180a8602a152805c2a15150642a17 else 0x121442a2b0a8542a150a8602e1a0b8582a17)) else (if i < 110 then (if i < 109 then 0xa8542a150a8542a150b8542a150a85c2e17 else 0xa8602a150a8542a180a8542a170a8542a17) else (if i < 111 then piece15 else piece15))))

def advanceCodeGroup7 (i : Nat) : Nat := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0xe8542a180a8603a150a85c2a150b8542a15 else 0xa8603a150e8542a180b8542a170a8602e15) else (if i < 115 then 0xe8542a180a8543a150a85c2e150b8542a15 else 0xe8542a180a8602a150a85c4a150b8542a15)) else (if i < 118 then (if i < 117 then 0xe8542a180a8982a150a85c2e150b8542a15 else 0xa8542a150a8542a150a8542a150a8542e17) else (if i < 119 then 0xa8542a150a8542a180a8542a150a8542a17 else 0xe8542a150a8542a150a85c2a150a8542a15))) else (if i < 124 then (if i < 122 then (if i < 121 then 0xe8542a150a8542a150a85c2a150a8542a15 else 0xa8603a150e8542a150b8542a150a8542a15) else (if i < 123 then 0xa8603a150e8542a150b8542a150a8542a15 else 0xe9442a1a0a8602a15488602e1b0b8542a17)) else (if i < 126 then (if i < 125 then 0xea4c2a180a8602a152805c2e150c86c2a17 else piece15) else (if i < 127 then 0xe8542a180a8602a150a85c2e150a8542a17 else 0xe8542a150a8602a150a85c2e150b8542a17))))

def advanceCodeGroup8 (i : Nat) : Nat := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then piece15 else piece16) else (if i < 131 then piece16 else 0xe9702a180a8603a150c85c2a173086c2a17)) else (if i < 134 then (if i < 133 then 0xe8682a600a8543a152e8602e1b0b8602a17 else 0x2f27844150e8542a150c9402a170a85c2e15) else (if i < 135 then 0x2f06044150e8542a150b8542a170c85c2e17 else 0x2f8603a1a120542a180b8542a170a85c2a17))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x2f8683a15120542a184f9442a170a85c2a15 else 0xa8542a150a8542a150a85c2a150b8542a17) else (if i < 139 then 0xa8542a180a8542a150a85c2a150a8542a17 else 0xe9442a150a8542a150a8602e170b8542a15)) else (if i < 142 then (if i < 141 then 0xa8603a150e8542a150b8542a170a86c2a15 else 0xe8542a180a8602a152805c2a150a8602a15) else (if i < 143 then 0xa8603a160e8582a150b8542a1b0a85c2a15 else 0xa8602a1a0a8542a150a8602a1a0a8542a17))))

def advanceCodeGroup9 (i : Nat) : Nat := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0xa8542a150a8542a150b85c2a150c8642a17 else 0xa8602a150a8542a150b8542a170a8542a17) else (if i < 147 then 0xa8542a150a8542a150b8542a150a85c2a15 else 0xa8602a150a8542a150b8542a150a85c2a17)) else (if i < 150 then (if i < 149 then 0xa8602a150a8542a150a8542a170a8542a15 else 0xa8542a150a8542a180b8542a150a85c2a15) else (if i < 151 then 0xa8602a150a8542a150a8542a170a8542e15 else 0x3aa243a1a0e8602a1547aa82a1a0b8542a15))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x3b2403a180e8542a15452b02e150c8642a15 else 0xa9a44415110542a18341c42a170a85c2e15) else (if i < 155 then 0xe8542a180a8602a150a85c2a150b8542a17 else 0xe8542a180a8542a150a85c2e150b8542a17)) else (if i < 158 then (if i < 157 then 0xa8602a150a8542a150a8542a150a8542a15 else 0xa8542a150a8542a150b8542a150a8542a15) else (if i < 159 then 0xe8542a150a8542a150a85c2a150a8542a17 else 0xe8542a150a8542a150a85c2a150a8542a17))))

def advanceCodeGroup10 (i : Nat) : Nat := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0xa8542a150a8542a150a8542a150a8542e17 else 0xa8542a150a8542a180a8542a150a8542a17) else (if i < 163 then 0xa8603a150e8542a150b8702a17428542e15 else 0xa8603c870e8542a180b86c2a150a85c2a15)) else (if i < 166 then (if i < 165 then 0xe8602a180a8542a150a85c2a150b8542a15 else 0xe8542a180a8542a150b85c2a150b8542a15) else (if i < 167 then piece16 else piece16))) else (if i < 172 then (if i < 170 then (if i < 169 then 0xe8542a150a8542a150a8542a150a8542a17 else 0xe8542a150a8542a150a8542a150a8542a17) else (if i < 171 then piece15 else 0xe8602a1a0a8542a150b8602a1a0b8542a17)) else (if i < 174 then (if i < 173 then piece15 else 0xe8602a180a8542a150b85c2a150c8642a17) else (if i < 175 then 0xa8603a150e8542a150b8542a170a8542a15 else 0xa8603a150e8542a150b8542a150a85c2a15))))

def advanceCodeGroup11 (i : Nat) : Nat := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0xe9702a150a8682a180c86c2a150c86c2a17 else 0xe8682a1a0a8542a152e870321b0a8542e17) else (if i < 179 then 0x110542a180a8602a15280642a15308542a17 else 0x121442a600a8542a150a8682e150b8582a17)) else (if i < 182 then (if i < 181 then 0xa8602a150e8542a180b8542a170a85c2a15 else 0xa8603a150a8542a150b8542a170a85c2e15) else (if i < 183 then 0xea542a180a8603a150a87c3e150a8542a15 else 0xf0582a150a8803a154b0802e150b8542a15))) else (if i < 188 then (if i < 186 then (if i < 185 then 0xe8542a180a8542a150a85c2e150b8542a17 else 0xe8542a180a8602a150a85c2a150b8542a17) else (if i < 187 then 0xa8603c150e8542a150b8542a170a85c2a15 else 0xa8603a150e8542a150b8542a170a85c2a15)) else (if i < 190 then (if i < 189 then 0xa8602a150a8542a150b8542a150a8542a15 else 0xa8602a150a8542a150b8542a150a8542a15) else (if i < 191 then 0xe8542a150a8602a150b85c2a150c86c2a17 else 0xe8602a1a0a8542a150a8602e1b0a8542a17))))

def advanceCodeGroup12 (i : Nat) : Nat := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then piece19 else piece19) else (if i < 195 then 0xa8542a150a8542a180b8542a150c85c2a17 else 0xa8602a1a0a8542a150a8542a170a8542e17)) else (if i < 198 then (if i < 197 then 0x3b1a42a150e8542a15280642a15429f02e17 else 0x3a9443a870a8542a18340682a7b0a8542a17) else (if i < 199 then 0xa8542a150a8542a180c8642a150a85c2a15 else 0xa8682a150a8542a150a8682a170a8542e15))) else (if i < 204 then (if i < 202 then (if i < 201 then 0xa8682a510a8542a18340682a1b0a8542e19 else 0xa9a42a150a8542a180c8642a152806c2e1a) else (if i < 203 then 0xa8603a150e8542a150b8542a150a85c2a15 else 0xa8603a150e8542a150b8542a170a8542a15)) else (if i < 206 then (if i < 205 then 0xe8602a180a8542a150b85c2a150b8542a15 else 0xe8542a180a8602a150a85c2a150b8542a15) else (if i < 207 then 0xe8542a180a8542a150a85c2e150b8542a15 else 0xa8602a150a8542a150b8542a170a8542a17))))

def advanceCodeGroup13 (i : Nat) : Nat := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0xa8602a150a8542a150b8542a150a85c2a17 else 0xa8542a150a8542a180b8542a150a85c2a15) else (if i < 211 then 0xa8602a150a8542a150a8542a170a8542e15 else 0xe8542a150a8542a150c8642a15308542a17)) else (if i < 214 then (if i < 213 then 0xe8682a600a8542a150a8682a150a8542a17 else 0x370602a510f0542a150b86c2a1a0a85c2a17) else (if i < 215 then 0x378603a150a8542a150b86c2a17280642a17 else 0xe8542a180a8602a150a85c2a150b8542a15))) else (if i < 220 then (if i < 218 then (if i < 217 then 0xe8542a180a8542a150a85c2e150b8542a15 else 0x3b8542a180a8542a150c8642a150b8542a17) else (if i < 219 then 0x3c0682a180a8542a150a8682a150b8542a17 else 0xa8682a1a0a8542a15340682a1a0a8542a17)) else (if i < 222 then (if i < 221 then 0xa9a42a150a8542a150c8642a150c8642a17 else piece19) else (if i < 223 then piece19 else 0x3b0602a150e8542a150b8642a15280642a17))))

def advanceCodeGroup14 (i : Nat) : Nat := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x3a8603a510a8542a150b8682a1a0a8542a17 else 0xa8602a150a8542a150b8642a150b8542a17) else (if i < 227 then 0xa8602a180a8542a150b8682a150a8542a17 else 0xa8542a180a8542a150a85c2a150a8542a17)) else (if i < 230 then (if i < 229 then 0xa8542a150a8542a150a85c2a150b8542a17 else 0xa8602a150a8542a150b8542a150a8542a17) else (if i < 231 then 0xe8602a1a0a8542a180b8542a150a8542a17 else 0xe8602a150a8542a150b8542a150c8542e17))) else (if i < 236 then (if i < 234 then (if i < 233 then 0xa8602a1a0a8542a180b8542a170c85c2e17 else 0x2f0602a150a8542a150b8542a150a8542a17) else (if i < 235 then 0x2f8602a150a8542a150b8542a150a8542a17 else 0xa8602a150a8542a150b8542a150a8542a17)) else (if i < 238 then (if i < 237 then 0x83d056cf130fc681887bec7c172a8f43e4b else 0x83d04a15130fc681887bec7c172a8a83e15) else (if i < 239 then 0x83d04a15130fc681887bec7c172a8a83e15 else 0x77bb0ae252a8a84a237bc48563e130fc421f))))

def advanceCodeGroup15 (i : Nat) : Nat := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0x77bb0a8252b0a84a237bc48563e130fc421f else 0x77bb0ae252b0a84a237bc48563e130fc421f) else (if i < 243 then 0x77bb0ae252b0a84a237bc48563e130fc421f else 0xac244a15130d02a180bc1c7c2b57b5c2e15)) else (if i < 246 then (if i < 245 then 0x77bb0a8182a8a84a157bc485615130fc4217 else 0x77bb0ae182a8a84a157bc485615130fc4217) else (if i < 247 then 0x77bb0ae182a8a84a157bc485615130fc4217 else 0x83d04a54150fc6a2087bec7c3b680602e4a))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x83d04a54130fc682087bec7c2b0b05c2e16 else 0x83d04a54130fc682087bec7c2b0b05c2e16) else (if i < 251 then 0xb0604aae130fc2a1881c046ad80b0a82e15 else 0x83d45615150fd321888bec7c5b0b1682ee5)) else (if i < 254 then (if i < 253 then 0x83d04a15150fc6a1887bec7c17429682e17 else 0x83d05687130fc681887bec7c5b0b0602e17) else (if i < 255 then 0x83d04a15130fc681887bec7c170b05c2e15 else 0x77bb0a89b8b0a84a237bc4c56a20b8582c17))))

def advanceCodeGroup16 (i : Nat) : Nat := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0xb060e487130542a180f9096a170b05c2e15 else 0x168a03c15130fc6818179142a170a85c2e15) else (if i < 259 then 0xb0604487130542a180f908425b0b05c2e15 else 0xf11c2c1e2a8a84a231994c56330b8542a17)) else (if i < 262 then (if i < 261 then 0x110582c180a8603a151087c56350b8582a17 else 0x110582c180a8603a151087c56150b8582a17) else (if i < 263 then 0xa8804a15382d02a180b90c2c174285c2e15 else 0x160b84a150e8586818139107c170b05c2e15))) else (if i < 268 then (if i < 266 then (if i < 265 then 0xa8804a151208c2a180b90c2c17429682e15 else 0xe8c8a8180a8a84a152314856150e8c84217) else (if i < 267 then 0x1208c2a180a8a83a150a8802e150b8d02a17 else 0x1208c2a180a8a83a150a8802e150b8582a17)) else (if i < 270 then (if i < 269 then 0x77bb22e182a8a84a157bc4856154d28c4217 else 0x77bb0a8608b0a84a157bc4c56870b8582c17) else (if i < 271 then 0xb0604aae130542a180f9086ad80b05c2e15 else 0x77bb0a8252a8a84a237bc48563e0b8582c17))))

def advanceCodeGroup17 (i : Nat) : Nat := (if i < 276 then (if i < 274 then (if i < 273 then 0x77bb0a8252b0a84a237bc48563e0b8582c17 else 0x77bb0a8252b0a84a237bc48563e0b8582c17) else (if i < 275 then 0x77bb0a8182a8a84a157bc4856150b8582c17 else 0x77bb0a8182a8a84a157bc4856150b8582c17)) else (if i < 278 then (if i < 277 then 0x77bb22e182a8a84a157bc48561530a142c17 else 0xa8804a15130d02a180b90c2a1757b5c2e15) else (if i < 279 then 0xb0603c160f0542a180f8542a200a85c2a15 else 0xa8803a150e8582a150b8582a170a87c2e15)))

def advanceCode (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then advanceCodeGroup0 i else advanceCodeGroup1 i) else (if i < 48 then advanceCodeGroup2 i else advanceCodeGroup3 i)) else (if i < 96 then (if i < 80 then advanceCodeGroup4 i else advanceCodeGroup5 i) else (if i < 112 then advanceCodeGroup6 i else advanceCodeGroup7 i))) else (if i < 192 then (if i < 160 then (if i < 144 then advanceCodeGroup8 i else advanceCodeGroup9 i) else (if i < 176 then advanceCodeGroup10 i else advanceCodeGroup11 i)) else (if i < 224 then (if i < 208 then advanceCodeGroup12 i else advanceCodeGroup13 i) else (if i < 240 then advanceCodeGroup14 i else advanceCodeGroup15 i)))) else (if i < 272 then advanceCodeGroup16 i else advanceCodeGroup17 i))

def allowedGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (join16 (join8 piece760 (join4 (join2 (join1 piece415 piece413) (join1 piece336 piece303)) (join2 (join1 piece387 piece303) (join1 piece278 piece543)))) 0x9669) else (join16 (join8 piece792 piece779) 0xd7ff)) else (if i < 3 then (join16 (join8 piece792 (join4 piece756 (join2 piece716 piece680))) 0x6bff) else (join16 (join8 piece792 (join4 piece756 (join2 (join1 piece630 piece530) piece680))) 0x79ff))) else (if i < 6 then (if i < 5 then (join16 (join8 piece792 piece778) 0x96ff) else (join16 (join8 piece790 (join4 (join2 piece716 (join1 piece630 piece503)) (join2 piece716 (join1 piece630 piece285)))) 0x7ddf)) else (if i < 7 then (join16 (join8 (join4 piece756 (join2 piece716 (join1 piece581 piece314))) (join4 piece730 (join2 piece716 (join1 piece290 piece543)))) 0x966f) else (join16 (join8 (join4 piece756 (join2 (join1 piece630 piece601) (join1 piece581 piece314))) (join4 piece730 piece740)) 0x977f)))) else (if i < 12 then (if i < 10 then (if i < 9 then (join16 (join8 (join4 piece756 (join2 piece716 (join1 piece315 piece578))) (join4 (join2 piece716 (join1 piece327 piece504)) (join2 piece716 piece680))) 0x699f) else (join16 (join8 piece790 (join4 piece756 (join2 piece716 (join1 piece630 piece285)))) 0x7fd7)) else (if i < 11 then (join16 piece796 0xbf6b) else (join16 (join8 (join4 piece756 (join2 (join1 piece630 piece601) (join1 piece581 piece320))) (join4 piece756 piece740)) 0x9779))) else (if i < 14 then (if i < 13 then (join16 piece795 0x6b96) else (join16 (join8 (join4 piece756 (join2 piece716 (join1 piece630 piece320))) piece779) 0xd77d)) else (if i < 15 then (join16 (join8 (join4 piece756 (join2 (join1 piece630 piece356) (join1 piece312 piece578))) (join4 piece756 (join2 (join1 piece630 piece531) piece680))) 0x7997) else (join16 piece796 0x9669)))))

def allowedGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then (join16 piece797 0xffff) else (join16 piece796 0x9779)) else (if i < 19 then (join16 piece795 0x6996) else (join16 (join8 (join4 piece756 (join2 piece716 (join1 piece601 piece630))) (join4 piece756 (join2 piece716 (join1 piece356 piece630)))) 0xbffb))) else (if i < 22 then (if i < 21 then (join16 piece795 0x7997) else (join16 piece796 0x966f)) else (if i < 23 then (join16 (join8 (join4 piece756 piece730) piece792) 0xff6f) else (join16 piece796 0x977f)))) else (if i < 28 then (if i < 26 then (if i < 25 then (join16 piece794 0x699f) else (join16 piece797 0xff7f)) else (if i < 27 then (join16 piece797 0xff9f) else (join16 piece797 0xbfff))) else (if i < 30 then (if i < 29 then (join16 piece797 0xfbbf) else (join16 piece793 0x7997)) else (if i < 31 then (join16 piece794 0x799f) else (join16 piece797 0xff6f)))))

def allowedGroup2 (i : Nat) : Nat := (if i < 36 then (if i < 34 then (if i < 33 then (join16 piece795 0x699f) else (join16 piece795 0x799f)) else (if i < 35 then (join16 piece793 0x799f) else (join16 piece797 0xbffb))) else (if i < 37 then (join16 piece797 0xffef) else (join16 piece797 0xfffb)))

def allowed (i : Nat) : Nat := (if i < 32 then (if i < 16 then allowedGroup0 i else allowedGroup1 i) else allowedGroup2 i)

def requiredGroup0 (i : Nat) : Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (join16 (join8 piece760 (join4 (join2 (join1 piece415 piece413) (join1 piece336 piece280)) (join2 (join1 piece387 piece302) (join1 piece278 piece539)))) 0x9669) else (join16 (join8 (join4 (join2 (join1 piece472 piece483) (join1 piece480 piece475)) (join2 (join1 piece393 piece494) (join1 piece501 piece408))) (join4 (join2 (join1 piece417 piece510) (join1 piece495 piece500)) (join2 (join1 piece388 piece513) (join1 piece430 piece540)))) 0xd7ff)) else (if i < 3 then (join16 (join8 (join4 (join2 (join1 piece477 piece319) (join1 piece479 piece619)) (join2 (join1 piece395 piece319) (join1 piece399 piece591))) (join4 (join2 (join1 piece418 piece342) (join1 piece497 piece536)) (join2 (join1 piece518 piece574) (join1 piece547 piece284)))) 0x6bff) else (join16 (join8 (join4 (join2 (join1 piece473 piece487) (join1 piece478 piece621)) (join2 (join1 piece394 piece508) piece715)) (join4 (join2 (join1 piece414 piece511) (join1 piece497 piece536)) (join2 (join1 piece363 piece530) (join1 piece440 piece283)))) 0x79ff))) else (if i < 6 then (if i < 5 then (join16 (join8 (join4 (join2 (join1 piece479 piece619) (join1 piece628 piece476)) (join2 (join1 piece509 piece591) (join1 piece591 piece409))) (join4 (join2 (join1 piece344 piece536) (join1 piece536 piece499)) (join2 (join1 piece604 piece344) (join1 piece289 piece542)))) 0x96ff) else (join16 (join8 (join4 (join2 (join1 piece491 piece484) (join1 piece481 piece463)) (join2 (join1 piece391 piece515) (join1 piece528 piece453))) (join4 (join2 (join1 piece419 piece613) (join1 piece527 piece503)) (join2 (join1 piece606 piece572) (join1 piece535 piece281)))) 0x7ddf)) else (if i < 7 then (join16 (join8 (join4 (join2 (join1 piece490 piece463) (join1 piece469 piece618)) (join2 (join1 piece383 piece438) (join1 piece437 piece314))) (join4 (join2 (join1 piece343 piece572) (join1 piece505 piece293)) (join2 (join1 piece608 piece516) (join1 piece286 piece443)))) 0x966f) else (join16 (join8 (join4 (join2 (join1 piece488 piece486) (join1 piece468 piece620)) (join2 (join1 piece381 piece600) (join1 piece537 piece314))) (join4 (join2 (join1 piece416 piece612) (join1 piece533 piece293)) (join2 (join1 piece605 piece304) (join1 piece279 piece443)))) 0x977f)))) else (if i < 12 then (if i < 10 then (if i < 9 then (join16 (join8 (join4 (join2 (join1 piece469 piece618) (join1 piece618 piece464)) (join2 (join1 piece609 piece428) (join1 piece315 piece453))) (join4 (join2 (join1 piece553 piece614) (join1 piece295 piece504)) (join2 (join1 piece521 piece575) piece679))) 0x699f) else (join16 (join8 (join4 (join2 (join1 piece462 piece485) (join1 piece482 piece615)) (join2 (join1 piece392 piece515) (join1 piece398 piece576))) (join4 (join2 piece694 (join1 piece288 piece558)) (join2 (join1 piece523 piece572) (join1 piece535 piece282)))) 0x7fd7)) else (if i < 11 then (join16 (join8 (join4 (join2 piece687 (join1 piece497 piece622)) (join2 (join1 piece515 piece602) (join1 piece580 piece318))) (join4 (join2 piece705 piece684) (join2 (join1 piece608 piece344) (join1 piece287 piece443)))) 0xbf6b) else (join16 (join8 (join4 (join2 (join1 piece489 piece326) (join1 piece467 piece622)) (join2 (join1 piece382 piece532) (join1 piece404 piece317))) (join4 (join2 (join1 piece363 piece536) (join1 piece402 piece498)) (join2 (join1 piece522 piece304) (join1 piece279 piece443)))) 0x9779))) else (if i < 14 then (if i < 13 then (join16 (join8 (join4 (join2 piece707 (join1 piece629 piece465)) (join2 (join1 piece609 piece428) (join1 piece324 piece577))) (join4 (join2 piece698 (join1 piece496 piece557)) (join2 (join1 piece344 piece575) (join1 piece440 piece282)))) 0x6b96) else (join16 (join8 (join4 (join2 piece708 (join1 piece625 piece301)) (join2 (join1 piece611 piece517) (join1 piece323 piece453))) (join4 (join2 piece698 (join1 piece375 piece559)) (join2 (join1 piece365 piece573) (join1 piece548 piece284)))) 0x6b96)) else (if i < 15 then (join16 (join8 (join4 (join2 (join1 piece392 piece344) (join1 piece624 piece616)) (join2 (join1 piece610 piece572) (join1 piece535 piece316))) (join4 (join2 (join1 piece523 piece572) (join1 piece535 piece301)) (join2 (join1 piece412 piece514) (join1 piece431 piece541)))) 0xd77d) else (join16 (join8 (join4 (join2 (join1 piece382 piece579) (join1 piece625 piece617)) (join2 (join1 piece605 piece328) (join1 piece312 piece453))) (join4 (join2 (join1 piece522 piece512) (join1 piece375 piece559)) (join2 (join1 piece364 piece531) (join1 piece440 piece282)))) 0x7997)))))

def requiredGroup1 (i : Nat) : Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then (join16 (join8 (join4 (join2 (join1 piece609 piece326) (join1 piece626 piece623)) (join2 (join1 piece524 piece602) (join1 piece437 piece318))) (join4 (join2 (join1 piece343 piece575) piece683) (join2 (join1 piece607 piece345) (join1 piece287 piece540)))) 0x9669) else (join16 (join8 (join4 (join2 (join1 piece579 piece326) piece714) (join2 (join1 piece345 piece602) (join1 piece437 piece318))) (join4 (join2 (join1 piece343 piece536) piece684) (join2 (join1 piece575 piece344) (join1 piece287 piece540)))) 0x9669)) else (if i < 19 then (join16 (join8 (join4 (join2 (join1 piece492 piece326) piece714) piece725) piece777) 0x9669) else piece802)) else (if i < 22 then (if i < 21 then piece802 else (join16 (join8 piece763 (join4 (join2 piece708 (join1 piece544 piece301)) piece742)) 0xffff)) else (if i < 23 then (join16 (join8 (join4 (join2 (join1 piece545 piece326) piece712) piece729) (join4 (join2 piece712 piece685) piece742)) 0xffff) else (join16 (join8 (join4 piece729 (join2 (join1 piece602 piece319) piece713)) (join4 piece741 (join2 (join1 piece344 piece544) (join1 piece544 piece407)))) 0xffff)))) else (if i < 28 then (if i < 26 then (if i < 25 then (join16 (join8 (join4 (join2 piece713 piece684) piece752) (join4 piece751 (join2 piece705 (join1 piece544 piece429)))) 0xffff) else (join16 (join8 (join4 (join2 piece688 (join1 piece288 piece454)) (join2 piece710 (join1 piece401 piece455))) (join4 piece743 (join2 (join1 piece345 piece342) (join1 piece448 piece397)))) 0xffff)) else (if i < 27 then (join16 (join8 (join4 (join2 piece709 (join1 piece502 piece294)) (join2 piece687 (join1 piece400 piece457))) (join4 piece731 (join2 (join1 piece445 piece544) (join1 piece441 piece396)))) 0xffff) else (join16 (join8 (join4 (join2 piece689 piece710) (join2 piece703 (join1 piece598 piece591))) (join4 (join2 piece694 (join1 piece497 piece544)) (join2 (join1 piece363 piece544) (join1 piece451 piece342)))) 0xffff))) else (if i < 30 then (if i < 29 then (join16 (join8 (join4 (join2 piece688 (join1 piece502 piece463)) (join2 piece703 (join1 piece599 piece460))) (join4 (join2 piece694 (join1 piece497 piece544)) (join2 piece711 piece696))) 0xffff) else (join16 (join8 (join4 (join2 (join1 piece326 piece545) piece691) (join2 piece692 piece706)) piece767) 0xffff)) else (if i < 31 then (join16 (join8 (join4 (join2 piece707 piece691) piece746) piece767) 0xffff) else (join16 (join8 piece782 (join4 (join2 piece699 (join1 piece301 piece544)) piece731)) 0xffff)))))

def requiredGroup2 (i : Nat) : Nat := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then (join16 (join8 (join4 (join2 piece713 piece691) (join2 piece699 piece706)) (join4 piece742 (join2 piece712 piece697))) 0xffff) else (join16 (join8 piece763 (join4 (join2 piece708 (join1 piece544 piece301)) piece741)) 0xffff)) else (if i < 35 then (join16 (join8 piece782 piece767) 0xffff) else (join16 (join8 (join4 (join2 piece693 piece713) piece729) (join4 (join2 piece712 piece697) piece742)) 0xffff))) else (if i < 38 then (if i < 37 then (join16 (join8 piece784 piece767) 0xffff) else (join16 (join8 (join4 piece726 (join2 piece691 (join1 piece526 piece544))) (join4 (join2 piece697 (join1 piece301 piece544)) piece731)) 0xffff)) else (if i < 39 then (join16 (join8 (join4 piece726 (join2 piece699 (join1 piece506 piece544))) (join4 piece751 (join2 piece712 piece682))) 0xffff) else (join16 (join8 piece784 (join4 piece741 piece731)) 0xffff)))) else (if i < 44 then (if i < 42 then (if i < 41 then (join16 (join8 (join4 (join2 piece713 piece691) piece746) (join4 piece741 piece731)) 0xffff) else (join16 (join8 (join4 (join2 piece691 piece715) (join2 piece710 (join1 piece501 piece319))) (join4 piece731 (join2 piece696 piece694))) 0xffff)) else (if i < 43 then (join16 (join8 (join4 piece726 (join2 piece700 piece707)) (join4 piece741 (join2 piece705 piece682))) 0xffff) else (join16 (join8 (join4 piece728 (join2 piece691 piece708)) (join4 piece744 (join2 piece705 piece698))) 0xffff))) else (if i < 46 then (if i < 45 then piece820 else piece815) else (if i < 47 then piece805 else (join16 (join8 (join4 piece750 (join2 piece699 piece706)) (join4 (join2 piece698 piece705) (join2 piece705 (join1 piece544 piece334)))) 0xffff)))))

def requiredGroup3 (i : Nat) : Nat := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then (join16 (join8 piece791 (join4 piece751 (join2 piece705 (join1 piece445 piece439)))) 0xffff) else (join16 (join8 (join4 (join2 piece711 piece692) (join2 piece688 (join1 piece435 piece454))) (join4 piece744 (join2 piece709 (join1 piece567 piece442)))) 0xffff)) else (if i < 51 then (join16 (join8 (join4 (join2 piece691 piece705) (join2 piece711 (join1 piece545 piece405))) (join4 (join2 piece705 piece698) piece751)) 0xffff) else (join16 (join8 (join4 (join2 piece691 piece711) piece726) (join4 piece721 (join2 piece697 (join1 piece432 piece544)))) 0xffff))) else (if i < 54 then (if i < 53 then (join16 (join8 (join4 piece747 (join2 piece708 piece693)) (join4 piece721 piece742)) 0xffff) else (join16 (join8 (join4 (join2 piece691 piece707) piece728) (join4 (join2 piece711 piece685) (join2 piece697 piece708))) 0xffff)) else (if i < 55 then (join16 (join8 piece785 (join4 piece741 piece748)) 0xffff) else (join16 (join8 piece782 (join4 (join2 piece697 piece711) piece748)) 0xffff)))) else (if i < 60 then (if i < 58 then (if i < 57 then (join16 (join8 (join4 (join2 piece711 (join1 piece408 piece544)) (join2 piece699 (join1 piece319 piece597))) (join4 piece743 (join2 piece705 (join1 piece444 piece292)))) 0xffff) else (join16 (join8 (join4 piece727 (join2 piece688 (join1 piece288 piece456))) (join4 piece745 (join2 piece711 (join1 piece569 piece342)))) 0xffff)) else (if i < 59 then (join16 (join8 piece791 (join4 piece741 (join2 piece705 piece701))) 0xffff) else (join16 (join8 (join4 piece726 (join2 (join1 piece528 piece319) (join1 piece288 piece458))) (join4 piece745 (join2 piece709 (join1 piece556 piece342)))) 0xffff))) else (if i < 62 then (if i < 61 then (join16 (join8 (join4 (join2 piece711 piece692) (join2 piece688 (join1 piece435 piece544))) (join4 piece744 (join2 piece709 (join1 piece567 piece427)))) 0xffff) else (join16 (join8 (join4 piece734 (join2 piece699 (join1 piece319 piece594))) (join4 (join2 piece711 piece712) (join2 piece705 (join1 piece446 piece342)))) 0xffff)) else (if i < 63 then (join16 (join8 (join4 piece752 piece728) piece786) 0xffff) else (join16 (join8 (join4 piece747 (join2 piece706 piece693)) (join4 piece721 (join2 piece681 piece712))) 0xffff)))))

def requiredGroup4 (i : Nat) : Nat := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then piece811 else piece810) else (if i < 67 then piece815 else (join16 (join8 (join4 piece752 piece729) (join4 (join2 piece712 piece697) piece742)) 0xffff))) else (if i < 70 then (if i < 69 then (join16 (join8 (join4 piece746 (join2 piece706 (join1 piece545 piece405))) (join4 (join2 piece705 piece685) piece751)) 0xffff) else (join16 (join8 piece763 (join4 piece721 (join2 piece699 (join1 piece432 piece544)))) 0xffff)) else (if i < 71 then piece820 else (join16 (join8 (join4 (join2 piece691 piece705) piece726) (join4 (join2 piece705 piece685) piece741)) 0xffff)))) else (if i < 76 then (if i < 74 then (if i < 73 then (join16 (join8 (join4 (join2 piece688 piece711) (join2 piece703 piece709)) (join4 piece743 (join2 (join1 piece345 piece544) (join1 piece451 piece342)))) 0xffff) else (join16 (join8 (join4 (join2 piece709 (join1 piece502 piece294)) (join2 piece691 (join1 piece408 piece460))) (join4 (join2 piece705 (join1 piece497 piece544)) piece732)) 0xffff)) else (if i < 75 then (join16 (join8 (join4 (join2 piece688 (join1 piece468 piece618)) (join2 piece706 (join1 piece587 piece319))) (join4 (join2 piece711 piece698) piece741)) 0xffff) else (join16 (join8 (join4 (join2 piece709 piece706) (join2 (join1 piece381 piece544) (join1 piece584 piece319))) (join4 piece721 (join2 (join1 piece605 piece292) piece705))) 0xffff))) else (if i < 78 then (if i < 77 then piece810 else piece811) else (if i < 79 then piece809 else piece807))))

def requiredGroup5 (i : Nat) : Nat := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then (join16 (join8 (join4 piece726 (join2 (join1 piece528 piece319) (join1 piece544 piece461))) (join4 (join2 piece711 piece681) (join2 piece711 (join1 piece288 piece565)))) 0xffff) else (join16 (join8 (join4 (join2 piece706 piece710) piece727) (join4 piece743 (join2 piece694 (join1 piece452 piece566)))) 0xffff)) else (if i < 83 then piece805 else (join16 (join8 (join4 piece750 (join2 piece699 piece706)) (join4 piece741 (join2 piece705 (join1 piece544 piece334)))) 0xffff))) else (if i < 86 then (if i < 85 then (join16 (join8 piece763 piece780) 0xffff) else (join16 (join8 piece764 (join4 piece721 piece741)) 0xffff)) else (if i < 87 then (join16 (join8 piece764 (join4 piece721 (join2 piece681 piece705))) 0xffff) else (join16 (join8 (join4 (join2 piece691 piece705) piece728) (join4 (join2 piece711 piece698) piece741)) 0xffff)))) else (if i < 92 then (if i < 90 then (if i < 89 then piece826 else piece826) else (if i < 91 then (join16 (join8 (join4 (join2 piece709 (join1 piece502 piece463)) (join2 piece711 piece715)) (join4 (join2 piece705 (join1 piece497 piece544)) (join2 (join1 piece344 piece544) (join1 piece445 piece376)))) 0xffff) else (join16 (join8 (join4 (join2 piece688 piece685) (join2 piece703 (join1 piece528 piece454))) piece773) 0xffff))) else (if i < 94 then (if i < 93 then (join16 (join8 (join4 (join2 piece706 piece706) piece726) (join4 piece748 piece743)) 0xffff) else (join16 (join8 (join4 (join2 piece687 piece706) piece726) piece781) 0xffff)) else (if i < 95 then (join16 (join8 piece764 (join4 piece748 piece743)) 0xffff) else (join16 (join8 piece763 piece781) 0xffff)))))

def requiredGroup6 (i : Nat) : Nat := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then (join16 (join8 (join4 piece728 (join2 piece690 piece705)) piece772) 0xffff) else (join16 (join8 (join4 (join2 piece706 (join1 piece502 piece294)) piece755) piece770) 0xffff)) else (if i < 99 then piece810 else piece811)) else (if i < 102 then (if i < 101 then (join16 (join8 (join4 piece734 (join2 piece690 piece715)) (join4 piece743 (join2 (join1 piece345 piece544) piece696))) 0xffff) else (join16 (join8 (join4 (join2 piece706 (join1 piece502 piece294)) (join2 piece690 piece715)) (join4 piece743 (join2 piece709 piece696))) 0xffff)) else (if i < 103 then piece819 else piece821))) else (if i < 108 then (if i < 106 then (if i < 105 then piece811 else piece810) else (if i < 107 then (join16 (join8 (join4 (join2 piece706 (join1 piece408 piece294)) piece755) piece770) 0xffff) else (join16 (join8 (join4 piece728 (join2 piece689 piece705)) piece772) 0xffff))) else (if i < 110 then (if i < 109 then (join16 (join8 (join4 (join2 piece687 piece706) piece727) piece788) 0xffff) else (join16 (join8 (join4 piece749 piece749) (join4 piece748 piece743)) 0xffff)) else (if i < 111 then piece832 else piece832))))

def requiredGroup7 (i : Nat) : Nat := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then (join16 (join8 (join4 piece727 piece747) (join4 piece741 piece731)) 0xffff) else (join16 (join8 (join4 (join2 piece691 piece705) piece726) (join4 piece731 piece741)) 0xffff)) else (if i < 115 then (join16 (join8 piece783 (join4 (join2 piece697 piece711) piece731)) 0xffff) else piece807)) else (if i < 118 then (if i < 117 then piece809 else piece830) else (if i < 119 then piece829 else piece813))) else (if i < 124 then (if i < 122 then (if i < 121 then piece813 else piece818) else (if i < 123 then piece818 else (join16 (join8 (join4 piece726 (join2 piece690 (join1 piece288 piece458))) (join4 piece743 (join2 piece709 piece696))) 0xffff))) else (if i < 126 then (if i < 125 then (join16 (join8 (join4 piece734 (join2 piece691 (join1 piece319 piece591))) (join4 piece743 (join2 piece705 (join1 piece446 piece342)))) 0xffff) else piece832) else (if i < 127 then (join16 (join8 (join4 piece749 piece746) piece767) 0xffff) else (join16 (join8 piece782 (join4 piece743 piece732)) 0xffff)))))

def requiredGroup8 (i : Nat) : Nat := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then piece832 else piece831) else (if i < 131 then piece831 else (join16 (join8 (join4 (join2 piece706 (join1 piece502 piece463)) (join2 piece706 (join1 piece319 piece408))) (join4 piece741 (join2 piece705 (join1 piece445 piece342)))) 0xffff))) else (if i < 134 then (if i < 133 then (join16 (join8 (join4 (join2 piece706 (join1 piece288 piece319)) (join2 piece690 (join1 piece288 piece454))) (join4 (join2 piece697 piece711) (join2 (join1 piece363 piece544) piece695))) 0xffff) else (join16 (join8 (join4 piece746 (join2 piece706 (join1 piece591 piece408))) (join4 piece732 (join2 piece701 (join1 piece450 piece560)))) 0xffff)) else (if i < 135 then (join16 (join8 piece762 (join4 piece732 (join2 piece701 (join1 piece288 piece560)))) 0xffff) else (join16 (join8 (join4 (join2 piece706 piece706) piece726) (join4 (join2 piece705 (join1 piece544 piece427)) (join2 piece695 (join1 piece288 piece552)))) 0xffff)))) else (if i < 140 then (if i < 138 then (if i < 137 then (join16 (join8 (join4 piece747 (join2 piece706 (join1 piece535 piece459))) (join4 (join2 piece705 (join1 piece544 piece427)) (join2 piece697 (join1 piece430 piece552)))) 0xffff) else (join16 (join8 piece785 piece788) 0xffff)) else (if i < 139 then piece827 else (join16 (join8 (join4 piece727 (join2 piece687 piece705)) (join4 piece750 (join2 piece711 piece696))) 0xffff))) else (if i < 142 then (if i < 141 then (join16 (join8 (join4 (join2 piece711 piece710) piece726) piece780) 0xffff) else (join16 (join8 (join4 piece743 piece755) piece767) 0xffff)) else (if i < 143 then (join16 (join8 (join4 piece747 (join2 piece710 piece691)) (join4 (join2 piece711 piece698) (join2 piece698 piece705))) 0xffff) else (join16 (join8 (join4 piece749 (join2 piece709 piece705)) (join4 piece750 (join2 piece709 piece705))) 0xffff)))))

def requiredGroup9 (i : Nat) : Nat := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then (join16 (join8 piece761 piece788) 0xffff) else piece822) else (if i < 147 then (join16 (join8 (join4 piece747 piece727) piece788) 0xffff) else piece823)) else (if i < 150 then (if i < 149 then (join16 (join8 (join4 piece750 piece749) piece781) 0xffff) else piece828) else (if i < 151 then piece825 else (join16 (join8 (join4 piece727 (join2 piece709 (join1 piece592 piece411))) (join4 (join2 piece711 piece694) (join2 piece695 (join1 piece433 piece447)))) 0xffff)))) else (if i < 156 then (if i < 154 then (if i < 153 then (join16 (join8 (join4 piece733 (join2 piece691 (join1 piece538 piece410))) (join4 piece732 (join2 piece694 (join1 piece436 piece449)))) 0xffff) else (join16 (join8 (join4 piece746 (join2 piece706 (join1 piece588 piece434))) (join4 (join2 piece705 piece701) (join2 piece701 (join1 piece403 piece544)))) 0xffff)) else (if i < 155 then (join16 (join8 piece785 piece767) 0xffff) else (join16 (join8 piece782 piece768) 0xffff))) else (if i < 158 then (if i < 157 then (join16 (join8 piece788 piece781) 0xffff) else (join16 (join8 (join4 piece750 piece727) piece788) 0xffff)) else (if i < 159 then piece812 else piece812))))

def requiredGroup10 (i : Nat) : Nat := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then piece830 else piece829) else (if i < 163 then (join16 (join8 (join4 (join2 piece691 (join1 piece544 piece618)) (join2 piece706 (join1 piece528 piece319))) piece780) 0xffff) else (join16 (join8 (join4 piece747 (join2 piece711 piece690)) (join4 piece731 (join2 (join1 piece605 piece292) piece705))) 0xffff))) else (if i < 166 then (if i < 165 then (join16 (join8 (join4 piece727 piece747) piece766) 0xffff) else (join16 (join8 (join4 piece727 (join2 piece711 piece687)) piece768) 0xffff)) else (if i < 167 then piece831 else piece831))) else (if i < 172 then (if i < 170 then (if i < 169 then piece814 else piece814) else (if i < 171 then piece832 else (join16 (join8 (join4 piece726 (join2 piece709 (join1 piece288 piece319))) (join4 piece750 (join2 piece709 piece694))) 0xffff))) else (if i < 174 then (if i < 173 then piece832 else (join16 (join8 piece761 piece766) 0xffff)) else (if i < 175 then piece816 else piece817))))

def requiredGroup11 (i : Nat) : Nat := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then (join16 (join8 (join4 piece734 (join2 piece711 (join1 piece502 piece408))) (join4 (join2 piece705 piece709) (join2 piece711 (join1 piece445 piece342)))) 0xffff) else (join16 (join8 (join4 (join2 piece687 piece711) (join2 (join1 piece502 piece408) (join1 piece528 piece454))) (join4 piece750 (join2 piece709 piece695))) 0xffff)) else (if i < 179 then (join16 (join8 (join4 (join2 piece706 (join1 piece544 piece463)) (join2 piece711 (join1 piece408 piece591))) piece770) 0xffff) else (join16 (join8 (join4 piece728 (join2 piece691 piece709)) piece773) 0xffff))) else (if i < 182 then (if i < 181 then piece821 else piece819) else (if i < 183 then (join16 (join8 (join4 piece750 (join2 piece693 piece707)) (join4 piece741 (join2 piece705 (join1 piece568 piece342)))) 0xffff) else (join16 (join8 (join4 piece727 (join2 piece691 (join1 piece343 piece596))) (join4 (join2 piece697 piece708) (join2 piece711 piece682))) 0xffff)))) else (if i < 188 then (if i < 186 then (if i < 185 then (join16 (join8 piece782 piece768) 0xffff) else (join16 (join8 piece785 piece767) 0xffff)) else (if i < 187 then (join16 (join8 piece764 (join4 piece732 (join2 piece681 piece705))) 0xffff) else (join16 (join8 piece764 piece780) 0xffff))) else (if i < 190 then (if i < 189 then piece824 else piece824) else (if i < 191 then (join16 (join8 (join4 piece734 (join2 piece711 piece687)) (join4 piece743 piece732)) 0xffff) else (join16 (join8 (join4 piece749 (join2 piece690 piece705)) (join4 piece750 (join2 piece709 piece694))) 0xffff)))))

def requiredGroup12 (i : Nat) : Nat := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then piece806 else piece806) else (if i < 195 then (join16 (join8 (join4 (join2 piece706 (join1 piece319 piece408)) piece727) piece787) 0xffff) else (join16 (join8 (join4 (join2 piece687 piece711) piece749) (join4 piece750 (join2 piece709 piece705))) 0xffff))) else (if i < 198 then (if i < 197 then (join16 (join8 (join4 (join2 piece687 (join1 piece467 piece618)) (join2 piece711 (join1 piece408 piece591))) (join4 piece732 (join2 piece711 (join1 piece403 piece449)))) 0xffff) else (join16 (join8 (join4 piece749 (join2 (join1 piece383 piece544) (join1 piece430 piece434))) (join4 piece748 (join2 (join1 piece605 piece342) (join1 piece535 piece447)))) 0xffff)) else (if i < 199 then (join16 (join8 (join4 piece747 piece733) piece787) 0xffff) else (join16 (join8 (join4 (join2 piece691 piece711) (join2 piece706 piece709)) (join4 piece750 (join2 piece711 piece709))) 0xffff)))) else (if i < 204 then (if i < 202 then (if i < 201 then (join16 (join8 (join4 (join2 piece688 piece711) (join2 piece710 (join1 piece430 piece434))) (join4 piece748 (join2 (join1 piece535 piece544) piece709))) 0xffff) else (join16 (join8 (join4 (join2 piece689 piece715) piece733) (join4 piece748 (join2 piece711 (join1 piece403 piece544)))) 0xffff)) else (if i < 203 then piece817 else piece816)) else (if i < 206 then (if i < 205 then (join16 (join8 (join4 piece727 (join2 piece711 piece687)) piece766) 0xffff) else piece808) else (if i < 207 then (join16 (join8 piece783 piece768) 0xffff) else piece822))))

def requiredGroup13 (i : Nat) : Nat := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then piece823 else piece828) else (if i < 211 then piece825 else (join16 (join8 (join4 (join2 piece706 (join1 piece544 piece463)) piece733) piece769) 0xffff))) else (if i < 214 then (if i < 213 then (join16 (join8 (join4 piece749 (join2 piece711 piece709)) (join4 piece750 (join2 (join1 piece363 piece544) piece695))) 0xffff) else (join16 (join8 (join4 (join2 piece706 piece706) (join2 piece709 piece690)) (join4 (join2 piece711 piece681) (join2 (join1 piece535 piece544) (join1 piece288 piece564)))) 0xffff)) else (if i < 215 then (join16 (join8 (join4 (join2 piece706 (join1 piece408 piece591)) (join2 piece706 piece690)) (join4 piece750 (join2 piece697 (join1 piece288 piece563)))) 0xffff) else piece808))) else (if i < 220 then (if i < 218 then (if i < 217 then (join16 (join8 piece783 piece768) 0xffff) else (join16 (join8 (join4 piece726 piece733) (join4 piece750 (join2 piece705 (join1 piece544 piece562)))) 0xffff)) else (if i < 219 then (join16 (join8 (join4 piece726 (join2 piece711 piece709)) (join4 piece750 (join2 piece705 (join1 piece430 piece561)))) 0xffff) else (join16 (join8 (join4 piece749 (join2 piece709 (join1 piece430 piece434))) (join4 piece750 (join2 piece709 piece709))) 0xffff))) else (if i < 222 then (if i < 221 then (join16 (join8 (join4 (join2 piece706 (join1 piece408 piece408)) piece733) (join4 piece750 (join2 piece711 (join1 piece403 piece544)))) 0xffff) else piece806) else (if i < 223 then piece806 else (join16 (join8 (join4 (join2 piece706 (join1 piece408 piece591)) (join2 piece711 piece688)) (join4 piece732 (join2 piece711 (join1 piece288 piece449)))) 0xffff)))))

def requiredGroup14 (i : Nat) : Nat := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then (join16 (join8 (join4 piece749 (join2 piece709 piece689)) (join4 piece750 (join2 piece696 (join1 piece288 piece447)))) 0xffff) else (join16 (join8 (join4 piece726 (join2 piece711 piece688)) piece781) 0xffff)) else (if i < 227 then (join16 (join8 (join4 piece749 (join2 piece711 piece689)) (join4 piece750 (join2 piece705 piece705))) 0xffff) else piece827)) else (if i < 230 then (if i < 229 then (join16 (join8 piece785 piece788) 0xffff) else (join16 (join8 piece765 piece781) 0xffff)) else (if i < 231 then (join16 (join8 piece765 (join4 piece748 (join2 piece709 piece694))) 0xffff) else (join16 (join8 (join4 (join2 piece687 (join1 piece544 piece408)) piece727) (join4 piece750 (join2 piece711 piece694))) 0xffff)))) else (if i < 236 then (if i < 234 then (if i < 233 then (join16 (join8 piece762 (join4 piece748 (join2 piece709 piece705))) 0xffff) else (join16 (join8 piece765 (join4 piece750 (join2 piece711 (join1 piece288 piece560)))) 0xffff)) else (if i < 235 then (join16 (join8 piece765 (join4 piece750 (join2 piece711 (join1 piece288 piece552)))) 0xffff) else (join16 (join8 piece765 piece781) 0xffff))) else (if i < 238 then (if i < 237 then (join16 (join8 (join4 (join2 (join1 piece402 piece326) (join1 piece375 piece559)) piece724) (join4 piece722 (join2 (join1 piece462 piece345) piece704))) 0x9779) else piece804) else (if i < 239 then piece804 else (join16 (join8 piece776 (join4 piece754 (join2 (join1 piece344 piece573) piece679))) 0x6996)))))

def requiredGroup15 (i : Nat) : Nat := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then (join16 (join8 piece776 piece759) 0x6996) else piece798) else (if i < 243 then piece798 else (join16 (join8 (join4 (join2 piece691 (join1 piece627 piece622)) (join2 (join1 piece345 piece602) (join1 piece582 piece319))) (join4 (join2 piece705 (join1 piece536 piece301)) (join2 piece699 (join1 piece333 piece544)))) 0xbffb))) else (if i < 246 then (if i < 245 then (join16 (join8 piece775 piece758) 0x7997) else piece800) else (if i < 247 then piece800 else (join16 (join8 (join4 (join2 (join1 piece438 piece319) (join1 piece288 piece477)) (join2 (join1 piece428 piece602) piece686)) (join4 (join2 (join1 piece343 piece572) piece683) (join2 (join1 piece575 piece344) piece704))) 0x966f)))) else (if i < 252 then (if i < 250 then (if i < 249 then piece803 else piece803) else (if i < 251 then (join16 (join8 (join4 (join2 piece691 (join1 piece294 piece545)) (join2 (join1 piece525 piece572) (join1 piece583 piece322))) (join4 (join2 piece705 piece684) (join2 (join1 piece608 piece344) piece712))) 0xff6f) else (join16 (join8 (join4 (join2 (join1 piece488 piece319) (join1 piece468 piece545)) (join2 (join1 piece381 piece602) (join1 piece537 piece316))) (join4 (join2 (join1 piece288 piece612) piece683) (join2 piece700 (join1 piece289 piece539)))) 0x977f))) else (if i < 254 then (if i < 253 then (join16 (join8 (join4 (join2 piece687 (join1 piece468 piece618)) piece724) (join4 (join2 (join1 piece288 piece572) piece683) (join2 piece699 piece704))) 0x977f) else (join16 (join8 (join4 (join2 piece687 piece712) (join2 (join1 piece381 piece602) piece686)) (join4 piece722 (join2 (join1 piece605 piece345) piece704))) 0x977f)) else (if i < 255 then (join16 (join8 (join4 piece752 piece724) (join4 piece722 (join2 piece699 piece704))) 0x977f) else (join16 (join8 (join4 piece729 (join2 (join1 piece609 piece345) (join1 piece323 piece453))) (join4 (join2 (join1 piece553 piece344) (join1 piece294 piece551)) (join2 (join1 piece365 piece575) piece679))) 0x699f)))))

def requiredGroup16 (i : Nat) : Nat := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then (join16 (join8 (join4 piece752 (join2 (join1 piece319 piece603) (join1 piece584 piece326))) (join4 piece723 (join2 (join1 piece605 piece520) piece712))) 0xff7f) else (join16 (join8 (join4 piece746 (join2 piece706 (join1 piece590 piece506))) (join4 piece722 (join2 piece681 (join1 piece291 piece546)))) 0xff7f)) else (if i < 259 then (join16 (join8 (join4 piece752 (join2 (join1 piece381 piece579) (join1 piece584 piece326))) (join4 piece723 (join2 (join1 piece605 piece376) piece712))) 0xff7f) else (join16 (join8 (join4 piece726 (join2 (join1 piece593 piece345) (join1 piece507 piece593))) (join4 piece754 (join2 (join1 piece292 piece545) (join1 piece550 piece292)))) 0xff9f))) else (if i < 262 then (if i < 261 then (join16 (join8 (join4 piece728 (join2 (join1 piece572 piece345) (join1 piece326 piece579))) piece771) 0xff9f) else (join16 (join8 (join4 piece728 (join2 piece700 (join1 piece326 piece579))) piece771) 0xff9f)) else (if i < 263 then (join16 (join8 (join4 (join2 piece691 (join1 piece319 piece618)) (join2 piece713 (join1 piece587 piece319))) (join4 (join2 piece705 (join1 piece570 piece519)) (join2 piece699 piece708))) 0xbfff) else (join16 (join8 (join4 piece752 (join2 (join1 piece319 piece602) (join1 piece585 piece321))) (join4 (join2 (join1 piece288 piece536) piece698) (join2 piece699 (join1 piece526 piece555)))) 0xbfff)))) else (if i < 268 then (if i < 266 then (if i < 265 then (join16 (join8 (join4 (join2 piece691 (join1 piece468 piece618)) (join2 piece713 (join1 piece587 piece319))) (join4 (join2 piece705 (join1 piece553 piece427)) (join2 piece699 piece708))) 0xbfff) else (join16 (join8 (join4 (join2 (join1 piece319 piece579) (join1 piece554 piece342)) (join2 piece700 (join1 piece529 piece589))) (join4 (join2 piece699 (join1 piece294 piece544)) (join2 (join1 piece288 piece575) (join1 piece554 piece342)))) 0xfbbf)) else (if i < 267 then (join16 (join8 (join4 (join2 piece706 (join1 piece536 piece319)) (join2 piece691 piece708)) piece774) 0xfbbf) else (join16 (join8 (join4 piece728 (join2 piece691 piece708)) piece774) 0xfbbf))) else (if i < 270 then (if i < 269 then (join16 (join8 (join4 (join2 (join1 piece319 piece579) (join1 piece625 piece465)) piece735) piece757) 0x7997) else (join16 (join8 (join4 piece729 (join2 (join1 piece605 piece345) (join1 piece323 piece453))) (join4 (join2 piece699 (join1 piece294 piece551)) (join2 (join1 piece363 piece575) piece679))) 0x799f)) else (if i < 271 then (join16 (join8 (join4 piece752 (join2 (join1 piece525 piece572) (join1 piece584 piece326))) (join4 piece723 (join2 (join1 piece608 piece344) piece712))) 0xff6f) else (join16 (join8 (join4 piece729 piece736) (join4 piece754 (join2 (join1 piece344 piece575) piece679))) 0x699f)))))

def requiredGroup17 (i : Nat) : Nat := (if i < 276 then (if i < 274 then (if i < 273 then piece799 else piece799) else (if i < 275 then piece801 else piece801)) else (if i < 278 then (if i < 277 then (join16 (join8 (join4 (join2 piece713 (join1 piece618 piece463)) piece735) piece757) 0x799f) else (join16 (join8 (join4 (join2 piece691 (join1 piece627 piece622)) (join2 piece706 (join1 piece587 piece319))) (join4 (join2 piece705 (join1 piece536 piece301)) (join2 piece699 piece708))) 0xbffb)) else (if i < 279 then (join16 (join8 (join4 piece747 (join2 piece708 piece693)) (join4 piece721 (join2 piece682 piece712))) 0xffef) else (join16 (join8 (join4 (join2 piece691 piece707) piece728) piece786) 0xfffb))))

def required (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then requiredGroup0 i else requiredGroup1 i) else (if i < 48 then requiredGroup2 i else requiredGroup3 i)) else (if i < 96 then (if i < 80 then requiredGroup4 i else requiredGroup5 i) else (if i < 112 then requiredGroup6 i else requiredGroup7 i))) else (if i < 192 then (if i < 160 then (if i < 144 then requiredGroup8 i else requiredGroup9 i) else (if i < 176 then requiredGroup10 i else requiredGroup11 i)) else (if i < 224 then (if i < 208 then requiredGroup12 i else requiredGroup13 i) else (if i < 240 then requiredGroup14 i else requiredGroup15 i)))) else (if i < 272 then requiredGroup16 i else requiredGroup17 i))

def initial : Nat := 0x7fff

def next (q a : Nat) : Nat := (nextCode q >>> (6*a)) % 64
def advance (w a : Nat) : Nat := (advanceCode w >>> (9*a)) % 512
def segment (b a : Nat) : Nat := (b >>> (406*a)) % 2^406
def terminal (b : Nat) : Nat := b >>> 6496
def sub (x y : Nat) : Bool := x &&& y == x

def collect (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, i, m => if m = 0 then 0 else
    let tail := collect f k (i+1) (m/2)
    if m%2 = 1 then f i ||| tail else tail

def image (m : Nat) : Nat := collect row 406 0 m

def upperOK (q : Nat) : Bool := sub (image (upper q)) (allowed q) &&
  (terminal (allowed q) == endSet q) &&
  (List.range 16).all fun a => segment (allowed q) a == upper (next q a)

def lowerOK (w : Nat) : Bool := sub (required w) (image (lower w)) &&
  (terminal (required w) == endSet (tag w)) &&
  (List.range 16).all fun a =>
    (tag (advance w a) == next (tag w) a) &&
    (advance w a < 280) && (segment (required w) a == lower (advance w a))

theorem seed : tag 0 = 0 ∧ sub (lower 0) initial = true ∧ sub initial (upper 0) = true := by decide

end A221589Packed

namespace A221589Packed

theorem sub_bit {x y : Nat} (h : sub x y = true) {j : Nat} (hj : x.testBit j = true) :
    y.testBit j = true := by
  have eq : x &&& y = x := by simpa [sub] using h
  have both := congrArg (fun n : Nat => n.testBit j) eq
  simpa [hj] using both

theorem collect_bit (f : Nat → Nat) (n i m z : Nat) :
    (collect f n i m).testBit z = true ↔
      ∃ j, j < n ∧ m.testBit j = true ∧ (f (i+j)).testBit z = true := by
  induction n generalizing i m with
  | zero => simp [collect]
  | succ n ih =>
    by_cases hm : m = 0
    · subst m; simp [collect]
    have splitWitness (j : Nat) (hj : j < n+1) (hb : m.testBit j = true)
        (hf : (f (i+j)).testBit z = true) :
        (m % 2 = 1 ∧ (f i).testBit z = true) ∨
        ∃ t, t < n ∧ (m / 2).testBit t = true ∧ (f (i+1+t)).testBit z = true := by
      cases j with
      | zero => exact Or.inl ⟨Nat.mod_two_eq_one_iff_testBit_zero.mpr hb, by simpa using hf⟩
      | succ t =>
        exact Or.inr ⟨t, by omega, by simpa [Nat.testBit_div_two] using hb,
          by simpa only [Nat.add_right_comm i 1 t, Nat.add_assoc] using hf⟩
    have equiv :
        (∃ j, j < n+1 ∧ m.testBit j = true ∧ (f (i+j)).testBit z = true) ↔
        (m % 2 = 1 ∧ (f i).testBit z = true) ∨
        ∃ t, t < n ∧ (m / 2).testBit t = true ∧ (f (i+1+t)).testBit z = true := by
      constructor
      · intro h
        obtain ⟨j, hj, hb, hf⟩ := h
        exact splitWitness j hj hb hf
      · intro h
        rcases h with ⟨hm, hf⟩ | ⟨t, ht, hb, hf⟩
        · exact ⟨0, by omega, Nat.mod_two_eq_one_iff_testBit_zero.mp hm, by simpa using hf⟩
        · exact ⟨t+1, by omega, by simpa [Nat.testBit_div_two] using hb,
            by simpa only [Nat.add_right_comm i 1 t, Nat.add_assoc] using hf⟩
    rw [equiv]
    by_cases hbit : m % 2 = 1
    · simp [collect, hm, hbit, ih]
    · simp [collect, hm, hbit, ih]

theorem image_bit (m z : Nat) :
    (image m).testBit z = true ↔
      ∃ s : Fin 406, m.testBit s.val = true ∧ (row s.val).testBit z = true := by
  rw [image, collect_bit]
  simp only [Nat.zero_add]
  constructor
  · intro h
    obtain ⟨j, hj, hm, hf⟩ := h
    exact ⟨⟨j,hj⟩, hm, hf⟩
  · intro h
    obtain ⟨s, hm, hf⟩ := h
    exact ⟨s.val, s.isLt, hm, hf⟩

theorem segment_bit (b a : Nat) (t : Fin 406) :
    (segment b a).testBit t.val = b.testBit (406*a+t.val) := by
  simp [segment, t.isLt]

theorem terminal_bit (b z : Nat) : (terminal b).testBit z = b.testBit (6496+z) := by simp [terminal]

def edge (s : Fin 406) (a : Fin 16) (t : Fin 406) : Prop :=
  (row s.val).testBit (406*a.val+t.val) = true

def finish (s : Fin 406) (a : Fin 16) : Prop :=
  (row s.val).testBit (6496+a.val) = true

end A221589Packed

namespace A221589Packed

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem next_eq : ∀ (q : Fin 38) (a : Fin 16), next q.val a.val = (A221589DFA.next q a).val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem end_eq : ∀ (q : Fin 38), endSet q.val = A221589DFA.finalMasks q := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem tagBound : ∀ w : Fin 280, tag w.val < 38 := by decide +kernel

def label (w : Fin 280) : Fin 38 := ⟨tag w.val, tagBound w⟩

theorem upperFacts {q : Fin 38} (h : upperOK q.val = true) (a : Fin 16) :
    sub (image (upper q.val)) (allowed q.val) = true ∧
    terminal (allowed q.val) = endSet q.val ∧
    segment (allowed q.val) a.val = upper (A221589DFA.next q a).val := by
  simp only [upperOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, (h.2 a.val a.isLt).trans (congrArg upper (next_eq q a))⟩

theorem lowerFacts {w : Fin 280} (h : lowerOK w.val = true) (a : Fin 16) :
    sub (required w.val) (image (lower w.val)) = true ∧
    terminal (required w.val) = endSet (tag w.val) ∧
    tag (advance w.val a.val) = (A221589DFA.next (label w) a).val ∧
    advance w.val a.val < 280 ∧ segment (required w.val) a.val = lower (advance w.val a.val) := by
  simp only [lowerOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have m := h.2 a.val a.isLt
  exact ⟨h.1.1, h.1.2, m.1.1.trans (next_eq (label w) a), m.1.2, m.2⟩

theorem fromChecks
    (upperChecks : ∀ q : Fin 38, upperOK q.val = true)
    (lowerChecks : ∀ w : Fin 280, lowerOK w.val = true)
    (xs : List (Fin 16)) (z : Fin 16) :
    (∃ s : Fin 406, initial.testBit s.val = true ∧
      A221589Intervals.reaches edge finish s xs z) ↔
    A221589Intervals.accepts A221589DFA.next (fun q a => A221589DFA.acceptsFinal q a = true)
      0 xs z := by
  let adv (w : Fin 280) (a : Fin 16) : Fin 280 :=
    ⟨advance w.val a.val, (lowerFacts (lowerChecks w) a).2.2.2.1⟩
  apply A221589Intervals.interval_certificate edge finish A221589DFA.next
    (fun q a => A221589DFA.acceptsFinal q a = true) (fun s => initial.testBit s.val = true)
    0 (0 : Fin 280) label adv
    (fun q s => (upper q.val).testBit s.val = true)
    (fun w s => (lower w.val).testBit s.val = true)
  · exact Fin.ext seed.1
  · intro s h; exact sub_bit seed.2.2 h
  · intro s h; exact sub_bit seed.2.1 h
  · intro q s a t hs hedge
    have h := upperFacts (upperChecks q) a
    rw [← h.2.2, segment_bit]
    exact sub_bit h.1 ((image_bit _ _).mpr ⟨s,hs,hedge⟩)
  · intro q s a hs hend
    have h := upperFacts (upperChecks q) a
    change (A221589DFA.finalMasks q).testBit a.val = true
    rw [← end_eq, ← h.2.1, terminal_bit]
    exact sub_bit h.1 ((image_bit _ _).mpr ⟨s,hs,hend⟩)
  · intro w a
    exact Fin.ext (lowerFacts (lowerChecks w) a).2.2.1
  · intro w a t ht
    have h := lowerFacts (lowerChecks w) a
    change (lower (advance w.val a.val)).testBit t.val = true at ht
    rw [← h.2.2.2.2, segment_bit] at ht
    exact (image_bit _ _).mp (sub_bit h.1 ht)
  · intro w a ha
    have h := lowerFacts (lowerChecks w) a
    change (A221589DFA.finalMasks (label w)).testBit a.val = true at ha
    rw [← end_eq] at ha
    change (endSet (tag w.val)).testBit a.val = true at ha
    rw [← h.2.1, terminal_bit] at ha
    exact (image_bit _ _).mp (sub_bit h.1 ha)

end A221589Packed

namespace A221589Packed

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upperChecks : ∀ q : Fin 38, upperOK q.val = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lowerChecks : ∀ w : Fin 280, lowerOK w.val = true := by decide +kernel

end A221589Packed

namespace A221589Packed

theorem language (xs : List (Fin 16)) (z : Fin 16) :
    (∃ s : Fin 406, initial.testBit s.val = true ∧
      A221589Intervals.reaches edge finish s xs z) ↔
    A221589Intervals.accepts A221589DFA.next (fun q a => A221589DFA.acceptsFinal q a = true)
      0 xs z :=
  fromChecks upperChecks lowerChecks xs z

end A221589Packed

namespace A221589Nfa

def representatives (k : Nat) : Nat := (0xe4a494908464545044402414100400 >>> (8*k)) % 256

def classData (k : Nat) : Nat := (0xeee69ce4ab964a3c63a69696a6eed69c6ae3c9aa634496e9e8de4a92963c4c39eae9e4ab3caa6c3541a6ac3c5a6c3511e69aa6a4e3c9629ea44a926343469a439611e4a96c3c962988926c3e441424e469a7dd1e4eb4a926eecab69eba496d944a6e4c349a43621be7dae695caba4e3c9629ea4b1d08d1eb4a92635bae45c3eab4692eba4c53962719a4eed8d1ddb4ae9269e4abe96e4bac4e3c96294d71d808d174a9263e4c3eab49eba4c53962d1d718ec9ea4bd8d17eb4a926c35eba4c53962d7180edcba9876543210 >>> (4*k)) % 16

def degreeData (k : Nat) : Nat := (0x5585919595a99494959a858584859899051924242561614149491646a650526a5256526466565852562616121818194149a5a958585950555151252519656559250561656464656a585941454558595a25550101091818191a818998999a51592220222812121680829496848489868888889092949996a8021606080820222a28286266282829686924242640404542a4a66065626466151444a4505954040514151469656465101114191515141a15455169545a5455545955555455a54945515159414155554945616169656aa90906595610121012292a18292640425456444449464848484aa0a2a9aaa8a860656062646966686a454040425954564444494648484a5055505268696a58585aa9a6010404050951655454555915101111101511111818191a21212124242a25290101151504040a050960656161686a6968696a2121242a25298181959584848a858990959191a8aaa998999aa1a1a4aaa5a90216020808080a526658585a2025202220252228282a8085808294999688888aa0a5a2a8aa005014050000645500190014055069 >>> (8*k)) % 256

def permutationData (k : Nat) : Nat := (0x394e72781e4e939c368772b4398db1781e4e636c1e4e939c278793e42d8de19c364b72781b8793d8368772b439c9b1b4394e72781e8dd29c36c6b1b4398db1781e4e636c1e4e939c278763b42d8db16c1e4e636c1ec9d2d827c6d2e42dc9e1d8274b63781bc6d2d827c6d2e439c9e1e42d4e726c1ec9d2d836c6e1e42dc9e1d8364b72781b4b939c368772b4398db1781b4b636c1bc6d2d827c6d2e42dc9e1d8364b72781bc6d2d836c6e1e439c9e1e4394e72781ec9d2d836c6e1e439c9e1e4394e72781e4e939c368772b4398db1781e4e636c1ec9d2d827c6d2e42dc9e1d8364b72781bc6d2d836c6e1e439c9e1e4394e72781ec9d2d836c6e1e439c9e1e4 >>> (8*k)) % 256

def inverseData (k : Nat) : Nat := (0x934e8d9c4b4e397887368db49372b19c4b4e2d6c4b4e3978273639e46372e178871e8d9c1b3639d887368db493d2b1b4934e8d9c4b72c97887c6b1b49372b19c4b4e2d6c4b4e397827362db46372b16c4b4e2d6c4bd2c9d827c6c9e463d2e1d8271e2d9c1bc6c9d827c6c9e493d2e1e4634e8d6c4bd2c9d887c6e1e463d2e1d8871e8d9c1b1e397887368db49372b19c1b1e2d6c1bc6c9d827c6c9e463d2e1d8871e8d9c1bc6c9d887c6e1e493d2e1e4934e8d9c4bd2c9d887c6e1e493d2e1e4934e8d9c4b4e397887368db49372b19c4b4e2d6c4bd2c9d827c6c9e463d2e1d8871e8d9c1bc6c9d887c6e1e493d2e1e4934e8d9c4bd2c9d887c6e1e493d2e1e4 >>> (8*k)) % 256

def initData (k : Nat) : Nat := (0x88817dd1d7d1dd7269935cc4abe4aeb29694bae3c5c4eab29964bea4eba3cc553cc6299a4bea4eb71dd8088d17dd1d7b4ae9269c35ce4abb4ea9296e4bac3c55c3cab4e6929ae4bba4ec53c9629ea4b7d1dd71d8808dd17be4aeb4a9926cc355cc3abe4aeb46992bae4c5c3eab49692bea4eba4cc5399627dd1d7d1dd718880 >>> (4*k)) % 16

def downData (k : Nat) : Nat := (if k < 7 then (if k < 3 then (if k < 1 then 0x500000005000000051515151a0000000500000005000000051515151a0000000500000005000000051515151a5454545954545459545454596969696e0000000500000005000000051515151a0000000500000005000000051515151a0000000500000005000000051515151a5454545954545459545454596969696e0000000500000005000000051515151a0000000500000005000000051515151a0000000500000005000000051515151a5454545954545459545454596969696e5050505550505055505050556565656a5050505550505055505050556565656a5050505550505055505050556565656aa4a4a4a9a4a4a4a9a4a4a4a9b9b9b9be else (if k < 2 then 0x40100000401040408051111151200000401000004010404080511111512040408050404080508080c0915151916505054515050545154545855616165620000040100000401040408051111151200000401000004010404080511111512040408050404080508080c0915151916505054515050545154545855616165620000040100000401040408051111151200000401000004010404080511111512040408050404080508080c0915151916505054515050545154545855616165625050545150505451545458556161656250505451505054515454585561616562545458555454585558585c5965656966a0a0a4a1a0a0a4a1a4a4a8a5b1b1b5b2 else 0x500000005101010150505050a0000000500000005101010150505050a1010101510101015202020251515151a4444444944444449545454594949494e0000000500000005101010150505050a0000000500000005101010150505050a1010101510101015202020251515151a4444444944444449545454594949494e1010101510101015202020251515151a1010101510101015202020251515151a2020202520202025303030352525252a5454545954545459646464695959595e4040404540404045505050554545454a4040404540404045505050554545454a5050505550505055606060655555555a8484848984848489949494998989898e)) else (if k < 5 then (if k < 4 then 0x40100000401141418150101050200000401000004011414181501010502141418151414181528282c2915151916404044414040444154545855414145420000040100000401141418150101050200000401000004011414181501010502141418151414181528282c2915151916404044414040444154545855414145421010141110101411242428251111151210101411101014112424282511111512242428252424282538383c3925252926505054515050545164646865515155524040444140404441545458554141454240404441404044415454585541414542545458555454585568686c695555595680808481808084819494989581818582 else 0x40110101411040408050101050210101411202024211414181511111512040408051414181508080c0905050906404044415050545144444845414145421010141120202421141418151111151220202421303034312424282521212522141418152424282518181c1915151916505054516060646154545855515155520000040110101411040408050101050210101411202024211414181511111512040408051414181508080c0905050906404044415050545144444845414145424040444150505451444448454141454250505451606064615454585551515552444448455454585548484c494545494680808481909094918484888581818582) else (if k < 6 then 0x500000005000000051515151a0000000500000005000000051515151a4040404540404045404040455555555a1414141914141419141414192929292e0000000500000005000000051515151a0000000500000005000000051515151a4040404540404045404040455555555a1414141914141419141414192929292e4040404540404045404040455555555a4040404540404045404040455555555a8080808580808085808080859595959a5454545954545459545454596969696e1010101510101015101010152525252a1010101510101015101010152525252a5050505550505055505050556565656a2424242924242429242424293939393e else 0x40100000401040408051111151200000401000004010404080511111512444448454444484548484c4955555956101014111010141114141815212125220000040100000401040408051111151200000401000004010404080511111512444448454444484548484c4955555956101014111010141114141815212125224040444140404441444448455151555240404441404044414444484551515552848488858484888588888c8995959996505054515050545154545855616165621010141110101411141418152121252210101411101014111414181521212522545458555454585558585c596565696620202421202024212424282531313532))) else (if k < 11 then (if k < 9 then (if k < 8 then 0x500000005101010150505050a0000000500000005101010150505050a5050505550505055606060655555555a0404040904040409141414190909090e0000000500000005101010150505050a0000000500000005101010150505050a5050505550505055606060655555555a0404040904040409141414190909090e5050505550505055606060655555555a5050505550505055606060655555555aa0a0a0a5a0a0a0a5b0b0b0b5a5a5a5aa5454545954545459646464695959595e0000000500000005101010150505050a0000000500000005101010150505050a5050505550505055606060655555555a0404040904040409141414190909090e else 0x40100000401141418150101050200000401000004011414181501010502545458555454585568686c6955555956000004010000040114141815010105020000040100000401141418150101050200000401000004011414181501010502545458555454585568686c6955555956000004010000040114141815010105025050545150505451646468655151555250505451505054516464686551515552a4a4a8a5a4a4a8a5b8b8bcb9a5a5a9a6505054515050545164646865515155520000040100000401141418150101050200000401000004011414181501010502545458555454585568686c695555595600000401000004011414181501010502) else (if k < 10 then 0x40110101411040408050101050210101411202024211414181511111512444448455454585548484c4945454946000004011010141104040805010105021010141120202421141418151111151220202421303034312424282521212522545458556464686558585c5955555956101014112020242114141815111115124040444150505451444448454141454250505451606064615454585551515552848488859494989588888c8985858986404044415050545144444845414145420000040110101411040408050101050210101411202024211414181511111512444448455454585548484c494545494600000401101014110404080501010502 else 0x40100000401040408051111151240404441404044414444484551515552040408050404080508080c0915151916101014111010141114141815212125224040444140404441444448455151555280808481808084818484888591919592444448454444484548484c4955555956505054515050545154545855616165620000040100000401040408051111151240404441404044414444484551515552040408050404080508080c0915151916101014111010141114141815212125221010141110101411141418152121252250505451505054515454585561616562141418151414181518181c192525292620202421202024212424282531313532)) else (if k < 13 then (if k < 12 then 0x500000005101010150505050a4040404540404045505050554545454a1010101510101015202020251515151a0404040904040409141414190909090e4040404540404045505050554545454a8080808580808085909090958585858a5050505550505055606060655555555a4444444944444449545454594949494e1010101510101015202020251515151a5050505550505055606060655555555a2020202520202025303030352525252a1414141914141419242424291919191e0000000500000005101010150505050a4040404540404045505050554545454a1010101510101015202020251515151a0404040904040409141414190909090e else 0x40100000401141418150101050240404441404044415454585541414542141418151414181528282c2915151916000004010000040114141815010105024040444140404441545458554141454280808481808084819494989581818582545458555454585568686c6955555956404044414040444154545855414145421010141110101411242428251111151250505451505054516464686551515552242428252424282538383c3925252926101014111010141124242825111115120000040100000401141418150101050240404441404044415454585541414542141418151414181528282c291515191600000401000004011414181501010502) else (if k < 14 then 0x40110101411040408050101050250505451606064615454585551515552040408051414181508080c09050509060000040110101411040408050101050250505451606064615454585551515552a0a0a4a1b0b0b4b1a4a4a8a5a1a1a5a2545458556464686558585c5955555956505054516060646154545855515155520000040110101411040408050101050250505451606064615454585551515552040408051414181508080c0905050906000004011010141104040805010105020000040110101411040408050101050250505451606064615454585551515552040408051414181508080c090505090600000401101014110404080501010502 else 0x8080848190909491848488858181858250505451606064615454585551515552444448455454585548484c4945454946404044415050545144444845414145425050545160606461545458555151555220202421303034312424282521212522141418152424282518181c1915151916101014112020242114141815111115124040444150505451444448454141454210101411202024211414181511111512040408051414181508080c0905050906000004011010141104040805010105024040444150505451444448454141454210101411202024211414181511111512040408051414181508080c090505090600000401101014110404080501010502))))

def nextData (k : Nat) : Nat := (if k < 7 then (if k < 3 then (if k < 1 then 0x20102b0081c1a2c008340e2c148a85428010181231018141832020281633170bc602d010240c310202c1433018300a32170c05e2d1108c4621128984e241289c4c240f880401e0280c1832030081231050101633178b8602d038041a2c04000102b068040e2c150a45428058101433048080c310600c0a32180b85e2d130944e24118884621138944c241007c401e0283006320502c0833030240431178c05c2d058280833060140632048180431180bc5c2d03834022c0681c022c04020002b150a852281309c4a24138984a241188c4421100803e1e0c06432170d8703a1a0d874381a0a8582c140e06c3a1a0c86032170e86c381a0b0542c140e074361a0e870361a0c86430170b0582a140904c26110984826110984c241108040200f else (if k < 2 then 0x20fc7e0081cfe7f3e1f4507b148a8f42801019088401814c4624120c5a81170bd002d3a1d4e6723c1e4ee760f8803c66381c4de6e1108cd86b12898da51349a8d0670f880cc1e0280cc46203009088441a085a81178b9002d03804fe7f04000fc7e3e9f0507b150a4f4283c9e0ee763a9d0e6721007c3c66389c0de6e13094da5111888d86b351a4d0671007ccc1e02830c6620502cca6430184be5e178c0ba2d05828ca6406014c66230980be5e180bcba2d2d970b4592e16cb4592c160ae562a954a8531309ca45113898a451281409e4e100809a1e0c06494490d870984b239208c450a85888140e06c984b0c86094492411c8c450b05488142110c82402190882401f8fc7c3d1e0f0763a0904c72380984872381b8dc6c3508040680f else 0x20102b0081c1a2c3e1f588c3148a854280101812310181418324120d8cc5170bc602d3a1d580bf3c1e584c10f8817cbd381c5786e1108c4621128984e24349a976ba0f880401e0280c183203008123141a098cc5178b8602d038041a2c04000102b3e9f188c3150a454283c9e184c13a9d180bf1007d7cbd389c1786e130944e24118884621351a576ba1007c401e4d2656eb64ea7972b85a2d566b2582c55eae4f27572b84ca696eb65aad166b258ac15eae0904d5aac098495aac0804156aa54aa550365329d4aa453a994aa451a8d44a146231409f4d26532984ea79389b4b25d2a9449a4924914f275389b4ca6932984ba592a944924d249147a411c8d4823d1c8d46231168a44a2510870904c26110984826111b8dd0c8508040200f)) else (if k < 5 then (if k < 4 then 0x20fc7e0081cfe7f148a8507a3e1f4f62801019088401814c462170bc5a804120d022d1108cd66c12898a26d0f8803c66349a8ce683a1d4e4733c1e4ec77381c4dc6f0f880cc1e0280cc462030090884178b85a8041a09022d03804fe7f04000fc7e150a4507a3e9f0f62813094a26d11888d66c1007c3c66351a4ce683c9e0ec773a9d0e473389c0dc6f1007ccc1e4d2659ed04ea79a2d249a4922d74b25dacae4f275a2d24ca699ed04924d22d74ba59acae0904c7039098487039080401e341b8dc6a3647a41aad44823daad444a250ed346231949f4d265a0cf4ea79a4d1582c55cce5a2d59a914f275a4d14ca69a0cf58ac15cce5aad19a915329d98cb53a9998cb462313eca51a8d92c80904c723809848723854aa46cc708040680f else 0x20fc7e3e310f67b3e1f4507b3e1f4f6283a300e4720faf8cc667ebccdcfe7ebcdfc6e3a1d4e6727ebadd2fe0f8803c667ebb1d26e3a1d4e4737ebadfce97ebb0dce90f880cc1e4d2dda0d05a2cd9acd4b3f15ce54b3f1caae092b47239082ac68341bbec6cd81bbedb03647be9a8e46d3e5b2df462813ee36f3e1b8e147be9c8d46d3e5bed96f3e1c2dc46281c69f02830c66241b19ec8130184be5e41bddec2d3cb09da76102f89a66743d5cef4763cdd46e2d970b459783c9def12c160ae56783c1de533cbb9da77763add4e9743a1cee6100809a1e4d265a0cf4b255cad64b25d5cd65a2d59a9147a39c8d54622dc6ca6f389c2db6d381be8747a41a8d56f375b8db462313eca6d369b2870904c72381ba19b0351b8dc6c3508040680f) else (if k < 6 then 0x20102b0081c1a2c008340e2c148a85428010181231018141832020281633170bc602d3a1d580bf3c1e584c185c317d0a381c5786e1108c4621128984e241289c4c240f880401e0280c1832030081231050101633178b8602d038041a2c04000102b068040e2c150a454283c9e184c13a9d180bf8642d7d0a389c1786e130944e24118884621138944c241007c401e4d2656eb64ea7972b8844260f06582c55eae4f27572b84ca696eb684c220f0658ac15eae0904d5aac098495aac82c15570454aa550365329d4aa453a994aa481c0e050146231409f4d26532984ea79389b4ea713c9b49a4924914f275389b4ca6932984e2753c9b4924d249147a411c8d4823d1c8d8040116ff44a2510870904c26110984826110984c241108040200f else 0x20fc7e0081cfe7f3e1f4507b148a8f42801019088401814c4624120c5a81170bd002d1108cd66c12898a26d0f8803c66884461e683a1d4e4733c1e4ec777ebb0dce90f880cc1e0280cc46203009088441a085a81178b9002d03804fe7f04000fc7e3e9f0507b150a4f42813094a26d11888d66c1007c3c6688c421e683c9e0ec773a9d0e473763f4dce91007ccc1e4d2659ed04ea79a2d25a2d522cd582c59cae4f275a2d24ca699ed05aad122cd58ac19cae0904c7039098487039080401e3454aa58e3647a41aad44823daad46d3690ed946231949f4d265a0cf4ea79a4d14b25d5cd649a49ae914f275a4d14ca69a0cf4ba595cd64924dae915329d98cb53a9998cb462313eca8743a1ac80904c72380984872381b8dc6c3508040680f))) else (if k < 11 then (if k < 9 then (if k < 8 then 0x20102b0081c1a2c3e1f588c3148a854280101812310181418324120d8cc5170bc602d1108e69331289a31350f8817cbd8844664683a1d4eb303c1e5dd317ebb1d72f0f880401e0280c183203008123141a098cc5178b8602d038041a2c04000102b3e9f188c3150a454281309631351188a69331007d7cbd88c4264683c9e1dd313a9d0eb30763f5d72f1007c401e0c066592b0d8725d2d94caa512792c9a48460e06e5d2d0c862592b954a651279349648460904d5aac098495aac0804156aa54aa550362110e47222190a472290c86411f1f8fe3c3e02830191c0502c1d1d41bdd8d1b8d466325f058281d1d06014191c7ba0d8d1b8cc6a325f1309e31171389a3117100817d168ac56284f2d970b9132e16cb913783c1e5122c160b057 else 0x20fc7e0081cfe7f148a8507a3e1f4f62801019088401814c462170bc5a804120d022d1108cd66c12898a26d0f8803c66349a8ce680102509420202cc943170c05b419fd027d3d0280cc462030090884178b85a8041a09022d03804fe7f04000fc7e150a4507a3e9f0f62813094a26d11888d66c1007c3c66351a4ce6805810c943048090942180b85b41a04fe7d3d0c064924a0d870964c0a8582844239208a460e06c964c0c860924a0b05428442411c8a460904c7039098487039080401e341b8dc6a360e074973c0e870973c0b058293b9d4ea733802830c4630502cc865178c05a5d30184bc5f05828c86506014c463180bc5a5d30980bc5f1309ca25213898a252100803c4d281409c4f03834ff370681cff37150a851362c160ac57) else (if k < 10 then 0x20fc7e3e310f67b3e1f4507b3e1f4f6283a300e4720faf8cc667ebccdcfe7ebcdfc6e1108cd66c34aeccf550f8803c66349a8ce68010250942413190354413dc5b549fd027d3d4d2dda0d05a2cd9acd4b3f15ce54b3f1caae092b47239082ac68341bbec6cd81bbedb03653295995351a899352462813ee3a8d429f4e4f2e5a54b5aacd9b494bbf15d4aa453699464d2659ed04b255ace55a2d522cd4b25dacae47a39aae44622d94e36d3810edf6f389b6e10904c70391ba186ad8080401e341b8dc6a364f271a34b4ba55ad4a5aad52349a45228f4602830c46341b1902f641bdc5af630184bc5f3cb08eced102f8cc4d763ccdcea743d5e8e71309ca252352eccf45100803c4d281409c4f03834ff373eb10f7443e9f451442c160ac57 else 0x20fc7e0081cfe7f3e1f4507b148a8f4283a300e47285afab55a7ebccdcfe382f2ce6e3a1d4e6723c1e4ee760f8803c66381c4de6e3a1d4e4733c1e4ec777ebb0dce90f880cc1e4d2dda0d08441ecd664b3f15ce5582becaae092b4723982aaec9641bbec6cd854aa2c63647be9a8e4afd7ab95d462813ee3b1586c0e147be9c8d4afd7abb5c6f3e1c2dc46281c69f02830c6620502cca6430184be5e178c0ba2d3cb09da76862fab75a743d5cef438af2b26e2d970b4592e16cb4592c160ae562a954a8533cbb9da77771e5da77743a1cee6100809a1e4d265a0cf4ea79a4d14b25d5cd649a49ae9147a39c8d58022eb1576f389c2db44a22ac8747a41a8d54823da8d5462313eca44a25a6870904c72380984872381b8dc6c3508040680f)) else (if k < 13 then (if k < 12 then 0x20102b0081c1a2c3e1f588c3148a854283a300eabf85afa190a7ebcdd77b382f0e26e3a1d580bf3c1e584c10f8817cbd381c5786e3a1d4eb303c1e5dd317ebb1d72f0f880401e4d2dd32b68441e13064b3f12b7a582bd62ae092b426ac82aae0b041bbed0d7954aa1523647be91d73afd7af177462811776b1586dee147be9216eafd7abf756f3e1bb7446281189f4d2656eb64ea7972b85a2d566b2582c55eae47a39f5738022ee5716d381f370b15bec2e10904d5aac098495aac0804156aa54aa5503647a41f56e4823df56e6d369f36d46231409f02830191c0502c1d1d41bdd8d1b8d466325f3cb09dd6a862fa196c763cdd76bb4da2d2e73cbb9856a771e5856a100817d16b4da6d0e72d970b9132e16cb913783c1e5122c160b057 else 0x20fc7e0081cfe7f148a8507a3e1f4f6283a300e47285afab55a382f0dd677ebcdfc6e1108cd66c12898a26d0f8803c66349a8ce680102509420202cc943170c05b419fd027d3d4d2dda0d08441ecd66582bd5d654b3f1caae092b4723982aaec96454aa06d631bbedb03653295995381c0b017f462813ee3a8d429f4e4f2e5a54b84c1ecd7e58abd5d7da453699464d2659ed04ea79a2d249a4922d74b25dacae47a39aae48022eaf5844a210f566f389b6e10904c7039098487039080401e341b8dc6a364f271a34b4e279a34b49249237ca45228f4602830c4630502cc865178c05a5d30184bc5f3cb08eced862fab55b38af0dd59743d5e8e71309ca25213898a252100803c4d281409c4f03834ff370681cff37150a851362c160ac57) else (if k < 14 then 0x20fc7e3e310f67b3e1f4507b3e1f4f628114d0d86c0faf8cc6634e0cd15534e0eaa683a1d4e6727ebadd2fe0f8803c667ebb1d26e010250942413190354413dc5b549fd027d3d0c4b0944a94ca3178b23e248d9423e272846092b47239082ac68341bbec6cd81bbedb0362148c839390c8325911fc787d90c7e3b1b8c0e4b8993c954a3178a246248d889d61f0d3802830c66241b19ec8130184be5e41bddec2d13460a46d102f89a66286089f813560e8a682d970b459783c9def12c160ae56783c1de5305838cb437bb19ed5430984bf85a0503093d02830c46341b1902f641bdc5af630184bc5f13460da52102f8cc4d3560cd1452860b024f3cbb8eeed763add2ea100803c4d743a1cce703834ff373eb10f7443e9f451442c160ac57 else 0x55c16c9647da19b0d87d8dc6cd87d8ddb036af5e2bb5d5022dc6e37c389c3957c38b2ae1af57eb95d7c375b995502313ee37c379b8e183c26cd7e7e255cb4a7e25d5d4aa6d22994645dcab158703e5bedf713e1c395713e32ae1092b47239082ac68341bbec6cd81bbedb03647be9a8e46d3e5b2df462813ee36f3e1b8e14f2e5a54b5aacd9b494bbf15d4aa453699465f432b75a79badd4fe7aba1cef479bb1d46e3cb09da76102f89a66743d5cef4763cdd46e2d970b459783c9def12c160ae56783c1de5305838cb437bb19ed5430984bf85a0503093d5f432b55b79badfcea79bb0dcea7aba1e8e73cb08eced102f8cc4d763ccdcea743d5e8e73cbb8eeed763add2ea100803c4d743a1cce703834ff373eb10f7443e9f451442c160ac57))))

end A221589Nfa

namespace A221589Nfa

def digit (r j : Nat) : Nat := (r >>> (2*j)) % 4

def rowClass (s : Nat) : Nat := classData s
def reprCode (k : Nat) : Nat := representatives k
def rowCode (s : Nat) : Nat := reprCode (rowClass s)
def incCode (s : Nat) : Nat := degreeData s
def pairDown (k u : Nat) : Nat := (downData k >>> (8*u)) % 256
def pairNext (k u : Nat) : Nat := (nextData k >>> (9*u)) % 512
def initialOf (u : Nat) : Nat := initData u
def rename (u c : Nat) : Nat := digit (permutationData u) c
def unrename (u c : Nat) : Nat := digit (inverseData u) c

def bit1 (a : Nat) : Nat := if a = 1 then 1 else 0
def terminal (d : Nat) : Nat :=
  bit1 (digit d 0) + 2*bit1 (digit d 1) + 4*bit1 (digit d 2) + 8*bit1 (digit d 3)
def label (d w : Nat) : Nat :=
  bit1 (digit d 0 + digit w 0) + 2*bit1 (digit d 1 + digit w 1) +
  4*bit1 (digit d 2 + digit w 2) + 8*bit1 (digit d 3 + digit w 3)
def enter (s u : Nat) : Nat := pairNext (rowClass s) u
def speak (s u : Nat) : Nat := label (incCode s) (pairDown (rowClass s) u)

def eqn (a b : Nat) : Nat := if a = b then 1 else 0
def horizontal (u j : Nat) : Nat :=
  (if 0 < j then eqn (digit u (j-1)) (digit u j) else 0) +
  (if j < 3 then eqn (digit u (j+1)) (digit u j) else 0)
def vertical (r u j : Nat) : Nat :=
  (if 0 < j then eqn (digit u (j-1)) (digit r j) else 0) +
  eqn (digit u j) (digit r j) +
  (if j < 3 then eqn (digit u (j+1)) (digit r j) else 0)

def allBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem allBelow_spec {n : Nat} {p : Nat → Bool} (h : allBelow n p = true)
    {i : Nat} (hi : i < n) : p i = true :=
  (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

def pairCheck (k u : Nat) : Bool := Id.run do
  let s := pairNext k u
  let r := reprCode k
  return s < 406 && allBelow 4 (fun j =>
    digit (rowCode s) j == rename u (digit u j) &&
    digit (incCode s) j == min 2 (horizontal u j + vertical u r j) &&
    digit (pairDown k u) j == vertical r u j)

def firstCheck (u : Nat) : Bool := Id.run do
  let s := initialOf u
  return s < 406 && allBelow 4 (fun j =>
    digit (rowCode s) j == rename u (digit u j) &&
    digit (incCode s) j == min 2 (horizontal u j) &&
    unrename u (rename u j) == j && rename u (unrename u j) == j)

def keyOf (s : Nat) : Nat := rowCode s + 256 * incCode s

end A221589Nfa

namespace A221589Nfa

def expected (s : Nat) : Nat := A221589Packed.row s % (1 <<< 6496)
def packPos (s u : Nat) : Nat := 406 * speak s u + enter s u
def built (s : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => (1 <<< packPos s u) ||| built s us

def rowCheck (s : Nat) : Bool :=
  built s (List.range 256) == expected s

def metaCheck (s : Nat) : Bool :=
  rowClass s < 15 && incCode s < 256 && rowCode s < 256 &&
  (A221589Packed.row s >>> 6496 == (1 <<< terminal (incCode s))) &&
  (A221589Packed.initial.testBit s == (initialOf (rowCode s) == s))

def distinctCheck (s : Nat) : Bool :=
  allBelow s (fun t => keyOf s != keyOf t)

def startsCovered (u : Nat) : Bool := A221589Packed.initial.testBit (initialOf u)

theorem built_spec (s : Nat) (us : List Nat) (p : Nat) :
    (built s us).testBit p = true ↔ ∃ u ∈ us, packPos s u = p := by
  induction us with
  | nil => simp [built]
  | cons u us ih =>
    simp [built, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih]

end A221589Nfa

namespace A221589Nfa

theorem check_info {s : Nat} (h : metaCheck s = true) :
    rowClass s < 15 ∧ incCode s < 256 ∧ rowCode s < 256 ∧
    (A221589Packed.row s >>> 6496) = (1 <<< terminal (incCode s)) ∧
    (A221589Packed.initial.testBit s = true ↔ initialOf (rowCode s) = s) := by
  simp only [metaCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h, initial⟩ := h
  obtain ⟨h, terminalEq⟩ := h
  obtain ⟨⟨c, d⟩, r⟩ := h
  refine ⟨c, d, r, terminalEq, ?_⟩
  rw [initial, beq_iff_eq]

theorem pair_info {k u : Nat} (h : pairCheck k u = true) :
    pairNext k u < 406 ∧ ∀ j < 4,
      digit (rowCode (pairNext k u)) j = rename u (digit u j) ∧
      digit (incCode (pairNext k u)) j = min 2 (horizontal u j + vertical u (reprCode k) j) ∧
      digit (pairDown k u) j = vertical (reprCode k) u j := by
  simp only [pairCheck, Id.run, pure, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have p := allBelow_spec h.2 hj
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using p

theorem first_info {u : Nat} (h : firstCheck u = true) :
    initialOf u < 406 ∧ ∀ j < 4,
      digit (rowCode (initialOf u)) j = rename u (digit u j) ∧
      digit (incCode (initialOf u)) j = min 2 (horizontal u j) ∧
      unrename u (rename u j) = j ∧ rename u (unrename u j) = j := by
  simp only [firstCheck, Id.run, pure, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have p := allBelow_spec h.2 hj
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using p

theorem initial_iff {s : Nat} (hs : metaCheck s = true)
    (starts : ∀ u < 256, startsCovered u = true) :
    A221589Packed.initial.testBit s = true ↔ ∃ u < 256, initialOf u = s := by
  obtain ⟨_, _, hr, _, H⟩ := check_info hs
  constructor
  · exact fun h => ⟨rowCode s, hr, H.mp h⟩
  · rintro ⟨u, hu, rfl⟩
    exact starts u hu

theorem edges_iff {s m t : Nat} (hm : m < 16) (ht : t < 406)
    (hs : metaCheck s = true) (hr : rowCheck s = true)
    (pairs : ∀ k < 15, ∀ u < 256, pairCheck k u = true) :
    (A221589Packed.row s).testBit (406*m+t) = true ↔
      ∃ u < 256, speak s u = m ∧ enter s u = t := by
  have hc := (check_info hs).1
  have eqRows : built s (List.range 256) = expected s := beq_iff_eq.mp hr
  have small : 406*m+t < 6496 := by omega
  have e : (expected s).testBit (406*m+t) = (A221589Packed.row s).testBit (406*m+t) := by
    simp [expected, Nat.shiftLeft_eq, Nat.testBit_mod_two_pow, small]
  rw [← e, ← eqRows]
  simp only [built_spec, List.mem_range]
  constructor
  · rintro ⟨u, hu, p⟩
    have bound := (pair_info (pairs _ hc u hu)).1
    change enter s u < 406 at bound
    unfold packPos at p
    exact ⟨u, hu, by omega, by omega⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨u, hu, by simp [packPos, h1, h2]⟩

theorem end_iff {s z : Nat} (hs : metaCheck s = true) :
    (A221589Packed.row s).testBit (6496+z) = true ↔ z = terminal (incCode s) := by
  have h := (check_info hs).2.2.2.1
  rw [← Nat.testBit_shiftRight, h]
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

theorem key_injective {s t : Nat} (hs : s < 406) (ht : t < 406)
    (checks : ∀ x < 406, distinctCheck x = true) (h : keyOf s = keyOf t) : s = t := by
  by_cases hst : s < t
  · have ne := allBelow_spec (show allBelow t _ = true from checks t ht) hst
    simp [h] at ne
  · by_cases hts : t < s
    · have ne := allBelow_spec (show allBelow s _ = true from checks s hs) hts
      simp [h] at ne
    · omega

end A221589Nfa

namespace A221589Nfa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem firsts : allBelow 256 firstCheck = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem starts : allBelow 256 startsCovered = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem digitRebuild : allBelow 256 (fun n => n == digit n 0 + 4*digit n 1 + 16*digit n 2 + 64*digit n 3) = true := by decide

end A221589Nfa

namespace A221589Nfa

def decodeRow (r : Nat) (j : Fin 4) : Fin 4 :=
  ⟨digit r j.val, Nat.mod_lt _ (by decide)⟩

def packRow (r : Fin 4 → Fin 4) : Fin 256 :=
  ⟨(r 0).val + 4*(r 1).val + 16*(r 2).val + 64*(r 3).val,
    by have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt; omega⟩

theorem decode_pack (r : Fin 4 → Fin 4) : decodeRow (packRow r).val = r := by
  funext j
  apply Fin.ext
  have := (r 0).isLt
  have := (r 1).isLt
  have := (r 2).isLt
  have := (r 3).isLt
  rcases j with ⟨j,hj⟩
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl <;> change digit _ _ = _ <;>
    simp [digit, packRow, Nat.shiftRight_eq_div_pow] <;> omega

theorem pack_decode (r : Fin 256) : packRow (decodeRow r.val) = r := by
  apply Fin.ext
  exact (beq_iff_eq.mp (allBelow_spec digitRebuild r.isLt)).symm

def normalize (r : Fin 256) : Equiv.Perm (Fin 4) where
  toFun c := ⟨rename r.val c.val, Nat.mod_lt _ (by decide)⟩
  invFun c := ⟨unrename r.val c.val, Nat.mod_lt _ (by decide)⟩
  left_inv c := Fin.ext ((first_info (allBelow_spec firsts r.isLt)).2 c.val c.isLt).2.2.1
  right_inv c := Fin.ext ((first_info (allBelow_spec firsts r.isLt)).2 c.val c.isLt).2.2.2

def stateRow (s : Fin 406) : Fin 4 → Fin 4 := decodeRow (rowCode s.val)
def stateDeg (s : Fin 406) (j : Fin 4) : Nat := digit (incCode s.val) j.val

theorem state_ext {s t : Fin 406} (hs : metaCheck s.val = true) (ht : metaCheck t.val = true)
    (hc : ∀ x < 406, distinctCheck x = true)
    (hr : stateRow s = stateRow t) (hd : stateDeg s = stateDeg t) : s = t := by
  have rows : rowCode s.val = rowCode t.val := by
    have hb := congrArg packRow hr
    let a : Fin 256 := ⟨rowCode s.val, (check_info hs).2.2.1⟩
    let b : Fin 256 := ⟨rowCode t.val, (check_info ht).2.2.1⟩
    change packRow (decodeRow a.val) = packRow (decodeRow b.val) at hb
    rw [pack_decode, pack_decode] at hb
    exact congrArg Fin.val hb
  have ds : incCode s.val = incCode t.val := by
    have es := beq_iff_eq.mp (allBelow_spec digitRebuild (check_info hs).2.1)
    have et := beq_iff_eq.mp (allBelow_spec digitRebuild (check_info ht).2.1)
    have a := congrFun hd 0
    have b := congrFun hd 1
    have c := congrFun hd 2
    have d := congrFun hd 3
    change digit (incCode s.val) 0 = digit (incCode t.val) 0 at a
    change digit (incCode s.val) 1 = digit (incCode t.val) 1 at b
    change digit (incCode s.val) 2 = digit (incCode t.val) 2 at c
    change digit (incCode s.val) 3 = digit (incCode t.val) 3 at d
    omega
  exact Fin.ext (key_injective s.isLt t.isLt hc (by simp [keyOf, rows, ds]))

end A221589Nfa

namespace A221589Nfa

open A221589Rows

theorem sum4 (f : Fin 4 → Nat) : (∑ j, f j) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero, Nat.add_assoc] <;> rfl

theorem colors_eq {r u : Nat} {i j : Fin 4} :
    decodeRow r i = decodeRow u j ↔ digit r i.val = digit u j.val := Fin.ext_iff

theorem horizontal_eq (u : Nat) (j : Fin 4) :
    horizontal u j.val = sameRow (decodeRow u) j := by
  unfold sameRow
  rw [sum4]
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;>
    norm_num [horizontal, eqn, colors_eq, side]

theorem vertical_eq (r u : Nat) (j : Fin 4) :
    vertical r u j.val = adjacentRow (decodeRow r) (decodeRow u) j := by
  unfold adjacentRow
  rw [sum4]
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;>
    norm_num [vertical, eqn, colors_eq, side] <;> norm_num [Fin.ext_iff] <;>
    first | rfl | (repeat' apply And.intro) <;> intro h <;> exfalso <;> revert h <;> decide

theorem bit1_eq (n : Nat) : bit1 n = (decide (n=1)).toNat := by
  by_cases h : n=1 <;> simp [bit1, h]

theorem end_eq (s : Fin 406) : terminal (incCode s.val) = (finish (stateDeg s)).val := by
  simp only [terminal, finish, stateDeg, packMask, bit1_eq] <;> rfl

theorem start_semantics (u : Fin 256) :
    ∃ s : Fin 406, s.val = initialOf u.val ∧
      stateRow s = normalize u ∘ decodeRow u.val ∧ stateDeg s = startDeg (decodeRow u.val) := by
  have h := first_info (allBelow_spec firsts u.isLt)
  refine ⟨⟨_, h.1⟩, rfl, ?_, ?_⟩
  · funext j
    exact Fin.ext ((h.2 j.val j.isLt).1)
  · funext j
    exact ((h.2 j.val j.isLt).2.1).trans (congrArg (min 2) (horizontal_eq u.val j))

theorem move_semantics (s : Fin 406) (u : Fin 256)
    (hm : metaCheck s.val = true) (hp : ∀ k < 15, ∀ v < 256, pairCheck k v = true) :
    ∃ t : Fin 406, t.val = enter s.val u.val ∧
      speak s.val u.val = (emit (stateRow s) (stateDeg s) (decodeRow u.val)).val ∧
      stateRow t = normalize u ∘ decodeRow u.val ∧
      stateDeg t = nextDeg (stateRow s) (decodeRow u.val) := by
  have h := pair_info (hp _ (check_info hm).1 u.val u.isLt)
  refine ⟨⟨_, h.1⟩, rfl, ?_, ?_, ?_⟩
  · have e (j : Fin 4) : digit (pairDown (rowClass s.val) u.val) j.val =
        adjacentRow (stateRow s) (decodeRow u.val) j :=
      ((h.2 j.val j.isLt).2.2).trans (vertical_eq _ _ _)
    let d := pairDown (rowClass s.val) u.val
    have masks : (fun j : Fin 4 => decide (stateDeg s j + digit d j.val = 1)) =
        fun j => decide (stateDeg s j + adjacentRow (stateRow s) (decodeRow u.val) j = 1) := by
      funext j
      rw [show digit d j.val = _ from e j]
    calc
      _ = (packMask (fun j : Fin 4 => decide (stateDeg s j + digit d j.val = 1))).val := by
        simp only [speak, label, bit1_eq, packMask, stateDeg, d] <;> rfl
      _ = _ := congrArg (fun f => (packMask f).val) masks
  · funext j
    exact Fin.ext ((h.2 j.val j.isLt).1)
  · funext j
    exact ((h.2 j.val j.isLt).2.1).trans (by rw [horizontal_eq u.val j,
      vertical_eq u.val (reprCode (rowClass s.val)) j]; rfl)

end A221589Nfa

namespace A221589Nfa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata0 : allBelow 16 (fun i => metaCheck (i+0)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata1 : allBelow 16 (fun i => metaCheck (i+16)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata2 : allBelow 16 (fun i => metaCheck (i+32)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata3 : allBelow 16 (fun i => metaCheck (i+48)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata4 : allBelow 16 (fun i => metaCheck (i+64)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata5 : allBelow 16 (fun i => metaCheck (i+80)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata6 : allBelow 16 (fun i => metaCheck (i+96)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata7 : allBelow 16 (fun i => metaCheck (i+112)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata8 : allBelow 16 (fun i => metaCheck (i+128)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata9 : allBelow 16 (fun i => metaCheck (i+144)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata10 : allBelow 16 (fun i => metaCheck (i+160)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata11 : allBelow 16 (fun i => metaCheck (i+176)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata12 : allBelow 16 (fun i => metaCheck (i+192)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata13 : allBelow 16 (fun i => metaCheck (i+208)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata14 : allBelow 16 (fun i => metaCheck (i+224)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata15 : allBelow 16 (fun i => metaCheck (i+240)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata16 : allBelow 16 (fun i => metaCheck (i+256)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata17 : allBelow 16 (fun i => metaCheck (i+272)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata18 : allBelow 16 (fun i => metaCheck (i+288)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata19 : allBelow 16 (fun i => metaCheck (i+304)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata20 : allBelow 16 (fun i => metaCheck (i+320)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata21 : allBelow 16 (fun i => metaCheck (i+336)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata22 : allBelow 16 (fun i => metaCheck (i+352)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata23 : allBelow 16 (fun i => metaCheck (i+368)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata24 : allBelow 16 (fun i => metaCheck (i+384)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaMetadata25 : allBelow 6 (fun i => metaCheck (i+400)) = true := by decide

theorem metaCheckCertified {s : Nat} (hs : s < 406) : metaCheck s = true := by
  by_cases h : s < 16
  · have ok := allBelow_spec NfaMetadata0 (i := s-0) (by omega)
    simpa only [show s-0+0 = s by omega] using ok
  by_cases h : s < 32
  · have ok := allBelow_spec NfaMetadata1 (i := s-16) (by omega)
    simpa only [show s-16+16 = s by omega] using ok
  by_cases h : s < 48
  · have ok := allBelow_spec NfaMetadata2 (i := s-32) (by omega)
    simpa only [show s-32+32 = s by omega] using ok
  by_cases h : s < 64
  · have ok := allBelow_spec NfaMetadata3 (i := s-48) (by omega)
    simpa only [show s-48+48 = s by omega] using ok
  by_cases h : s < 80
  · have ok := allBelow_spec NfaMetadata4 (i := s-64) (by omega)
    simpa only [show s-64+64 = s by omega] using ok
  by_cases h : s < 96
  · have ok := allBelow_spec NfaMetadata5 (i := s-80) (by omega)
    simpa only [show s-80+80 = s by omega] using ok
  by_cases h : s < 112
  · have ok := allBelow_spec NfaMetadata6 (i := s-96) (by omega)
    simpa only [show s-96+96 = s by omega] using ok
  by_cases h : s < 128
  · have ok := allBelow_spec NfaMetadata7 (i := s-112) (by omega)
    simpa only [show s-112+112 = s by omega] using ok
  by_cases h : s < 144
  · have ok := allBelow_spec NfaMetadata8 (i := s-128) (by omega)
    simpa only [show s-128+128 = s by omega] using ok
  by_cases h : s < 160
  · have ok := allBelow_spec NfaMetadata9 (i := s-144) (by omega)
    simpa only [show s-144+144 = s by omega] using ok
  by_cases h : s < 176
  · have ok := allBelow_spec NfaMetadata10 (i := s-160) (by omega)
    simpa only [show s-160+160 = s by omega] using ok
  by_cases h : s < 192
  · have ok := allBelow_spec NfaMetadata11 (i := s-176) (by omega)
    simpa only [show s-176+176 = s by omega] using ok
  by_cases h : s < 208
  · have ok := allBelow_spec NfaMetadata12 (i := s-192) (by omega)
    simpa only [show s-192+192 = s by omega] using ok
  by_cases h : s < 224
  · have ok := allBelow_spec NfaMetadata13 (i := s-208) (by omega)
    simpa only [show s-208+208 = s by omega] using ok
  by_cases h : s < 240
  · have ok := allBelow_spec NfaMetadata14 (i := s-224) (by omega)
    simpa only [show s-224+224 = s by omega] using ok
  by_cases h : s < 256
  · have ok := allBelow_spec NfaMetadata15 (i := s-240) (by omega)
    simpa only [show s-240+240 = s by omega] using ok
  by_cases h : s < 272
  · have ok := allBelow_spec NfaMetadata16 (i := s-256) (by omega)
    simpa only [show s-256+256 = s by omega] using ok
  by_cases h : s < 288
  · have ok := allBelow_spec NfaMetadata17 (i := s-272) (by omega)
    simpa only [show s-272+272 = s by omega] using ok
  by_cases h : s < 304
  · have ok := allBelow_spec NfaMetadata18 (i := s-288) (by omega)
    simpa only [show s-288+288 = s by omega] using ok
  by_cases h : s < 320
  · have ok := allBelow_spec NfaMetadata19 (i := s-304) (by omega)
    simpa only [show s-304+304 = s by omega] using ok
  by_cases h : s < 336
  · have ok := allBelow_spec NfaMetadata20 (i := s-320) (by omega)
    simpa only [show s-320+320 = s by omega] using ok
  by_cases h : s < 352
  · have ok := allBelow_spec NfaMetadata21 (i := s-336) (by omega)
    simpa only [show s-336+336 = s by omega] using ok
  by_cases h : s < 368
  · have ok := allBelow_spec NfaMetadata22 (i := s-352) (by omega)
    simpa only [show s-352+352 = s by omega] using ok
  by_cases h : s < 384
  · have ok := allBelow_spec NfaMetadata23 (i := s-368) (by omega)
    simpa only [show s-368+368 = s by omega] using ok
  by_cases h : s < 400
  · have ok := allBelow_spec NfaMetadata24 (i := s-384) (by omega)
    simpa only [show s-384+384 = s by omega] using ok
  have ok := allBelow_spec NfaMetadata25 (i := s-400) (by omega)
  simpa only [show s-400+400 = s by omega] using ok

end A221589Nfa

namespace A221589Nfa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct0 : allBelow 32 (fun i => distinctCheck (i+0)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct1 : allBelow 32 (fun i => distinctCheck (i+32)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct2 : allBelow 32 (fun i => distinctCheck (i+64)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct3 : allBelow 32 (fun i => distinctCheck (i+96)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct4 : allBelow 32 (fun i => distinctCheck (i+128)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct5 : allBelow 32 (fun i => distinctCheck (i+160)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct6 : allBelow 32 (fun i => distinctCheck (i+192)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct7 : allBelow 32 (fun i => distinctCheck (i+224)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct8 : allBelow 32 (fun i => distinctCheck (i+256)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct9 : allBelow 32 (fun i => distinctCheck (i+288)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct10 : allBelow 32 (fun i => distinctCheck (i+320)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct11 : allBelow 32 (fun i => distinctCheck (i+352)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaDistinct12 : allBelow 22 (fun i => distinctCheck (i+384)) = true := by decide

theorem distinctCheckCertified {s : Nat} (hs : s < 406) : distinctCheck s = true := by
  by_cases h : s < 32
  · have ok := allBelow_spec NfaDistinct0 (i := s-0) (by omega)
    simpa only [show s-0+0 = s by omega] using ok
  by_cases h : s < 64
  · have ok := allBelow_spec NfaDistinct1 (i := s-32) (by omega)
    simpa only [show s-32+32 = s by omega] using ok
  by_cases h : s < 96
  · have ok := allBelow_spec NfaDistinct2 (i := s-64) (by omega)
    simpa only [show s-64+64 = s by omega] using ok
  by_cases h : s < 128
  · have ok := allBelow_spec NfaDistinct3 (i := s-96) (by omega)
    simpa only [show s-96+96 = s by omega] using ok
  by_cases h : s < 160
  · have ok := allBelow_spec NfaDistinct4 (i := s-128) (by omega)
    simpa only [show s-128+128 = s by omega] using ok
  by_cases h : s < 192
  · have ok := allBelow_spec NfaDistinct5 (i := s-160) (by omega)
    simpa only [show s-160+160 = s by omega] using ok
  by_cases h : s < 224
  · have ok := allBelow_spec NfaDistinct6 (i := s-192) (by omega)
    simpa only [show s-192+192 = s by omega] using ok
  by_cases h : s < 256
  · have ok := allBelow_spec NfaDistinct7 (i := s-224) (by omega)
    simpa only [show s-224+224 = s by omega] using ok
  by_cases h : s < 288
  · have ok := allBelow_spec NfaDistinct8 (i := s-256) (by omega)
    simpa only [show s-256+256 = s by omega] using ok
  by_cases h : s < 320
  · have ok := allBelow_spec NfaDistinct9 (i := s-288) (by omega)
    simpa only [show s-288+288 = s by omega] using ok
  by_cases h : s < 352
  · have ok := allBelow_spec NfaDistinct10 (i := s-320) (by omega)
    simpa only [show s-320+320 = s by omega] using ok
  by_cases h : s < 384
  · have ok := allBelow_spec NfaDistinct11 (i := s-352) (by omega)
    simpa only [show s-352+352 = s by omega] using ok
  have ok := allBelow_spec NfaDistinct12 (i := s-384) (by omega)
  simpa only [show s-384+384 = s by omega] using ok

end A221589Nfa

namespace A221589Nfa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows0 : allBelow 8 (fun i => rowCheck (i+0)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows1 : allBelow 8 (fun i => rowCheck (i+8)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows2 : allBelow 8 (fun i => rowCheck (i+16)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows3 : allBelow 8 (fun i => rowCheck (i+24)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows4 : allBelow 8 (fun i => rowCheck (i+32)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows5 : allBelow 8 (fun i => rowCheck (i+40)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows6 : allBelow 8 (fun i => rowCheck (i+48)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows7 : allBelow 8 (fun i => rowCheck (i+56)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows8 : allBelow 8 (fun i => rowCheck (i+64)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows9 : allBelow 8 (fun i => rowCheck (i+72)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows10 : allBelow 8 (fun i => rowCheck (i+80)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows11 : allBelow 8 (fun i => rowCheck (i+88)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows12 : allBelow 8 (fun i => rowCheck (i+96)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows13 : allBelow 8 (fun i => rowCheck (i+104)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows14 : allBelow 8 (fun i => rowCheck (i+112)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows15 : allBelow 8 (fun i => rowCheck (i+120)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows16 : allBelow 8 (fun i => rowCheck (i+128)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows17 : allBelow 8 (fun i => rowCheck (i+136)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows18 : allBelow 8 (fun i => rowCheck (i+144)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows19 : allBelow 8 (fun i => rowCheck (i+152)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows20 : allBelow 8 (fun i => rowCheck (i+160)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows21 : allBelow 8 (fun i => rowCheck (i+168)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows22 : allBelow 8 (fun i => rowCheck (i+176)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows23 : allBelow 8 (fun i => rowCheck (i+184)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows24 : allBelow 8 (fun i => rowCheck (i+192)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows25 : allBelow 8 (fun i => rowCheck (i+200)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows26 : allBelow 8 (fun i => rowCheck (i+208)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows27 : allBelow 8 (fun i => rowCheck (i+216)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows28 : allBelow 8 (fun i => rowCheck (i+224)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows29 : allBelow 8 (fun i => rowCheck (i+232)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows30 : allBelow 8 (fun i => rowCheck (i+240)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows31 : allBelow 8 (fun i => rowCheck (i+248)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows32 : allBelow 8 (fun i => rowCheck (i+256)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows33 : allBelow 8 (fun i => rowCheck (i+264)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows34 : allBelow 8 (fun i => rowCheck (i+272)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows35 : allBelow 8 (fun i => rowCheck (i+280)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows36 : allBelow 8 (fun i => rowCheck (i+288)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows37 : allBelow 8 (fun i => rowCheck (i+296)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows38 : allBelow 8 (fun i => rowCheck (i+304)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows39 : allBelow 8 (fun i => rowCheck (i+312)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows40 : allBelow 8 (fun i => rowCheck (i+320)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows41 : allBelow 8 (fun i => rowCheck (i+328)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows42 : allBelow 8 (fun i => rowCheck (i+336)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows43 : allBelow 8 (fun i => rowCheck (i+344)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows44 : allBelow 8 (fun i => rowCheck (i+352)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows45 : allBelow 8 (fun i => rowCheck (i+360)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows46 : allBelow 8 (fun i => rowCheck (i+368)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows47 : allBelow 8 (fun i => rowCheck (i+376)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows48 : allBelow 8 (fun i => rowCheck (i+384)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows49 : allBelow 8 (fun i => rowCheck (i+392)) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem NfaRows50 : allBelow 6 (fun i => rowCheck (i+400)) = true := by decide

theorem rowCheckCertified {s : Nat} (hs : s < 406) : rowCheck s = true := by
  by_cases h : s < 8
  · have ok := allBelow_spec NfaRows0 (i := s-0) (by omega)
    simpa only [show s-0+0 = s by omega] using ok
  by_cases h : s < 16
  · have ok := allBelow_spec NfaRows1 (i := s-8) (by omega)
    simpa only [show s-8+8 = s by omega] using ok
  by_cases h : s < 24
  · have ok := allBelow_spec NfaRows2 (i := s-16) (by omega)
    simpa only [show s-16+16 = s by omega] using ok
  by_cases h : s < 32
  · have ok := allBelow_spec NfaRows3 (i := s-24) (by omega)
    simpa only [show s-24+24 = s by omega] using ok
  by_cases h : s < 40
  · have ok := allBelow_spec NfaRows4 (i := s-32) (by omega)
    simpa only [show s-32+32 = s by omega] using ok
  by_cases h : s < 48
  · have ok := allBelow_spec NfaRows5 (i := s-40) (by omega)
    simpa only [show s-40+40 = s by omega] using ok
  by_cases h : s < 56
  · have ok := allBelow_spec NfaRows6 (i := s-48) (by omega)
    simpa only [show s-48+48 = s by omega] using ok
  by_cases h : s < 64
  · have ok := allBelow_spec NfaRows7 (i := s-56) (by omega)
    simpa only [show s-56+56 = s by omega] using ok
  by_cases h : s < 72
  · have ok := allBelow_spec NfaRows8 (i := s-64) (by omega)
    simpa only [show s-64+64 = s by omega] using ok
  by_cases h : s < 80
  · have ok := allBelow_spec NfaRows9 (i := s-72) (by omega)
    simpa only [show s-72+72 = s by omega] using ok
  by_cases h : s < 88
  · have ok := allBelow_spec NfaRows10 (i := s-80) (by omega)
    simpa only [show s-80+80 = s by omega] using ok
  by_cases h : s < 96
  · have ok := allBelow_spec NfaRows11 (i := s-88) (by omega)
    simpa only [show s-88+88 = s by omega] using ok
  by_cases h : s < 104
  · have ok := allBelow_spec NfaRows12 (i := s-96) (by omega)
    simpa only [show s-96+96 = s by omega] using ok
  by_cases h : s < 112
  · have ok := allBelow_spec NfaRows13 (i := s-104) (by omega)
    simpa only [show s-104+104 = s by omega] using ok
  by_cases h : s < 120
  · have ok := allBelow_spec NfaRows14 (i := s-112) (by omega)
    simpa only [show s-112+112 = s by omega] using ok
  by_cases h : s < 128
  · have ok := allBelow_spec NfaRows15 (i := s-120) (by omega)
    simpa only [show s-120+120 = s by omega] using ok
  by_cases h : s < 136
  · have ok := allBelow_spec NfaRows16 (i := s-128) (by omega)
    simpa only [show s-128+128 = s by omega] using ok
  by_cases h : s < 144
  · have ok := allBelow_spec NfaRows17 (i := s-136) (by omega)
    simpa only [show s-136+136 = s by omega] using ok
  by_cases h : s < 152
  · have ok := allBelow_spec NfaRows18 (i := s-144) (by omega)
    simpa only [show s-144+144 = s by omega] using ok
  by_cases h : s < 160
  · have ok := allBelow_spec NfaRows19 (i := s-152) (by omega)
    simpa only [show s-152+152 = s by omega] using ok
  by_cases h : s < 168
  · have ok := allBelow_spec NfaRows20 (i := s-160) (by omega)
    simpa only [show s-160+160 = s by omega] using ok
  by_cases h : s < 176
  · have ok := allBelow_spec NfaRows21 (i := s-168) (by omega)
    simpa only [show s-168+168 = s by omega] using ok
  by_cases h : s < 184
  · have ok := allBelow_spec NfaRows22 (i := s-176) (by omega)
    simpa only [show s-176+176 = s by omega] using ok
  by_cases h : s < 192
  · have ok := allBelow_spec NfaRows23 (i := s-184) (by omega)
    simpa only [show s-184+184 = s by omega] using ok
  by_cases h : s < 200
  · have ok := allBelow_spec NfaRows24 (i := s-192) (by omega)
    simpa only [show s-192+192 = s by omega] using ok
  by_cases h : s < 208
  · have ok := allBelow_spec NfaRows25 (i := s-200) (by omega)
    simpa only [show s-200+200 = s by omega] using ok
  by_cases h : s < 216
  · have ok := allBelow_spec NfaRows26 (i := s-208) (by omega)
    simpa only [show s-208+208 = s by omega] using ok
  by_cases h : s < 224
  · have ok := allBelow_spec NfaRows27 (i := s-216) (by omega)
    simpa only [show s-216+216 = s by omega] using ok
  by_cases h : s < 232
  · have ok := allBelow_spec NfaRows28 (i := s-224) (by omega)
    simpa only [show s-224+224 = s by omega] using ok
  by_cases h : s < 240
  · have ok := allBelow_spec NfaRows29 (i := s-232) (by omega)
    simpa only [show s-232+232 = s by omega] using ok
  by_cases h : s < 248
  · have ok := allBelow_spec NfaRows30 (i := s-240) (by omega)
    simpa only [show s-240+240 = s by omega] using ok
  by_cases h : s < 256
  · have ok := allBelow_spec NfaRows31 (i := s-248) (by omega)
    simpa only [show s-248+248 = s by omega] using ok
  by_cases h : s < 264
  · have ok := allBelow_spec NfaRows32 (i := s-256) (by omega)
    simpa only [show s-256+256 = s by omega] using ok
  by_cases h : s < 272
  · have ok := allBelow_spec NfaRows33 (i := s-264) (by omega)
    simpa only [show s-264+264 = s by omega] using ok
  by_cases h : s < 280
  · have ok := allBelow_spec NfaRows34 (i := s-272) (by omega)
    simpa only [show s-272+272 = s by omega] using ok
  by_cases h : s < 288
  · have ok := allBelow_spec NfaRows35 (i := s-280) (by omega)
    simpa only [show s-280+280 = s by omega] using ok
  by_cases h : s < 296
  · have ok := allBelow_spec NfaRows36 (i := s-288) (by omega)
    simpa only [show s-288+288 = s by omega] using ok
  by_cases h : s < 304
  · have ok := allBelow_spec NfaRows37 (i := s-296) (by omega)
    simpa only [show s-296+296 = s by omega] using ok
  by_cases h : s < 312
  · have ok := allBelow_spec NfaRows38 (i := s-304) (by omega)
    simpa only [show s-304+304 = s by omega] using ok
  by_cases h : s < 320
  · have ok := allBelow_spec NfaRows39 (i := s-312) (by omega)
    simpa only [show s-312+312 = s by omega] using ok
  by_cases h : s < 328
  · have ok := allBelow_spec NfaRows40 (i := s-320) (by omega)
    simpa only [show s-320+320 = s by omega] using ok
  by_cases h : s < 336
  · have ok := allBelow_spec NfaRows41 (i := s-328) (by omega)
    simpa only [show s-328+328 = s by omega] using ok
  by_cases h : s < 344
  · have ok := allBelow_spec NfaRows42 (i := s-336) (by omega)
    simpa only [show s-336+336 = s by omega] using ok
  by_cases h : s < 352
  · have ok := allBelow_spec NfaRows43 (i := s-344) (by omega)
    simpa only [show s-344+344 = s by omega] using ok
  by_cases h : s < 360
  · have ok := allBelow_spec NfaRows44 (i := s-352) (by omega)
    simpa only [show s-352+352 = s by omega] using ok
  by_cases h : s < 368
  · have ok := allBelow_spec NfaRows45 (i := s-360) (by omega)
    simpa only [show s-360+360 = s by omega] using ok
  by_cases h : s < 376
  · have ok := allBelow_spec NfaRows46 (i := s-368) (by omega)
    simpa only [show s-368+368 = s by omega] using ok
  by_cases h : s < 384
  · have ok := allBelow_spec NfaRows47 (i := s-376) (by omega)
    simpa only [show s-376+376 = s by omega] using ok
  by_cases h : s < 392
  · have ok := allBelow_spec NfaRows48 (i := s-384) (by omega)
    simpa only [show s-384+384 = s by omega] using ok
  by_cases h : s < 400
  · have ok := allBelow_spec NfaRows49 (i := s-392) (by omega)
    simpa only [show s-392+392 = s by omega] using ok
  have ok := allBelow_spec NfaRows50 (i := s-400) (by omega)
  simpa only [show s-400+400 = s by omega] using ok

end A221589Nfa

namespace A221589Nfa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair0 : allBelow 256 (pairCheck 0) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair1 : allBelow 256 (pairCheck 1) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair2 : allBelow 256 (pairCheck 2) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair3 : allBelow 256 (pairCheck 3) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair4 : allBelow 256 (pairCheck 4) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair5 : allBelow 256 (pairCheck 5) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair6 : allBelow 256 (pairCheck 6) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair7 : allBelow 256 (pairCheck 7) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair8 : allBelow 256 (pairCheck 8) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair9 : allBelow 256 (pairCheck 9) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair10 : allBelow 256 (pairCheck 10) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair11 : allBelow 256 (pairCheck 11) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair12 : allBelow 256 (pairCheck 12) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair13 : allBelow 256 (pairCheck 13) = true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pair14 : allBelow 256 (pairCheck 14) = true := by decide

theorem pairCertified (k u : Nat) (hk : k < 15) (hu : u < 256) : pairCheck k u = true := by
  by_cases h : k = 0
  · subst k; exact allBelow_spec pair0 hu
  by_cases h : k = 1
  · subst k; exact allBelow_spec pair1 hu
  by_cases h : k = 2
  · subst k; exact allBelow_spec pair2 hu
  by_cases h : k = 3
  · subst k; exact allBelow_spec pair3 hu
  by_cases h : k = 4
  · subst k; exact allBelow_spec pair4 hu
  by_cases h : k = 5
  · subst k; exact allBelow_spec pair5 hu
  by_cases h : k = 6
  · subst k; exact allBelow_spec pair6 hu
  by_cases h : k = 7
  · subst k; exact allBelow_spec pair7 hu
  by_cases h : k = 8
  · subst k; exact allBelow_spec pair8 hu
  by_cases h : k = 9
  · subst k; exact allBelow_spec pair9 hu
  by_cases h : k = 10
  · subst k; exact allBelow_spec pair10 hu
  by_cases h : k = 11
  · subst k; exact allBelow_spec pair11 hu
  by_cases h : k = 12
  · subst k; exact allBelow_spec pair12 hu
  by_cases h : k = 13
  · subst k; exact allBelow_spec pair13 hu
  have h : k = 14 := by omega
  subst k; exact allBelow_spec pair14 hu

end A221589Nfa

namespace A221589Nfa

open A221589Rows

theorem pair_all : ∀ k < 15, ∀ u < 256, pairCheck k u = true :=
  fun k hk u hu => pairCertified k u hk hu

theorem state_unique {s t : Fin 406} (hr : stateRow s = stateRow t)
    (hd : stateDeg s = stateDeg t) : s = t :=
  state_ext (metaCheckCertified s.isLt) (metaCheckCertified t.isLt)
    (fun _ h => distinctCheckCertified h) hr hd

theorem initial_semantic (s : Fin 406) :
    A221589Packed.initial.testBit s.val = true ↔
    ∃ u : Fin 256, stateRow s = normalize u ∘ decodeRow u.val ∧
      stateDeg s = startDeg (decodeRow u.val) := by
  rw [initial_iff (metaCheckCertified s.isLt) (fun _ h => allBelow_spec starts h)]
  constructor
  · rintro ⟨v, hv, hs⟩
    let u : Fin 256 := ⟨v,hv⟩
    obtain ⟨t, ht, hr, hd⟩ := start_semantics u
    have e : t = s := Fin.ext (ht.trans hs)
    exact ⟨u, e ▸ hr, e ▸ hd⟩
  · rintro ⟨u, hr, hd⟩
    obtain ⟨t, ht, rt, dt⟩ := start_semantics u
    have e : t = s := state_unique (rt.trans hr.symm) (dt.trans hd.symm)
    exact ⟨u.val, u.isLt, ht.symm.trans (congrArg Fin.val e)⟩

theorem initial_exists (u : Fin 256) : ∃ s : Fin 406,
    A221589Packed.initial.testBit s.val = true ∧
    stateRow s = normalize u ∘ decodeRow u.val ∧ stateDeg s = startDeg (decodeRow u.val) := by
  obtain ⟨s, _, hr, hd⟩ := start_semantics u
  exact ⟨s, (initial_semantic s).2 ⟨u, hr, hd⟩, hr, hd⟩

theorem step_semantic (s t : Fin 406) (m : Fin 16) :
    (A221589Packed.row s.val).testBit (406*m.val+t.val) = true ↔
    ∃ u : Fin 256, m = emit (stateRow s) (stateDeg s) (decodeRow u.val) ∧
      stateRow t = normalize u ∘ decodeRow u.val ∧
      stateDeg t = nextDeg (stateRow s) (decodeRow u.val) := by
  rw [edges_iff m.isLt t.isLt (metaCheckCertified s.isLt) (rowCheckCertified s.isLt) pair_all]
  constructor
  · rintro ⟨v, hv, hm, ht⟩
    let u : Fin 256 := ⟨v,hv⟩
    obtain ⟨t', et, em, hr, hd⟩ := move_semantics s u (metaCheckCertified s.isLt) pair_all
    have e : t' = t := Fin.ext (et.trans ht)
    exact ⟨u, Fin.ext (hm.symm.trans em), e ▸ hr, e ▸ hd⟩
  · rintro ⟨u, hm, hr, hd⟩
    obtain ⟨t', et, em, rt, dt⟩ := move_semantics s u (metaCheckCertified s.isLt) pair_all
    have e : t' = t := state_unique (rt.trans hr.symm) (dt.trans hd.symm)
    exact ⟨u.val, u.isLt, em.trans (congrArg Fin.val hm.symm), et.symm.trans (congrArg Fin.val e)⟩

theorem step_exists (s : Fin 406) (u : Fin 256) : ∃ t : Fin 406,
    (A221589Packed.row s.val).testBit
      (406*(emit (stateRow s) (stateDeg s) (decodeRow u.val)).val+t.val) = true ∧
    stateRow t = normalize u ∘ decodeRow u.val ∧
    stateDeg t = nextDeg (stateRow s) (decodeRow u.val) := by
  obtain ⟨t, _, _, hr, hd⟩ := move_semantics s u (metaCheckCertified s.isLt) pair_all
  exact ⟨t, (step_semantic s t _).2 ⟨u, rfl, hr, hd⟩, hr, hd⟩

theorem terminal_semantic (s : Fin 406) (z : Fin 16) :
    (A221589Packed.row s.val).testBit (6496+z.val) = true ↔ z = finish (stateDeg s) := by
  rw [end_iff (metaCheckCertified s.isLt), end_eq, Fin.ext_iff]

end A221589Nfa

namespace A221589Proof

open OMA.S_oeis_a221589 PowerSeries

theorem closed_of_missing_growth (h5 : a 5 = 1043774)
    (growth : ∀ n : ℕ, 5 ≤ n →
      (16 : ℤ) ^ (n + 1) - a (n + 1) = 4 * (16 ^ n - a n)) :
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9) := by
  intro n h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  induction k with
  | zero => norm_num [h5]
  | succ k ih =>
    have H := growth (k + 5) (by omega)
    have prev := ih (by omega)
    rw [show 2 * (k + 1 + 5) - 9 = (2 * (k + 5) - 9) + 2 by omega,
      pow_add (2 : ℤ) _ 2]
    change (a (k + 5 + 1) : ℤ) = _
    linarith

theorem conclusion_of_counts (h1 : a 1 = 8) (h2 : a 2 = 180)
    (h3 : a 3 = 3760) (h4 : a 4 = 64324)
    (hc : ∀ n : ℕ, 4 < n → (a n : ℤ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9)) :
    type_of% @OMA.S_oeis_a221589.main := by
  refine ⟨?_, hc⟩
  have hq (n : ℕ) (hn : 4 < n) :
      (a n : ℚ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9) := by exact_mod_cast hc n hn
  have h5 := hq 5 (by decide)
  have h6 := hq 6 (by decide)
  have recA (k : ℕ) : (a (k + 7) : ℚ) - 20 * a (k + 6) + 64 * a (k + 5) = 0 := by
    rw [hq _ (by omega), hq _ (by omega), hq _ (by omega),
      show 2 * (k + 7) - 9 = 2 * k + 5 by omega,
      show 2 * (k + 6) - 9 = 2 * k + 3 by omega,
      show 2 * (k + 5) - 9 = 2 * k + 1 by omega]
    simp only [pow_add]
    ring
  let x := (PowerSeries.X : PowerSeries ℚ)
  let c := (PowerSeries.C : ℚ →+* PowerSeries ℚ)
  have hd : A * ((1 - 4*x) * (1 - 16*x)) =
      A - c 20 * (A*x^1) + c 64 * (A*x^2) := by simp only [c, map_ofNat]; ring
  have hn : 2*x*(4+10*x+336*x^2+322*x^3-1033*x^4-368*x^5) =
      c 8*x^1 + c 20*x^2 + c 672*x^3 + c 644*x^4 - c 2066*x^5 - c 736*x^6 := by
    simp only [c, map_ofNat]
    ring
  rw [hd, hn]
  apply PowerSeries.ext
  intro n
  simp only [A, x, c, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases h : n < 7
  · interval_cases n <;> norm_num [h1, h2, h3, h4] at h5 h6 ⊢ <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    rw [show k+7-1 = k+6 by omega, show k+7-2 = k+5 by omega]
    linarith [recA k]

theorem conclusion_of_recurrence (h1 : a 1 = 8) (h2 : a 2 = 180)
    (h3 : a 3 = 3760) (h4 : a 4 = 64324) (h5 : a 5 = 1043774)
    (h6 : a 6 = 16758008)
    (recA : ∀ k : ℕ, (a (k + 7) : ℤ) = 20 * a (k + 6) - 64 * a (k + 5)) :
    type_of% @OMA.S_oeis_a221589.main := by
  apply conclusion_of_counts h1 h2 h3 h4
  apply closed_of_missing_growth h5
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  induction k with
  | zero => norm_num [h5, h6]
  | succ k ih =>
    have prev := ih (by omega)
    change (16 : ℤ) ^ (k+7) - a (k+7) = 4 * (16 ^ (k+6) - a (k+6))
    change (16 : ℤ) ^ (k+6) - a (k+6) = 4 * (16 ^ (k+5) - a (k+5)) at prev
    rw [recA k]
    simp only [pow_add] at prev ⊢
    linarith

end A221589Proof

namespace A221589Proof

open OMA.S_oeis_a221589 A221589DFA

theorem conclusion_of_word_count (h : ∀ k : ℕ, (a (k+1) : ℤ) = tails k 0) :
    type_of% @OMA.S_oeis_a221589.main := by
  have c (k : ℕ) : (a (k+1) : ℤ) = A221589Transfer.count (k+1) 0 :=
    (h k).trans (tailCount k 0)
  have initial := A221589Transfer.initialCounts
  simp only [List.cons.injEq, and_true] at initial
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := initial
  apply conclusion_of_recurrence
  · exact_mod_cast (c 0).trans h1
  · exact_mod_cast (c 1).trans h2
  · exact_mod_cast (c 2).trans h3
  · exact_mod_cast (c 3).trans h4
  · exact_mod_cast (c 4).trans h5
  · exact_mod_cast (c 5).trans h6
  · intro k
    rw [h (k+6), h (k+5), h (k+4)]
    exact A221589DFA.recurrence k 0

end A221589Proof

namespace A221589BoardCount

open A221589Rows A221589Nfa

theorem correct_words (k : ℕ) (w : Fin (k+1) → Fin 16) :
    w ∈ Set.range (@word (k+1)) ↔ A221589DFA.wordOK k 0 w := by
  let edge (s : Fin 406) (a : Fin 16) (t : Fin 406) :=
    (A221589Packed.row s.val).testBit (406*a.val+t.val) = true
  let stop (s : Fin 406) (a : Fin 16) :=
    (A221589Packed.row s.val).testBit (6496+a.val) = true
  let init (s : Fin 406) := A221589Packed.initial.testBit s.val = true
  have paths (s xs z) : A221589Intervals.reaches edge stop s xs z ↔
      real (stateRow s) (stateDeg s) xs z := by
    apply finite_paths stateRow stateDeg edge stop
    · intro s x t ht
      obtain ⟨u, ex, er, ed⟩ := (step_semantic s t x).mp ht
      exact ⟨_, ex.symm, ⟨normalize u, er⟩, ed⟩
    · intro s r
      obtain ⟨t, h, er, ed⟩ := step_exists s (packRow r)
      rw [decode_pack] at h er ed
      exact ⟨t, h, ⟨normalize _, er⟩, ed⟩
    · intro s z
      exact (terminal_semantic s z).trans eq_comm
  apply Iff.trans (b := ∃ s, init s ∧ A221589Intervals.reaches edge stop s
    (List.ofFn (fun i : Fin k => w i.castSucc)) (w (Fin.last k)))
  · apply from_start stateRow stateDeg edge stop init _ _ paths w
    · intro s hs
      obtain ⟨u, er, ed⟩ := (initial_semantic s).mp hs
      exact ⟨_, ⟨normalize u, er⟩, ed⟩
    · intro r
      obtain ⟨s, h, er, ed⟩ := initial_exists (packRow r)
      rw [decode_pack] at er ed
      exact ⟨s, h, ⟨normalize _, er⟩, ed⟩
  · exact A221589Packed.language _ _

theorem sequence_eq (k : ℕ) : (OMA.S_oeis_a221589.a (k+1) : ℤ) = A221589DFA.tails k 0 := by
  have e : Set.range (@word (k+1)) = {w | A221589DFA.wordOK k 0 w} :=
    Set.ext (correct_words k)
  rw [count_words, e]
  exact A221589DFA.acceptedWordCount k 0

end A221589BoardCount

theorem OMA.solution : type_of% @OMA.S_oeis_a221589.main := by
  exact A221589Proof.conclusion_of_word_count A221589BoardCount.sequence_eq
