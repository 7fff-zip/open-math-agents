import OMAStatements.S_oeis_a269437
import Mathlib

namespace Rep269437
open Finset
def cnt (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (univ.filter fun y : Fin m → Fin k => Function.Surjective y ∧ Q (fun i => (y i).val)).card

theorem fib (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y))
    (S : Finset (Fin N)) :
    cnt m Q S.card =
    ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
      fun x => univ.image x = S).card := by
  have hlt : ∀ a b : Fin S.card,
      ((S.orderEmbOfFin rfl a : Fin N).val < (S.orderEmbOfFin rfl b : Fin N).val) ↔
        a.val < b.val := by
    intro a b
    show (S.orderEmbOfFin rfl a) < (S.orderEmbOfFin rfl b) ↔ a < b
    exact OrderEmbedding.lt_iff_lt _
  unfold cnt
  refine Finset.card_bij (fun y _ i => S.orderEmbOfFin rfl (y i)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hsurj, hq⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hQ (fun i => ((S.orderEmbOfFin rfl (y i) : Fin N)).val) (fun i => (y i).val)
        (fun i j => hlt (y i) (y j))).2 hq
    · ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro hs
        have h2 : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := h2
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    obtain ⟨hx1, himg⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hx1
    have hmem : ∀ i, ∃ j, S.orderEmbOfFin rfl j = x i := by
      intro i
      have h1 : x i ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have h2 : x i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hmem
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, funext hy⟩
    · intro j
      have h1 : S.orderEmbOfFin rfl j ∈ univ.image x := by
        rw [himg]; exact Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      exact ⟨i, (S.orderEmbOfFin rfl).injective ((hy i).trans hi)⟩
    · refine (hQ (fun i => (x i).val) (fun i => (y i).val) (fun i j => ?_)).1 hq
      have h3 := hlt (y i) (y j)
      rw [hy i, hy j] at h3
      exact h3

/-- an order-pattern property is counted by a sum of binomials -/
theorem pattern_count (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y)) :
    (univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).card =
      ∑ k ∈ range (N + 1), N.choose k * cnt m Q k := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m → Fin N => univ.image x)
    (s := univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val))
    (t := (univ : Finset (Fin N)).powerset)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_univ _)))
  rw [h1]
  have h2 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
        fun x => univ.image x = S).card = cnt m Q S.card :=
    fun S _ => (fib m N Q hQ S).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_zero (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) (hk : m < k) :
    cnt m Q k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨hs, -⟩
  have h := Fintype.card_le_of_surjective y hs
  simp only [Fintype.card_fin] at h
  omega


/-- a plain sum `f 0 + ... + f (k - 1)`, cheap for the kernel to evaluate -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ a ∈ range k, f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- number of lists of `m` values below `k` passing the test `B`, by direct recursion -/
def cntL : (m : ℕ) → (k : ℕ) → (B : List ℕ → Bool) → ℕ
  | 0, _, B => cond (B []) 1 0
  | m + 1, k, B => sumTo (fun a => cntL m k (fun l => B (a :: l))) k

theorem linkL : ∀ (m k : ℕ) (B : List ℕ → Bool),
    (univ.filter fun x : Fin m → Fin k => B (List.ofFn fun i => (x i).val) = true).card =
      cntL m k B
  | 0, k, B => by
    cases h : B [] <;> simp [cntL, h]
  | m + 1, k, B => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Fin k => x 0)
      (t := univ) (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    have hf : ∀ b : Fin k,
        (filter (fun x => x 0 = b)
          (univ.filter fun x : Fin (m + 1) → Fin k =>
            B (List.ofFn fun i => (x i).val) = true)).card =
        cntL m k (fun l => B (b.val :: l)) := by
      intro b
      rw [← linkL m k (fun l => B (b.val :: l))]
      refine Finset.card_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx0⟩ := Finset.mem_filter.1 hx
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 hx1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [List.ofFn_succ, hx0] at hp
        exact hp
      · intro x1 h1 x2 h2 h
        have a1 := (Finset.mem_filter.1 h1).2
        have a2 := (Finset.mem_filter.1 h2).2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact a1.trans a2.symm
        · exact congrFun h j
      · intro t ht
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 ht
        refine ⟨Fin.cons b t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [List.ofFn_succ]
          simpa using hp
        · simp
        · funext i
          simp
    rw [Finset.sum_congr rfl (fun b _ => hf b)]
    show _ = sumTo _ k
    rw [sumTo_eq,
      ← Fin.sum_univ_eq_sum_range (fun a => cntL m k (fun l => B (a :: l))) k]



def repL (b1 b2 b3 b4 : Bool) (a b c d : ℕ) : List ℕ :=
  (bif b1 then [a] else []) ++ (bif b2 then [b] else []) ++ (bif b3 then [c] else []) ++ (bif b4 then [d] else [])

theorem allowed_congr (b1 b2 b3 b4 : Bool) (a b c d a' b' c' d' : ℕ)
    (h1 : b ≤ a ↔ b' ≤ a') (h2 : c ≤ a ↔ c' ≤ a') (h3 : d ≤ a ↔ d' ≤ a')
    (h4 : c ≤ b ↔ c' ≤ b') (h5 : d ≤ b ↔ d' ≤ b') (h6 : d ≤ c ↔ d' ≤ c') :
    OMA.S_oeis_a269437.allowed (repL b1 b2 b3 b4 a b c d) = OMA.S_oeis_a269437.allowed (repL b1 b2 b3 b4 a' b' c' d') := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp [repL, OMA.S_oeis_a269437.allowed, h1, h2, h3, h4, h5, h6]

def BN (a b c d e : ℕ) : Bool :=
  OMA.S_oeis_a269437.allowed (repL (decide (b = a)) (decide (c = b)) (decide (d = c)) (decide (e = d)) a b c d)

def Q (x : Fin 5 → ℕ) : Prop := BN (x 0) (x 1) (x 2) (x 3) (x 4) = true

instance Q_dec : DecidablePred Q := fun x => by
  unfold Q
  infer_instance

theorem hQ (x y : Fin 5 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  have hl : ∀ i j, x i ≤ x j ↔ y i ≤ y j := fun i j => by
    have := h j i
    omega
  have he : ∀ i j, x i = x j ↔ y i = y j := fun i j => by
    have h1 := h i j
    have h2 := h j i
    omega
  have d1 : decide (x 1 = x 0) = decide (y 1 = y 0) := decide_eq_decide.2 (he 1 0)
  have d2 : decide (x 2 = x 1) = decide (y 2 = y 1) := decide_eq_decide.2 (he 2 1)
  have d3 : decide (x 3 = x 2) = decide (y 3 = y 2) := decide_eq_decide.2 (he 3 2)
  have d4 : decide (x 4 = x 3) = decide (y 4 = y 3) := decide_eq_decide.2 (he 4 3)
  have E := allowed_congr (decide (y 1 = y 0)) (decide (y 2 = y 1)) (decide (y 3 = y 2)) (decide (y 4 = y 3))
    (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) (hl 1 0) (hl 2 0) (hl 3 0) (hl 2 1) (hl 3 1) (hl 3 2)
  unfold Q BN
  rw [d1, d2, d3, d4, E]

def K (N : ℕ) : ℕ := (univ.filter fun x : Fin 5 → Fin N => Q (fun i => (x i).val)).card

theorem ifb {q : ℕ} (u v : Fin q) (l : List ℕ) :
    (if u = v then l else []) = (bif decide (u.val = v.val) then l else []) := by
  by_cases h : u = v
  · have h' : u.val = v.val := congrArg Fin.val h
    rw [if_pos h, decide_eq_true h']
    rfl
  · have h' : ¬u.val = v.val := fun e => h (Fin.ext e)
    rw [if_neg h, decide_eq_false h']
    rfl

theorem rep_val {q : ℕ} (a b c d e : Fin q) :
    OMA.S_oeis_a269437.allowed (OMA.S_oeis_a269437.repeats a b c d e) = BN a.val b.val c.val d.val e.val := by
  unfold OMA.S_oeis_a269437.repeats BN repL
  rw [ifb, ifb, ifb, ifb]

def B : List ℕ → Bool
  | [a, b, c, d, e] => BN a b c d e
  | _ => false

theorem hQB (x : Fin 5 → ℕ) : Q x ↔ B (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4] := by
    rfl
  rw [e]
  exact Iff.rfl

theorem Kt (N : ℕ) : K N = cntL 5 N B := by
  rw [← linkL]
  unfold K
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem KS (N : ℕ) : K N = ∑ k ∈ range (N + 1), N.choose k * cnt 5 Q k :=
  pattern_count 5 N Q hQ

def G (a b c d e : ℕ) : ℚ := if BN a b c d e = true then 1 else 0

theorem count_eq (n : ℕ) : OMA.S_oeis_a269437.count n = ((K (n + 1) : ℕ) : ℚ) := by
  have hs : ∀ f : ℕ → ℚ, ∑ a : Fin (n + 1), f a.val = ∑ a ∈ range (n + 1), f a :=
    fun f => Fin.sum_univ_eq_sum_range f (n + 1)
  have h5 : ∀ a b c d : ℕ, ∑ e : Fin (n + 1), G a b c d e.val = ∑ e ∈ range (n + 1), G a b c d e :=
    fun a b c d => hs (G a b c d)
  have h4 : ∀ a b c : ℕ, ∑ d : Fin (n + 1), ∑ e ∈ range (n + 1), G a b c d.val e =
      ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e :=
    fun a b c => hs (fun d => ∑ e ∈ range (n + 1), G a b c d e)
  have h3 : ∀ a b : ℕ, ∑ c : Fin (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c.val d e =
      ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e :=
    fun a b => hs (fun c => ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e)
  have h2 : ∀ a : ℕ, ∑ b : Fin (n + 1), ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b.val c d e =
      ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e :=
    fun a => hs (fun b => ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e)
  have h1 : ∑ a : Fin (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a.val b c d e =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e :=
    hs (fun a => ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e)
  have hN : ((K (n + 1) : ℕ) : ℚ) =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ e ∈ range (n + 1), G a b c d e := by
    rw [Kt, show cntL 5 (n + 1) B = sumTo (fun a => sumTo (fun b => sumTo (fun c => sumTo (fun d =>
      sumTo (fun e => cond (BN a b c d e) 1 0) (n + 1)) (n + 1)) (n + 1)) (n + 1)) (n + 1) from rfl]
    simp only [sumTo_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    unfold G
    cases BN a b c d e <;> simp
  rw [hN]
  unfold OMA.S_oeis_a269437.count
  simp only [rep_val]
  show ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), ∑ e : Fin (n + 1),
    G a.val b.val c.val d.val e.val = _
  simp only [h5, h4, h3, h2, h1]

theorem A0 : cntL 5 0 B = 0 := by decide +kernel
theorem A1 : cntL 5 1 B = 1 := by decide +kernel
theorem A2 : cntL 5 2 B = 28 := by decide +kernel
theorem A3 : cntL 5 3 B = 222 := by decide +kernel
theorem A4 : cntL 5 4 B = 964 := by decide +kernel
theorem A5 : cntL 5 5 B = 2995 := by decide +kernel

theorem cg0 : cnt 5 Q 0 = 0 := by
  have h := KS 0
  rw [show K 0 = 0 from (Kt 0).trans A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem cg1 : cnt 5 Q 1 = 1 := by
  have h := KS 1
  rw [show K 1 = 1 from (Kt 1).trans A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem cg2 : cnt 5 Q 2 = 26 := by
  have h := KS 2
  rw [show K 2 = 28 from (Kt 2).trans A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem cg3 : cnt 5 Q 3 = 141 := by
  have h := KS 3
  rw [show K 3 = 222 from (Kt 3).trans A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem cg4 : cnt 5 Q 4 = 240 := by
  have h := KS 4
  rw [show K 4 = 964 from (Kt 4).trans A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, cg3, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem cg5 : cnt 5 Q 5 = 120 := by
  have h := KS 5
  rw [show K 5 = 2995 from (Kt 5).trans A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, cg3, cg4, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide] at h
  omega

theorem K_sum (N : ℕ) : K N = N.choose 0 * 0 + N.choose 1 * 1 + N.choose 2 * 26 + N.choose 3 * 141 + N.choose 4 * 240 + N.choose 5 * 120 := by
  rw [KS]
  have e1 : ∑ k ∈ range (N + 1), N.choose k * cnt 5 Q k =
      ∑ k ∈ range (N + 7), N.choose k * cnt 5 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : N < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 6, N.choose k * cnt 5 Q k =
      ∑ k ∈ range (N + 7), N.choose k * cnt 5 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 5 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 5 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, cg3, cg4, cg5]
  ring

theorem ch1 (N : ℕ) : (1 : ℤ) * (N.choose 1 : ℤ) = N := by
  rw [Nat.choose_one_right, one_mul]

theorem ch2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 2 = N.choose 1 + N.choose 2 := Nat.choose_succ_succ' N 1
    have h1 := ch1 N
    rw [e]
    push_cast
    linarith

theorem ch3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 3 = N.choose 2 + N.choose 3 := Nat.choose_succ_succ' N 2
    have h1 := ch2 N
    rw [e]
    push_cast
    linarith

theorem ch4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 4 = N.choose 3 + N.choose 4 := Nat.choose_succ_succ' N 3
    have h1 := ch3 N
    rw [e]
    push_cast
    linarith

theorem ch5 (N : ℕ) : 120 * (N.choose 5 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 5 = N.choose 4 + N.choose 5 := Nat.choose_succ_succ' N 4
    have h1 := ch4 N
    rw [e]
    push_cast
    linarith

theorem hF (N : ℕ) : 120 * ((K N : ℕ) : ℤ) =
    0 + 120 * ((N : ℤ)) + 1560 * ((N : ℤ) * ((N : ℤ) - 1)) + 2820 * ((N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2)) + 1200 * ((N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3)) + 120 * ((N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4)) := by
  have ha : ((K N : ℕ) : ℤ) = (N.choose 0 : ℤ) * 0 + (N.choose 1 : ℤ) * 1 + (N.choose 2 : ℤ) * 26 + (N.choose 3 : ℤ) * 141 + (N.choose 4 : ℤ) * 240 + (N.choose 5 : ℤ) * 120 := by
    rw [K_sum]
    push_cast
    ring
  have h0 : (N.choose 0 : ℤ) = 1 := by simp
  linear_combination 120 * ha + 0 * h0 + 120 * ch1 N + 1560 * ch2 N + 2820 * ch3 N + 1200 * ch4 N + 120 * ch5 N

theorem hc (n : ℕ) : OMA.S_oeis_a269437.count n = (n : ℚ) ^ 5 + 5 * n ^ 4 + 17 * n ^ 3 / 2 + 8 * n ^ 2 + 9 * n / 2 + 1 := by
  rw [count_eq]
  have h' := congrArg (Int.cast : ℤ → ℚ) (hF (n + 1))
  push_cast at h' ⊢
  linear_combination (1 / 120 : ℚ) * h'

theorem ht (m : ℕ) : OMA.S_oeis_a269437.terms (m + 1) = OMA.S_oeis_a269437.count (m + 1) := rfl

theorem t0 : OMA.S_oeis_a269437.terms 0 = 0 := rfl

theorem hrec (n : ℕ) : OMA.S_oeis_a269437.terms (n + 7) = 6 * OMA.S_oeis_a269437.terms (n + 6) - 15 * OMA.S_oeis_a269437.terms (n + 5) +
    20 * OMA.S_oeis_a269437.terms (n + 4) - 15 * OMA.S_oeis_a269437.terms (n + 3) + 6 * OMA.S_oeis_a269437.terms (n + 2) - OMA.S_oeis_a269437.terms (n + 1) := by
  rw [show n + 7 = n + 6 + 1 from rfl, show n + 6 = n + 5 + 1 from rfl, show n + 5 = n + 4 + 1 from rfl,
    show n + 4 = n + 3 + 1 from rfl, show n + 3 = n + 2 + 1 from rfl, show n + 2 = n + 1 + 1 from rfl]
  simp only [ht, hc]
  push_cast
  ring

theorem t1 : OMA.S_oeis_a269437.terms 1 = 28 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, ht, hc]
  norm_num
theorem t2 : OMA.S_oeis_a269437.terms 2 = 222 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ht, hc]
  norm_num
theorem t3 : OMA.S_oeis_a269437.terms 3 = 964 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, ht, hc]
  norm_num
theorem t4 : OMA.S_oeis_a269437.terms 4 = 2995 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, ht, hc]
  norm_num
theorem t5 : OMA.S_oeis_a269437.terms 5 = 7536 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, ht, hc]
  norm_num
theorem t6 : OMA.S_oeis_a269437.terms 6 = 16408 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, ht, hc]
  norm_num

theorem key (n : ℕ) : OMA.S_oeis_a269437.terms n
      + (-6) * (if 1 ≤ n then OMA.S_oeis_a269437.terms (n - 1) else 0)
      + (15) * (if 2 ≤ n then OMA.S_oeis_a269437.terms (n - 2) else 0)
      + (-20) * (if 3 ≤ n then OMA.S_oeis_a269437.terms (n - 3) else 0)
      + (15) * (if 4 ≤ n then OMA.S_oeis_a269437.terms (n - 4) else 0)
      + (-6) * (if 5 ≤ n then OMA.S_oeis_a269437.terms (n - 5) else 0)
      + (1) * (if 6 ≤ n then OMA.S_oeis_a269437.terms (n - 6) else 0)
      = (28) * (if n = 1 then 1 else 0) + (54) * (if n = 2 then 1 else 0) + (52) * (if n = 3 then 1 else 0) + (-19) * (if n = 4 then 1 else 0) + (6) * (if n = 5 then 1 else 0) + (-1) * (if n = 6 then 1 else 0) := by
  by_cases hn : n < 7
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    · norm_num [t0]
    · norm_num [t1, t0]
    · norm_num [t2, t1, t0]
    · norm_num [t3, t2, t1, t0]
    · norm_num [t4, t3, t2, t1, t0]
    · norm_num [t5, t4, t3, t2, t1, t0]
    · norm_num [t6, t5, t4, t3, t2, t1, t0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simp only [if_pos (show 1 ≤ m + 7 by omega), if_pos (show 2 ≤ m + 7 by omega), if_pos (show 3 ≤ m + 7 by omega), if_pos (show 4 ≤ m + 7 by omega), if_pos (show 5 ≤ m + 7 by omega), if_pos (show 6 ≤ m + 7 by omega), if_neg (show ¬m + 7 = 1 by omega), if_neg (show ¬m + 7 = 2 by omega), if_neg (show ¬m + 7 = 3 by omega), if_neg (show ¬m + 7 = 4 by omega), if_neg (show ¬m + 7 = 5 by omega), if_neg (show ¬m + 7 = 6 by omega)]
    rw [show m + 7 - 1 = m + 6 from by omega, show m + 7 - 2 = m + 5 from by omega, show m + 7 - 3 = m + 4 from by omega, show m + 7 - 4 = m + 3 from by omega, show m + 7 - 5 = m + 2 from by omega, show m + 7 - 6 = m + 1 from by omega]
    linear_combination hrec m

end Rep269437

theorem OMA.solution : type_of% @OMA.S_oeis_a269437.main := by
  refine ⟨Rep269437.hc, Rep269437.hrec, ?_⟩
  show (1 - PowerSeries.X) ^ 6 * PowerSeries.mk OMA.S_oeis_a269437.terms = (PowerSeries.X * (28 + 54 * PowerSeries.X + 52 * PowerSeries.X ^ 2 - 19 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) : PowerSeries ℚ)
  have km20 : (PowerSeries.C (-20 : ℚ) : PowerSeries ℚ) = (-20 : PowerSeries ℚ) := by
    rw [map_neg]
    first
      | exact congrArg Neg.neg (map_ofNat _ _)
      | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
      | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 20)
      | norm_num
  have km19 : (PowerSeries.C (-19 : ℚ) : PowerSeries ℚ) = (-19 : PowerSeries ℚ) := by
    rw [map_neg]
    first
      | exact congrArg Neg.neg (map_ofNat _ _)
      | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
      | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 19)
      | norm_num
  have km6 : (PowerSeries.C (-6 : ℚ) : PowerSeries ℚ) = (-6 : PowerSeries ℚ) := by
    rw [map_neg]
    first
      | exact congrArg Neg.neg (map_ofNat _ _)
      | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
      | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 6)
      | norm_num
  have km1 : (PowerSeries.C (-1 : ℚ) : PowerSeries ℚ) = (-1 : PowerSeries ℚ) := by simp
  have k1 : (PowerSeries.C (1 : ℚ) : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by simp
  have k6 : (PowerSeries.C (6 : ℚ) : PowerSeries ℚ) = (6 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat PowerSeries.C _
      | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 6
      | norm_num
  have k15 : (PowerSeries.C (15 : ℚ) : PowerSeries ℚ) = (15 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat PowerSeries.C _
      | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 15
      | norm_num
  have k28 : (PowerSeries.C (28 : ℚ) : PowerSeries ℚ) = (28 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat PowerSeries.C _
      | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 28
      | norm_num
  have k52 : (PowerSeries.C (52 : ℚ) : PowerSeries ℚ) = (52 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat PowerSeries.C _
      | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 52
      | norm_num
  have k54 : (PowerSeries.C (54 : ℚ) : PowerSeries ℚ) = (54 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat PowerSeries.C _
      | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 54
      | norm_num
  have el : (1 - PowerSeries.X) ^ 6 * PowerSeries.mk OMA.S_oeis_a269437.terms
      = PowerSeries.C (1 : ℚ) * PowerSeries.mk OMA.S_oeis_a269437.terms
      + PowerSeries.C (-6 : ℚ) * (PowerSeries.mk OMA.S_oeis_a269437.terms * PowerSeries.X ^ 1)
      + PowerSeries.C (15 : ℚ) * (PowerSeries.mk OMA.S_oeis_a269437.terms * PowerSeries.X ^ 2)
      + PowerSeries.C (-20 : ℚ) * (PowerSeries.mk OMA.S_oeis_a269437.terms * PowerSeries.X ^ 3)
      + PowerSeries.C (15 : ℚ) * (PowerSeries.mk OMA.S_oeis_a269437.terms * PowerSeries.X ^ 4)
      + PowerSeries.C (-6 : ℚ) * (PowerSeries.mk OMA.S_oeis_a269437.terms * PowerSeries.X ^ 5)
      + PowerSeries.C (1 : ℚ) * (PowerSeries.mk OMA.S_oeis_a269437.terms * PowerSeries.X ^ 6) := by
    simp only [km20, km19, km6, km1, k1, k6, k15, k28, k52, k54]
    ring
  have er : (PowerSeries.X * (28 + 54 * PowerSeries.X + 52 * PowerSeries.X ^ 2 - 19 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) : PowerSeries ℚ)
      = PowerSeries.C (28 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (54 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (52 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.C (-19 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (6 : ℚ) * PowerSeries.X ^ 5 + PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ 6 := by
    simp only [km20, km19, km6, km1, k1, k6, k15, k28, k52, k54]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  linear_combination Rep269437.key n
