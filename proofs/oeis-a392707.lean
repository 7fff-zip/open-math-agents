import OMAStatements.S_oeis_a392707
import Mathlib

/-! Proof by a bijection through difference lists. Write a weakly increasing list of parts
`q₁ ≤ … ≤ q_k` with partial alternating sums `s_j = q_j - s_{j-1}` (`s₀ = 0`), and let
`t_j = s_j - s_{j-1}`. Then `q_j = 2 s_{j-1} + t_j`; recursively
`toQ (a :: t) = a :: (toQ t).map (· + 2a)`, and `0 < s₁ < … < s_k` iff every `t_j ≥ 1`.
On the other side, `t` encodes the odd partition with `t_j` copies of `2(k - j) + 1`
(`toB (a :: t) = replicate a (2|t| + 1) + toB t`); all `t_j ≥ 1` is exactly the condition that
the odd parts present are `1, 3, …, 2k - 1`. Both encodings preserve `n = ∑ (2(k-j)+1) t_j`. -/

namespace OMA.P_a392707
open OMA.S_oeis_a392707

/-! ### The two encodings -/

def toQ : List ℕ → List ℕ
  | [] => []
  | a :: t => a :: (toQ t).map (· + 2 * a)

def toB : List ℕ → Multiset ℕ
  | [] => 0
  | a :: t => Multiset.replicate a (2 * t.length + 1) + toB t

lemma sum_map_add_const (L : List ℕ) (c : ℕ) : (L.map (· + c)).sum = L.sum + L.length * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

lemma toQ_length : ∀ t : List ℕ, (toQ t).length = t.length
  | [] => rfl
  | a :: t => by simp [toQ, toQ_length t]

lemma toQ_sum : ∀ t : List ℕ, (toQ t).sum = (toB t).sum
  | [] => rfl
  | a :: t => by
    simp only [toQ, toB, List.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      sum_map_add_const, toQ_sum t, toQ_length]
    ring

/-! ### Partial alternating sums of `toQ t` -/

lemma pas0Aux_shift : ∀ (R : List ℕ) (d : ℤ) (c : ℕ),
    pas0Aux (d + c) (R.map (· + 2 * c)) = (pas0Aux d R).map (· + (c : ℤ))
  | [], _, _ => rfl
  | x :: R, d, c => by
    simp only [List.map_cons, pas0Aux]
    have e : ((x + 2 * c : ℕ) : ℤ) - (d + c) = ((x : ℤ) - d) + c := by push_cast; ring
    rw [e, pas0Aux_shift R]

lemma pas0_cons (a : ℕ) (R : List ℕ) :
    pas0 (a :: R.map (· + 2 * a)) = (a : ℤ) :: (pas0 R).map (· + (a : ℤ)) := by
  have h := pas0Aux_shift R 0 a
  rw [zero_add] at h
  unfold pas0
  simp only [pas0Aux, sub_zero]
  rw [h]

lemma pw_cons_iff (a : ℕ) (L : List ℤ) :
    ((0 : ℤ) :: (a : ℤ) :: L.map (· + (a : ℤ))).Pairwise (· < ·) ↔
      0 < a ∧ ((0 : ℤ) :: L).Pairwise (· < ·) := by
  simp only [List.pairwise_cons, List.mem_cons, List.mem_map, List.pairwise_map,
    add_lt_add_iff_right]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have ha : (0 : ℤ) < a := h0 a (Or.inl rfl)
    refine ⟨by exact_mod_cast ha, fun y hy => ?_, h2⟩
    have := h1 (y + a) ⟨y, hy, rfl⟩
    linarith
  · rintro ⟨ha, h1, h2⟩
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    refine ⟨fun y hy => ?_, fun y hy => ?_, h2⟩
    · rcases hy with rfl | ⟨z, hz, rfl⟩
      · exact ha'
      · have := h1 z hz; linarith
    · obtain ⟨z, hz, rfl⟩ := hy
      have := h1 z hz; linarith

lemma cond_toQ : ∀ t : List ℕ, ((0 : ℤ) :: pas0 (toQ t)).Pairwise (· < ·) ↔ ∀ x ∈ t, 1 ≤ x
  | [] => by simp [toQ, pas0, pas0Aux]
  | a :: t => by
    rw [toQ, pas0_cons, pw_cons_iff, cond_toQ t, List.forall_mem_cons]
    exact Iff.rfl

lemma toQ_sorted : ∀ t : List ℕ, (toQ t).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | a :: t => by
    rw [toQ, List.pairwise_cons, List.pairwise_map]
    refine ⟨fun y hy => ?_, List.Pairwise.imp (fun h => by omega) (toQ_sorted t)⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    omega

lemma toQ_pos (t : List ℕ) (ht : ∀ x ∈ t, 1 ≤ x) : ∀ x ∈ toQ t, 0 < x := by
  cases t with
  | nil => simp [toQ]
  | cons a t =>
    intro x hx
    have ha := ht a (List.mem_cons_self ..)
    rw [toQ, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      omega

lemma toQ_inj : ∀ t u : List ℕ, toQ t = toQ u → t = u
  | [], [], _ => rfl
  | [], b :: u, h => by simp [toQ] at h
  | a :: t, [], h => by simp [toQ] at h
  | a :: t, b :: u, h => by
    simp only [toQ, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := List.map_injective_iff.mpr (add_left_injective (2 * a)) h2
    rw [toQ_inj t u this]

lemma ge_of_cond (a : ℕ) (rest : List ℕ) (hs : (a :: rest).Pairwise (· ≤ ·))
    (hc : ((0 : ℤ) :: pas0 (a :: rest)).Pairwise (· < ·)) : ∀ x ∈ rest, 2 * a < x := by
  cases rest with
  | nil => simp
  | cons b r =>
    have hc' : ((0 : ℤ) :: (a : ℤ) :: ((b : ℤ) - a) :: pas0Aux ((b : ℤ) - a) r).Pairwise (· < ·) := by
      simpa [pas0, pas0Aux] using hc
    have hb : (a : ℤ) < (b : ℤ) - a :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hc').2).1 _ (List.mem_cons_self ..)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 x hx
      omega

lemma toQ_surj : ∀ (n : ℕ) (q : List ℕ), q.length = n → q.Pairwise (· ≤ ·) →
    ((0 : ℤ) :: pas0 q).Pairwise (· < ·) → ∃ t, toQ t = q
  | _, [], _, _, _ => ⟨[], rfl⟩
  | 0, _ :: _, hl, _, _ => by simp at hl
  | n + 1, a :: rest, hl, hs, hc => by
    have hge := ge_of_cond a rest hs hc
    have hR : rest = (rest.map (· - 2 * a)).map (· + 2 * a) := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id rest]
      exact List.map_congr_left (fun x hx => by have := hge x hx; simp; omega)
    rw [hR, pas0_cons, pw_cons_iff] at hc
    rw [hR, List.pairwise_cons, List.pairwise_map] at hs
    have hl' : (rest.map (· - 2 * a)).length = n := by simp at hl ⊢; exact hl
    obtain ⟨t, ht⟩ := toQ_surj n _ hl' (List.Pairwise.imp (fun h => by omega) hs.2) hc.2
    exact ⟨a :: t, by rw [toQ, ht, ← hR]⟩

lemma sort_coe_of_asc (M : List ℕ) (hM : M.Pairwise (· ≤ ·)) :
    (M : Multiset ℕ).sort (· ≤ ·) = M := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using hM)

/-! ### The odd-part side -/

lemma toB_lt : ∀ (t : List ℕ), ∀ x ∈ toB t, x % 2 = 1 ∧ x < 2 * t.length
  | [] => by simp [toB]
  | a :: t => by
    intro x hx
    simp only [toB, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · simp only [List.length_cons]; omega
    · have := toB_lt t x hx; simp only [List.length_cons]; omega

lemma mem_toB (t : List ℕ) (ht : ∀ y ∈ t, 1 ≤ y) (x : ℕ) :
    x ∈ toB t ↔ x % 2 = 1 ∧ x < 2 * t.length := by
  induction t with
  | nil => simp [toB]
  | cons a t ih =>
    simp only [toB, Multiset.mem_add, Multiset.mem_replicate, List.length_cons]
    rw [ih (fun y hy => ht y (List.mem_cons_of_mem a hy))]
    have := ht a (List.mem_cons_self ..)
    constructor
    · rintro (⟨_, rfl⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1, h2⟩
      by_cases h : x = 2 * t.length + 1
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr ⟨h1, by omega⟩

lemma toB_inj_len : ∀ t u : List ℕ, t.length = u.length → toB t = toB u → t = u
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: t, b :: u, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [toB] at h
    have c := congrArg (Multiset.count (2 * u.length + 1)) h
    rw [hl] at h
    simp only [Multiset.count_add, hl, Multiset.count_replicate_self] at c
    have z1 : Multiset.count (2 * u.length + 1) (toB t) = 0 :=
      Multiset.count_eq_zero.mpr (fun hm => by have := toB_lt t _ hm; omega)
    have z2 : Multiset.count (2 * u.length + 1) (toB u) = 0 :=
      Multiset.count_eq_zero.mpr (fun hm => by have := toB_lt u _ hm; omega)
    rw [z1, z2, add_zero, add_zero] at c
    subst c
    rw [toB_inj_len t u hl (add_left_cancel h)]

lemma len_eq (t u : List ℕ) (ht : ∀ y ∈ t, 1 ≤ y) (hu : ∀ y ∈ u, 1 ≤ y) (h : toB t = toB u) :
    t.length = u.length := by
  have key : ∀ x, (x % 2 = 1 ∧ x < 2 * t.length) ↔ (x % 2 = 1 ∧ x < 2 * u.length) := fun x => by
    rw [← mem_toB t ht, ← mem_toB u hu, h]
  rcases Nat.lt_trichotomy t.length u.length with hlt | heq | hgt
  · have := (key (2 * u.length - 1)).mpr ⟨by omega, by omega⟩; omega
  · exact heq
  · have := (key (2 * t.length - 1)).mp ⟨by omega, by omega⟩; omega

def fromB (M : Multiset ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => M.count (2 * k + 1) :: fromB M k

lemma fromB_length (M : Multiset ℕ) : ∀ k, (fromB M k).length = k
  | 0 => rfl
  | k + 1 => by simp [fromB, fromB_length M k]

lemma mem_fromB (M : Multiset ℕ) : ∀ k x, x ∈ fromB M k ↔ ∃ i < k, x = M.count (2 * i + 1)
  | 0, x => by simp [fromB]
  | k + 1, x => by
    rw [fromB, List.mem_cons, mem_fromB M k x]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = k
      · subst h; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

lemma toB_fromB (M : Multiset ℕ) (hM : ∀ x ∈ M, x % 2 = 1) :
    ∀ k, toB (fromB M k) = M.filter (· < 2 * k)
  | 0 => by simp [fromB, toB]
  | k + 1 => by
    rw [fromB, toB, fromB_length, toB_fromB M hM k]
    ext y
    simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    by_cases hk : y = 2 * k + 1
    · subst hk
      split_ifs <;> omega
    by_cases hy : y ∈ M
    · have := hM y hy
      split_ifs <;> omega
    · rw [Multiset.count_eq_zero.mpr hy]
      split_ifs <;> omega

lemma toB_dropWhile : ∀ L : List ℕ, toB (L.dropWhile (· = 0)) = toB L
  | [] => rfl
  | a :: L => by
    rw [List.dropWhile_cons]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      subst h
      rw [toB_dropWhile L]
      simp [toB]
    · rfl

lemma dropWhile_pos (M : Multiset ℕ) (hM : ∀ x ∈ M, ∀ y, y % 2 = 1 → y ≤ x → y ∈ M) :
    ∀ k, ∀ x ∈ (fromB M k).dropWhile (· = 0), 1 ≤ x
  | 0 => by simp [fromB]
  | k + 1 => by
    rw [fromB, List.dropWhile_cons]
    split_ifs with h
    · exact dropWhile_pos M hM k
    · simp only [decide_eq_true_eq] at h
      have hk : 2 * k + 1 ∈ M := Multiset.count_ne_zero.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · obtain ⟨i, hi, rfl⟩ := (mem_fromB M k x).mp hx
        exact Multiset.count_pos.mpr (hM _ hk (2 * i + 1) (by omega) (by omega))

/-! ### The bijections -/

variable (n : ℕ)

def T := {t : List ℕ // (∀ x ∈ t, 1 ≤ x) ∧ (toB t).sum = n}
def A := {p : Nat.Partition n // ((0 : ℤ) :: pas0 (p.parts.sort (· ≤ ·))).Pairwise (· < ·)}
def B := {r : Nat.Partition n //
    (∀ x ∈ r.parts, Odd x) ∧ (∀ x ∈ r.parts, ∀ y : ℕ, Odd y → y ≤ x → y ∈ r.parts)}

def fA (x : T n) : A n :=
  ⟨⟨(toQ x.1 : Multiset ℕ), fun {i} hi => toQ_pos x.1 x.2.1 i (Multiset.mem_coe.mp hi),
    by rw [Multiset.sum_coe, toQ_sum, x.2.2]⟩,
   by
    show ((0 : ℤ) :: pas0 (((toQ x.1 : List ℕ) : Multiset ℕ).sort (· ≤ ·))).Pairwise (· < ·)
    rw [sort_coe_of_asc _ (toQ_sorted _)]
    exact (cond_toQ x.1).mpr x.2.1⟩

lemma fA_bij : Function.Bijective (fA n) := by
  constructor
  · intro x y hxy
    have h1 : ((toQ x.1 : List ℕ) : Multiset ℕ) = (toQ y.1 : Multiset ℕ) := by
      have := congrArg (fun z : A n => z.1.parts) hxy
      simpa [fA] using this
    have h2 : toQ x.1 = toQ y.1 := by
      rw [← sort_coe_of_asc _ (toQ_sorted x.1), ← sort_coe_of_asc (toQ y.1) (toQ_sorted y.1), h1]
    exact Subtype.ext (toQ_inj _ _ h2)
  · rintro ⟨p, hp⟩
    obtain ⟨t, ht⟩ := toQ_surj _ (p.parts.sort (· ≤ ·)) rfl (Multiset.pairwise_sort _ _) hp
    have hpos : ∀ x ∈ t, 1 ≤ x := (cond_toQ t).mp (by rw [ht]; exact hp)
    have hsum : (toB t).sum = n := by
      rw [← toQ_sum, ht]
      have := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≤ ·))
      rw [Multiset.sum_coe] at this
      rw [this, p.parts_sum]
    refine ⟨⟨t, hpos, hsum⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
    show ((toQ t : List ℕ) : Multiset ℕ) = p.parts
    rw [ht, Multiset.sort_eq]

def fB (x : T n) : B n :=
  ⟨⟨toB x.1, fun {i} hi => by have := toB_lt x.1 i hi; omega, x.2.2⟩,
   fun y hy => Nat.odd_iff.mpr (toB_lt x.1 y hy).1,
   fun y hy z hz hzy => (mem_toB x.1 x.2.1 z).mpr
     ⟨Nat.odd_iff.mp hz, by have := (toB_lt x.1 y hy).2; omega⟩⟩

lemma fB_bij : Function.Bijective (fB n) := by
  constructor
  · intro x y hxy
    have h1 : toB x.1 = toB y.1 := by
      have := congrArg (fun z : B n => z.1.parts) hxy
      simpa [fB] using this
    exact Subtype.ext (toB_inj_len _ _ (len_eq _ _ x.2.1 y.2.1 h1) h1)
  · rintro ⟨r, hodd, hdown⟩
    have hM : ∀ x ∈ r.parts, x % 2 = 1 := fun x hx => Nat.odd_iff.mp (hodd x hx)
    have hM' : ∀ x ∈ r.parts, ∀ y, y % 2 = 1 → y ≤ x → y ∈ r.parts :=
      fun x hx y hy hyx => hdown x hx y (Nat.odd_iff.mpr hy) hyx
    have hB : toB ((fromB r.parts n).dropWhile (· = 0)) = r.parts := by
      rw [toB_dropWhile, toB_fromB _ hM]
      refine Multiset.filter_eq_self.mpr fun x hx => ?_
      have := Nat.Partition.le_of_mem_parts hx
      have := r.parts_pos hx
      omega
    refine ⟨⟨(fromB r.parts n).dropWhile (· = 0), dropWhile_pos _ hM' n, by rw [hB, r.parts_sum]⟩,
      Subtype.ext (Nat.Partition.ext ?_)⟩
    exact hB

theorem result : type_of% @OMA.S_oeis_a392707.main := by
  intro n _
  unfold a392707Count a053251Count
  show Nat.card (A n) = Nat.card (B n)
  rw [← Nat.card_eq_of_bijective (fA n) (fA_bij n), ← Nat.card_eq_of_bijective (fB n) (fB_bij n)]

end OMA.P_a392707

theorem OMA.solution : type_of% @OMA.S_oeis_a392707.main := OMA.P_a392707.result
