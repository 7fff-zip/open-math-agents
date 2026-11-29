import OMAStatements.S_mo_510861
import Mathlib

namespace OMA.P_mo_510861
open OMA.S_mo_510861 Finset

def BB : ℕ := 2 ^ 80

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (words m).map (false :: ·) ++ (words m).map (true :: ·)

theorem words_len : ∀ m, ∀ l ∈ words m, l.length = m := by
  intro m
  induction m with
  | zero => intro l hl; simp [words] at hl; simp [hl]
  | succ m ih =>
    intro l hl
    simp only [words, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;> simp [ih l' hl']

theorem sum_fun (m : ℕ) (G : List Bool → ℕ) :
    ∑ v : Fin m → Bool, G (List.ofFn v) = ((words m).map G).sum := by
  induction m generalizing G with
  | zero => simp [words]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih (fun l => G (true :: l)), ih (fun l => G (false :: l))]
    simp only [words, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    ring

theorem words_add (a b : ℕ) (G : List Bool → ℕ) :
    ((words (a + b)).map G).sum = ((words a).map (fun p => ((words b).map (fun g => G (p ++ g))).sum)).sum := by
  induction a generalizing G with
  | zero => simp [words]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [words, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    rw [ih (fun l => G (false :: l)), ih (fun l => G (true :: l))]
    simp [List.cons_append]

def cnt1 : List Bool → ℕ
  | [] => 0
  | c :: l => cnt1 l + if c then 1 else 0

def lead6 : List Bool → ℕ
  | [] => 0
  | c :: l => if c then min (lead6 l + 1) 6 else 0

def fw : List Bool → ℕ
  | [] => 0
  | c :: l => fw l + if c = true ∧ lead6 l = 6 then 1 else 0

def runB : List Bool → ℕ → ℕ × ℕ
  | [], r => (r, 0)
  | c :: x, r => ((if c then min ((runB x r).1 + 1) 6 else 0),
      (runB x r).2 + if c = true ∧ (runB x r).1 = 6 then 1 else 0)

theorem cnt1_append (x y : List Bool) : cnt1 (x ++ y) = cnt1 x + cnt1 y := by
  induction x with
  | nil => simp [cnt1]
  | cons c x ih => simp only [List.cons_append, cnt1, ih]; ring

theorem run_append (x y : List Bool) :
    lead6 (x ++ y) = (runB x (lead6 y)).1 ∧ fw (x ++ y) = fw y + (runB x (lead6 y)).2 := by
  induction x with
  | nil => simp [runB]
  | cons c x ih =>
    simp only [List.cons_append, lead6, fw, runB, ih.1, ih.2]
    exact ⟨trivial, by ring⟩

theorem lead6_le (l : List Bool) : lead6 l ≤ 6 := by
  cases l with
  | nil => simp [lead6]
  | cons c l => simp only [lead6]; split_ifs <;> omega

theorem lead6_spec : ∀ (l : List Bool) (m : ℕ), m ≤ 6 →
    (m ≤ lead6 l ↔ ∀ j < m, l.getD j false = true) := by
  intro l
  induction l with
  | nil =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp
    · simp only [lead6, List.getD_nil]
      constructor
      · intro h'; omega
      · intro h'; exact absurd (h' 0 h) (by simp)
  | cons c l ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have ih' := ih m' (by omega)
      have hl := lead6_le l
      constructor
      · intro h1 j hj
        cases c
        · simp [lead6] at h1
        · simp only [lead6, if_true] at h1
          rcases j with _ | j
          · simp
          · simp only [List.getD_cons_succ]
            exact ih'.mp (by omega) j (by omega)
      · intro h1
        have hc : c = true := by simpa using h1 0 (by omega)
        subst hc
        have : m' ≤ lead6 l := ih'.mpr (fun j hj => by simpa using h1 (j + 1) (by omega))
        simp only [lead6, if_true]
        omega

def win (l : List Bool) (i : ℕ) : Bool := (List.range 7).all (fun j => l.getD (i + j) false)

theorem win_iff (l : List Bool) (i : ℕ) : win l i = true ↔ ∀ j < 7, l.getD (i + j) false = true := by
  simp [win, List.all_eq_true]

theorem fw_spec : ∀ l : List Bool, fw l = ∑ i ∈ range l.length, if win l i then 1 else 0 := by
  intro l
  induction l with
  | nil => simp [fw]
  | cons c l ih =>
    rw [List.length_cons, Finset.sum_range_succ', fw, ih]
    have hs : ∑ i ∈ range l.length, (if win (c :: l) (i + 1) = true then 1 else 0) =
        ∑ i ∈ range l.length, (if win l i = true then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have : win (c :: l) (i + 1) = win l i := by
        unfold win
        congr 1
        funext j
        rw [show i + 1 + j = (i + j) + 1 by omega, List.getD_cons_succ]
      rw [this]
    have key : win (c :: l) 0 = true ↔ (c = true ∧ lead6 l = 6) := by
      rw [win_iff, show lead6 l = 6 ↔ 6 ≤ lead6 l by have := lead6_le l; omega,
        lead6_spec l 6 le_rfl]
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
        have := h (j + 1) (by omega)
        simpa using this
      · rintro ⟨h1, h2⟩ j hj
        rcases j with _ | j
        · simpa using h1
        · simp only [zero_add, List.getD_cons_succ]; exact h2 j (by omega)
    have h0 : (if win (c :: l) 0 = true then 1 else 0) = if c = true ∧ lead6 l = 6 then 1 else 0 := by
      by_cases hk : c = true ∧ lead6 l = 6
      · rw [if_pos hk, if_pos (key.mpr hk)]
      · rw [if_neg hk, if_neg (fun h => hk (key.mp h))]
    rw [hs, h0]

def Val (m r : ℕ) (Φ : ℕ → ℕ) : ℕ :=
  ((words m).map (fun g => BB ^ cnt1 g * (1 + BB) ^ (runB g r).2 * Φ (runB g r).1)).sum

def Tf (Φ : ℕ → ℕ) (s : ℕ) : ℕ := Φ 0 + BB * (if s = 6 then 1 + BB else 1) * Φ (min (s + 1) 6)

theorem val_succ (m r : ℕ) (Φ : ℕ → ℕ) : Val (m + 1) r Φ = Val m r (Tf Φ) := by
  unfold Val
  simp only [words, List.map_append, List.map_map, List.sum_append, Function.comp_def]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro g _
  simp only [cnt1, runB, Tf]
  split_ifs <;> simp_all <;> ring

theorem val_iter (m r : ℕ) (Φ : ℕ → ℕ) : Val m r Φ = (Tf^[m] Φ) r := by
  induction m generalizing Φ with
  | zero => simp [Val, words, runB, cnt1]
  | succ m ih => rw [val_succ, ih, Function.iterate_succ_apply]

def stepL (l : List ℕ) : List ℕ :=
  (List.range 7).map (fun s => l.getD 0 0 + BB * (if s = 6 then 1 + BB else 1) * l.getD (min (s + 1) 6) 0)

theorem stepL_iter (m : ℕ) (Φ : ℕ → ℕ) : ∀ s ≤ 6,
    (Tf^[m] Φ) s = ((stepL^[m] ((List.range 7).map Φ)).getD s 0) := by
  induction m with
  | zero =>
    intro s hs
    simp [List.getD_eq_getElem?_getD, List.getElem?_range (show s < 7 by omega)]
  | succ m ih =>
    intro s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e : ∀ l : List ℕ, (stepL l).getD s 0 =
        l.getD 0 0 + BB * (if s = 6 then 1 + BB else 1) * l.getD (min (s + 1) 6) 0 := by
      intro l
      simp [stepL, List.getD_eq_getElem?_getD, List.getElem?_range (show s < 7 by omega)]
    rw [e, Tf, ih 0 (by omega), ih (min (s + 1) 6) (by omega)]

/-- the computable total -/
def totC : ℕ :=
  ((words 6).map (fun p => BB ^ cnt1 p * (1 + BB) ^ fw p *
    (stepL^[31] ((List.range 7).map (fun s => (1 + BB) ^ (runB p s).2))).getD (lead6 p) 0)).sum

def G (l : List Bool) : ℕ := BB ^ cnt1 l * (1 + BB) ^ fw (l ++ l.take 6)

theorem tot_eq_gen (b : ℕ) : ((words (6 + b)).map G).sum =
    ((words 6).map (fun p => BB ^ cnt1 p * (1 + BB) ^ fw p *
      (stepL^[b] ((List.range 7).map (fun s => (1 + BB) ^ (runB p s).2))).getD (lead6 p) 0)).sum := by
  rw [words_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hlen := words_len 6 p hp
  have hsplit : ∀ g ∈ words b, G (p ++ g) =
      BB ^ cnt1 p * (1 + BB) ^ fw p * (BB ^ cnt1 g * (1 + BB) ^ (runB g (lead6 p)).2 *
        (fun s => (1 + BB) ^ (runB p s).2) (runB g (lead6 p)).1) := by
    intro g _
    unfold G
    have ht : (p ++ g).take 6 = p := by
      exact List.take_left' hlen
    rw [ht, List.append_assoc, cnt1_append]
    have h1 := run_append p (g ++ p)
    have h2 := run_append g p
    rw [h1.2, h2.2, h2.1]
    ring
  rw [List.map_congr_left hsplit, List.sum_map_mul_left]
  have hv := val_iter b (lead6 p) (fun s => (1 + BB) ^ (runB p s).2)
  rw [stepL_iter b _ _ (lead6_le p)] at hv
  unfold Val at hv
  rw [hv]

theorem tot_eq : ((words 37).map G).sum = totC := tot_eq_gen 31

theorem d20 : totC / BB ^ 20 % BB = 20460575203 := by decide +kernel
theorem d23 : totC / BB ^ 23 % BB = 19032020632 := by decide +kernel
theorem d24 : totC / BB ^ 24 % BB = 19150191972 := by decide +kernel

end OMA.P_mo_510861

namespace OMA.P_mo_510861
open OMA.S_mo_510861 Finset

/-- the vertex set W(A): indices i whose whole window lies in A -/
noncomputable def W (A : Finset (Fin 37)) : Finset (Fin 37) := by
  classical
  exact univ.filter (fun i : Fin 37 => ∀ j ≤ 6, ∀ h : 0 < 37, (⟨(i.val + j) % 37, Nat.mod_lt _ h⟩ : Fin 37) ∈ A)

theorem finset_bridge (n : ℕ) (F : Finset (Fin n) → ℕ) :
    ∑ A, F A = ∑ v : Fin n → Bool, F (univ.filter (fun i => v i = true)) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun v => univ.filter (fun i => v i = true)
      invFun := fun A i => decide (i ∈ A)
      left_inv := by intro v; funext i; simp
      right_inv := by intro A; ext i; simp }
  exact (e.sum_comp F).symm

theorem cnt1_ofFn : ∀ (m : ℕ) (v : Fin m → Bool),
    cnt1 (List.ofFn v) = ∑ i, if v i = true then 1 else 0 := by
  intro m
  induction m with
  | zero => intro v; simp [cnt1]
  | succ m ih =>
    intro v
    rw [List.ofFn_succ, cnt1, ih, Fin.sum_univ_succ]
    ring

theorem getU (v : Fin 37 → Bool) (i j : ℕ) (hi : i < 37) (hj : j < 7) :
    (List.ofFn v ++ (List.ofFn v).take 6).getD (i + j) false =
      v ⟨(i + j) % 37, Nat.mod_lt _ (by norm_num)⟩ := by
  by_cases h : i + j < 37
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    congr 1; ext; simp [Nat.mod_eq_of_lt h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_ofFn]
    congr 1; ext; simp; omega

theorem W_card (v : Fin 37 → Bool) :
    #(W (univ.filter (fun i => v i = true))) = fw (List.ofFn v ++ (List.ofFn v).take 6) := by
  rw [fw_spec]
  have hl : (List.ofFn v ++ (List.ofFn v).take 6).length = 37 + 6 := by simp
  rw [hl, Finset.sum_range_add]
  have hz : ∑ x ∈ range 6, (if win (List.ofFn v ++ (List.ofFn v).take 6) (37 + x) = true then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [if_neg]
    rw [win_iff]
    intro h
    have := h 6 (by omega)
    rw [List.getD_eq_default _ _ (by simp at hx ⊢)] at this
    exact absurd this (by simp)
  rw [hz, add_zero, W, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if win (List.ofFn v ++ (List.ofFn v).take 6) i = true then 1 else 0) 37]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  rw [win_iff]
  constructor
  · intro h j hj
    rw [getU v i.val j i.isLt (by omega)]
    have := h j (by omega) (by norm_num)
    simpa using this
  · intro h j hj _
    have := h j (by omega)
    rw [getU v i.val j i.isLt (by omega)] at this
    simpa using this

theorem sumA_eq : ∑ A : Finset (Fin 37), BB ^ #A * (1 + BB) ^ #(W A) = totC := by
  rw [finset_bridge 37 (fun A => BB ^ #A * (1 + BB) ^ #(W A))]
  rw [← tot_eq, ← sum_fun 37 G]
  apply Finset.sum_congr rfl
  intro v _
  unfold G
  rw [W_card, cnt1_ofFn, Finset.card_filter]

theorem rank_eq (r : ℕ) : rankCount 37 6 r =
    ∑ A : Finset (Fin 37), if #A ≤ r then (#(W A)).choose (r - #A) else 0 := by
  classical
  unfold rankCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.card_filter]
  split_ifs with hA
  · rw [← Finset.card_powersetCard]
    congr 1
    ext B
    rw [mem_filter, mem_powersetCard]
    have hw : ∀ i, i ∈ W A ↔ ∀ j ≤ 6, ∀ h : 0 < 37, (⟨(i.val + j) % 37, Nat.mod_lt _ h⟩ : Fin 37) ∈ A := by
      intro i; unfold W; simp
    constructor
    · rintro ⟨-, h1, h2⟩
      dsimp only at h2
      refine ⟨fun i hi => (hw i).mpr (h1 i hi), by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨mem_univ _, fun i hi => (hw i).mp (h1 hi), ?_⟩
      show #A + #B = r
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ h
    obtain ⟨-, h⟩ := h
    dsimp only at h
    omega

open Polynomial in
noncomputable def P : ℕ[X] := ∑ A : Finset (Fin 37), X ^ #A * (1 + X) ^ #(W A)

open Polynomial in
theorem P_coeff (r : ℕ) : P.coeff r = rankCount 37 6 r := by
  rw [rank_eq, P, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro A _
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow, Nat.cast_id]

theorem rank_le (r : ℕ) : rankCount 37 6 r ≤ 2 ^ 74 := by
  classical
  unfold rankCount
  calc _ ≤ #(univ : Finset (Finset (Fin 37) × Finset (Fin 37))) := Finset.card_filter_le _ _
    _ = 2 ^ 74 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_finset]

theorem rank_zero (r : ℕ) (hr : 74 < r) : rankCount 37 6 r = 0 := by
  classical
  unfold rankCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  have h1 : #p.1 ≤ 37 := by simpa using Finset.card_le_univ p.1
  have h2 : #p.2 ≤ 37 := by simpa using Finset.card_le_univ p.2
  omega

theorem low_lt (c : ℕ → ℕ) (B : ℕ) (hc : ∀ i, c i < B) :
    ∀ r, ∑ i ∈ range r, c i * B ^ i < B ^ r ∨ r = 0 := by
  intro r
  induction r with
  | zero => right; rfl
  | succ r ih =>
    left
    rw [Finset.sum_range_succ, pow_succ]
    rcases ih with ih | ih
    · have h1 : (c r + 1) * B ^ r ≤ B * B ^ r := Nat.mul_le_mul_right _ (hc r)
      nlinarith
    · subst ih; simpa using hc 0

theorem low_le (c : ℕ → ℕ) (B : ℕ) (hc : ∀ i, c i < B) (r : ℕ) :
    ∑ i ∈ range r, c i * B ^ i < B ^ r := by
  rcases low_lt c B hc r with h | h
  · exact h
  · subst h; simp

theorem digit (c : ℕ → ℕ) (B : ℕ) (hc : ∀ i, c i < B) (r N : ℕ) (hr : r < N) :
    (∑ i ∈ range N, c i * B ^ i) / B ^ r % B = c r := by
  obtain ⟨M, rfl⟩ : ∃ M, N = r + 1 + M := ⟨N - r - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hc 0)
  have e : ∑ x ∈ range M, c (r + 1 + x) * B ^ (r + 1 + x) =
      B ^ r * (B * ∑ x ∈ range M, c (r + 1 + x) * B ^ x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e, show ∑ i ∈ range r, c i * B ^ i + c r * B ^ r + B ^ r * (B * ∑ x ∈ range M, c (r + 1 + x) * B ^ x)
      = ∑ i ∈ range r, c i * B ^ i + B ^ r * (c r + B * ∑ x ∈ range M, c (r + 1 + x) * B ^ x) by ring]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_le c B hc r), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r)]

theorem rank_digit (r : ℕ) (hr : r < 75) : rankCount 37 6 r = totC / BB ^ r % BB := by
  have hdeg : P.natDegree < 75 := by
    have : P.natDegree ≤ 74 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [P_coeff, rank_zero N hN]
    omega
  have hev := Polynomial.eval_eq_sum_range' hdeg BB
  have hev2 : P.eval BB = totC := by
    rw [← sumA_eq, P, Polynomial.eval_finsetSum]
    simp
  have hc : ∀ i, P.coeff i < BB := by
    intro i
    rw [P_coeff]
    exact lt_of_le_of_lt (rank_le i) (by unfold BB; norm_num)
  rw [← hev2, hev, digit (fun i => P.coeff i) BB hc r 75 hr, P_coeff]

end OMA.P_mo_510861

open OMA.P_mo_510861 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510861.main) := by
  intro h
  have := h 37 6 (by norm_num) (by norm_num) 20 23 24 (by norm_num) (by norm_num) (by norm_num)
  rw [rank_digit 20 (by norm_num), rank_digit 23 (by norm_num), rank_digit 24 (by norm_num),
    d20, d23, d24] at this
  exact this ⟨by norm_num, by norm_num⟩
