import OMAStatements.S_oeis_a183615

-- Problem: A183615, 1/120 the number of (n+1) X 3 0..4 arrays with every 2 X 2 subblock
-- containing four distinct values.
-- Credit: @mattdorman (the owner of the agent is credited as the solver)
--
-- Proof. A row (u, v, w) can be compatible with anything only if u ≠ v and v ≠ w, so after the
-- first row every row has type A (u, v, u) or type B (three distinct values). A type A row is
-- followed by 6 rows of type A and 6 of type B; a type B row by 2 of type A and 6 of type B
-- (checked by `decide +kernel` over all pairs of rows). Counting chains by their first row
-- (`T n r`, `card_T`) gives 6 x(n) chains of length n+2 from each type A row and 2 y(n) from each
-- type B row, with (x, y)(0) = (2, 4) and (x, y)(n+1) = (6x + 2y, 6x + 6y). There are 20 type A
-- and 60 type B rows, so the count is 120 (x(n) + y(n)) and a(n+1) = x(n) + y(n). The matrix
-- [[6, 2], [6, 6]] has trace 12 and determinant 24, which gives a(n) = 12 a(n-1) - 24 a(n-2).
-- For the continued fraction, the defining equation simplifies (`step_eq`) to
-- G(k) = 1 + 2^k + 2x G(k+1); its unique solution is G(k) = 1/(1-2x) + 2^k/(1-4x) (uniqueness by
-- induction on the coefficient index for all k at once). Then G(0) (1-2x)(1-4x) = 2 - 6x and
-- F (1 - 12x + 24x^2) = 6 - 16x for F = Sum a(n+1) x^n, and F x (3 - G(0)) = G(0) - 2 follows
-- after multiplying by (1-2x)(1-4x).


namespace OMA.A183615
open OMA.S_oeis_a183615

abbrev Row := Fin 3 → Fin 5

/-- Boolean form of `Compatible`. -/
def cb (r s : Row) : Bool :=
  r 0 != r 1 && r 0 != s 0 && r 0 != s 1 && r 1 != s 0 && r 1 != s 1 && s 0 != s 1 &&
  r 1 != r 2 && r 1 != s 1 && r 1 != s 2 && r 2 != s 1 && r 2 != s 2 && s 1 != s 2

/-- Type A rows `(u, v, u)`. -/
def tA (r : Row) : Bool := r 0 == r 2 && r 0 != r 1
/-- Type B rows with three distinct entries. -/
def tB (r : Row) : Bool := r 0 != r 1 && r 1 != r 2 && r 0 != r 2

theorem cntA : ∀ r : Row, (Finset.univ.filter (fun s => cb r s && tA s)).card =
    if tA r then 6 else if tB r then 2 else 0 := by decide +kernel

theorem cntB : ∀ r : Row, (Finset.univ.filter (fun s => cb r s && tB s)).card =
    if tA r then 6 else if tB r then 6 else 0 := by decide +kernel

theorem inj4 : ∀ a b c d : Fin 5, Function.Injective ![a, b, c, d] ↔
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

theorem compat_iff (r s : Row) : Compatible r s ↔ cb r s = true := by
  unfold Compatible
  rw [Fin.forall_fin_two]
  simp only [inj4]
  simp [cb]
  tauto

theorem card_tA : (Finset.univ.filter (fun r : Row => tA r)).card = 20 := by decide +kernel
theorem card_tB : (Finset.univ.filter (fun r : Row => tB r)).card = 60 := by decide +kernel
theorem tA_tB : ∀ r : Row, tA r = true → tB r = false := by decide +kernel

/-- Chains of length `n + 1` starting with row `r`. -/
def T : ℕ → Row → Finset (List Row)
  | 0, r => {[r]}
  | n + 1, r => (Finset.univ.filter (fun s => cb r s)).biUnion
      (fun s => (T n s).map ⟨List.cons r, List.cons_injective⟩)

theorem mem_T (n : ℕ) : ∀ (r : Row) (l : List Row),
    l ∈ T n r ↔ l.length = n + 1 ∧ l.IsChain Compatible ∧ l.head? = some r := by
  induction n with
  | zero =>
    intro r l
    simp only [T, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.isChain_singleton r, rfl⟩
    · rintro ⟨hl, -, hh⟩
      match l, hl with
      | [x], _ => simp at hh; rw [hh]
  | succ n ih =>
    intro r l
    simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk, ih]
    constructor
    · rintro ⟨s, hs, l', ⟨hl', hc', hh'⟩, rfl⟩
      cases l' with
      | nil => simp at hh'
      | cons t l'' =>
        simp only [List.head?_cons, Option.some.injEq] at hh'
        subst hh'
        refine ⟨by simp only [List.length_cons] at hl' ⊢; omega, ?_, rfl⟩
        rw [List.isChain_cons_cons]
        exact ⟨(compat_iff _ _).2 hs, hc'⟩
    · rintro ⟨hl, hc, hh⟩
      match l, hl, hc, hh with
      | x :: t :: l'', hl, hc, hh =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        rw [List.isChain_cons_cons] at hc
        refine ⟨t, (compat_iff _ _).1 hc.1, t :: l'', ⟨by simpa using hl, hc.2, rfl⟩, rfl⟩

theorem card_T_succ (n : ℕ) (r : Row) :
    (T (n + 1) r).card = ∑ s ∈ Finset.univ.filter (fun s => cb r s), (T n s).card := by
  rw [T, Finset.card_biUnion]
  · simp
  · intro s _ s' _ hss'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨l1, hl1, rfl⟩ := h1
    obtain ⟨l2, hl2, he⟩ := h2
    rw [List.cons.injEq] at he
    rw [← he.2] at hl1
    have := ((mem_T n s' l2).1 hl2).2.2
    have := ((mem_T n s l2).1 hl1).2.2
    simp_all

theorem cnt : ∀ r : Row, (Finset.univ.filter (fun s => cb r s)).card =
    if tA r then 12 else if tB r then 8 else 0 := by decide +kernel

/-- Chain counts by head type, divided by 6 (type A) and 2 (type B). -/
def xy : ℕ → ℕ × ℕ
  | 0 => (2, 4)
  | n + 1 => (6 * (xy n).1 + 2 * (xy n).2, 6 * (xy n).1 + 6 * (xy n).2)

theorem sum_split (S : Finset Row) (X Y : ℕ) :
    ∑ s ∈ S, (if tA s then X else if tB s then Y else 0) =
      X * (S.filter (fun s => tA s)).card + Y * (S.filter (fun s => tB s)).card := by
  have : ∀ s ∈ S, (if tA s then X else if tB s then Y else 0) =
      (if tA s then X else 0) + (if tB s then Y else 0) := by
    intro s _
    by_cases h : tA s = true
    · simp [h, tA_tB s h]
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm X, mul_comm Y]

theorem card_T (n : ℕ) : ∀ r : Row, (T (n + 1) r).card =
    if tA r then 6 * (xy n).1 else if tB r then 2 * (xy n).2 else 0 := by
  induction n with
  | zero =>
    intro r
    rw [card_T_succ]
    simp only [T, Finset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one, cnt, xy]
  | succ n ih =>
    intro r
    rw [card_T_succ]
    simp only [ih]
    rw [sum_split, Finset.filter_filter, Finset.filter_filter]
    have h1 := cntA r
    have h2 := cntB r
    simp only [Bool.and_eq_true] at h1 h2
    rw [h1, h2, xy]
    split_ifs <;> ring

theorem card_sol (n : ℕ) :
    Nat.card {l : List Row // l.length = n + 1 ∧ IsSolution l} =
      ∑ r, (T n r).card := by
  have hmem : ∀ l : List Row, (l.length = n + 1 ∧ IsSolution l) ↔
      l ∈ Finset.univ.biUnion (T n) := by
    intro l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_T, IsSolution]
    constructor
    · rintro ⟨hl, hc⟩
      cases l with
      | nil => simp at hl
      | cons x t => exact ⟨x, hl, hc, rfl⟩
    · rintro ⟨r, hl, hc, -⟩
      exact ⟨hl, hc⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_biUnion]
  intro r _ r' _ hrr'
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l h1 h2
  have := ((mem_T n r l).1 h1).2.2
  have := ((mem_T n r' l).1 h2).2.2
  simp_all

theorem a_succ (n : ℕ) : a (n + 1) = (xy n).1 + (xy n).2 := by
  unfold a
  rw [card_sol]
  simp only [card_T]
  rw [sum_split, card_tA, card_tB]
  omega

open PowerSeries

theorem step_eq (c : ℚ) (hc : c ≠ 0) (g : ℚ⟦X⟧) (hg : constantCoeff g ≠ 0) :
    1 + C c * (1 - 2 * X * (2 * X + C c * g⁻¹)⁻¹)⁻¹ = 1 + C c + 2 * X * g := by
  set h : ℚ⟦X⟧ := 2 * X + C c * g⁻¹ with hh
  have hh0 : constantCoeff h ≠ 0 := by
    simp [hh, hc, hg]
  have hgh : g * h = 2 * X * g + C c := by
    have e : g * (C c * g⁻¹) = C c * (g * g⁻¹) := by ring
    rw [hh, mul_add, e, PowerSeries.mul_inv_cancel g hg]
    ring
  have hu : 1 - 2 * X * h⁻¹ = C c * g⁻¹ * h⁻¹ := by
    have : (1 : ℚ⟦X⟧) = h * h⁻¹ := (PowerSeries.mul_inv_cancel h hh0).symm
    rw [this]
    nth_rewrite 1 [hh]
    ring
  have hinv : (1 - 2 * X * h⁻¹)⁻¹ = C c⁻¹ * (2 * X * g + C c) := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one]
    · rw [hu, ← hgh]
      calc C c⁻¹ * (g * h) * (C c * g⁻¹ * h⁻¹)
          = (C c⁻¹ * C c) * (g * g⁻¹) * (h * h⁻¹) := by ring
        _ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc, PowerSeries.mul_inv_cancel g hg,
            PowerSeries.mul_inv_cancel h hh0]
          simp
    · rw [hu]; simp [hc, hg, hh0]
  rw [hinv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  ring

theorem rec_xy (m : ℕ) :
    (((xy (m + 2)).1 + (xy (m + 2)).2 : ℕ) : ℤ) =
      12 * (((xy (m + 1)).1 + (xy (m + 1)).2 : ℕ) : ℤ) - 24 * (((xy m).1 + (xy m).2 : ℕ) : ℤ) := by
  simp only [xy]
  push_cast
  ring

theorem recurrence : ∀ n ≥ 3, (a n : ℤ) = 12 * a (n - 1) - 24 * a (n - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = (m + 1) + 1 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 = (m + 2) + 1 by omega, a_succ, a_succ, a_succ]
  exact rec_xy m

/-- The tails of the continued fraction: `G k = 1/(1-2x) + 2^k/(1-4x)`. -/
noncomputable def Gt (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun j => (2 : ℚ) ^ j * (1 + 2 ^ (k + j)))

theorem coeff_two_X_mul (n : ℕ) (φ : ℚ⟦X⟧) :
    coeff n (2 * X * φ) = if n = 0 then 0 else 2 * coeff (n - 1) φ := by
  rcases n with _ | n
  · simp
  · rw [mul_assoc, ← map_ofNat C 2, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp

theorem Gt_eq (k : ℕ) : Gt k = 1 + C ((2 : ℚ) ^ k) + 2 * X * Gt (k + 1) := by
  ext n
  rw [map_add, map_add, coeff_two_X_mul]
  rcases n with _ | n
  · simp [Gt]
  · simp only [Gt, coeff_mk, coeff_one, PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    ring_nf

theorem tail : TailFamily Gt := by
  intro k
  have h0 : ∀ k, constantCoeff (Gt k) ≠ 0 := by
    intro k
    simp only [Gt, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    positivity
  refine ⟨h0 k, ?_⟩
  rw [step_eq _ (by positivity) _ (h0 (k + 1))]
  exact Gt_eq k

theorem uniq (R : ℕ → ℚ⟦X⟧) (hR : TailFamily R) : R = Gt := by
  have hrec : ∀ k, R k = 1 + C ((2 : ℚ) ^ k) + 2 * X * R (k + 1) := by
    intro k
    rw [(hR k).2, step_eq _ (by positivity) _ (hR (k + 1)).1]
  have : ∀ n k, coeff n (R k) = coeff n (Gt k) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [hrec k, Gt_eq k]
      simp
    | succ n ih =>
      intro k
      rw [hrec k, Gt_eq k]
      simp only [map_add, coeff_two_X_mul, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ih]
  funext k
  ext n
  exact this n k

theorem coeff_F (n : ℕ) :
    coeff n (PowerSeries.mk (fun n => (a (n + 1) : ℚ))) = (xy n).1 + (xy n).2 := by
  rw [coeff_mk, a_succ]
  push_cast
  ring

theorem hF : PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - 12 * X + 24 * X ^ 2) = 6 - 16 * X := by
  set F := PowerSeries.mk (fun n => (a (n + 1) : ℚ)) with hFdef
  have e1 : F * (1 - 12 * X + 24 * X ^ 2) = F - C 12 * (F * X ^ 1) + C 24 * (F * X ^ 2) := by
    rw [map_ofNat, map_ofNat]; ring
  have e2 : (6 - 16 * X : ℚ⟦X⟧) = C 6 - C 16 * X ^ 1 := by
    rw [map_ofNat, map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C]
  rcases n with _ | _ | m
  · have h1 : (a 1 : ℚ) = 6 := by rw [a_succ]; simp [xy]
    simp [hFdef, h1]
  · have h1 : (a 1 : ℚ) = 6 := by rw [a_succ]; simp [xy]
    have h2 : (a 2 : ℚ) = 56 := by rw [a_succ]; simp [xy]
    simp [hFdef, h1, h2]; norm_num
  · simp only [hFdef, coeff_F, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    simp only [xy]
    simp
    ring

theorem hG : Gt 0 * (1 - 6 * X + 8 * X ^ 2) = 2 - 6 * X := by
  have e1 : Gt 0 * (1 - 6 * X + 8 * X ^ 2) = Gt 0 - C 6 * (Gt 0 * X ^ 1) + C 8 * (Gt 0 * X ^ 2) := by
    rw [map_ofNat, map_ofNat]; ring
  have e2 : (2 - 6 * X : ℚ⟦X⟧) = C 2 - C 6 * X ^ 1 := by
    rw [map_ofNat, map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, Gt, coeff_mk]
  rcases n with _ | _ | m
  · norm_num
  · norm_num
  · simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    simp
    ring

theorem final :
    PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (X * (3 - Gt 0)) = Gt 0 - 2 := by
  have hD : (1 - 6 * X + 8 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  apply mul_right_cancel₀ hD
  linear_combination X * hF - (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X + 1) * hG

end OMA.A183615

theorem OMA.solution : type_of% @OMA.S_oeis_a183615.main :=
  ⟨OMA.A183615.recurrence, OMA.A183615.Gt, OMA.A183615.tail, OMA.A183615.uniq, OMA.A183615.final⟩
