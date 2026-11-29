import OMAStatements.S_mo_478832
import Mathlib

namespace P478832

open OMA.S_mo_478832 PowerSeries Classical

/-- Weight of a path from height `h`: semilength plus area. Every step weighs at least 1. -/
def wt : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => (h + 1) + wt (h + 1) p
  | h, Step.D :: p => h + wt (h - 1) p
  | h, Step.F :: p => (2 * h + 1) + wt h p

theorem len_area (p : List Step) : ∀ h, ok h p → len2 p + area2 h p = 2 * wt h p := by
  induction p with
  | nil => intro h _; simp [len2, area2, wt]
  | cons s p ih =>
    intro h hp
    cases s with
    | U => have := ih _ hp; simp only [len2, area2, wt]; omega
    | D => have := ih _ hp.2; have := hp.1; simp only [len2, area2, wt]; omega
    | F => have := ih _ hp; simp only [len2, area2, wt]; omega

theorem len_par (p : List Step) : ∀ h, ok h p → (len2 p + h) % 2 = 0 := by
  induction p with
  | nil => intro h hp; simp only [ok] at hp; simp [len2, hp]
  | cons s p ih =>
    intro h hp
    cases s with
    | U => have := ih _ hp; simp only [len2]; omega
    | D => have := ih _ hp.2; have := hp.1; simp only [len2]; omega
    | F => have := ih _ hp; simp only [len2]; omega

theorem length_le (p : List Step) : ∀ h, ok h p → p.length ≤ wt h p := by
  induction p with
  | nil => intro h _; simp
  | cons s p ih =>
    intro h hp
    cases s with
    | U => have := ih _ hp; simp only [wt, List.length_cons]; omega
    | D => have := ih _ hp.2; have := hp.1; simp only [wt, List.length_cons]; omega
    | F => have := ih _ hp; simp only [wt, List.length_cons]; omega

/-- All lists of length at most `m`. -/
def L : ℕ → Finset (List Step)
  | 0 => {[]}
  | m + 1 => insert [] ((L m).image (List.cons Step.U) ∪ (L m).image (List.cons Step.D) ∪
      (L m).image (List.cons Step.F))

theorem mem_L (m : ℕ) : ∀ p : List Step, p ∈ L m ↔ p.length ≤ m := by
  induction m with
  | zero => intro p; cases p <;> simp [L]
  | succ m ih =>
    intro p
    cases p with
    | nil => simp [L]
    | cons s p =>
      cases s <;> simp [L, ih]

theorem card_L_succ (P : List Step → Prop) [DecidablePred P] (m : ℕ) :
    ((L (m + 1)).filter P).card = (if P [] then 1 else 0) +
      ((L m).filter (fun p => P (Step.U :: p))).card +
      ((L m).filter (fun p => P (Step.D :: p))).card +
      ((L m).filter (fun p => P (Step.F :: p))).card := by
  have hinj : ∀ s : Step, Function.Injective (List.cons s) := fun s a b h => List.cons_injective h
  rw [L, Finset.filter_insert, Finset.filter_union, Finset.filter_union, Finset.filter_image,
    Finset.filter_image, Finset.filter_image]
  have hnot : [] ∉ ((L m).filter (fun p => P (Step.U :: p))).image (List.cons Step.U) ∪
      ((L m).filter (fun p => P (Step.D :: p))).image (List.cons Step.D) ∪
      ((L m).filter (fun p => P (Step.F :: p))).image (List.cons Step.F) := by simp
  have d1 : Disjoint (((L m).filter (fun p => P (Step.U :: p))).image (List.cons Step.U))
      (((L m).filter (fun p => P (Step.D :: p))).image (List.cons Step.D)) := by
    rw [Finset.disjoint_left]; intro a ha hb; simp at ha hb
    obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, h⟩ := hb; simp at h
  have d2 : Disjoint (((L m).filter (fun p => P (Step.U :: p))).image (List.cons Step.U) ∪
      ((L m).filter (fun p => P (Step.D :: p))).image (List.cons Step.D))
      (((L m).filter (fun p => P (Step.F :: p))).image (List.cons Step.F)) := by
    rw [Finset.disjoint_left]; intro a ha hb; simp at ha hb
    obtain ⟨y, -, rfl⟩ := hb
    rcases ha with ⟨x, -, h⟩ | ⟨x, -, h⟩ <;> simp at h
  split_ifs with h0
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ (hinj _),
      Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _)]
    ring
  · rw [Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ (hinj _),
      Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _)]
    ring

/-- Number of paths from height `d` with weight `n`, among lists of length at most `m`. -/
noncomputable def C (m d n : ℕ) : ℕ := ((L m).filter (fun p => ok d p ∧ wt d p = n)).card

theorem C_stable (m d n : ℕ) (h : n ≤ m) : C m d n = C n d n := by
  unfold C; congr 1; ext p
  simp only [Finset.mem_filter, mem_L]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h2 ▸ length_le p d h1, h1, h2⟩
  · rintro ⟨-, h1, h2⟩; exact ⟨(h2 ▸ length_le p d h1).trans h, h1, h2⟩

theorem card_shift (m c n : ℕ) (Q : List Step → Prop) (w : List Step → ℕ) :
    ((L m).filter (fun p => Q p ∧ c + w p = n)).card =
      if c ≤ n then ((L m).filter (fun p => Q p ∧ w p = n - c)).card else 0 := by
  split_ifs with h
  · congr 1; apply Finset.filter_congr; intro p _; constructor <;> rintro ⟨a, b⟩ <;>
      exact ⟨a, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ ⟨_, hb⟩; omega

theorem C_succ (m d n : ℕ) : C (m + 1) d n = (if d = 0 ∧ n = 0 then 1 else 0) +
    (if d + 1 ≤ n then C m (d + 1) (n - (d + 1)) else 0) +
    (if 1 ≤ d ∧ d ≤ n then C m (d - 1) (n - d) else 0) +
    (if 2 * d + 1 ≤ n then C m d (n - (2 * d + 1)) else 0) := by
  unfold C
  rw [card_L_succ]
  simp only [ok, wt]
  congr 1
  · congr 1
    · congr 1
      · simp only [eq_comm (a := 0) (b := n)]
      · exact card_shift m (d + 1) n (ok (d + 1)) (wt (d + 1))
    · by_cases hd : 1 ≤ d
      · have := card_shift m d n (ok (d - 1)) (wt (d - 1))
        simp only [hd, true_and]
        rw [this]
      · simp only [hd, false_and, if_false]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ h; simp_all
  · exact card_shift m (2 * d + 1) n (ok d) (wt d)

/-- `E d n`: the number of paths from height `d` to `0` (never below `0`) of weight `n`. -/
noncomputable def E (d n : ℕ) : ℕ := C n d n

theorem E_zero (d : ℕ) : E d 0 = if d = 0 then 1 else 0 := by
  unfold E C
  rw [show L 0 = {[]} from rfl]
  split_ifs with h
  · subst h; rw [Finset.card_eq_one]; refine ⟨[], ?_⟩
    ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · rintro rfl; exact ⟨rfl, by simp [ok, wt]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p hp
    simp at hp; subst hp; simp [ok, h]

theorem E_succ (d m : ℕ) : E d (m + 1) =
    (if d + 1 ≤ m + 1 then E (d + 1) (m + 1 - (d + 1)) else 0) +
    (if 1 ≤ d ∧ d ≤ m + 1 then E (d - 1) (m + 1 - d) else 0) +
    (if 2 * d + 1 ≤ m + 1 then E d (m + 1 - (2 * d + 1)) else 0) := by
  unfold E
  rw [C_succ]
  have h0 : ¬ (d = 0 ∧ m + 1 = 0) := by omega
  rw [if_neg h0, zero_add]
  congr 1
  · congr 1
    · split_ifs with h
      · exact C_stable _ _ _ (by omega)
      · rfl
    · split_ifs with h
      · exact C_stable _ _ _ (by omega)
      · rfl
  · split_ifs with h
    · exact C_stable _ _ _ (by omega)
    · rfl

/-! The power series side. -/

theorem cc_cf (M j : ℕ) : constantCoeff (cf M j) = 1 := by
  cases M with
  | zero => simp [cf]
  | succ M => simp [cf, PowerSeries.constantCoeff_inv]

/-- The level `i` factor for depth `N`. -/
noncomputable def c (N i : ℕ) : PowerSeries ℚ := cf (N - i) i

theorem c_eq (N d : ℕ) (h : d < N) :
    c N d = 1 + X ^ (2 * d + 1) * c N d + X ^ (2 * d + 2) * c N d * c N (d + 1) := by
  unfold c
  have hN : N - d = (N - (d + 1)) + 1 := by omega
  rw [hN, cf]
  set φ : PowerSeries ℚ := 1 - X ^ (2 * d + 1) - X ^ (2 * d + 2) * cf (N - (d + 1)) (d + 1)
  have hφ : constantCoeff φ ≠ 0 := by simp [φ]
  have := PowerSeries.mul_inv_cancel φ hφ
  simp only [φ] at this ⊢
  linear_combination this

noncomputable def P (N : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | d + 1 => P N d * c N d

def t : ℕ → ℕ
  | 0 => 0
  | d + 1 => t d + (d + 1)

noncomputable def Q (N d : ℕ) : PowerSeries ℚ := X ^ t d * P N (d + 1)

theorem Q_rec (N d : ℕ) (h : d < N) :
    Q N d = (if d = 0 then 1 else 0) + X ^ (2 * d + 1) * Q N d + X ^ (d + 1) * Q N (d + 1) +
      (if 1 ≤ d then X ^ d * Q N (d - 1) else 0) := by
  have hc := c_eq N d h
  cases d with
  | zero =>
    simp only [Q, P, t, if_true]
    simp only [zero_add, one_mul, pow_zero, Nat.mul_zero, mul_one] at hc ⊢
    simp only [show ¬ (1 ≤ 0) from by omega, if_false, add_zero]
    linear_combination hc
  | succ e =>
    simp only [Q, P, t, show e + 1 ≠ 0 from by omega, show 1 ≤ e + 1 from by omega, if_true,
      if_false, Nat.add_sub_cancel]
    simp only [pow_add, pow_succ] at hc ⊢
    linear_combination (X ^ t e * X ^ e * X * P N e * c N e) * hc

theorem coeff_Q_zero (N d : ℕ) : coeff 0 (Q N d) = if d = 0 then 1 else 0 := by
  unfold Q
  rw [coeff_X_pow_mul']
  cases d with
  | zero => simp [t, P, c, cc_cf]
  | succ e =>
    have : ¬ t (e + 1) ≤ 0 := by simp [t]
    simp [this]

theorem main_ind (N : ℕ) : ∀ n d, d + n ≤ N → (E d n : ℚ) = coeff n (Q N d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hdn
    cases n with
    | zero => rw [E_zero, coeff_Q_zero]; push_cast; rfl
    | succ m =>
      rw [Q_rec N d (by omega), E_succ]
      simp only [map_add, coeff_X_pow_mul']
      have h1 : coeff (m + 1) (if d = 0 then (1 : PowerSeries ℚ) else 0) = 0 := by
        split_ifs <;> simp
      rw [h1, zero_add, Nat.cast_add, Nat.cast_add, Nat.cast_ite, Nat.cast_ite, Nat.cast_ite,
        Nat.cast_zero]
      have e1 : (if d + 1 ≤ m + 1 then (E (d + 1) (m + 1 - (d + 1)) : ℚ) else 0) =
          if d + 1 ≤ m + 1 then coeff (m + 1 - (d + 1)) (Q N (d + 1)) else 0 := by
        split_ifs with h
        · exact ih _ (by omega) _ (by omega)
        · rfl
      have e2 : (if 1 ≤ d ∧ d ≤ m + 1 then (E (d - 1) (m + 1 - d) : ℚ) else 0) =
          coeff (m + 1) (if 1 ≤ d then X ^ d * Q N (d - 1) else 0) := by
        by_cases hd : 1 ≤ d
        · rw [if_pos hd, coeff_X_pow_mul']
          by_cases hd2 : d ≤ m + 1
          · rw [if_pos ⟨hd, hd2⟩, if_pos hd2]; exact ih _ (by omega) _ (by omega)
          · rw [if_neg (fun h => hd2 h.2), if_neg hd2]
        · rw [if_neg (fun h => hd h.1), if_neg hd, map_zero]
      have e3 : (if 2 * d + 1 ≤ m + 1 then (E d (m + 1 - (2 * d + 1)) : ℚ) else 0) =
          if 2 * d + 1 ≤ m + 1 then coeff (m + 1 - (2 * d + 1)) (Q N d) else 0 := by
        split_ifs with h
        · exact ih _ (by omega) _ (by omega)
        · rfl
      rw [e1, e2, e3]
      ring

/-- The antidiagonal sum of `T` counts paths from height `0` of weight `n`. -/
theorem sum_T (n : ℕ) : ∑ k ∈ Finset.range (n + 1), T (n - k) k = E 0 n := by
  have hT : ∀ k ∈ Finset.range (n + 1), T (n - k) k =
      (((L n).filter (fun p => ok 0 p ∧ wt 0 p = n)).filter
        (fun p => area2 0 p / 2 = k)).card := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold T
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, mem_L]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := len_area p 0 h1
      have hw : wt 0 p = n := by omega
      exact ⟨⟨hw ▸ length_le p 0 h1, h1, hw⟩, by omega⟩
    · rintro ⟨⟨-, h1, h2⟩, h3⟩
      have := len_area p 0 h1
      have := len_par p 0 h1
      refine ⟨h1, by omega, by omega⟩
  rw [Finset.sum_congr rfl hT, E, C]
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp
  have := len_area p 0 hp.2.1
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

end P478832

open P478832 in
theorem OMA.solution : type_of% @OMA.S_mo_478832.main := by
  intro n N hN
  have h1 := main_ind N n 0 (by omega)
  have hQ : Q N 0 = OMA.S_mo_478832.cf N 0 := by
    simp [Q, P, t, c]
  rw [hQ] at h1
  rw [← h1, ← sum_T]
  push_cast
  rfl
