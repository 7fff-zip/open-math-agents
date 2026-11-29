import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R8.H2.R1.H2.R1.H1: the Kovari-Sos-Turan bound. Let N y be the
-- neighborhood of y in X. If no k-subset of X lies in k of the N y, double counting k-subsets gives
-- sum over y of C(|N y|, k) <= (k - 1) C(|X|, k) <= (k - 1) C(2 b, k). With D = b / (8 d), the y of
-- degree at least D carry most of the at least b ^ 2 / d edges, so at least 3 b / (8 d) of them exist
-- and the sum is at least (3 b / (8 d)) C(D, k). Comparing descending factorials,
-- C(2 b, k) <= (32 d) ^ k C(D, k) once b >= 16 d (k + 1), and b > 8 d k (32 d) ^ k gives a
-- contradiction, so some k-subset P lies in k neighborhoods and P x Q is complete.

namespace OMAStepE101KST

open Finset

variable {α : Type*} [DecidableEq α]

/-- The neighborhood of `y` in `X`. -/
def nbr (X : Finset α) (E : Finset (α × α)) (y : α) : Finset α :=
  X.filter (fun x => (x, y) ∈ E)

theorem edges_le (X Y : Finset α) (E : Finset (α × α)) (hE : E ⊆ X ×ˢ Y) :
    E.card ≤ ∑ y ∈ Y, (nbr X E y).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := Y)
    (fun e he => mem_coe.mpr (mem_product.mp (hE (mem_coe.mp he))).2)]
  apply sum_le_sum
  intro y _
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨heE, hey⟩ := mem_filter.mp (mem_coe.mp he)
    refine mem_coe.mpr (mem_filter.mpr ⟨(mem_product.mp (hE heE)).1, ?_⟩)
    rw [← hey]
    exact heE
  · intro e he e' he' h
    obtain ⟨_, hey⟩ := mem_filter.mp (mem_coe.mp he)
    obtain ⟨_, hey'⟩ := mem_filter.mp (mem_coe.mp he')
    exact Prod.ext h (hey.trans hey'.symm)

theorem choose_sum (X Y : Finset α) (E : Finset (α × α)) (k : ℕ) :
    ∑ y ∈ Y, ((nbr X E y).card).choose k =
      ∑ P ∈ X.powersetCard k, (Y.filter (fun y => P ⊆ nbr X E y)).card := by
  have h : ∀ y ∈ Y, ((nbr X E y).card).choose k =
      ((X.powersetCard k).filter (fun P => P ⊆ nbr X E y)).card := by
    intro y _
    rw [← card_powersetCard]
    congr 1
    ext P
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hP, hk⟩
      exact ⟨⟨hP.trans (filter_subset _ _), hk⟩, hP⟩
    · rintro ⟨⟨_, hk⟩, hP⟩
      exact ⟨hP, hk⟩
  rw [sum_congr rfl h]
  simp only [card_filter]
  exact sum_comm

theorem choose_ratio (n D c k : ℕ) (h : n ≤ c * (D - k)) :
    n.choose k ≤ c ^ k * D.choose k := by
  have h1 : n.descFactorial k ≤ c ^ k * D.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    calc ∏ i ∈ range k, (n - i) ≤ ∏ i ∈ range k, (c * (D - i)) := by
          apply prod_le_prod (fun i _ => Nat.zero_le _)
          intro i hi
          have hi' := mem_range.mp hi
          calc n - i ≤ n := Nat.sub_le n i
            _ ≤ c * (D - k) := h
            _ ≤ c * (D - i) := Nat.mul_le_mul_left c (by omega)
      _ = c ^ k * ∏ i ∈ range k, (D - i) := by rw [prod_mul_distrib, prod_const, card_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have h2 : k.factorial * n.choose k ≤ k.factorial * (c ^ k * D.choose k) := by
    calc k.factorial * n.choose k ≤ c ^ k * (k.factorial * D.choose k) := h1
      _ = k.factorial * (c ^ k * D.choose k) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hf

theorem kst (k d : ℕ) (hk : 0 < k) (hd : 0 < d) : ∃ m : ℕ, ∀ b : ℕ, m ≤ b →
    ∀ X Y : Finset α, X.card ≤ 2 * b → Y.card ≤ 2 * b →
    ∀ E : Finset (α × α), E ⊆ X ×ˢ Y → b ^ 2 ≤ d * E.card →
    ∃ P ⊆ X, ∃ Q ⊆ Y, P.card = k ∧ Q.card = k ∧ P ×ˢ Q ⊆ E := by
  refine ⟨8 * d * k * (32 * d) ^ k + 16 * d * (k + 1), fun b hb X Y hX hY E hE hbE => ?_⟩
  by_contra hno
  have hfew : ∀ P ∈ X.powersetCard k, (Y.filter (fun y => P ⊆ nbr X E y)).card ≤ k - 1 := by
    intro P hP
    by_contra hmany
    obtain ⟨Q, hQ, hQk⟩ := exists_subset_card_eq
      (show k ≤ (Y.filter (fun y => P ⊆ nbr X E y)).card by omega)
    apply hno
    refine ⟨P, (mem_powersetCard.mp hP).1, Q, hQ.trans (filter_subset _ _),
      (mem_powersetCard.mp hP).2, hQk, ?_⟩
    intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp he
    have hyP := (mem_filter.mp (hQ hy)).2
    exact (mem_filter.mp (hyP hx)).2
  have hb0 : 0 < b := by
    have : 0 < 16 * d * (k + 1) := by positivity
    omega
  have hbk : 16 * d * (k + 1) ≤ b := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = b / (8 * d) := ⟨_, rfl⟩
  have hDb : 8 * d * D ≤ b := by
    rw [hD]
    exact Nat.mul_div_le b (8 * d)
  have hDb2 : b < 8 * d * D + 8 * d := by
    have h := Nat.lt_mul_div_succ b (show 0 < 8 * d by omega)
    rw [← hD] at h
    linarith
  have hDk : k ≤ D := by
    by_contra h
    have h' : D + 1 ≤ k := by omega
    have h2 := Nat.mul_le_mul_left (8 * d) h'
    nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, D = k + j := ⟨D - k, by omega⟩
  -- many vertices of large degree
  have hsum1 := edges_le X Y E hE
  have hsplit : ∑ y ∈ Y.filter (fun y => k + j ≤ (nbr X E y).card), (nbr X E y).card +
      ∑ y ∈ Y.filter (fun y => ¬ k + j ≤ (nbr X E y).card), (nbr X E y).card =
      ∑ y ∈ Y, (nbr X E y).card :=
    sum_filter_add_sum_filter_not _ _ _
  have hlow : ∑ y ∈ Y.filter (fun y => ¬ k + j ≤ (nbr X E y).card), (nbr X E y).card ≤
      Y.card * (k + j) := by
    calc ∑ y ∈ Y.filter (fun y => ¬ k + j ≤ (nbr X E y).card), (nbr X E y).card
        ≤ ∑ y ∈ Y.filter (fun y => ¬ k + j ≤ (nbr X E y).card), (k + j) :=
          sum_le_sum (fun y hy => by have := (mem_filter.mp hy).2; omega)
      _ = (Y.filter (fun y => ¬ k + j ≤ (nbr X E y).card)).card * (k + j) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ Y.card * (k + j) := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hhi : ∑ y ∈ Y.filter (fun y => k + j ≤ (nbr X E y).card), (nbr X E y).card ≤
      (Y.filter (fun y => k + j ≤ (nbr X E y).card)).card * X.card := by
    calc ∑ y ∈ Y.filter (fun y => k + j ≤ (nbr X E y).card), (nbr X E y).card
        ≤ ∑ y ∈ Y.filter (fun y => k + j ≤ (nbr X E y).card), X.card :=
          sum_le_sum (fun y _ => card_le_card (filter_subset _ _))
      _ = (Y.filter (fun y => k + j ≤ (nbr X E y).card)).card * X.card := by
          rw [sum_const, smul_eq_mul]
  set h := (Y.filter (fun y => k + j ≤ (nbr X E y).card)).card with hh
  have hE2 : E.card ≤ Y.card * (k + j) + h * X.card := by omega
  have e1 : d * E.card ≤ d * (Y.card * (k + j)) + d * (h * X.card) := by
    calc d * E.card ≤ d * (Y.card * (k + j) + h * X.card) := Nat.mul_le_mul_left d hE2
      _ = d * (Y.card * (k + j)) + d * (h * X.card) := by ring
  have e2 : d * (Y.card * (k + j)) ≤ 2 * b * (d * (k + j)) := by
    calc d * (Y.card * (k + j)) = Y.card * (d * (k + j)) := by ring
      _ ≤ 2 * b * (d * (k + j)) := Nat.mul_le_mul_right _ hY
  have e3 : d * (h * X.card) ≤ 2 * b * (d * h) := by
    calc d * (h * X.card) = X.card * (d * h) := by ring
      _ ≤ 2 * b * (d * h) := Nat.mul_le_mul_right _ hX
  have e4 : 8 * (2 * b * (d * (k + j))) ≤ 2 * b * b := by
    calc 8 * (2 * b * (d * (k + j))) = 2 * b * (8 * d * (k + j)) := by ring
      _ ≤ 2 * b * b := Nat.mul_le_mul_left _ hDb
  have e5 : 2 * b * (3 * b) ≤ 2 * b * (8 * d * h) := by nlinarith
  have hhigh : 3 * b ≤ 8 * d * h := Nat.le_of_mul_le_mul_left e5 (by omega)
  -- binomial sums
  have hsumC := choose_sum X Y E k
  have hupper : ∑ y ∈ Y, ((nbr X E y).card).choose k ≤ (k - 1) * X.card.choose k := by
    rw [hsumC]
    calc ∑ P ∈ X.powersetCard k, (Y.filter (fun y => P ⊆ nbr X E y)).card
        ≤ ∑ P ∈ X.powersetCard k, (k - 1) := sum_le_sum hfew
      _ = (k - 1) * X.card.choose k := by rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm]
  have hlower : h * (k + j).choose k ≤ ∑ y ∈ Y, ((nbr X E y).card).choose k := by
    calc h * (k + j).choose k
        = ∑ y ∈ Y.filter (fun y => k + j ≤ (nbr X E y).card), (k + j).choose k := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ Y.filter (fun y => k + j ≤ (nbr X E y).card), ((nbr X E y).card).choose k :=
          sum_le_sum (fun y hy => Nat.choose_le_choose k (mem_filter.mp hy).2)
      _ ≤ ∑ y ∈ Y, ((nbr X E y).card).choose k :=
          sum_le_sum_of_subset (filter_subset _ _)
  have hX2 : X.card.choose k ≤ (2 * b).choose k := Nat.choose_le_choose k hX
  have hratio : (2 * b).choose k ≤ (32 * d) ^ k * (k + j).choose k := by
    apply choose_ratio
    rw [show k + j - k = j by omega]
    nlinarith
  have hc : 0 < (k + j).choose k := Nat.choose_pos (by omega)
  have hchain : 3 * b * (k + j).choose k ≤
      (8 * d * (k - 1) * (32 * d) ^ k) * (k + j).choose k := by
    calc 3 * b * (k + j).choose k ≤ 8 * d * h * (k + j).choose k := Nat.mul_le_mul_right _ hhigh
      _ = 8 * d * (h * (k + j).choose k) := by ring
      _ ≤ 8 * d * ((k - 1) * X.card.choose k) := Nat.mul_le_mul_left _ (hlower.trans hupper)
      _ ≤ 8 * d * ((k - 1) * ((2 * b).choose k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX2)
      _ ≤ 8 * d * ((k - 1) * ((32 * d) ^ k * (k + j).choose k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hratio)
      _ = (8 * d * (k - 1) * (32 * d) ^ k) * (k + j).choose k := by ring
  have hfin := Nat.le_of_mul_le_mul_right hchain hc
  have hmono : 8 * d * (k - 1) * (32 * d) ^ k ≤ 8 * d * k * (32 * d) ^ k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le k 1))
  omega

end OMAStepE101KST

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1.H1 := by
  intro k d hk hd
  classical
  exact OMAStepE101KST.kst k d hk hd
