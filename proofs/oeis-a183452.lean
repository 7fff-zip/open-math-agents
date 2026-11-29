import OMAStatements.S_oeis_a183452

-- Problem: oeis-a183452
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a183452.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A183452

open OMA.S_oeis_a183452
open scoped BigOperators

abbrev Row := Fin 5 → Bool

def z : Row := fun _ => false

def near (r : Row) (j : Fin 5) : ℕ :=
  ∑ c : Fin 5, if Nat.dist c j ≤ 1 ∧ r c = true then 1 else 0

def side (r : Row) (j : Fin 5) : ℕ :=
  ∑ c : Fin 5, if c ≠ j ∧ Nat.dist c j ≤ 1 ∧ r c = true then 1 else 0

def good (r s t : Row) : Prop :=
  ∀ j, s j = true → near r j + side s j + near t j = 3

instance (r s t : Row) : Decidable (good r s t) := by
  unfold good
  infer_instance

def W : ℕ → Row → Row → ℕ
  | 0, r, s => if good r s z then 1 else 0
  | k+1, r, s => ∑ t : Row, if good r s t then W k s t else 0

theorem W_zero (r s : Row) : W 0 r s = if good r s z then 1 else 0 := rfl

theorem W_succ (k : ℕ) (r s : Row) :
    W (k+1) r s = ∑ t : Row, if good r s t then W k s t else 0 := rfl

def rowCount (x i : ℕ) (r : Row) (j : Fin 5) : ℕ :=
  if Nat.dist x i ≤ 1 then if x = i then side r j else near r j else 0

theorem nbrs_rows {n : ℕ} (A : Fin n → Row) (i : Fin n) (j : Fin 5) :
    nbrs A i j = ∑ x : Fin n, rowCount x i (A x) j := by
  rw [nbrs, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : Nat.dist x i ≤ 1
  · by_cases e : x = i
    · subst x
      simp [rowCount, side, Prod.mk.injEq]
    · have ne : (x : ℕ) ≠ i := fun he => e (Fin.ext he)
      simp [rowCount, near, Prod.mk.injEq, h, e, ne]
  · simp [rowCount, h]

theorem nbrs_cons_succ {n : ℕ} (A : Fin n → Row) (s : Row) (i : Fin n) (j : Fin 5) :
    nbrs (Fin.cons s A) i.succ j =
      nbrs A i j + if i.val = 0 then near s j else 0 := by
  rw [nbrs_rows, nbrs_rows, Fin.sum_univ_succ, Nat.add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    change rowCount (x.val + 1) (i.val + 1) (A x) j = rowCount x.val i.val (A x) j
    simp [rowCount, Nat.dist_succ_succ]
  · by_cases hi : i.val = 0
    · simp [rowCount, Nat.dist_zero_left, hi]
    · have hs : ¬i.val.succ ≤ 1 := by omega
      simp [rowCount, Nat.dist_zero_left, hi, hs]

theorem nbrs_cons_one (A : Fin 0 → Row) (s : Row) (j : Fin 5) :
    nbrs (Fin.cons s A) 0 j = side s j := by
  rw [nbrs_rows, Fin.sum_univ_succ]
  simp [rowCount]

theorem nbrs_cons_two {n : ℕ} (A : Fin n → Row) (s t : Row) (j : Fin 5) :
    nbrs (Fin.cons s (Fin.cons t A)) 0 j = side s j + near t j := by
  rw [nbrs_rows, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h (i : Fin n) : ¬i.val.succ.succ ≤ 1 := by omega
  simp [rowCount, Nat.dist_zero_right, h]

def valid {n : ℕ} (r : Row) (A : Fin n → Row) : Prop :=
  ∀ i j, A i j = true →
    nbrs A i j + (if i.val = 0 then near r j else 0) = 3

theorem valid_one (A : Fin 0 → Row) (r s : Row) :
    valid r (Fin.cons s A) ↔ good r s z := by
  simp [valid, good, Fin.forall_fin_succ, nbrs_cons_one, near, z, Nat.add_comm]

theorem valid_cons {n : ℕ} (A : Fin n → Row) (r s t : Row) :
    valid r (Fin.cons s (Fin.cons t A)) ↔ good r s t ∧ valid s (Fin.cons t A) := by
  unfold valid good
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp [nbrs_cons_two, Nat.add_comm, Nat.add_left_comm]
  · simp [nbrs_cons_succ]

theorem sum_rows {n : ℕ} (f : (Fin (n+1) → Row) → ℕ) :
    (∑ A, f A) = ∑ s : Row, ∑ A : Fin n → Row, f (Fin.cons s A) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Row)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem W_count (k : ℕ) (r s : Row) :
    W k r s = ∑ A : Fin k → Row, @ite ℕ (valid r (Fin.cons s A))
      (Classical.propDecidable _) 1 0 := by
  classical
  induction k generalizing r s with
  | zero =>
    rw [W_zero, Fintype.sum_unique]
    simp only [valid_one]
  | succ k ih =>
    rw [W_succ, sum_rows]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : good r s t <;> simp [valid_cons, h, ih]

theorem a_succ (k : ℕ) :
    a (k+1) = ∑ s : Row, W k z s := by
  classical
  rw [a, Finset.card_filter, sum_rows]
  apply Finset.sum_congr rfl
  intro s _
  rw [W_count]
  apply Finset.sum_congr rfl
  intro A _
  simp [valid, near, z]

end A183452

namespace A183452

def nearTab : Array (Nat) := #[
  0,
  5,
  21,
  26,
  84,
  89,
  105,
  110,
  336,
  341,
  357,
  362,
  420,
  425,
  441,
  446,
  320,
  325,
  341,
  346,
  404,
  409,
  425,
  430,
  656,
  661,
  677,
  682,
  740,
  745,
  761,
  766]


def sideTab : Array (Nat) := #[
  0,
  4,
  17,
  21,
  68,
  72,
  85,
  89,
  272,
  276,
  289,
  293,
  340,
  344,
  357,
  361,
  64,
  68,
  81,
  85,
  132,
  136,
  149,
  153,
  336,
  340,
  353,
  357,
  404,
  408,
  421,
  425]


def labelTab : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 1, 5, 1, 2, 1, 6, 1, 5, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 7, 1, 1, 1, 1],
  #[0, 8, 9, 10, 4, 11, 12, 1, 2, 6, 11, 1, 5, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13, 13, 14, 1, 1, 1, 1],
  #[0, 8, 9, 10, 15, 2, 16, 1, 2, 6, 11, 1, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13, 13, 14, 1, 1, 1, 1],
  #[0, 18, 19, 20, 15, 21, 22, 1, 2, 11, 6, 1, 17, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 23, 23, 24, 1, 1, 1, 1],
  #[0, 1, 9, 1, 15, 1, 16, 1, 9, 1, 25, 1, 16, 1, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 15, 2, 22, 1, 9, 27, 28, 1, 16, 6, 29, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 30, 11, 31, 1, 9, 27, 28, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 18, 20, 1, 30, 33, 1, 1, 9, 34, 35, 1, 32, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 1, 2, 3, 15, 1, 17, 1, 9, 1, 11, 13, 16, 1, 1, 1, 8, 1, 6, 13, 2, 1, 1, 1, 10, 1, 1, 14, 1, 1, 1, 1],
  #[0, 8, 9, 10, 15, 2, 16, 1, 9, 27, 25, 36, 16, 6, 26, 1, 8, 37, 27, 36, 2, 6, 6, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  #[0, 8, 9, 10, 30, 11, 32, 1, 9, 27, 25, 36, 32, 1, 1, 1, 8, 37, 27, 36, 11, 1, 1, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  #[0, 18, 19, 20, 30, 33, 31, 1, 9, 34, 28, 35, 32, 26, 1, 1, 8, 39, 40, 35, 11, 6, 1, 1, 10, 41, 41, 42, 1, 1, 1, 1],
  #[0, 1, 9, 1, 30, 1, 32, 1, 19, 1, 28, 1, 31, 1, 1, 1, 8, 1, 27, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 30, 11, 31, 1, 19, 40, 43, 1, 31, 1, 1, 1, 8, 37, 40, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 44, 1, 1, 1, 19, 40, 43, 1, 1, 1, 1, 1, 8, 37, 40, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 18, 20, 1, 44, 32, 1, 1, 19, 45, 46, 1, 1, 1, 1, 1, 8, 39, 35, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 1, 2, 3, 4, 1, 5, 1, 9, 1, 11, 13, 12, 1, 11, 1, 8, 1, 6, 13, 11, 1, 11, 1, 10, 1, 1, 14, 1, 1, 1, 1],
  #[0, 8, 9, 10, 4, 11, 12, 1, 9, 27, 25, 36, 12, 11, 47, 1, 8, 37, 27, 36, 11, 6, 11, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  #[0, 8, 9, 10, 15, 2, 16, 1, 9, 27, 25, 36, 16, 6, 26, 1, 8, 37, 27, 36, 2, 6, 6, 1, 10, 36, 36, 38, 1, 1, 1, 1],
  #[0, 18, 19, 20, 15, 21, 22, 1, 9, 34, 28, 35, 16, 48, 29, 1, 8, 39, 40, 35, 2, 11, 6, 1, 10, 41, 41, 42, 1, 1, 1, 1],
  #[0, 1, 9, 1, 15, 1, 16, 1, 19, 1, 28, 1, 22, 1, 29, 1, 8, 1, 27, 1, 2, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 15, 2, 22, 1, 19, 40, 43, 1, 22, 6, 49, 1, 8, 37, 40, 1, 2, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 30, 11, 31, 1, 19, 40, 43, 1, 31, 1, 1, 1, 8, 37, 40, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 18, 20, 1, 30, 33, 1, 1, 19, 45, 46, 1, 31, 29, 1, 1, 8, 39, 35, 1, 11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 1, 2, 3, 15, 1, 17, 1, 19, 1, 6, 23, 22, 1, 1, 1, 18, 1, 11, 23, 21, 1, 11, 1, 20, 1, 1, 24, 1, 1, 1, 1],
  #[0, 8, 9, 10, 15, 2, 16, 1, 19, 40, 28, 41, 22, 6, 29, 1, 18, 39, 34, 41, 21, 11, 48, 1, 20, 35, 35, 42, 1, 1, 1, 1],
  #[0, 8, 9, 10, 30, 11, 32, 1, 19, 40, 28, 41, 31, 1, 1, 1, 18, 39, 34, 41, 33, 6, 26, 1, 20, 35, 35, 42, 1, 1, 1, 1],
  #[0, 18, 19, 20, 30, 33, 31, 1, 19, 45, 43, 46, 31, 29, 1, 1, 18, 50, 45, 46, 33, 51, 29, 1, 20, 46, 46, 49, 1, 1, 1, 1],
  #[0, 1, 9, 1, 30, 1, 32, 1, 20, 1, 35, 1, 1, 1, 1, 1, 18, 1, 34, 1, 33, 1, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 30, 11, 31, 1, 20, 35, 46, 1, 1, 1, 1, 1, 18, 39, 45, 1, 33, 6, 29, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 8, 19, 1, 44, 1, 1, 1, 20, 35, 46, 1, 1, 1, 1, 1, 18, 39, 45, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 18, 20, 1, 44, 32, 1, 1, 20, 46, 49, 1, 1, 1, 1, 1, 18, 50, 46, 1, 32, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]


def endTab : Array (Bool) := #[
  true,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  true,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  true,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  false,
  true,
  false,
  false,
  false,
  false,
  true,
  false,
  false]


def targetTab : Array (List Nat) := #[
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 5, 6, 6, 7],
  [],
  [1, 1, 1, 1],
  [1, 1, 20, 24],
  [1, 1, 1, 26],
  [1, 1, 1, 1, 1, 31],
  [1],
  [49],
  [1, 1, 1, 1, 1, 1, 10, 14],
  [1, 1, 1, 1, 1, 1, 1, 1, 2, 10, 14, 16],
  [1, 1, 6, 11, 18, 19, 23, 23],
  [1, 1],
  [1, 1, 28, 32],
  [42],
  [46, 46],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 16, 16, 25],
  [1, 1, 1, 19, 27, 30],
  [1, 1, 1, 11],
  [1, 1, 1, 1, 1, 1, 6, 8, 9, 11, 11, 11, 11, 12, 13, 13],
  [1, 1, 1, 1, 6, 8, 9, 11, 13, 13, 15, 17],
  [0, 1, 2, 3],
  [1, 1, 1, 6, 22, 28],
  [1, 9],
  [35, 35],
  [20],
  [1, 1, 1, 1, 38],
  [37],
  [1, 1, 38],
  [11, 32, 36, 36],
  [8],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9, 15],
  [0, 1],
  [1, 8],
  [1, 1, 1, 2, 19, 27],
  [6, 6, 6, 26, 36, 36],
  [10],
  [41, 41],
  [1, 38],
  [43, 45, 45, 50],
  [1, 1, 36, 36],
  [1, 36, 36],
  [28, 34, 39, 40],
  [18, 19],
  [25, 27, 27, 30, 37],
  [0, 1, 1, 1],
  [2, 16, 25, 27, 27, 37],
  [8, 9],
  [40, 40, 44],
  [11, 40, 40],
  [0],
  [6, 11, 11, 25, 27, 27, 37, 47],
  [6, 40, 40]]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def polyTab : Array (List ℤ) := #[
  [-1, 0, -4, 54, 5, 225, -1048, -220, -4681, 8633, 3636, 44218, -27235, -28499, -193505, 26101, 112156, 428565, 33672, -219874, -477744, -69880, 172976, 175128, 7648, 8704, 1824, -1664, -384, -384],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 55, 57, 4, -1109, -1175, -132, 9943, 10616, 1322, -39307, -41633, -3886, 73779, 78196, 3836, -58728, -60792, -3408, -4096, -544, 448, 64, 128, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 1, 40, 0, -38, -534, -1, 471, 2812, 23, -2178, -7093, -116, 4580, 8808, 80, -3696, -3840, -256, -448, -192, 0, 0],
  [0, -1, 0, 1, 56, 2, -53, -1168, -68, 1041, 11186, 737, -9226, -50640, -2931, 37030, 117689, 6026, -72083, -138620, -4204, 55688, 59736, 3920, 4032, 672, -448, -64, -128, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 1, 56, 2, -53, -1168, -68, 1041, 11186, 737, -9226, -50640, -2931, 37030, 117689, 6026, -72083, -138620, -4204, 55688, 59736, 3920, 4032, 672, -448, -64, -128, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -6, 1, 18, 118, -15, -15, -396, -76, -316, 772, 452, 752, -496, -688, -768, -64, -64, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, -2, 27, 3, 47, -217, -72, -281, 725, 376, 726, -1016, -780, -1112, 464, 656, 768, 64, 64, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, -4, 1, 24, 76, -23, -145, -198, 98, 276, 114, -148, -68, -8, -32, -48, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, -7, -1, 115, 132, -9, -626, -407, 92, 1260, 552, -48, -1040, 64, -128, -320, -576, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -4, 1, 28, 92, -27, -241, -502, 190, 856, 906, -540, -1172, -464, 560, 224, 32, 128, 192, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -6, 42, 8, 130, -198, -174, -592, 658, 600, 820, -488, -656, -720, -64, -64, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, -2, 1, 38, 66, -34, -476, -671, 357, 2280, 2265, -1274, -5009, -3692, 2116, 5080, 2000, -1008, -768, 0, -192, -192, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, -1, 33, 2, 29, -335, -57, -266, 1121, 452, 1042, -1788, -1232, -1864, 960, 1344, 1536, 128, 128, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, -5, 13, 1, 114, 84, -26, -646, -684, 54, 1715, 1660, -148, -2152, -1008, 48, 512, -64, -64, -192, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, -3, 1, 33, 79, -28, -355, -586, 216, 1502, 1590, -594, -2887, -2124, 708, 2376, 1040, 80, -320, 64, 64, 192, 0, 0],
  [-1, 0, 0, 55, 2, 2, -1111, -64, -68, 10011, 605, 717, -40024, -1609, -2277, 76056, 2140, 1696, -60424, -368, -3040, -1056, 512, -64, 128, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -6, 26, 1, 144, -203, -66, -892, 714, 544, 2302, -1236, -1280, -2904, 1024, 1216, 1216, -448, 128, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, -2, 27, 3, 47, -217, -72, -281, 725, 376, 726, -1016, -780, -1112, 464, 656, 768, 64, 64, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -8, 2, 48, 152, -46, -290, -396, 196, 552, 228, -296, -136, -16, -64, -96, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 55, 2, 2, -1111, -64, -68, 10011, 605, 717, -40024, -1609, -2277, 76056, 2140, 1696, -60424, -368, -3040, -1056, 512, -64, 128, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 40, 0, -38, -534, -1, 471, 2812, 23, -2178, -7093, -116, 4580, 8808, 80, -3696, -3840, -256, -448, -192, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 40, 0, -38, -534, -1, 471, 2812, 23, -2178, -7093, -116, 4580, 8808, 80, -3696, -3840, -256, -448, -192, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 40, 0, -38, -534, -1, 471, 2812, 23, -2178, -7093, -116, 4580, 8808, 80, -3696, -3840, -256, -448, -192, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -1, -2, 97, 14, 6, -611, -11, 168, 1576, -220, -500, -1792, 560, 560, 448, -512, 64, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -6, 1, 18, 118, -15, -15, -396, -76, -316, 772, 452, 752, -496, -688, -768, -64, -64, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, -4, 1, 34, 120, -28, -382, -1105, 213, 1718, 3715, -522, -3557, -5724, 556, 2856, 2928, 304, 768, 128, -64, -192, 0, 0],
  [-1, 0, 1, 56, 2, -53, -1168, -68, 1041, 11186, 737, -9226, -50640, -2931, 37030, 117689, 6026, -72083, -138620, -4204, 55688, 59736, 3920, 4032, 672, -448, -64, -128, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -6, 1, 18, 118, -15, -15, -396, -76, -316, 772, 452, 752, -496, -688, -768, -64, -64, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 37, 1, -5, -455, -29, 116, 2226, 239, -676, -5503, -710, 1693, 6684, 788, -1320, -2800, -176, -768, -128, 64, 192, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 1, 36, 0, -34, -438, -5, 359, 2216, 27, -1614, -5441, -20, 3308, 6564, -112, -2640, -2704, 0, -320, -128, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -4, 1, 24, 76, -23, -145, -198, 98, 276, 114, -148, -68, -8, -32, -48, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 48, -2, -56, -298, 2, 282, 826, 48, -636, -1122, -96, 528, 568, 128, 64, 32, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 40, 0, -38, -534, -1, 471, 2812, 23, -2178, -7093, -116, 4580, 8808, 80, -3696, -3840, -256, -448, -192, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 1, 40, 0, -38, -534, -1, 471, 2812, 23, -2178, -7093, -116, 4580, 8808, 80, -3696, -3840, -256, -448, -192, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 96, -4, -112, -596, 4, 564, 1652, 96, -1272, -2244, -192, 1056, 1136, 256, 128, 64, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 96, -4, -112, -596, 4, 564, 1652, 96, -1272, -2244, -192, 1056, 1136, 256, 128, 64, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 24, -1, -28, -149, 1, 141, 413, 24, -318, -561, -48, 264, 284, 64, 32, 16, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, -4, 1, 28, 92, -27, -241, -502, 190, 856, 906, -540, -1172, -464, 560, 224, 32, 128, 192, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -4, 0, 3, 156, 1, -118, -2016, -32, 1502, 10143, 305, -6994, -24657, -986, 14763, 29508, 876, -11928, -12432, -720, -1024, -640, -64, -192, 0],
  [-1, 0, 1, 56, 2, -53, -1168, -68, 1041, 11186, 737, -9226, -50640, -2931, 37030, 117689, 6026, -72083, -138620, -4204, 55688, 59736, 3920, 4032, 672, -448, -64, -128, 0, 0],
  [0, 0, 0, 0, 0, -4, -1, 4, 159, 33, -150, -2107, -339, 1827, 10982, 1213, -8260, -27330, -2252, 17088, 33368, 1280, -13440, -13824, -896, -1664, -768, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, -3, 21, 4, 65, -99, -87, -296, 329, 300, 410, -244, -328, -360, -32, -32, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 1, 56, 2, -53, -1168, -68, 1041, 11178, 737, -9218, -50448, -2939, 36806, 116497, 6034, -70955, -135316, -4012, 53144, 55248, 3536, 6144, 2944, 64, 192, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 8, 192, -8, -224, -1192, 8, 1128, 3304, 192, -2544, -4488, -384, 2112, 2272, 512, 256, 128, 0],
  [-1, 0, 1, 56, 2, -53, -1168, -68, 1041, 11186, 737, -9226, -50640, -2931, 37030, 117689, 6026, -72083, -138620, -4204, 55688, 59736, 3920, 4032, 672, -448, -64, -128, 0, 0],
  [0, 0, -1, 0, 1, 52, 2, -49, -1008, -68, 889, 9042, 733, -7334, -39200, -2847, 28094, 88125, 5570, -52635, -100084, -3692, 38360, 39888, 2512, 4352, 2176, 64, 192, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 8, 192, -8, -224, -1192, 8, 1128, 3304, 192, -2544, -4488, -384, 2112, 2272, 512, 256, 128, 0]]


def qList : List ℤ := [-1, 1, 1, 60, -52, -58, -1393, 980, 1261, 15867, -7896, -12862, -94858, 24304, 65529, 311194, -20075, -184239, -567185, -37876, 275562, 537480, 73800, -168944, -174456, -8096, -8768, -1952, 1664, 384, 384]

def numList : List ℤ := [1, 5, 6, -57, -283, -345, 1200, 5942, 7234, -11532, -57080, -67623, 52803, 259034, 285093, -132231, -612804, -600857, 181998, 753306, 607360, -99176, -344072, -182104, -16800, -10592, -288, 2048, 768, 384]

def initial : List Nat := [0, 1, 2, 3, 4, 1, 5, 1, 2, 1, 6, 1, 5, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 7, 1, 1, 1, 1]

def nClasses : Nat := 52

abbrev Mask := Fin 32

def nearM (r : Mask) (j : Fin 5) : Nat :=
  ((nearTab[r.val]?.getD 0) >>> (2 * j.val)) % 4

def sideM (r : Mask) (j : Fin 5) : Nat :=
  ((sideTab[r.val]?.getD 0) >>> (2 * j.val)) % 4

def bitOK (r s t : Mask) (j : Fin 5) : Bool :=
  !s.val.testBit j.val || (nearM r j + sideM s j + nearM t j == 3)

def fits (r s t : Mask) : Bool :=
  bitOK r s t 0 && bitOK r s t 1 && bitOK r s t 2 && bitOK r s t 3 && bitOK r s t 4

def cls (r s : Mask) : Nat := ((labelTab[r.val]?.getD #[])[s.val]?).getD 0
def endFlag (c : Nat) : Bool := endTab[c]?.getD false
def targets (c : Nat) : List Nat := targetTab[c]?.getD []
def poly (c : Nat) : List ℤ := polyTab[c]?.getD []
def masks : List Mask := List.finRange 32
def choices (r s : Mask) : List Mask := masks.filter (fits r s)

def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: u, b :: v => (a+b) :: addL u v

def sumP : List Nat → List ℤ
  | [] => List.replicate 30 0
  | c :: cs => addL (poly c) (sumP cs)

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: ins a bs

def order : List Nat → List Nat
  | [] => []
  | a :: as => ins a (order as)

theorem ins_perm (a : Nat) (l : List Nat) : (ins a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    simp only [ins]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (.swap _ _ _)

theorem order_perm (l : List Nat) : (order l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (ins_perm a (order l)).trans (ih.cons a)

def labelOK (r s : Mask) : Bool :=
  (fits r s 0 == endFlag (cls r s)) &&
  (order ((choices r s).map (cls s)) == targets (cls r s)) &&
  (cls r s < nClasses)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem labels_checked : ∀ r s : Mask, labelOK r s = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem polynomials_checked : ∀ i : Fin nClasses,
    poly i.val ++ [0] = addL (if endFlag i.val then qList else List.replicate 31 0)
      (0 :: sumP (targets i.val)) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem initial_checked : masks.map (cls 0) = initial ∧ sumP initial = numList.map (- ·) := by decide +kernel

open PowerSeries
open scoped BigOperators

def decode (s : Mask) : Row := fun j => s.val.testBit j.val

noncomputable def rowEquiv : Mask ≃ Row := Equiv.ofBijective decode (by
  apply (Fintype.bijective_iff_injective_and_card decode).2
  constructor
  · have bits : ∀ r s : Mask, (∀ j : Fin 5, decode r j = decode s j) → r = s := by decide +kernel
    exact fun _ _ h => bits _ _ (congrFun h)
  · simp [Mask, Row])

theorem decode_zero : decode 0 = z := by decide +kernel

theorem good_bits (r s t : Mask) : good (decode r) (decode s) (decode t) ↔ fits r s t = true := by
  have tab : ∀ (u : Mask) (j : Fin 5),
      near (decode u) j = nearM u j ∧ side (decode u) j = sideM u j := by decide +kernel
  have b (j : Fin 5) : bitOK r s t j = true ↔
      (decode s j = true → near (decode r) j + side (decode s) j + near (decode t) j = 3) := by
    rw [(tab r j).1, (tab s j).2, (tab t j).1]
    unfold bitOK decode
    cases s.val.testBit j.val <;> simp
  unfold fits good
  simp only [Bool.and_eq_true, b]
  constructor
  · exact fun h => ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ j
    fin_cases j <;> assumption

theorem maskSum (f : Row → ℕ) :
    (∑ t : Row, f t) = (masks.map fun t => f (decode t)).sum := by
  rw [← rowEquiv.sum_comp f, Fin.sum_univ_def]
  rfl

theorem filterSum {α} (l : List α) (p : α → Bool) (f : α → ℕ) :
    (l.map fun i => if p i then f i else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem castListSum {α} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℚ) = (l.map fun i => (f i : ℚ)).sum := by
  induction l <;> simp [*]

theorem coeffListSum {α} (l : List α) (f : α → PowerSeries ℚ) (k : ℕ) :
    coeff k (l.map f).sum = (l.map fun i => coeff k (f i)).sum := by
  induction l <;> simp [*]

theorem maskW_succ (k : ℕ) (r s : Mask) :
    W (k+1) (decode r) (decode s) = ((choices r s).map fun t => W k (decode s) (decode t)).sum := by
  rw [W_succ, maskSum]
  unfold choices
  rw [← filterSum]
  simp only [good_bits]

noncomputable def F (r s : Mask) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (W k (decode r) (decode s) : ℚ)

theorem F_eq (r s : Mask) : F r s = (if fits r s 0 then 1 else 0) +
    X * ((choices r s).map (F s)).sum := by
  ext k
  cases k with
  | zero =>
    simp only [F, coeff_mk, W_zero, ← decode_zero, good_bits, map_add, coeff_zero_X_mul, add_zero]
    cases h : fits r s 0 <;> simp
  | succ k =>
    simp only [F, coeff_mk, maskW_succ, castListSum, map_add, coeff_succ_X_mul, coeffListSum]
    cases h : fits r s 0 <;> simp

theorem F_start : (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else
    (OMA.S_oeis_a183452.a n : ℚ)) = X * (masks.map (F 0)).sum := by
  ext n
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ k =>
    simp only [coeff_mk, Nat.succ_ne_zero, if_false, a_succ, maskSum, castListSum,
      coeff_succ_X_mul, coeffListSum, F, decode_zero]

open PowerSeries

noncomputable abbrev qSeries : PowerSeries ℚ :=
  -1 + X + X ^ 2 + 60 * X ^ 3 - 52 * X ^ 4 - 58 * X ^ 5 - 1393 * X ^ 6 + 980 * X ^ 7 + 1261 * X ^ 8 + 15867 * X ^ 9 - 7896 * X ^ 10 - 12862 * X ^ 11 - 94858 * X ^ 12 + 24304 * X ^ 13 + 65529 * X ^ 14 + 311194 * X ^ 15 - 20075 * X ^ 16 - 184239 * X ^ 17 - 567185 * X ^ 18 - 37876 * X ^ 19 + 275562 * X ^ 20 + 537480 * X ^ 21 + 73800 * X ^ 22 - 168944 * X ^ 23 - 174456 * X ^ 24 - 8096 * X ^ 25 - 8768 * X ^ 26 - 1952 * X ^ 27 + 1664 * X ^ 28 + 384 * X ^ 29 + 384 * X ^ 30

noncomputable abbrev numSeries : PowerSeries ℚ :=
  1 + 5 * X + 6 * X ^ 2 - 57 * X ^ 3 - 283 * X ^ 4 - 345 * X ^ 5 + 1200 * X ^ 6 + 5942 * X ^ 7 + 7234 * X ^ 8 - 11532 * X ^ 9 - 57080 * X ^ 10 - 67623 * X ^ 11 + 52803 * X ^ 12 + 259034 * X ^ 13 + 285093 * X ^ 14 - 132231 * X ^ 15 - 612804 * X ^ 16 - 600857 * X ^ 17 + 181998 * X ^ 18 + 753306 * X ^ 19 + 607360 * X ^ 20 - 99176 * X ^ 21 - 344072 * X ^ 22 - 182104 * X ^ 23 - 16800 * X ^ 24 - 10592 * X ^ 25 - 288 * X ^ 26 + 2048 * X ^ 27 + 768 * X ^ 28 + 384 * X ^ 29

noncomputable def evalL : List ℤ → PowerSeries ℚ
  | [] => 0
  | a :: u => (a : PowerSeries ℚ) + X * evalL u

theorem eval_replicate (n : ℕ) : evalL (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evalL, ih]

theorem eval_pad (u : List ℤ) : evalL (u ++ [0]) = evalL u := by
  induction u with
  | nil => simp [evalL]
  | cons a u ih => simp [evalL, ih]

theorem eval_shift (u : List ℤ) : evalL (0 :: u) = X * evalL u := by simp [evalL]

theorem eval_neg (u : List ℤ) : evalL (u.map (- ·)) = -evalL u := by
  induction u with
  | nil => simp [evalL]
  | cons a u ih => simp [evalL, ih, add_comm]

theorem eval_addL (u v : List ℤ) : evalL (addL u v) = evalL u + evalL v := by
  induction u generalizing v with
  | nil => simp [addL, evalL]
  | cons a u ih =>
    cases v with
    | nil => simp [addL, evalL]
    | cons b v =>
      simp [addL, evalL, ih]
      ring

theorem eval_sumP (cs : List ℕ) : evalL (sumP cs) =
    (cs.map (fun c => evalL (poly c))).sum := by
  induction cs with
  | nil => exact eval_replicate 30
  | cons c cs ih => simp [sumP, eval_addL, ih]

set_option maxHeartbeats 0 in
theorem eval_q : evalL qList = qSeries := by
  norm_num [qList, qSeries, evalL]
  ring

set_option maxHeartbeats 0 in
theorem eval_num : evalL numList = numSeries := by
  norm_num [numList, numSeries, evalL]
  ring

noncomputable def P (r s : Mask) : PowerSeries ℚ := evalL (poly (cls r s))

theorem P_eq (r s : Mask) : P r s = (if fits r s 0 then qSeries else 0) +
    X * ((choices r s).map (P s)).sum := by
  have hb : fits r s 0 = endFlag (cls r s) ∧
      order ((choices r s).map (cls s)) = targets (cls r s) ∧ cls r s < nClasses := by
    simpa [labelOK, Bool.and_eq_true, and_assoc] using labels_checked r s
  have e0 : evalL (if endFlag (cls r s) then qList else List.replicate 31 0) =
      (if fits r s 0 then qSeries else 0) := by
    rw [hb.1]
    cases h : endFlag (cls r s) with
    | false => exact eval_replicate 31
    | true => exact eval_q
  have ep : ((targets (cls r s)).map (fun c => evalL (poly c))).sum =
      ((choices r s).map (P s)).sum := by
    rw [← hb.2.1]
    change _ = ((choices r s).map (fun t => evalL (poly (cls s t)))).sum
    have hp := (order_perm ((choices r s).map (cls s))).map (fun c => evalL (poly c))
    simpa only [List.map_map, Function.comp_def] using hp.sum_eq
  have he := congrArg evalL (polynomials_checked ⟨cls r s, hb.2.2⟩)
  change evalL (poly (cls r s) ++ [0]) =
    evalL (addL (if endFlag (cls r s) then qList else List.replicate 31 0)
      (0 :: sumP (targets (cls r s)))) at he
  simpa only [P, eval_pad, eval_addL, e0, eval_shift, eval_sumP, ep] using he

theorem P_start : (masks.map (P 0)).sum = -numSeries := by
  calc
    _ = ((masks.map (cls 0)).map (fun c => evalL (poly c))).sum := by
      rw [List.map_map]
      rfl
    _ = _ := by rw [initial_checked.1, ← eval_sumP, initial_checked.2, eval_neg, eval_num]

open PowerSeries

theorem sum_series_mul {α : Type*} (l : List α) (f : α → PowerSeries ℚ)
    (q : PowerSeries ℚ) : (l.map f).sum * q = (l.map (fun t => f t * q)).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [add_mul, ih]

theorem coeff_list_congr {α : Type*} (l : List α) (f g : α → PowerSeries ℚ)
    (n : ℕ) (h : ∀ t, coeff n (f t) = coeff n (g t)) :
    coeff n (l.map f).sum = coeff n (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [h, ih]

theorem transfer_unique {α : Type*} (q : PowerSeries ℚ)
    (adj : α → α → List α) (G H b : α → α → PowerSeries ℚ)
    (hG : ∀ r s, G r s = b r s + X * ((adj r s).map (G s)).sum)
    (hH : ∀ r s, H r s = b r s * q + X * ((adj r s).map (H s)).sum)
    (r s : α) : G r s * q = H r s := by
  have he (i j : α) : G i j * q =
      b i j * q + X * ((adj i j).map (fun t => G j t * q)).sum := by
    calc
      G i j * q = (b i j + X * ((adj i j).map (G j)).sum) * q :=
        congrArg (· * q) (hG i j)
      _ = _ := by rw [add_mul, mul_assoc, sum_series_mul]
  have hz (p : PowerSeries ℚ) : coeff 0 (X * p) = 0 := by
    rw [mul_comm, coeff_zero_mul_X]
  have hs (p : PowerSeries ℚ) (k : ℕ) : coeff (k+1) (X * p) = coeff k p := by
    rw [mul_comm, coeff_succ_mul_X]
  have hc (n : ℕ) : ∀ i j, coeff n (G i j * q) = coeff n (H i j) := by
    induction n with
    | zero =>
      intro i j
      rw [he i j, hH i j]
      simp only [map_add, hz]
    | succ k ih =>
      intro i j
      rw [he i j, hH i j]
      simp only [map_add, hs]
      rw [coeff_list_congr (adj i j) (fun t => G j t * q) (H j) k (ih j)]
  exact PowerSeries.ext (fun n => hc n r s)

theorem F_mul_q (r s : Mask) : F r s * qSeries = P r s := by
  refine transfer_unique qSeries choices F P
    (fun i j => if fits i j 0 then 1 else 0) F_eq ?_ r s
  intro i j
  rw [P_eq]
  by_cases h : fits i j 0 <;> simp [h]

end A183452

open A183452 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183452.main := by
  change _ * qSeries = -PowerSeries.X * numSeries
  rw [F_start, mul_assoc, sum_series_mul]
  simp only [F_mul_q, P_start, mul_neg, neg_mul]

