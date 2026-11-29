import OMAStatements.S_mo_264810
import Mathlib

open OMA.S_mo_264810

namespace MO264810

section
open Matrix Polynomial


lemma det_block_scalar {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (P Q S : Matrix m m R) (r : R) :
    (fromBlocks P Q (r • (1 : Matrix m m R)) S).det = (P * S - r • Q).det := by
  set S' : Matrix m m R[X] := S.map C + (X : R[X]) • (1 : Matrix m m R[X]) with hS'
  set M : Matrix (m ⊕ m) (m ⊕ m) R[X] :=
    fromBlocks (P.map C) (Q.map C) ((C r) • (1 : Matrix m m R[X])) S' with hM
  have hmul : M * fromBlocks S' 0 (-((C r) • (1 : Matrix m m R[X]))) 1 =
      fromBlocks (P.map C * S' - (C r) • Q.map C) (Q.map C) 0 S' := by
    simp only [hM, fromBlocks_multiply]
    congr 1
    · simp [sub_eq_add_neg]
    · simp
    · simp
    · simp
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one] at hdet
  have hmon : (S'.det).Monic := by
    have : S' = (X : R[X]) • (1 : Matrix m m R[X]) - (-S).map C := by
      rw [Matrix.map_neg _ (fun a => map_neg C a)]
      simp [hS', sub_eq_add_neg, add_comm]
    have h2 := Matrix.charpoly_monic (-S)
    rw [Matrix.charpoly, Matrix.charmatrix] at h2
    convert h2 using 2
    rw [this]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
  have hc : M.det = (P.map C * S' - (C r) • Q.map C).det := hmon.isRegular.right hdet
  have hc0 := congrArg (Polynomial.evalRingHom (0 : R)) hc
  rw [RingHom.map_det, RingHom.map_det] at hc0
  have e1 : (Polynomial.evalRingHom (0 : R)).mapMatrix M = fromBlocks P Q (r • 1) S := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [hM, hS', h]
  have e2 : (Polynomial.evalRingHom (0 : R)).mapMatrix (P.map C * S' - (C r) • Q.map C) =
      P * S - r • Q := by
    ext i j
    simp [hS', Matrix.mul_apply, Matrix.one_apply, Polynomial.eval_finsetSum, apply_ite]
  rw [e1, e2] at hc0
  exact hc0

end

open Matrix hiding J

variable {R : Type} [CommRing R]

lemma J_transpose (k : ℕ) : (J R k)ᵀ = J R k := by
  ext i j
  simp only [J, Matrix.transpose_apply, Matrix.of_apply]
  rw [Nat.add_comm (j : ℕ) i]

lemma J_mul_J (k : ℕ) : J R k * J R k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi := i.isLt
  have hj := j.isLt
  let l : Fin (2 ^ (k - 1)) := ⟨2 ^ (k - 1) - 1 - i, by omega⟩
  have hl : (l : ℕ) = 2 ^ (k - 1) - 1 - i := rfl
  rw [Finset.sum_eq_single l]
  · simp only [J, Matrix.of_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos (by rw [hl]; omega), if_pos (by rw [hl]; omega), if_pos rfl, mul_one]
    · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      rw [if_pos (by rw [hl]; omega), if_neg (by rw [hl]; omega), mul_zero, if_neg h]
  · intro b _ hb
    simp only [J, Matrix.of_apply]
    have : (i : ℕ) + b + 1 ≠ 2 ^ (k - 1) := by
      intro e; apply hb; ext; rw [hl]; omega
    rw [if_neg this, zero_mul]
  · simp

lemma eq_reindex {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin n) (M : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (h : ∀ x y, M (e x) (e y) = B x y) :
    M = Matrix.reindex e e B := by
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  simp [h]

lemma be_inl (n : ℕ) (x : Fin (2 ^ (n + 1 - 1))) : ((blockEquiv n (Sum.inl x)) : ℕ) = x := by
  simp [blockEquiv]

lemma be_inr (n : ℕ) (x : Fin (2 ^ (n + 1 - 1))) :
    ((blockEquiv n (Sum.inr x)) : ℕ) = 2 ^ n + x := by
  simp [blockEquiv]; omega

lemma J_succ (n : ℕ) : J R (n + 2) =
    Matrix.reindex (blockEquiv n) (blockEquiv n) (fromBlocks 0 (J R (n + 1)) (J R (n + 1)) 0) := by
  apply eq_reindex
  have hp : 2 ^ (n + 2 - 1) = 2 * 2 ^ n := by
    rw [show n + 2 - 1 = n + 1 by omega, pow_succ]; ring
  have hq : 2 ^ (n + 1 - 1) = 2 ^ n := by rw [show n + 1 - 1 = n by omega]
  rintro (x | x) (y | y)
  all_goals
    have hx : (x : ℕ) < 2 ^ n := lt_of_lt_of_eq x.isLt hq
    have hy : (y : ℕ) < 2 ^ n := lt_of_lt_of_eq y.isLt hq
    simp only [J, Matrix.of_apply, be_inl, be_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
    split_ifs <;> first | rfl | (exfalso; omega)

lemma A_succ (a : ℕ → R) (n : ℕ) : A a (n + 2) = Matrix.reindex (blockEquiv n) (blockEquiv n)
    (fromBlocks (A a (n + 1)) (a (n + 2) • J R (n + 1)) (-(a (n + 2) • J R (n + 1)))
      (A a (n + 1))) := rfl

lemma reindex_mul' {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin n) (X Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma reindex_transpose' {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin n) (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (Matrix.reindex e e X)ᵀ = Matrix.reindex e e Xᵀ := by
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix]

lemma reindex_smul_one {m n : ℕ} (e : Fin m ⊕ Fin m ≃ Fin n) (s : R) :
    Matrix.reindex e e (s • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)) = s • 1 := by
  ext i j
  simp [Matrix.one_apply]

lemma inv (a : ℕ → R) : ∀ n : ℕ,
    A a (n + 1) * (A a (n + 1))ᵀ = (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) • (1 : Matrix _ _ R) ∧
    (A a (n + 1) * J R (n + 1))ᵀ = A a (n + 1) * J R (n + 1) := by
  intro n
  induction n with
  | zero =>
    have hs : ∀ i j : Fin (2 ^ (0 + 1 - 1)), i = j := fun i j => by
      ext; have := i.isLt; have := j.isLt; simp at *; try omega
    constructor
    · ext i j
      have := hs i j
      subst this
      simp [A, Matrix.mul_apply, sq]
    · ext i j
      have := hs i j
      subst this
      rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hJ : J R (n + 1) * (A a (n + 1))ᵀ = A a (n + 1) * J R (n + 1) := by
      rw [← h2, Matrix.transpose_mul, J_transpose]
    constructor
    · rw [A_succ, reindex_transpose', reindex_mul', fromBlocks_transpose, fromBlocks_multiply,
        Finset.sum_Icc_succ_top (by omega), ← reindex_smul_one (blockEquiv n), ← fromBlocks_one,
        fromBlocks_smul]
      simp only [show n + 1 + 1 = n + 2 from rfl]
      congr 2
      · rw [h1, Matrix.transpose_smul, J_transpose, Matrix.smul_mul, Matrix.mul_smul, J_mul_J,
          smul_smul, ← add_smul, sq]
      · rw [Matrix.transpose_neg, Matrix.transpose_smul, J_transpose, Matrix.mul_neg,
          Matrix.mul_smul, Matrix.smul_mul, hJ, smul_zero, neg_add_cancel]
      · rw [Matrix.transpose_smul, J_transpose, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
          hJ, smul_zero, neg_add_cancel]
      · rw [h1, Matrix.transpose_neg, Matrix.transpose_smul, J_transpose, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul,
          ← add_smul, sq]
        congr 1; exact add_comm _ _
    · rw [A_succ, J_succ, reindex_mul', reindex_transpose', fromBlocks_multiply,
        fromBlocks_transpose]
      congr 2 <;> simp [h2] <;> rw [J_transpose]

lemma det_step (a : ℕ → R) (n : ℕ) :
    (A a (n + 2)).det = (∑ i ∈ Finset.Icc 1 (n + 2), a i ^ 2) ^ (2 ^ n) := by
  obtain ⟨h1, h2⟩ := inv a n
  have hJ : J R (n + 1) * (A a (n + 1))ᵀ = A a (n + 1) * J R (n + 1) := by
    rw [← h2, Matrix.transpose_mul, J_transpose]
  have hJJ : (J R (n + 1)).det * (J R (n + 1)).det = 1 := by rw [← det_mul, J_mul_J, det_one]
  have hBJ : A a (n + 1) * J R (n + 1) * (A a (n + 1) * J R (n + 1)) =
      (∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) • (1 : Matrix _ _ R) := by
    calc A a (n + 1) * J R (n + 1) * (A a (n + 1) * J R (n + 1))
        = A a (n + 1) * J R (n + 1) * (J R (n + 1) * (A a (n + 1))ᵀ) := by rw [hJ]
      _ = A a (n + 1) * (J R (n + 1) * J R (n + 1)) * (A a (n + 1))ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [J_mul_J, Matrix.mul_one, h1]
  have hconj : Matrix.reindex (blockEquiv n) (blockEquiv n)
      (fromBlocks (1 : Matrix _ _ R) 0 0 (J R (n + 1))) * A a (n + 2) *
      Matrix.reindex (blockEquiv n) (blockEquiv n) (fromBlocks (1 : Matrix _ _ R) 0 0 (J R (n + 1)))
      = Matrix.reindex (blockEquiv n) (blockEquiv n)
      (fromBlocks (A a (n + 1)) (a (n + 2) • 1) ((-a (n + 2)) • 1)
        (J R (n + 1) * A a (n + 1) * J R (n + 1))) := by
    rw [A_succ, reindex_mul', reindex_mul', fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    simp [Matrix.mul_assoc]
    rw [J_mul_J]
  have hdet : (A a (n + 2)).det = (fromBlocks (A a (n + 1)) (a (n + 2) • 1) ((-a (n + 2)) • 1)
        (J R (n + 1) * A a (n + 1) * J R (n + 1))).det := by
    have := congrArg Matrix.det hconj
    simp only [det_mul, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul] at this
    calc (A a (n + 2)).det = (J R (n + 1)).det * (J R (n + 1)).det * (A a (n + 2)).det := by
          rw [hJJ, one_mul]
      _ = (J R (n + 1)).det * (A a (n + 2)).det * (J R (n + 1)).det := by ring
      _ = _ := this
  have hm : A a (n + 1) * (J R (n + 1) * A a (n + 1) * J R (n + 1)) -
      (-a (n + 2)) • (a (n + 2) • (1 : Matrix _ _ R)) =
      ((∑ i ∈ Finset.Icc 1 (n + 1), a i ^ 2) + a (n + 2) ^ 2) • (1 : Matrix _ _ R) := by
    rw [show A a (n + 1) * (J R (n + 1) * A a (n + 1) * J R (n + 1)) =
      A a (n + 1) * J R (n + 1) * (A a (n + 1) * J R (n + 1)) by simp only [Matrix.mul_assoc],
      hBJ, smul_smul, ← sub_smul]
    congr 1; ring
  rw [hdet, det_block_scalar, hm, det_smul, det_one, mul_one, Fintype.card_fin,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), show n + 1 - 1 = n by omega]

end MO264810
open MO264810

theorem OMA.solution : type_of% @OMA.S_mo_264810.main := by
  intro R _ a n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [det_step, show k + 2 - 2 = k by omega]
