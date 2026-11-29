import OMAStatements.S_mo_464181
import Mathlib

/-!
# Disproof of the claim of MathOverflow 464181

The claim: one constant `C` with `‖f(A) - f(A + H)‖ ≤ C L ‖H‖` (Euclidean operator norm) for all
real symmetric matrices of all sizes and all `L`-Lipschitz `f`. It fails already for
`f = |·|`, `L = 1`.

Plan of the proof (all in the namespace `MO464181`).

1. Cayley transform (`cayley`, `comm_bound`, `comm_bound4`). For a skew-symmetric `K` the matrix
   `1 + K` is invertible with inverse `R`, and `U = 2 R - 1` is orthogonal. For a diagonal `D`,
   `U D Uᵀ - D = 2 R (D K - K D) R Uᵀ` and `2 (D K - K D) = -(1 + K) (D - U D Uᵀ) U (1 + K)`.
   Applying the claim to `A = diag(lam)` and `A + H = U diag(lam) Uᵀ` and rescaling `K` gives the
   commutator estimate `‖|D| K - K |D|‖ ≤ 4 |C| ‖D K - K D‖` for every skew-symmetric `K`.

2. A Hankel matrix of cosecants (`X0`, `X0_sq`, `s_bound`, `norm_X0_le`). For
   `x a = 1 / sin (π (a + 1/2) / N)` the `N × N` matrix `X0 i j = x (i + j)` satisfies
   `X0 * X0 = s • 1` with `s = ∑_{k < N} x k ^ 2 ≤ 6 N ^ 2`: off the diagonal the product
   `x (i + k) x (j + k)` is a difference of cotangents divided by `sin (π (j - i) / N)`, and the sum
   of a periodic function over a period does not depend on the starting point. Hence
   `‖X0‖ ≤ 3 N`.

3. The example (`Kmat`, `lamv`, `comm_lam`, `bilin_eq`, `S_lb`). Dimension `N = 2 M`, `M = 2 m`.
   Eigenvalues `lam i = 9 ^ (M - i)` for `i < M` and `lam i = -3 * 9 ^ (i - M)` for `i ≥ M`;
   `K i j = x (i + j) / (lam i - lam j)` when `lam i`, `lam j` have opposite signs and `0`
   otherwise. Then `D K - K D = (X0 - J X0 J) / 2` with `J = diag(± 1)`, of norm at most `3 N`,
   while the entries of `|D| K - K |D|` between the two halves are
   `(mu j - mu i) / (mu i + mu j) * x (i + j)`, all nonnegative, and at least
   `M / (π (c + 1))` on the `c`-th antidiagonal below the middle one. Testing with the two
   indicator vectors of the halves gives `m * (M / π) * (1 + 1/2 + ... + 1/m) ≤ 12 |C| N ^ 2`,
   so the harmonic sums would be bounded by `96 π |C|` (`no_const`), which is false.
-/

namespace MO464181

open scoped Matrix.Norms.L2Operator NNReal
open Matrix Finset

/-- The bilinear form of a matrix is bounded by its operator norm. -/
lemma bilin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    |u ⬝ᵥ M *ᵥ v| ≤ ‖M‖ * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) := by
  have h := Matrix.inner_toEuclideanCLM M (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have h1 := abs_real_inner_le_norm (WithLp.toLp 2 u)
    (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (WithLp.toLp 2 v))
  have h2 := (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h2
  have e : ∀ w : Fin n → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (w ⬝ᵥ w) := by
    intro w
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  rw [h] at h1
  rw [e u] at h1
  rw [e v] at h2
  calc |u ⬝ᵥ M *ᵥ v| ≤ _ := h1
    _ ≤ Real.sqrt (u ⬝ᵥ u) * (‖M‖ * Real.sqrt (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

lemma norm_one_le {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp

lemma norm_orth_le {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hU] at h
  have h1 := norm_one_le (n := n)
  nlinarith [norm_nonneg U]

/-- The claim of the question for the constant `C`. -/
def Hyp (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A H U V : Matrix (Fin n) (Fin n) ℝ) (lam sig : Fin n → ℝ)
      (L : ℝ≥0) (f : ℝ → ℝ),
      A.IsSymm →
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      A = U * Matrix.diagonal lam * U.transpose →
      A + H = V * Matrix.diagonal sig * V.transpose →
      LipschitzWith L f →
      ‖U * Matrix.diagonal (fun i => f (lam i)) * U.transpose
          - V * Matrix.diagonal (fun i => f (sig i)) * V.transpose‖ ≤ C * L * ‖H‖

lemma skew_quad {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) (z : Fin n → ℝ) :
    z ⬝ᵥ K *ᵥ z = 0 := by
  have h : z ⬝ᵥ K *ᵥ z = -(z ⬝ᵥ K *ᵥ z) := by
    calc z ⬝ᵥ K *ᵥ z = (Kᵀ *ᵥ z) ⬝ᵥ z := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = -(K *ᵥ z ⬝ᵥ z) := by rw [hK, Matrix.neg_mulVec, neg_dotProduct]
      _ = -(z ⬝ᵥ K *ᵥ z) := by rw [dotProduct_comm]
  linarith

lemma isUnit_one_add {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) : IsUnit (1 + K) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hz : (1 + K) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h2 : (x - y) ⬝ᵥ ((1 + K) *ᵥ (x - y)) = 0 := by rw [hz, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, skew_quad K hK, add_zero] at h2
  have := dotProduct_self_eq_zero.mp h2
  exact sub_eq_zero.mp this

/-- The Cayley transform of a skew-symmetric matrix and the commutator identities. -/
lemma cayley {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    ∃ U R : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ ‖R‖ ≤ 1 ∧
      ∀ D : Matrix (Fin n) (Fin n) ℝ,
        U * D * Uᵀ - D = (2 : ℝ) • (R * (D * K - K * D) * R * Uᵀ) ∧
        (2 : ℝ) • (D * K - K * D) = -((1 + K) * (D - U * D * Uᵀ) * U * (1 + K)) := by
  obtain ⟨u, hu⟩ := isUnit_one_add K hK
  set P : Matrix (Fin n) (Fin n) ℝ := 1 + K with hP
  set R : Matrix (Fin n) (Fin n) ℝ := ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)
    with hRdef
  have hPR : P * R = 1 := by rw [← hu]; exact u.mul_inv
  have hRP : R * P = 1 := by rw [← hu]; exact u.inv_mul
  set Q : Matrix (Fin n) (Fin n) ℝ := 1 - K with hQ
  set T : Matrix (Fin n) (Fin n) ℝ := Rᵀ with hT
  have hPt : Pᵀ = Q := by rw [hP, hQ, Matrix.transpose_add, Matrix.transpose_one, hK]; abel
  have hQT : Q * T = 1 := by
    have := congrArg Matrix.transpose hRP
    rw [Matrix.transpose_mul, Matrix.transpose_one, hPt] at this
    exact this
  have hTQ : T * Q = 1 := by
    have := congrArg Matrix.transpose hPR
    rw [Matrix.transpose_mul, Matrix.transpose_one, hPt] at this
    exact this
  have hPQ : P + Q = 1 + 1 := by rw [hP, hQ]; abel
  have key1 : R * T + R * T = R + T := by
    calc R * T + R * T = R * (1 + 1) * T := by noncomm_ring
      _ = R * (P + Q) * T := by rw [hPQ]
      _ = (R * P) * T + R * (Q * T) := by noncomm_ring
      _ = R + T := by rw [hRP, hQT, one_mul, mul_one]; abel
  have key2 : T * R + T * R = R + T := by
    calc T * R + T * R = T * (1 + 1) * R := by noncomm_ring
      _ = T * (P + Q) * R := by rw [hPQ]
      _ = T * (P * R) + (T * Q) * R := by noncomm_ring
      _ = R + T := by rw [hPR, hTQ, one_mul, mul_one]; abel
  set U : Matrix (Fin n) (Fin n) ℝ := R + R - 1 with hU
  have hUt : Uᵀ = T + T - 1 := by
    rw [hU, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
  have hUU : U * Uᵀ = 1 := by
    rw [hUt, hU]
    calc (R + R - 1) * (T + T - 1)
        = (R * T + R * T) + (R * T + R * T) - (R + R) - (T + T) + 1 := by noncomm_ring
      _ = 1 := by rw [key1]; abel
  have hUU' : Uᵀ * U = 1 := by
    rw [hUt, hU]
    calc (T + T - 1) * (R + R - 1)
        = (T * R + T * R) + (T * R + T * R) - (R + R) - (T + T) + 1 := by noncomm_ring
      _ = 1 := by rw [key2]; abel
  have hRnorm : ‖R‖ ≤ 1 := by
    have h1 : (2 : ℝ) • R = U + 1 := by rw [hU, two_smul]; abel
    have h2 : ‖(2 : ℝ) • R‖ = 2 * ‖R‖ := by rw [norm_smul]; simp
    have h3 : ‖U + 1‖ ≤ ‖U‖ + ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_add_le _ _
    have h4 := norm_orth_le U hUU'
    have h5 := norm_one_le (n := n)
    rw [h1] at h2
    linarith
  refine ⟨U, R, hUU, hUU', hRnorm, fun D => ⟨?_, ?_⟩⟩
  · have c1 : R * (D * K - K * D) * R = R * D - D * R := by
      have e : D * K - K * D = D * P - P * D := by rw [hP]; noncomm_ring
      rw [e]
      calc R * (D * P - P * D) * R = R * D * (P * R) - (R * P) * D * R := by noncomm_ring
        _ = R * D - D * R := by rw [hPR, hRP, one_mul, mul_one]
    rw [c1, two_smul]
    calc U * D * Uᵀ - D = U * D * Uᵀ - D * (U * Uᵀ) := by rw [hUU, mul_one]
      _ = (U * D - D * U) * Uᵀ := by noncomm_ring
      _ = (R * D - D * R) * Uᵀ + (R * D - D * R) * Uᵀ := by rw [hU]; noncomm_ring
  · have c2 : P * (D * R - R * D) * P = P * D - D * P := by
      calc P * (D * R - R * D) * P = P * D * (R * P) - (P * R) * D * P := by noncomm_ring
        _ = P * D - D * P := by rw [hPR, hRP, one_mul, mul_one]
    have c3 : (D - U * D * Uᵀ) * U = D * U - U * D := by
      calc (D - U * D * Uᵀ) * U = D * U - U * D * (Uᵀ * U) := by noncomm_ring
        _ = D * U - U * D := by rw [hUU', mul_one]
    have c4 : D * U - U * D = (D * R - R * D) + (D * R - R * D) := by rw [hU]; noncomm_ring
    calc (2 : ℝ) • (D * K - K * D) = -((P * D - D * P) + (P * D - D * P)) := by
          rw [two_smul, hP]; noncomm_ring
      _ = -(P * ((D * R - R * D) + (D * R - R * D)) * P) := by
          rw [← c2]; noncomm_ring
      _ = -(P * (D - U * D * Uᵀ) * U * P) := by rw [← c4, ← c3]; noncomm_ring

lemma lip_abs : LipschitzWith 1 (fun x : ℝ => |x|) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_abs_sub_abs_le_abs_sub x y

lemma norm_mul4_le {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    (norm_nonneg _))

lemma real_aux1 (p e u k : ℝ) (hp0 : 0 ≤ p) (he : 0 ≤ e) (hu0 : 0 ≤ u) (hp : p ≤ 1 + k)
    (hu : u ≤ 1) : p * e * u * p ≤ (1 + k) ^ 2 * e := by
  have h1 : p * p ≤ (1 + k) * (1 + k) := mul_self_le_mul_self hp0 hp
  have h2 : e * u ≤ e := by nlinarith
  have h3 : p * p * (e * u) ≤ (1 + k) * (1 + k) * e :=
    mul_le_mul h1 h2 (mul_nonneg he hu0) (by nlinarith)
  nlinarith

lemma real_aux2 (r c t : ℝ) (hr0 : 0 ≤ r) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (hr : r ≤ 1)
    (ht : t ≤ 1) : r * c * r * t ≤ c := by
  have h1 : r * r ≤ 1 := by nlinarith
  have h2 : c * t ≤ c := by nlinarith
  have h3 : r * r * (c * t) ≤ 1 * c := mul_le_mul h1 h2 (mul_nonneg hc ht0) zero_le_one
  nlinarith

lemma comm_bound (C : ℝ) (hC : Hyp C) {n : ℕ} (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    ‖diagonal (fun i => |lam i|) * K - K * diagonal (fun i => |lam i|)‖
      ≤ |C| * (1 + ‖K‖) ^ 2 * ‖diagonal lam * K - K * diagonal lam‖ := by
  obtain ⟨U, R, hUU, hUU', hR, hD⟩ := cayley K hK
  have hUmem : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; exact hUU
  have key := hC n (diagonal lam) (U * diagonal lam * Uᵀ - diagonal lam) 1 U lam lam 1
    (fun x => |x|) (Matrix.isSymm_diagonal lam) (one_mem _) hUmem (by simp) (by abel) lip_abs
  simp only [one_mul, Matrix.transpose_one, mul_one, NNReal.coe_one] at key
  generalize diagonal lam = Dl at key hD ⊢
  generalize diagonal (fun i => |lam i|) = Da at key hD ⊢
  have hUn := norm_orth_le U hUU'
  have hUtn : ‖Uᵀ‖ ≤ 1 := norm_orth_le Uᵀ (by rw [Matrix.transpose_transpose]; exact hUU)
  have hPn : ‖1 + K‖ ≤ 1 + ‖K‖ := (norm_add_le _ _).trans (by linarith [norm_one_le (n := n)])
  have hc := norm_nonneg (Dl * K - K * Dl)
  have hE := norm_nonneg (Da - U * Da * Uᵀ)
  have hH : ‖U * Dl * Uᵀ - Dl‖ ≤ 2 * ‖Dl * K - K * Dl‖ := by
    rw [(hD Dl).1, norm_smul, Real.norm_ofNat]
    have h1 := norm_mul4_le R (Dl * K - K * Dl) R Uᵀ
    have h2 := real_aux2 ‖R‖ ‖Dl * K - K * Dl‖ ‖Uᵀ‖ (norm_nonneg _) hc (norm_nonneg _) hR hUtn
    linarith
  have hA : 2 * ‖Da * K - K * Da‖ ≤ (1 + ‖K‖) ^ 2 * ‖Da - U * Da * Uᵀ‖ := by
    have e : ‖(2 : ℝ) • (Da * K - K * Da)‖ = 2 * ‖Da * K - K * Da‖ := by
      rw [norm_smul, Real.norm_ofNat]
    rw [← e, (hD Da).2, norm_neg]
    have h1 := norm_mul4_le (1 + K) (Da - U * Da * Uᵀ) U (1 + K)
    have h2 := real_aux1 ‖1 + K‖ ‖Da - U * Da * Uᵀ‖ ‖U‖ ‖K‖ (norm_nonneg _) hE (norm_nonneg _)
      hPn hUn
    linarith
  have hkey : ‖Da - U * Da * Uᵀ‖ ≤ |C| * (2 * ‖Dl * K - K * Dl‖) := by
    calc ‖Da - U * Da * Uᵀ‖ ≤ C * ‖U * Dl * Uᵀ - Dl‖ := key
      _ ≤ |C| * ‖U * Dl * Uᵀ - Dl‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * (2 * ‖Dl * K - K * Dl‖) := mul_le_mul_of_nonneg_left hH (abs_nonneg C)
  have hsq : 0 ≤ (1 + ‖K‖) ^ 2 := sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left hkey hsq
  have h6 : (1 + ‖K‖) ^ 2 * (|C| * (2 * ‖Dl * K - K * Dl‖))
      = 2 * (|C| * (1 + ‖K‖) ^ 2 * ‖Dl * K - K * Dl‖) := by ring
  linarith

/-- The cosecant at the half-integer points `π (a + 1/2) / N`. -/
noncomputable def xs (N a : ℕ) : ℝ := 1 / Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / N)

/-- The cotangent at the half-integer points `π (a + 1/2) / N`. -/
noncomputable def ct (N a : ℕ) : ℝ :=
  Real.cos (Real.pi * ((a : ℝ) + 1 / 2) / N) / Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / N)

lemma arg_shift (N : ℕ) (hN : 0 < N) (a : ℕ) :
    Real.pi * (((a + N : ℕ) : ℝ) + 1 / 2) / N = Real.pi * ((a : ℝ) + 1 / 2) / N + Real.pi := by
  have : (N : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma sin_ne (N : ℕ) (hN : 0 < N) (a : ℕ) :
    Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / N) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  have h1 : (2 * ((k : ℝ) * N)) = 2 * a + 1 := by
    field_simp at hk
    linarith
  have h2 : (2 * (k * (N : ℤ))) = 2 * (a : ℤ) + 1 := by exact_mod_cast h1
  omega

lemma xs_shift (N : ℕ) (hN : 0 < N) (a : ℕ) : xs N (a + N) = - xs N a := by
  unfold xs
  rw [arg_shift N hN a, Real.sin_add_pi, div_neg]

lemma ct_shift (N : ℕ) (hN : 0 < N) (a : ℕ) : ct N (a + N) = ct N a := by
  unfold ct
  rw [arg_shift N hN a, Real.sin_add_pi, Real.cos_add_pi, neg_div_neg_eq]

lemma sum_shift (g : ℕ → ℝ) (N : ℕ) (hg : ∀ a, g (a + N) = g a) (i : ℕ) :
    ∑ k ∈ range N, g (i + k) = ∑ k ∈ range N, g k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := Finset.sum_range_succ (fun k => g (i + k)) N
    have h2 := Finset.sum_range_succ' (fun k => g (i + k)) N
    have h3 : ∑ k ∈ range N, g (i + 1 + k) = ∑ k ∈ range N, g (i + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by congr 1; ring
    simp only [add_zero] at h2
    rw [h3, ← ih]
    have := hg i
    linarith

lemma sin_diff_ne (N : ℕ) (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    Real.sin (Real.pi * ((j : ℝ) - i) / N) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hN' : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hpi := Real.pi_ne_zero
  have h1 : (k : ℝ) * N = (j : ℝ) - i := by
    field_simp at hk
    linarith
  have h2 : k * (N : ℤ) = (j : ℤ) - i := by exact_mod_cast h1
  have hi' : (i : ℤ) < N := by exact_mod_cast hi
  have hj' : (j : ℤ) < N := by exact_mod_cast hj
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0
    apply hij
    have : (j : ℤ) = i := by linarith
    exact_mod_cast this.symm
  · nlinarith

lemma alg_aux (sa ca sb cb : ℝ) (ha : sa ≠ 0) (hb : sb ≠ 0) (hd : sb * ca - cb * sa ≠ 0) :
    1 / sa * (1 / sb) = (ca / sa - cb / sb) / (sb * ca - cb * sa) := by
  rw [eq_div_iff hd]
  field_simp

lemma prod_xs (N : ℕ) (hN : 0 < N) (i j k : ℕ)
    (hij : Real.sin (Real.pi * ((j : ℝ) - i) / N) ≠ 0) :
    xs N (i + k) * xs N (j + k)
      = (ct N (i + k) - ct N (j + k)) / Real.sin (Real.pi * ((j : ℝ) - i) / N) := by
  have ha := sin_ne N hN (i + k)
  have hb := sin_ne N hN (j + k)
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e : Real.pi * ((j : ℝ) - i) / N
      = Real.pi * (((j + k : ℕ) : ℝ) + 1 / 2) / N - Real.pi * (((i + k : ℕ) : ℝ) + 1 / 2) / N := by
    push_cast
    field_simp
    ring
  rw [e] at hij ⊢
  unfold xs ct
  rw [Real.sin_sub] at hij ⊢
  exact alg_aux _ _ _ _ ha hb hij

/-- The Hankel matrix of cosecants. -/
noncomputable def X0 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => xs N ((i : ℕ) + (j : ℕ))

lemma X0_transpose (N : ℕ) : (X0 N)ᵀ = X0 N := by
  ext i j
  simp [X0, add_comm]

lemma X0_sq (N : ℕ) (hN : 0 < N) :
    X0 N * X0 N = (∑ k ∈ range N, xs N k ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have e : ∑ k : Fin N, X0 N i k * X0 N k j
      = ∑ k ∈ range N, xs N ((i : ℕ) + k) * xs N ((j : ℕ) + k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => xs N ((i : ℕ) + k) * xs N ((j : ℕ) + k)) N]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [X0, add_comm]
  rw [e]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, smul_eq_mul, mul_one]
    rw [← sum_shift (fun a => xs N a ^ 2) N (fun a => by rw [xs_shift N hN a]; ring) (i : ℕ)]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [if_neg hij, smul_eq_mul, mul_zero]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have hs := sin_diff_ne N i j i.2 j.2 hne
    rw [Finset.sum_congr rfl fun k _ => prod_xs N hN i j k hs, ← Finset.sum_div,
      Finset.sum_sub_distrib, sum_shift (ct N) N (ct_shift N hN) i,
      sum_shift (ct N) N (ct_shift N hN) j, sub_self, zero_div]

lemma sin_arg_pos (N c : ℕ) (hc : c < N) :
    0 < Real.sin (Real.pi * ((c : ℝ) + 1 / 2) / N) := by
  have hN : (0 : ℝ) < N := by
    have : 0 < N := by omega
    positivity
  have hc' : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hN]
    have := Real.pi_pos
    nlinarith

lemma xs_pos (N c : ℕ) (hc : c < N) : 0 < xs N c := by
  unfold xs
  exact one_div_pos.mpr (sin_arg_pos N c hc)

lemma xs_ge (N c : ℕ) (hc : c < N) : (N : ℝ) / (Real.pi * ((c : ℝ) + 1)) ≤ xs N c := by
  have hN : (0 : ℝ) < N := by
    have : 0 < N := by omega
    positivity
  have hpi := Real.pi_pos
  have hs := sin_arg_pos N c hc
  have h1 : Real.sin (Real.pi * ((c : ℝ) + 1 / 2) / N) ≤ Real.pi * ((c : ℝ) + 1 / 2) / N :=
    Real.sin_le (by positivity)
  have h2 : Real.pi * ((c : ℝ) + 1 / 2) / N ≤ Real.pi * ((c : ℝ) + 1) / N := by
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith
  unfold xs
  have h3 : (N : ℝ) / (Real.pi * ((c : ℝ) + 1)) = 1 / (Real.pi * ((c : ℝ) + 1) / N) := by
    field_simp
  rw [h3]
  exact one_div_le_one_div_of_le hs (h1.trans h2)

lemma xs_reflect (N : ℕ) (c d : ℕ) (h : c + d + 1 = N) : xs N d = xs N c := by
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have e : Real.pi * ((d : ℝ) + 1 / 2) / N = Real.pi - Real.pi * ((c : ℝ) + 1 / 2) / N := by
    have hN2 : (N : ℝ) = c + d + 1 := by exact_mod_cast h.symm
    field_simp
    rw [hN2]
    ring
  unfold xs
  rw [e, Real.sin_pi_sub]

lemma sum_odd_sq (N : ℕ) :
    ∑ k ∈ range N, 1 / (2 * (k : ℝ) + 1) ^ 2 ≤ 3 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : 1 / (2 * (N : ℝ) + 1) ^ 2 ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have h2 : 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) = 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2) := by
      field_simp
      ring
    push_cast
    have h3 : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
    rw [h3]
    linarith

lemma csc_sq_le (x c : ℝ) (hc : 0 < c) (h : c ≤ x) : (1 / x) ^ 2 ≤ 1 / c ^ 2 := by
  rw [_root_.one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ hc.le h 2

lemma xs_sq_le (N k : ℕ) (hk : k < N) :
    xs N k ^ 2 ≤ (N : ℝ) ^ 2 * (1 / (2 * (k : ℝ) + 1) ^ 2
      + 1 / (2 * ((N - 1 - k : ℕ) : ℝ) + 1) ^ 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = k + d + 1 := ⟨N - 1 - k, by omega⟩
  have hd : k + d + 1 - 1 - k = d := by omega
  rw [hd]
  have hN : (0 : ℝ) < ((k + d + 1 : ℕ) : ℝ) := by positivity
  have hpi := Real.pi_pos
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have t1 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) ^ 2 := by positivity
  have t2 : (0 : ℝ) ≤ 1 / (2 * (d : ℝ) + 1) ^ 2 := by positivity
  have hN2 : (0 : ℝ) ≤ ((k + d + 1 : ℕ) : ℝ) ^ 2 := by positivity
  -- a common bound: if `c ≤ k + d + 1` then `xs N c ^ 2 ≤ N ^ 2 / (2 c + 1) ^ 2`
  have main : ∀ c : ℕ, 2 * c + 1 ≤ k + d + 1 →
      xs (k + d + 1) c ^ 2 ≤ ((k + d + 1 : ℕ) : ℝ) ^ 2 * (1 / (2 * (c : ℝ) + 1) ^ 2) := by
    intro c hcN
    have hcN' : 2 * (c : ℝ) + 1 ≤ ((k + d + 1 : ℕ) : ℝ) := by exact_mod_cast hcN
    have hx0 : 0 ≤ Real.pi * ((c : ℝ) + 1 / 2) / ((k + d + 1 : ℕ) : ℝ) := by positivity
    have hx1 : Real.pi * ((c : ℝ) + 1 / 2) / ((k + d + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN]
      nlinarith
    have hj := Real.mul_le_sin hx0 hx1
    have e : 2 / Real.pi * (Real.pi * ((c : ℝ) + 1 / 2) / ((k + d + 1 : ℕ) : ℝ))
        = (2 * (c : ℝ) + 1) / ((k + d + 1 : ℕ) : ℝ) := by
      field_simp
    rw [e] at hj
    have hpos : 0 < (2 * (c : ℝ) + 1) / ((k + d + 1 : ℕ) : ℝ) := by positivity
    have := csc_sq_le _ _ hpos hj
    unfold xs
    refine this.trans (le_of_eq ?_)
    field_simp
  by_cases hcase : 2 * k + 1 ≤ k + d + 1
  · have := main k hcase
    nlinarith
  · have h2 : 2 * d + 1 ≤ k + d + 1 := by omega
    have := main d h2
    rw [xs_reflect (k + d + 1) k d rfl] at this
    nlinarith

lemma s_bound (N : ℕ) : ∑ k ∈ range N, xs N k ^ 2 ≤ 6 * (N : ℝ) ^ 2 := by
  have h1 : ∑ k ∈ range N, xs N k ^ 2
      ≤ ∑ k ∈ range N, (N : ℝ) ^ 2 * (1 / (2 * (k : ℝ) + 1) ^ 2
        + 1 / (2 * ((N - 1 - k : ℕ) : ℝ) + 1) ^ 2) :=
    Finset.sum_le_sum fun k hk => xs_sq_le N k (Finset.mem_range.mp hk)
  have h2 := Finset.sum_range_reflect (fun j : ℕ => 1 / (2 * (j : ℝ) + 1) ^ 2) N
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h2] at h1
  have h3 := sum_odd_sq N
  have h4 : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
  have h5 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  nlinarith

lemma norm_X0_le (N : ℕ) (hN : 0 < N) : ‖X0 N‖ ≤ 3 * (N : ℝ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (X0 N)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, X0_transpose, X0_sq N hN, norm_smul] at h
  have hs := s_bound N
  have hs0 : 0 ≤ ∑ k ∈ range N, xs N k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [Real.norm_of_nonneg hs0] at h
  have h1 := norm_one_le (n := N)
  have h0 := norm_nonneg (X0 N)
  have h01 := norm_nonneg (1 : Matrix (Fin N) (Fin N) ℝ)
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

lemma comm_bound4 (C : ℝ) (hC : Hyp C) {n : ℕ} (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    ‖diagonal (fun i => |lam i|) * K - K * diagonal (fun i => |lam i|)‖
      ≤ 4 * |C| * ‖diagonal lam * K - K * diagonal lam‖ := by
  have hk0 := norm_nonneg K
  have ht : 0 < (1 + ‖K‖)⁻¹ := by positivity
  have htK : (1 + ‖K‖)⁻¹ * ‖K‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  generalize (1 + ‖K‖)⁻¹ = t at ht htK
  have h := comm_bound C hC lam (t • K) (by rw [Matrix.transpose_smul, hK, smul_neg])
  have e : ∀ D : Matrix (Fin n) (Fin n) ℝ, D * (t • K) - (t • K) * D = t • (D * K - K * D) := by
    intro D
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hk : ‖t • K‖ = t * ‖K‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  rw [e, e, hk, norm_smul, norm_smul, Real.norm_of_nonneg ht.le] at h
  generalize ‖diagonal (fun i => |lam i|) * K - K * diagonal (fun i => |lam i|)‖ = a at h ⊢
  have hb := norm_nonneg (diagonal lam * K - K * diagonal lam)
  generalize ‖diagonal lam * K - K * diagonal lam‖ = b at h hb ⊢
  have h1 : (1 + t * ‖K‖) ^ 2 ≤ 4 := by nlinarith [mul_nonneg ht.le hk0]
  have h2 : |C| * (1 + t * ‖K‖) ^ 2 * (t * b) ≤ |C| * 4 * (t * b) := by
    have hc := abs_nonneg C
    have htb := mul_nonneg ht.le hb
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) htb
  have h3 : t * a ≤ t * (4 * |C| * b) := by linarith
  exact le_of_mul_le_mul_left h3 ht

/-- The sign pattern: `+1` on the first half, `-1` on the second half. -/
noncomputable def sgn (M i : ℕ) : ℝ := if i < M then 1 else -1

/-- The absolute values of the eigenvalues. -/
noncomputable def mu (M i : ℕ) : ℝ := if i < M then 9 ^ (M - i) else 3 * 9 ^ (i - M)

lemma mu_pos (M i : ℕ) : 0 < mu M i := by
  unfold mu
  split_ifs <;> positivity

lemma sgn_cases (M i : ℕ) : sgn M i = 1 ∨ sgn M i = -1 := by
  unfold sgn
  split_ifs <;> simp

/-- The entries of the skew-symmetric matrix. -/
noncomputable def kN (M i j : ℕ) : ℝ :=
  (1 - sgn M i * sgn M j) / 2 * xs (M + M) (i + j) / (sgn M i * mu M i - sgn M j * mu M j)

/-- The skew-symmetric matrix. -/
noncomputable def Kmat (M : ℕ) : Matrix (Fin (M + M)) (Fin (M + M)) ℝ :=
  Matrix.of fun i j => kN M i j

/-- The eigenvalues. -/
noncomputable def lamv (M : ℕ) : Fin (M + M) → ℝ := fun i => sgn M i * mu M i

lemma kN_skew (M i j : ℕ) : kN M j i = - kN M i j := by
  unfold kN
  rw [show sgn M j * mu M j - sgn M i * mu M i = -(sgn M i * mu M i - sgn M j * mu M j) by ring,
    div_neg, add_comm j i, mul_comm (sgn M j) (sgn M i)]

lemma Kmat_skew (M : ℕ) : (Kmat M)ᵀ = - Kmat M := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  exact kN_skew M i j

lemma kN_comm (M i j : ℕ) :
    (sgn M i * mu M i - sgn M j * mu M j) * kN M i j
      = (1 - sgn M i * sgn M j) / 2 * xs (M + M) (i + j) := by
  unfold kN
  have hi := mu_pos M i
  have hj := mu_pos M j
  have key : sgn M i * sgn M j = 1 ∨ sgn M i * mu M i - sgn M j * mu M j ≠ 0 := by
    rcases sgn_cases M i with h1 | h1 <;> rcases sgn_cases M j with h2 | h2 <;> rw [h1, h2]
    · left; norm_num
    · right
      have : 0 < (1 : ℝ) * mu M i - -1 * mu M j := by linarith
      exact this.ne'
    · right
      have : (-1 : ℝ) * mu M i - 1 * mu M j < 0 := by linarith
      exact this.ne
    · left; norm_num
  rcases key with h | h
  · rw [h]
    simp
  · generalize sgn M i * mu M i - sgn M j * mu M j = d at h ⊢
    field_simp

lemma comm_lam (M : ℕ) :
    diagonal (lamv M) * Kmat M - Kmat M * diagonal (lamv M)
      = (1 / 2 : ℝ) • (X0 (M + M) - diagonal (fun i : Fin (M + M) => sgn M i) * X0 (M + M)
          * diagonal (fun i : Fin (M + M) => sgn M i)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, Kmat, X0, lamv, Matrix.of_apply]
  linear_combination kN_comm M i j

lemma comm_abs_apply (M : ℕ) (i j : Fin (M + M)) :
    (diagonal (fun i => |lamv M i|) * Kmat M - Kmat M * diagonal (fun i => |lamv M i|)) i j
      = (mu M i - mu M j) * kN M i j := by
  have habs : ∀ i : Fin (M + M), |lamv M i| = mu M i := by
    intro i
    unfold lamv
    rw [abs_mul, abs_of_pos (mu_pos _ _)]
    rcases sgn_cases M i with h | h <;> rw [h] <;> simp
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, habs, Kmat,
    Matrix.of_apply]
  ring

lemma norm_comm_lam (M : ℕ) (hM : 0 < M) :
    ‖diagonal (lamv M) * Kmat M - Kmat M * diagonal (lamv M)‖ ≤ 3 * ((M + M : ℕ) : ℝ) := by
  rw [comm_lam, norm_smul]
  have hJ : ‖(diagonal (fun i : Fin (M + M) => sgn M i) : Matrix (Fin (M + M)) (Fin (M + M)) ℝ)‖
      ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rcases sgn_cases M i with h | h <;> rw [h] <;> simp
  have hX := norm_X0_le (M + M) (by omega)
  generalize (diagonal (fun i : Fin (M + M) => sgn M i) : Matrix (Fin (M + M)) (Fin (M + M)) ℝ)
    = J at hJ ⊢
  have h1 : ‖X0 (M + M) - J * X0 (M + M) * J‖ ≤ ‖X0 (M + M)‖ + ‖J * X0 (M + M) * J‖ :=
    norm_sub_le _ _
  have h2 : ‖J * X0 (M + M) * J‖ ≤ ‖J‖ * ‖X0 (M + M)‖ * ‖J‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h3 : ‖J‖ * ‖X0 (M + M)‖ * ‖J‖ ≤ ‖X0 (M + M)‖ := by
    have hj0 := norm_nonneg J
    have hx0 := norm_nonneg (X0 (M + M))
    have := real_aux2 ‖J‖ ‖X0 (M + M)‖ 1 hj0 hx0 zero_le_one hJ le_rfl
    nlinarith
  have h4 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by rw [Real.norm_of_nonneg (by norm_num)]
  rw [h4]
  linarith

/-- The first test vector: the indicator of the second half. -/
noncomputable def uN (M i : ℕ) : ℝ := (1 - sgn M i) / 2

/-- The second test vector: the indicator of the first half. -/
noncomputable def vN (M i : ℕ) : ℝ := (1 + sgn M i) / 2

/-- The terms of the bilinear form. -/
noncomputable def tt (M a b : ℕ) : ℝ :=
  (9 ^ (M - b) - 3 * 9 ^ a) / (3 * 9 ^ a + 9 ^ (M - b)) * xs (M + M) (M + a + b)

lemma G_alg (x y w : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1 - -1) / 2 * ((x - y) * ((1 - -1 * 1) / 2 * w / (-1 * x - 1 * y))) * ((1 + 1) / 2)
      = (y - x) / (x + y) * w := by
  have h : x + y ≠ 0 := by positivity
  rw [show (-1 : ℝ) * x - 1 * y = -(x + y) by ring]
  field_simp
  ring

lemma G_eq (M a b : ℕ) (hb : b < M) :
    uN M (M + a) * ((mu M (M + a) - mu M b) * kN M (M + a) b) * vN M b = tt M a b := by
  have h1 : ¬ (M + a < M) := by omega
  unfold uN vN kN mu sgn tt
  simp only [h1, hb, if_true, if_false, Nat.add_sub_cancel_left]
  have hx : (0 : ℝ) < 3 * 9 ^ a := by positivity
  have hy : (0 : ℝ) < 9 ^ (M - b) := by positivity
  exact G_alg _ _ _ hx hy

lemma bilin_eq (M : ℕ) :
    (fun i : Fin (M + M) => uN M i) ⬝ᵥ
      (diagonal (fun i => |lamv M i|) * Kmat M - Kmat M * diagonal (fun i => |lamv M i|)) *ᵥ
        (fun j : Fin (M + M) => vN M j)
      = ∑ a ∈ range M, ∑ b ∈ range M, tt M a b := by
  have e1 : (fun i : Fin (M + M) => uN M i) ⬝ᵥ
      (diagonal (fun i => |lamv M i|) * Kmat M - Kmat M * diagonal (fun i => |lamv M i|)) *ᵥ
        (fun j : Fin (M + M) => vN M j)
      = ∑ i : Fin (M + M), ∑ j : Fin (M + M),
          uN M i * ((mu M i - mu M j) * kN M i j) * vN M j := by
    simp only [dotProduct, Matrix.mulVec, comm_abs_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i : Fin (M + M), ∑ j : Fin (M + M),
        uN M i * ((mu M i - mu M j) * kN M i j) * vN M j
      = ∑ i ∈ range (M + M), ∑ j ∈ range (M + M),
          uN M i * ((mu M i - mu M j) * kN M i j) * vN M j := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (M + M),
      uN M i * ((mu M i - mu M j) * kN M i j) * vN M j) (M + M)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      uN M i * ((mu M i - mu M j) * kN M i j) * vN M j) (M + M)]
  rw [e1, e2, Finset.sum_range_add]
  have z1 : ∑ i ∈ range M, ∑ j ∈ range (M + M),
      uN M i * ((mu M i - mu M j) * kN M i j) * vN M j = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    have hi' := Finset.mem_range.mp hi
    have : uN M i = 0 := by
      unfold uN sgn
      simp [hi']
    rw [this]
    ring
  rw [z1, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range_add]
  have z2 : ∑ b ∈ range M,
      uN M (M + a) * ((mu M (M + a) - mu M (M + b)) * kN M (M + a) (M + b)) * vN M (M + b)
        = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have : vN M (M + b) = 0 := by
      unfold vN sgn
      simp
    rw [this]
    ring
  rw [z2, add_zero]
  exact Finset.sum_congr rfl fun b hb => G_eq M a b (Finset.mem_range.mp hb)

lemma tt_lb (a b c : ℕ) :
    ((a + b + c + 1 : ℕ) : ℝ) / (Real.pi * ((c : ℝ) + 1)) ≤ tt (a + b + c + 1) a b := by
  unfold tt
  have hsub : a + b + c + 1 - b = a + c + 1 := by omega
  rw [hsub]
  have hx : (0 : ℝ) < 9 ^ a := by positivity
  have hc1 : (1 : ℝ) ≤ 9 ^ c := one_le_pow₀ (by norm_num)
  have hy : (9 : ℝ) ^ (a + c + 1) = 9 ^ a * 9 ^ c * 9 := by ring
  have hy2 : (9 : ℝ) * 9 ^ a ≤ 9 ^ (a + c + 1) := by
    rw [hy]
    nlinarith
  have hr : (1 / 2 : ℝ) ≤ ((9 : ℝ) ^ (a + c + 1) - 3 * 9 ^ a) / (3 * 9 ^ a + 9 ^ (a + c + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrefl := xs_reflect (a + b + c + 1 + (a + b + c + 1)) c (a + b + c + 1 + a + b) (by omega)
  rw [hrefl]
  have hge := xs_ge (a + b + c + 1 + (a + b + c + 1)) c (by omega)
  have hpi := Real.pi_pos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hw : (0 : ℝ) ≤ ((a + b + c + 1 + (a + b + c + 1) : ℕ) : ℝ) / (Real.pi * ((c : ℝ) + 1)) := by
    positivity
  have hprod := mul_le_mul hr hge hw (le_trans (by norm_num) hr)
  refine le_trans (le_of_eq ?_) hprod
  push_cast
  field_simp
  ring

lemma tt_nonneg (M a b : ℕ) (ha : a < M) (hb : b < M) : 0 ≤ tt M a b := by
  by_cases h : a + b < M
  · obtain ⟨c, hc⟩ : ∃ c, M = a + b + c + 1 := ⟨M - a - b - 1, by omega⟩
    subst hc
    have hpi := Real.pi_pos
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    exact le_trans (by positivity) (tt_lb a b c)
  · unfold tt
    apply mul_nonneg_of_nonpos_of_nonpos
    · apply div_nonpos_of_nonpos_of_nonneg
      · have h1 : (9 : ℝ) ^ (M - b) ≤ 9 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (0 : ℝ) < 9 ^ a := by positivity
        linarith
      · positivity
    · rw [show M + a + b = (a + b - M) + (M + M) by omega, xs_shift (M + M) (by omega) _]
      exact neg_nonpos.mpr (xs_pos (M + M) (a + b - M) (by omega)).le

lemma S_lb (m : ℕ) :
    (m : ℝ) * ((((m + m : ℕ) : ℝ) / Real.pi) * ∑ c ∈ range m, 1 / ((c : ℝ) + 1))
      ≤ ∑ a ∈ range (m + m), ∑ b ∈ range (m + m), tt (m + m) a b := by
  rw [Finset.sum_range_add]
  have hsecond : 0 ≤ ∑ a ∈ range m, ∑ b ∈ range (m + m), tt (m + m) (m + a) b :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      tt_nonneg (m + m) (m + a) b (by have := Finset.mem_range.mp ha; omega) (Finset.mem_range.mp hb)
  have hrow : ∀ a ∈ range m, (((m + m : ℕ) : ℝ) / Real.pi) * ∑ c ∈ range m, 1 / ((c : ℝ) + 1)
      ≤ ∑ b ∈ range (m + m), tt (m + m) a b := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have himg : (range m).image (fun c => m + m - 1 - a - c) ⊆ range (m + m) := by
      intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      have := Finset.mem_range.mp hc
      exact Finset.mem_range.mpr (by omega)
    have h1 : ∑ c ∈ range m, tt (m + m) a (m + m - 1 - a - c)
        ≤ ∑ b ∈ range (m + m), tt (m + m) a b := by
      rw [← Finset.sum_image (f := fun b => tt (m + m) a b) (g := fun c => m + m - 1 - a - c)
        (by
          intro x hx y hy hxy
          have hx' := Finset.mem_range.mp hx
          have hy' := Finset.mem_range.mp hy
          simp only at hxy
          omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun b hb _ =>
        tt_nonneg (m + m) a b (by omega) (Finset.mem_range.mp hb)
    refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc' := Finset.mem_range.mp hc
    obtain ⟨b, hb⟩ : ∃ b, b = m + m - 1 - a - c := ⟨_, rfl⟩
    rw [← hb]
    have hM : a + b + c + 1 = m + m := by omega
    have hlb := tt_lb a b c
    rw [hM] at hlb
    refine le_trans (le_of_eq ?_) hlb
    have hpi := Real.pi_ne_zero
    have hc0 : (c : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hfirst : (m : ℝ) * ((((m + m : ℕ) : ℝ) / Real.pi) * ∑ c ∈ range m, 1 / ((c : ℝ) + 1))
      ≤ ∑ a ∈ range m, ∑ b ∈ range (m + m), tt (m + m) a b := by
    have := Finset.sum_le_sum hrow
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  linarith

lemma dot_le {N : ℕ} (w : Fin N → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    Real.sqrt (w ⬝ᵥ w) ≤ Real.sqrt N := by
  apply Real.sqrt_le_sqrt
  unfold dotProduct
  calc ∑ i, w i * w i ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]
    _ = N := by simp

theorem no_const (C : ℝ) (hC : Hyp C) : False := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨m, hm, hm1⟩ := ((ht.eventually_gt_atTop (96 * Real.pi * |C|)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hK := Kmat_skew (m + m)
  have h4 := comm_bound4 C hC (lamv (m + m)) (Kmat (m + m)) hK
  have hn := norm_comm_lam (m + m) (by omega)
  have hb := bilin_le
    (diagonal (fun i => |lamv (m + m) i|) * Kmat (m + m)
      - Kmat (m + m) * diagonal (fun i => |lamv (m + m) i|))
    (fun i : Fin (m + m + (m + m)) => uN (m + m) i) (fun j : Fin (m + m + (m + m)) => vN (m + m) j)
  rw [bilin_eq] at hb
  have hS := S_lb m
  have hu := dot_le (fun i : Fin (m + m + (m + m)) => uN (m + m) i)
    (fun i => by unfold uN; rcases sgn_cases (m + m) i with h | h <;> rw [h] <;> norm_num)
    (fun i => by unfold uN; rcases sgn_cases (m + m) i with h | h <;> rw [h] <;> norm_num)
  have hv := dot_le (fun i : Fin (m + m + (m + m)) => vN (m + m) i)
    (fun i => by unfold vN; rcases sgn_cases (m + m) i with h | h <;> rw [h] <;> norm_num)
    (fun i => by unfold vN; rcases sgn_cases (m + m) i with h | h <;> rw [h] <;> norm_num)
  have hsq : Real.sqrt ((m + m + (m + m) : ℕ) : ℝ) * Real.sqrt ((m + m + (m + m) : ℕ) : ℝ)
      = ((m + m + (m + m) : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have huv := mul_le_mul hu hv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hsq] at huv
  have hq0 : 0 ≤ Real.sqrt ((fun i : Fin (m + m + (m + m)) => uN (m + m) i) ⬝ᵥ
    (fun i : Fin (m + m + (m + m)) => uN (m + m) i)) *
    Real.sqrt ((fun i : Fin (m + m + (m + m)) => vN (m + m) i) ⬝ᵥ
    (fun i : Fin (m + m + (m + m)) => vN (m + m) i)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  generalize Real.sqrt ((fun i : Fin (m + m + (m + m)) => uN (m + m) i) ⬝ᵥ
    (fun i : Fin (m + m + (m + m)) => uN (m + m) i)) *
    Real.sqrt ((fun i : Fin (m + m + (m + m)) => vN (m + m) i) ⬝ᵥ
    (fun i : Fin (m + m + (m + m)) => vN (m + m) i)) = q at hb huv hq0
  generalize ‖diagonal (fun i => |lamv (m + m) i|) * Kmat (m + m)
      - Kmat (m + m) * diagonal (fun i => |lamv (m + m) i|)‖ = z at hb h4
  generalize ‖diagonal (lamv (m + m)) * Kmat (m + m) - Kmat (m + m) * diagonal (lamv (m + m))‖
    = y at h4 hn
  generalize (∑ a ∈ range (m + m), ∑ b ∈ range (m + m), tt (m + m) a b) = S at hb hS
  generalize (∑ c ∈ range m, 1 / ((c : ℝ) + 1)) = Hm at hS hm
  push_cast at hS hn huv
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hpi := Real.pi_pos
  have hC0 := abs_nonneg C
  have hS1 : S ≤ z * q := le_trans (le_abs_self S) hb
  have hz : z ≤ 4 * |C| * (3 * ((m : ℝ) + m + (m + m))) := by
    have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 4 * |C|)
    linarith
  have hzq : z * q ≤ (4 * |C| * (3 * ((m : ℝ) + m + (m + m)))) * ((m : ℝ) + m + (m + m)) :=
    mul_le_mul hz huv hq0 (by positivity)
  have hfin : (m : ℝ) * (((m : ℝ) + m) / Real.pi * Hm) ≤ 192 * |C| * (m : ℝ) ^ 2 := by
    have : (4 * |C| * (3 * ((m : ℝ) + m + (m + m)))) * ((m : ℝ) + m + (m + m))
        = 192 * |C| * (m : ℝ) ^ 2 := by ring
    linarith
  have hfin2 : (m : ℝ) * (((m : ℝ) + m) / Real.pi * Hm) = 2 * (m : ℝ) ^ 2 * Hm / Real.pi := by
    field_simp
    ring
  rw [hfin2, div_le_iff₀ hpi] at hfin
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have : Hm ≤ 96 * Real.pi * |C| := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  linarith

end MO464181

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464181.main) := by
  rintro ⟨C, hC⟩
  exact MO464181.no_const C hC
