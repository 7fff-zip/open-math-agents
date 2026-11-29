import OMAStatements.S_oeis_a387631

namespace OMA.P_oeis_a387631

open Matrix OMA.S_oeis_a387631

/-! ### Abstract spectral bound -/

theorem energy_bound {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (hM : M.IsHermitian) (c D : ℝ) (hc : 0 ≤ c)
    (hlow : ∀ v : V → ℝ, -3 * c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v))
    (hup : ∀ v : V → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ D * c * (v ⬝ᵥ v))
    (htr : M.trace = 0) :
    2 * ∑ p, ∑ q, M p q ^ 2 ≤ (D + 3) * c * ∑ i, |hM.eigenvalues i| := by
  set μ := hM.eigenvalues with hμ
  have hunit : ∀ i, (⇑(hM.eigenvectorBasis i) : V → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1 := by
    intro i
    have h1 := hM.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [dotProduct_comm] using h2
  have hray : ∀ i, (⇑(hM.eigenvectorBasis i) : V → ℝ) ⬝ᵥ (M *ᵥ ⇑(hM.eigenvectorBasis i)) =
      μ i := by
    intro i
    rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, hunit, smul_eq_mul, mul_one]
  have hlo : ∀ i, -3 * c ≤ μ i := by
    intro i
    have := hlow (hM.eigenvectorBasis i)
    rwa [hray, hunit, mul_one] at this
  have hhi : ∀ i, μ i ≤ D * c := by
    intro i
    have := hup (hM.eigenvectorBasis i)
    rwa [hray, hunit, mul_one] at this
  have hsum : ∑ i, μ i = 0 := by
    have := hM.trace_eq_sum_eigenvalues
    rw [htr] at this
    simpa using this.symm
  have hsq : ∑ p, ∑ q, M p q ^ 2 = ∑ i, μ i ^ 2 := by
    have h1 : (M * M).trace = ∑ p, ∑ q, M p q ^ 2 := by
      simp only [trace, diag, mul_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hs : M q p = M p q := by
        have := congrFun (congrFun hM q) p
        simpa using this.symm
      rw [hs, sq]
    have h2 : (M * M).trace = ∑ i, μ i ^ 2 := by
      have hspec := hM.spectral_theorem
      set U := hM.eigenvectorUnitary
      set Dg := diagonal (RCLike.ofReal ∘ hM.eigenvalues : V → ℝ)
      have hMM : M * M = Unitary.conjStarAlgAut ℝ _ U (Dg * Dg) := by
        rw [map_mul, ← hspec]
      rw [hMM, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
        diagonal_mul_diagonal, trace_diagonal]
      simp [hμ, sq]
    rw [← h1, h2]
  rw [hsq]
  have hpt : ∀ i, μ i ^ 2 ≤ (D + 3) * c / 2 * |μ i| + (D - 3) * c / 2 * μ i := by
    intro i
    rcases le_or_gt 0 (μ i) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [hhi i]
    · rw [abs_of_neg h]
      nlinarith [hlo i]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero,
    add_zero] at this
  linarith

/-! ### Combinatorics of the board -/

variable {n : ℕ}

lemma xy_le (v : Vertex n) : x v + y v ≤ n - 1 := by
  rcases v with ⟨i, j⟩
  simp only [x, y]
  have := j.2
  have := i.2
  omega

lemma xyz (v : Vertex n) : x v + y v + z v = n - 1 := by
  have := xy_le v
  simp only [z]
  omega

lemma eq_of_xy {u v : Vertex n} (h1 : x u = x v) (h2 : y u = y v) : u = v := by
  rcases u with ⟨i, j⟩
  rcases v with ⟨i', j'⟩
  simp only [x, y] at h1 h2
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : j = j' := Fin.ext h2
  rfl

lemma adj_add (u v : Vertex n) :
    (if adjacent u v then (1 : ℝ) else 0) + (if u = v then 3 else 0) =
      (if x u = x v then 1 else 0) + (if y u = y v then 1 else 0) +
        (if z u = z v then 1 else 0) := by
  by_cases huv : u = v
  · subst huv
    simp only [adjacent, ne_eq, not_true_eq_false, false_and, if_false, if_true]
    norm_num
  · have hu := xyz u
    have hv := xyz v
    simp only [adjacent, huv, ne_eq, not_false_eq_true, true_and, if_false, add_zero]
    by_cases h1 : x u = x v <;> by_cases h2 : y u = y v <;> by_cases h3 : z u = z v <;>
      simp only [h1, h2, h3, if_true, if_false, true_or, or_true, or_false, false_or] <;>
      first
        | exact absurd (eq_of_xy h1 h2) huv
        | exact absurd (eq_of_xy h1 (by omega)) huv
        | exact absurd (eq_of_xy (by omega) h2) huv
        | norm_num

lemma sum_range_ite_lt (b m : ℕ) :
    ∑ j ∈ Finset.range m, (if b = j then (1 : ℝ) else 0) = if b < m then 1 else 0 := by
  rw [Finset.sum_ite_eq]
  simp

lemma count_x (p : Vertex n) : ∑ q : Vertex n, (if x p = x q then (1 : ℝ) else 0) = n - x p := by
  rw [Fintype.sum_sigma]
  change ∑ i : Fin n, ∑ j : Fin (n - i.val), (if p.1.val = i.val then (1 : ℝ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite,
    mul_one, mul_zero]
  change _ = (n : ℝ) - (p.1.val : ℝ)
  rw [Fin.sum_univ_eq_sum_range (fun i => if p.1.val = i then ((n - i : ℕ) : ℝ) else 0) n,
    Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr p.1.2)]
  rw [Nat.cast_sub p.1.2.le]

lemma count_y (p : Vertex n) : ∑ q : Vertex n, (if y p = y q then (1 : ℝ) else 0) = n - y p := by
  rw [Fintype.sum_sigma]
  have hin : ∀ i : Fin n, ∑ j : Fin (n - i.val),
      (if y p = y (⟨i, j⟩ : Vertex n) then (1 : ℝ) else 0) =
      if p.2.val < n - i.val then 1 else 0 := by
    intro i
    change ∑ j : Fin (n - i.val), (if p.2.val = (j : ℕ) then (1 : ℝ) else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => if p.2.val = j then (1 : ℝ) else 0) (n - i.val)]
    exact sum_range_ite_lt _ _
  simp only [hin]
  rw [Fin.sum_univ_eq_sum_range (fun i => if p.2.val < n - i then (1 : ℝ) else 0) n,
    Finset.sum_boole]
  have hy := xy_le p
  have hf : (Finset.range n).filter (fun i => p.2.val < n - i) = Finset.range (n - p.2.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    simp only [y] at hy
    omega
  rw [hf, Finset.card_range, Nat.cast_sub (by simp only [y, x] at hy; omega)]
  rfl

lemma count_z (p : Vertex n) : ∑ q : Vertex n, (if z p = z q then (1 : ℝ) else 0) = n - z p := by
  rw [Fintype.sum_sigma]
  have hp := xyz p
  have hin : ∀ i : Fin n, ∑ j : Fin (n - i.val),
      (if z p = z (⟨i, j⟩ : Vertex n) then (1 : ℝ) else 0) =
      if i.val + z p ≤ n - 1 then 1 else 0 := by
    intro i
    change ∑ j : Fin (n - i.val), (if z p = n - 1 - i.val - (j : ℕ) then (1 : ℝ) else 0) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun j => if z p = n - 1 - i.val - j then (1 : ℝ) else 0) (n - i.val)]
    rw [Finset.sum_eq_single (n - 1 - i.val - z p)]
    · by_cases h : i.val + z p ≤ n - 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    · intro j hj hne
      rw [if_neg]
      have := Finset.mem_range.mp hj
      omega
    · intro h
      by_cases h' : i.val + z p ≤ n - 1
      · exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg (by omega)]
  simp only [hin]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + z p ≤ n - 1 then (1 : ℝ) else 0) n,
    Finset.sum_boole]
  have hf : (Finset.range n).filter (fun i => i + z p ≤ n - 1) = Finset.range (n - z p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range, Nat.cast_sub (by omega)]

lemma degree_eq (p : Vertex n) : degree p = 2 * ((n : ℝ) - 1) := by
  have h := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => adj_add p q
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, count_x, count_y,
    count_z, Finset.sum_ite_eq] at h
  simp only [Finset.mem_univ, if_true] at h
  have hp := xyz p
  have hn : 1 ≤ n := by have := p.1.2; omega
  have hcast : (x p : ℝ) + y p + z p = n - 1 := by
    have : ((x p + y p + z p : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [hp]
    push_cast [Nat.cast_sub hn] at this
    linarith
  unfold degree
  linarith

lemma card_vertex : (Fintype.card (Vertex n) : ℝ) * 2 = n * (n + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - i) n]
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (m - i)) * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ, Nat.sub_zero]
      rw [add_mul, ih]
      ring
  exact_mod_cast key n

/-! ### Quadratic forms -/

lemma fiber_form (f : Vertex n → ℕ) (v : Vertex n → ℝ) :
    0 ≤ ∑ p, ∑ q, (if f p = f q then (1 : ℝ) else 0) * v p * v q := by
  have h : ∑ p, ∑ q, (if f p = f q then (1 : ℝ) else 0) * v p * v q =
      ∑ a ∈ Finset.univ.image f, (∑ p ∈ Finset.univ.filter (fun p => f p = a), v p) ^ 2 := by
    have h1 : ∀ p, ∑ q, (if f p = f q then (1 : ℝ) else 0) * v p * v q =
        v p * ∑ q ∈ Finset.univ.filter (fun q => f q = f p), v q := by
      intro p
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : f q = f p
      · rw [if_pos hq.symm, if_pos hq]
        ring
      · rw [if_neg (Ne.symm hq), if_neg hq]
        ring
    simp only [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f)
      (g := f) (fun p _ => Finset.mem_image_of_mem f (Finset.mem_univ p))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [h]
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- The adjacency matrix. -/
noncomputable def adjM (n : ℕ) : Matrix (Vertex n) (Vertex n) ℝ :=
  fun p q => if adjacent p q then 1 else 0

lemma adjM_symm (p q : Vertex n) : adjM n p q = adjM n q p := by
  have h : adjacent p q ↔ adjacent q p := by
    unfold adjacent
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, by omega⟩
  simp only [adjM, h]

lemma quad_low (v : Vertex n → ℝ) :
    -3 * (v ⬝ᵥ v) ≤ ∑ p, ∑ q, adjM n p q * v p * v q := by
  have hx := fiber_form x v
  have hy := fiber_form y v
  have hz := fiber_form z v
  have h : ∀ p q, adjM n p q * v p * v q =
      (if x p = x q then (1 : ℝ) else 0) * v p * v q +
      (if y p = y q then (1 : ℝ) else 0) * v p * v q +
      (if z p = z q then (1 : ℝ) else 0) * v p * v q -
      (if p = q then (3 : ℝ) else 0) * v p * v q := by
    intro p q
    have := adj_add p q
    simp only [adjM]
    linear_combination (v p * v q) * this
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h3 : ∑ p, ∑ q, (if p = q then (3 : ℝ) else 0) * v p * v q = 3 * (v ⬝ᵥ v) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [h3]
  linarith

lemma quad_up (v : Vertex n → ℝ) :
    ∑ p, ∑ q, adjM n p q * v p * v q ≤ 2 * ((n : ℝ) - 1) * (v ⬝ᵥ v) := by
  have hrow : ∀ p, ∑ q, adjM n p q = 2 * ((n : ℝ) - 1) := fun p => degree_eq p
  have hcol : ∀ q, ∑ p, adjM n p q = 2 * ((n : ℝ) - 1) := by
    intro q
    rw [← hrow q]
    exact Finset.sum_congr rfl fun p _ => adjM_symm p q
  have hnn : 0 ≤ ∑ p, ∑ q, adjM n p q * (v p - v q) ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (by unfold adjM; split_ifs <;> norm_num) (sq_nonneg _)
  have hexp : ∑ p, ∑ q, adjM n p q * (v p - v q) ^ 2 =
      2 * (2 * ((n : ℝ) - 1) * (v ⬝ᵥ v)) - 2 * ∑ p, ∑ q, adjM n p q * v p * v q := by
    have e1 : ∑ p, ∑ q, adjM n p q * v p ^ 2 = 2 * ((n : ℝ) - 1) * (v ⬝ᵥ v) := by
      simp only [← Finset.sum_mul, hrow, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e2 : ∑ p, ∑ q, adjM n p q * v q ^ 2 = 2 * ((n : ℝ) - 1) * (v ⬝ᵥ v) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcol, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e : ∀ p q, adjM n p q * (v p - v q) ^ 2 =
        adjM n p q * v p ^ 2 + adjM n p q * v q ^ 2 - 2 * (adjM n p q * v p * v q) := by
      intro p q
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1, e2]
    ring
  linarith

/-! ### Main -/

theorem normalized_bound (n : ℕ) :
    2 * ((2 * ((n : ℝ) - 1)) ^ 2 * Fintype.card (Vertex n)) ≤
      (2 * ((n : ℝ) - 1) + 3) * normalized n := by
  rcases Nat.lt_or_ge n 1 with hn | hn
  · have : n = 0 := by omega
    subst this
    have h0 : (0 : ℝ) ≤ normalized 0 := by
      unfold normalized energy
      exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Real.sqrt_nonneg _)
    simp
    nlinarith [h0]
  set D : ℝ := 2 * ((n : ℝ) - 1) with hD
  have hD0 : 0 ≤ D := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hD]
    linarith
  set c : ℝ := Real.sqrt 2 * D with hc
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hsom : sombor n = c • adjM n := by
    ext p q
    simp only [sombor, adjM, Matrix.smul_apply, smul_eq_mul, degree_eq, mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [← hD, show D ^ 2 + D ^ 2 = 2 * D ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hD0]
    · rfl
  have hM : (sombor n).IsHermitian := by
    ext p q
    change sombor n q p = sombor n p q
    simp [sombor, adjacent, eq_comm, add_comm]
  have hnorm : normalized n = (∑ i, |hM.eigenvalues i|) / Real.sqrt 2 := rfl
  have hquad : ∀ v : Vertex n → ℝ, v ⬝ᵥ (sombor n *ᵥ v) =
      c * ∑ p, ∑ q, adjM n p q * v p * v q := by
    intro v
    rw [hsom, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hb := energy_bound (sombor n) hM c D hc0
    (fun v => by rw [hquad]; nlinarith [quad_low v])
    (fun v => by rw [hquad]; nlinarith [quad_up v])
    (by
      simp only [trace, diag, sombor, adjacent, ne_eq, not_true_eq_false, false_and, if_false]
      simp)
  have hsq : ∑ p, ∑ q, sombor n p q ^ 2 = c ^ 2 * (D * Fintype.card (Vertex n)) := by
    have h1 : ∀ p q, sombor n p q ^ 2 = c ^ 2 * adjM n p q := by
      intro p q
      rw [hsom, Matrix.smul_apply, smul_eq_mul, mul_pow]
      unfold adjM
      split_ifs <;> norm_num
    simp only [h1, ← Finset.mul_sum]
    congr 1
    have h2 : ∀ p, ∑ q, adjM n p q = D := fun p => degree_eq p
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsq] at hb
  rw [hnorm]
  rcases eq_or_lt_of_le hD0 with h0 | hpos
  · rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
    apply mul_nonneg (by norm_num)
    exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Real.sqrt_nonneg _)
  · set E := ∑ i, |hM.eigenvalues i|
    have hcpos : 0 < c := by positivity
    have hcs : c / Real.sqrt 2 = D := by rw [hc]; field_simp
    have key : 2 * (c * (D * Fintype.card (Vertex n))) ≤ (D + 3) * E := by
      have h' : c * (2 * (c * (D * Fintype.card (Vertex n)))) ≤ c * ((D + 3) * E) := by
        nlinarith
      exact le_of_mul_le_mul_left h' hcpos
    rw [mul_div_assoc']
    rw [le_div_iff₀ hs2]
    have : c = Real.sqrt 2 * D := hc
    rw [this] at key
    nlinarith

theorem key : (∀ n : ℕ, 2 * n * ((n : ℝ) - 1) ^ 2 ≤ normalized n) ∧
    ∀ n : ℕ, 4 < n → (3 * (n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 24 * n) / 2 < normalized n := by
  have main : ∀ n : ℕ, 1 ≤ n → 2 * n * ((n : ℝ) - 1) ^ 2 ≤ normalized n := by
    intro n hn
    have hb := normalized_bound n
    have hc := card_vertex (n := n)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) - 1) + 3 := by linarith
    have : 2 * n * ((n : ℝ) - 1) ^ 2 * (2 * ((n : ℝ) - 1) + 3) ≤
        (2 * ((n : ℝ) - 1) + 3) * normalized n := by
      refine le_trans ?_ hb
      have e : 2 * ((2 * ((n : ℝ) - 1)) ^ 2 * Fintype.card (Vertex n)) =
          4 * ((n : ℝ) - 1) ^ 2 * (n * (n + 1)) := by
        rw [← hc]
        ring
      rw [e]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    nlinarith
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · rcases Nat.lt_or_ge n 1 with h | h
    · have : n = 0 := by omega
      subst this
      have h0 : (0 : ℝ) ≤ normalized 0 := by
        unfold normalized energy
        exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Real.sqrt_nonneg _)
      simpa using h0
    · exact main n h
  · have h := main n (by omega)
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

end OMA.P_oeis_a387631

theorem OMA.solution : type_of% @OMA.S_oeis_a387631.main := OMA.P_oeis_a387631.key
