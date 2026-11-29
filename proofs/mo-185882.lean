import OMAStatements.S_mo_185882

open Matrix

namespace OMA.P_mo_185882

theorem rayleigh {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (m : ℝ) (hm : ∀ i, m ≤ hA.eigenvalues₀ i) (v : V → ℝ) : m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hT : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) with hb
  set x : EuclideanSpace ℝ V := WithLp.toLp 2 v with hx
  have hev : ∀ i, hA.eigenvalues₀ i = hT.eigenvalues finrank_euclideanSpace i := fun i => rfl
  have h1 : v ⬝ᵥ (A *ᵥ v) = ∑ i, (b.repr x).ofLp i * (hA.eigenvalues₀ i * (b.repr x).ofLp i) := by
    have e1 := b.sum_inner_mul_inner x (toEuclideanLin A x)
    have e2 : inner ℝ x (toEuclideanLin A x) = v ⬝ᵥ (A *ᵥ v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply, hx, star_trivial,
        dotProduct_comm]
    rw [← e2, ← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← b.repr_apply_apply, ← b.repr_apply_apply, hb,
      hT.eigenvectorBasis_apply_self_apply, hev]
    simp
  have h2 : v ⬝ᵥ v = ∑ i, (b.repr x).ofLp i * (b.repr x).ofLp i := by
    have e1 := b.sum_inner_mul_inner x x
    have e2 : inner ℝ x x = v ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, hx, star_trivial]
    rw [← e2, ← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← b.repr_apply_apply]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_right (hm i) (mul_self_nonneg ((b.repr x).ofLp i))
  linarith

end OMA.P_mo_185882

open OMA.P_mo_185882 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185882.main) := by
  rintro ⟨n, k, ε, G, inst, hnk, hk, hε, ⟨hreg, -, hlow⟩, S, hS, hcard⟩
  have hA := G.isHermitian_adjMatrix ℝ
  have hR : ∀ v : Fin n → ℝ, -((1 - ε) * k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    intro v
    apply rayleigh hA
    intro i
    have hlt : Fintype.card (Fin n) - 1 < Fintype.card (Fin n) := by
      have := i.isLt
      omega
    have heig : OMA.S_mo_185882.eig G (Fintype.card (Fin n)) =
        hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, hlt⟩ := by
      unfold OMA.S_mo_185882.eig
      rw [dif_pos hlt]
    refine hlow.trans (heig.le.trans (hA.eigenvalues₀_antitone ?_))
    change i.val ≤ Fintype.card (Fin n) - 1
    have := i.isLt
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hdeg : ∀ i, G.degree i = k := hreg.degree_eq
  set t : ℝ := 1 - ε with ht
  set u : Fin n → ℝ := fun i => if i ∈ S then 1 else 0 with hu
  set e : Fin n → ℝ := Function.const (Fin n) 1 with he
  have hAe : G.adjMatrix ℝ *ᵥ e = (k : ℝ) • e := by
    ext i
    rw [he, SimpleGraph.adjMatrix_mulVec_const_apply, hdeg]
    simp
  have hAu : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    by_cases hi : i ∈ S
    · have : ∑ w ∈ G.neighborFinset i, u w = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hw' : w ∉ S := fun hwS => hS (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hwS)
          (G.ne_of_adj hw) hw
        simp [hu, hw']
      rw [this, mul_zero]
    · simp [hu, hi]
  have hsym : ∀ w : Fin n → ℝ, w ⬝ᵥ (G.adjMatrix ℝ *ᵥ e) = e ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    intro w
    rw [dotProduct_mulVec e, ← SimpleGraph.transpose_adjMatrix, vecMul_transpose,
      SimpleGraph.transpose_adjMatrix, dotProduct_comm]
  have hue : u ⬝ᵥ e = S.card := by
    simp [hu, he, dotProduct, Finset.sum_ite_mem]
  have huu : u ⬝ᵥ u = S.card := by
    simp [hu, dotProduct, Finset.sum_ite_mem]
  have hee : e ⬝ᵥ e = n := by
    simp [he, dotProduct]
  set v : Fin n → ℝ := u - t • e with hv
  have hvAv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = -(t ^ 2 * k * n) := by
    rw [hv, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct, hAu,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, ← hsym u, hAe]
    simp only [dotProduct_smul, smul_eq_mul, hue, hee, hcard]
    ring
  have hvv : v ⬝ᵥ v = t * n * ε := by
    rw [hv, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, huu, hue, dotProduct_comm e u, hue, hee, hcard]
    simp only [smul_eq_mul]
    rw [ht]
    ring
  have h1 := hR v
  rw [hvAv, hvv] at h1
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    rw [hcard] at this
    exact nonneg_of_mul_nonneg_left this hn0
  have ht1 : t = 0 := by
    have hpos : 0 < k * (n : ℝ) := mul_pos hk0 hn0
    have h3 : t ^ 3 * (k * n) ≤ 0 := by
      have : t = 1 - ε := ht
      nlinarith
    by_contra hne
    have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
    have : 0 < t ^ 3 * (k * n) := mul_pos (pow_pos this 3) hpos
    linarith
  -- now `ε = 1`: the quadratic form is nonnegative, which fails on an edge
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, G.Adj a b := by
    have hpos : 0 < G.degree ⟨0, by omega⟩ := by rw [hdeg]; omega
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj _).1 hpos
    exact ⟨_, b, hb⟩
  have h2 := hR (Pi.single a 1 - Pi.single b 1)
  rw [ht1] at h2
  have hne : a ≠ b := G.ne_of_adj hab
  have hq : (Pi.single a 1 - Pi.single b 1 : Fin n → ℝ) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ (Pi.single a 1 - Pi.single b 1)) = -2 := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one, single_dotProduct,
      one_mul, col_apply, SimpleGraph.adjMatrix_apply]
    rw [if_pos hab, if_pos hab.symm]
    norm_num
  rw [hq] at h2
  norm_num at h2
