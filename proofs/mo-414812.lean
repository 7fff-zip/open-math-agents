import OMAStatements.S_mo_414812
import Mathlib

namespace OMA.P414812

open Matrix

theorem mdl_field {K : Type*} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (u : Fin n → K)
    (h : N.det ≠ 0) : (N + vecMulVec u u).det = N.det + u ⬝ᵥ (N.adjugate *ᵥ u) := by
  have hU : IsUnit N.det := isUnit_iff_ne_zero.mpr h
  have := det_add_replicateCol_mul_replicateRow (ι := Unit) hU u u
  rw [vecMulVec_eq Unit, this, det_unique (n := Unit), Matrix.inv_def, Ring.inverse_eq_inv']
  simp [Matrix.mul_apply, replicateRow, replicateCol, dotProduct, mulVec, Finset.mul_sum,
    Matrix.smul_apply]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  simp_rw [← mul_assoc, mul_inv_cancel₀ h, one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    φ ((A + vecMulVec u u).det) = (φ.mapMatrix A + vecMulVec (φ ∘ u) (φ ∘ u)).det ∧
    φ (A.det + u ⬝ᵥ (A.adjugate *ᵥ u)) =
      (φ.mapMatrix A).det + (φ ∘ u) ⬝ᵥ ((φ.mapMatrix A).adjugate *ᵥ (φ ∘ u)) := by
  constructor
  · rw [RingHom.map_det, map_add]
    congr 2
    ext i j
    simp [vecMulVec_apply]
  · rw [map_add, RingHom.map_det, RingHom.map_dotProduct, ← RingHom.map_adjugate]
    congr 2
    funext i
    simp [RingHom.map_mulVec]

theorem mdl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (M + vecMulVec x x).det = M.det + x ⬝ᵥ (M.adjugate *ᵥ x) := by
  let R := MvPolynomial (Fin n × Fin n) ℝ
  let A : Matrix (Fin n) (Fin n) R := mvPolynomialX (Fin n) (Fin n) ℝ
  let u : Fin n → R := fun i => MvPolynomial.C (x i)
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hA : (A + vecMulVec u u).det = A.det + u ⬝ᵥ (A.adjugate *ᵥ u) := by
    apply hf
    have h0 : (f.mapMatrix A).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact (map_ne_zero_iff f hf).mpr (det_mvPolynomialX_ne_zero _ _)
    rw [(transfer f A u).1, (transfer f A u).2]
    exact mdl_field _ _ h0
  let e : R →+* ℝ := MvPolynomial.eval (fun p : Fin n × Fin n => M p.1 p.2)
  have h := congrArg e hA
  rw [(transfer e A u).1, (transfer e A u).2] at h
  have he : e.mapMatrix A = M := mvPolynomialX_mapMatrix_eval M
  have hu : e ∘ u = x := by
    funext i
    exact MvPolynomial.eval_C _
  rw [he, hu] at h
  exact h


theorem ie {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ∑ T : Finset ι, (-1 : ℝ) ^ (Fintype.card ι - T.card) * (if s ⊆ T then 1 else 0)
      = if s = Finset.univ then 1 else 0 := by
  rw [← Fintype.sum_bijective (fun U : Finset ι => Uᶜ) compl_involutive.bijective
    (fun U : Finset ι => (-1 : ℝ) ^ U.card * (if U ⊆ sᶜ then 1 else 0)) _ ?_]
  · simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun U : Finset ι => U ⊆ sᶜ) = sᶜ.powerset := by
      ext U; simp
    rw [hf]
    have := Finset.sum_powerset_neg_one_pow_card (x := sᶜ)
    have h2 : (∑ m ∈ sᶜ.powerset, (-1 : ℝ) ^ m.card) = ((∑ m ∈ sᶜ.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) := by
      push_cast; rfl
    rw [h2, this]
    simp [Finset.compl_eq_empty_iff]
  · intro U
    rw [Finset.card_compl, Nat.sub_sub_self (Finset.card_le_univ U)]
    congr 2
    simp [Finset.subset_compl_comm]

theorem sum_surj_perm {n : ℕ} (H : (Fin n → Fin n) → ℝ) :
    ∑ ψ : Fin n → Fin n, (if Function.Surjective ψ then H ψ else 0)
      = ∑ σ : Equiv.Perm (Fin n), H σ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (⇑σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _; simp [σ.surjective]
  · intro a _ b _ h; exact DFunLike.coe_injective h
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    exact ⟨Equiv.ofBijective ψ ⟨Finite.injective_iff_surjective.mpr hψ, hψ⟩,
      Finset.mem_univ _, rfl⟩
  · intro σ _; rfl


theorem det_expand {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (B : Fin n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → L → Fin n → ℝ)
    (hB : ∀ i, B i = ∑ l, vecMulVec (W i l) (W i l)) (T : Finset (Fin n)) :
    (∑ i ∈ T, B i).det = ∑ φ : Fin n → Fin n × L,
      if (∀ r, (φ r).1 ∈ T) then
        (∏ r, W (φ r).1 (φ r).2 r) * (Matrix.of fun r => W (φ r).1 (φ r).2).det else 0 := by
  have hrow : (∑ i ∈ T, B i) = Matrix.of fun r =>
      ∑ p ∈ T ×ˢ (Finset.univ : Finset L), W p.1 p.2 r • W p.1 p.2 := by
    ext r c
    simp [hB, Matrix.sum_apply, vecMulVec_apply, Finset.sum_product, Finset.sum_apply]
  rw [hrow]
  change (detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap
    (fun r => ∑ p ∈ T ×ˢ (Finset.univ : Finset L), W p.1 p.2 r • W p.1 p.2) = _
  rw [MultilinearMap.map_sum_finset]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hset : Fintype.piFinset (fun _ : Fin n => T ×ˢ (Finset.univ : Finset L))
      = Finset.univ.filter (fun φ : Fin n → Fin n × L => ∀ r, (φ r).1 ∈ T) := by
    ext φ; simp [Fintype.mem_piFinset]
  rw [hset]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem key {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (B : Fin n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → L → Fin n → ℝ)
    (hB : ∀ i, B i = ∑ l, vecMulVec (W i l) (W i l)) :
    ∑ T : Finset (Fin n), (-1 : ℝ) ^ (n - T.card) * (∑ i ∈ T, B i).det
      = ∑ lam : Fin n → L, (Matrix.of fun k => W k (lam k)).det ^ 2 := by
  set g : (Fin n → Fin n × L) → ℝ := fun φ =>
    (∏ r, W (φ r).1 (φ r).2 r) * (Matrix.of fun r => W (φ r).1 (φ r).2).det with hg
  have step1 : ∑ T : Finset (Fin n), (-1 : ℝ) ^ (n - T.card) * (∑ i ∈ T, B i).det
      = ∑ φ : Fin n → Fin n × L,
        (if Function.Surjective (fun r => (φ r).1) then g φ else 0) := by
    simp_rw [det_expand B W hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have h := ie (Finset.univ.image (fun r => (φ r).1))
    rw [Fintype.card_fin] at h
    have hs : (Finset.univ.image (fun r => (φ r).1) = Finset.univ) ↔
        Function.Surjective (fun r => (φ r).1) := by
      simp [Finset.eq_univ_iff_forall, Function.Surjective]
    have hT : ∀ T : Finset (Fin n), (∀ r, (φ r).1 ∈ T) ↔
        Finset.univ.image (fun r => (φ r).1) ⊆ T := by
      intro T; simp [Finset.image_subset_iff]
    calc ∑ T : Finset (Fin n), (-1 : ℝ) ^ (n - T.card) *
          (if (∀ r, (φ r).1 ∈ T) then g φ else 0)
        = g φ * ∑ T : Finset (Fin n), (-1 : ℝ) ^ (n - T.card) *
          (if Finset.univ.image (fun r => (φ r).1) ⊆ T then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hc : ∀ r, (φ r).1 ∈ T
          · rw [if_pos hc, if_pos ((hT T).mp hc)]; ring
          · rw [if_neg hc, if_neg (fun h' => hc ((hT T).mpr h'))]; ring
      _ = _ := by
          rw [h]
          by_cases hsur : Function.Surjective (fun r => (φ r).1)
          · rw [if_pos (hs.mpr hsur), if_pos hsur, mul_one]
          · rw [if_neg (fun h' => hsur (hs.mp h')), if_neg hsur, mul_zero]
  rw [step1]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin n) (fun _ => L)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have step2 : ∀ ψ : Fin n → Fin n, ∑ μ : Fin n → L,
      (if Function.Surjective (fun r =>
        ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin n) (fun _ => L)).symm (ψ, μ) r).1)
        then g ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin n) (fun _ => L)).symm (ψ, μ)) else 0)
      = if Function.Surjective ψ then
          ∑ μ : Fin n → L, g (fun r => (ψ r, μ r)) else 0 := by
    intro ψ
    split_ifs with h <;> simp [Equiv.arrowProdEquivProdArrow, h]
  simp_rw [step2]
  rw [sum_surj_perm (fun ψ => ∑ μ : Fin n → L, g (fun r => (ψ r, μ r)))]
  have step3 : ∀ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → L, g (fun r => (σ r, μ r))
      = ∑ lam : Fin n → L, (∏ r, (Matrix.of fun k => W k (lam k)) (σ r) r) *
          ((Equiv.Perm.sign σ : ℝ) * (Matrix.of fun k => W k (lam k)).det) := by
    intro σ
    rw [← (σ.symm.arrowCongr (Equiv.refl L)).sum_comp]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hsub : (Matrix.of fun r => W (σ r) (lam (σ r)))
        = (Matrix.of fun k => W k (lam k)).submatrix σ id := by
      ext; rfl
    simp only [hg, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply,
      id_eq, Matrix.of_apply]
    rw [hsub, det_permute]
  simp_rw [step3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hD := det_apply' (Matrix.of fun k => W k (lam k))
  calc _ = (Matrix.of fun k => W k (lam k)).det * ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, (Matrix.of fun k => W k (lam k)) (σ r) r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        ring
    _ = _ := by rw [← hD, sq]


theorem sum_powerset_map_succ {m : ℕ} (f : Finset (Fin (m + 1)) → ℝ) :
    ∑ t ∈ (Finset.univ.map (Fin.succEmb m)).powerset, f t
      = ∑ S : Finset (Fin m), f (S.map (Fin.succEmb m)) := by
  symm
  refine Finset.sum_nbij' (fun S => S.map (Fin.succEmb m))
    (fun t => Finset.univ.filter (fun k : Fin m => k.succ ∈ t)) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp only [Finset.mem_powerset]
    exact Finset.map_subset_map.mpr (Finset.subset_univ S)
  · intro t _
    simp
  · intro S _
    ext k; simp
  · intro t ht
    simp only [Finset.mem_powerset] at ht
    ext x
    cases x using Fin.cases with
    | zero =>
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_succEmb]
      constructor
      · rintro ⟨k, -, hk⟩; exact absurd hk (Fin.succ_ne_zero k)
      · intro h0
        have := ht h0
        simp at this
    | succ k =>
      simp
  · intro S _; rfl

theorem split {m : ℕ} (A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∑ T : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - T.card) *
        (∑ i ∈ T, (Fin.cons X A : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det
      = ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
        ((∑ i ∈ S, A i + X).det - (∑ i ∈ S, A i).det) := by
  have huniv : (Finset.univ : Finset (Fin (m + 1)))
      = insert 0 (Finset.univ.map (Fin.succEmb m)) := by
    ext i; cases i using Fin.cases <;> simp
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert (by simp),
    sum_powerset_map_succ, sum_powerset_map_succ (fun t => _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h0 : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := by simp
  have hS : S.card ≤ m := by simpa using Finset.card_le_univ S
  rw [Finset.sum_insert h0, Finset.card_insert_of_notMem h0, Finset.sum_map, Finset.card_map]
  simp only [Fin.coe_succEmb, Fin.cons_succ, Fin.cons_zero]
  have he : m + 1 - S.card = (m - S.card) + 1 := by omega
  have he2 : m + 1 - (S.card + 1) = m - S.card := by omega
  rw [he, he2, pow_succ, add_comm X]
  ring

end OMA.P414812

namespace OMA.P414812

open Matrix OMA.S_mo_414812

theorem solution_aux (m : ℕ) (A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA : ∀ i, (A i).PosSemidef) : (polarizedCofactor (m + 1) A).PosSemidef := by
  have hsymm : ∀ S : Finset (Fin m), (∑ i ∈ S, A i)ᵀ = ∑ i ∈ S, A i := by
    intro S
    rw [transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hA i).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hcof : ∀ S : Finset (Fin m), cofactorMatrix (∑ i ∈ S, A i) = adjugate (∑ i ∈ S, A i) := by
    intro S
    rw [cofactorMatrix, adjugate_transpose, hsymm]
  have hadj : ∀ S : Finset (Fin m), (adjugate (∑ i ∈ S, A i))ᵀ = adjugate (∑ i ∈ S, A i) := by
    intro S
    rw [adjugate_transpose, hsymm]
  have hpc : polarizedCofactor (m + 1) A = ((m.factorial : ℝ)⁻¹) •
      ∑ S : Finset (Fin m), ((-1 : ℝ) ^ (m - S.card)) • adjugate (∑ i ∈ S, A i) := by
    change ((m.factorial : ℝ)⁻¹) •
      ∑ S : Finset (Fin m), ((-1 : ℝ) ^ (m - S.card)) • cofactorMatrix (∑ i ∈ S, A i) = _
    simp only [hcof]
  rw [hpc]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_smul, transpose_sum, hadj]
  · intro x
    rw [star_trivial]
    simp only [smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    apply mul_nonneg (by positivity)
    have hmdl : ∀ S : Finset (Fin m), x ⬝ᵥ (adjugate (∑ i ∈ S, A i) *ᵥ x)
        = (∑ i ∈ S, A i + vecMulVec x x).det - (∑ i ∈ S, A i).det := by
      intro S; rw [mdl]; ring
    simp only [hmdl]
    change 0 ≤ ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
        ((∑ i ∈ S, A i + vecMulVec x x).det - (∑ i ∈ S, A i).det)
    rw [← split A (vecMulVec x x)]
    set B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Fin.cons (vecMulVec x x) A
    have hB : ∀ i, (B i).PosSemidef := by
      intro i
      cases i using Fin.cases with
      | zero =>
        have := posSemidef_vecMulVec_self_star x
        simpa [B, star_trivial] using this
      | succ k => simpa [B] using hA k
    have hrep := fun i => posSemidef_iff_eq_sum_vecMulVec.mp (hB i)
    choose k v hv using hrep
    let W : Fin (m + 1) → (Σ i, Fin (k i)) → Fin (m + 1) → ℝ :=
      fun i p => if p.1 = i then v p.1 p.2 else 0
    have hW : ∀ i, B i = ∑ p, vecMulVec (W i p) (W i p) := by
      intro i
      rw [hv i, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp [W, star_trivial]
      · intro b _ hb
        simp [W, hb]
      · simp
    rw [key B W hW]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end OMA.P414812

theorem OMA.solution : type_of% @OMA.S_mo_414812.main := by
  intro n hn A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.P414812.solution_aux m A hA
