import OMAStatements.S_mo_153865

/-!
# mo-153865: a polynomial null vector modulo an ideal

Let `t` be the largest size of a minor of `M` that is not in `I` (the empty minor is `1 ∉ I`).
Since `det M ∈ I`, `t < n`, so some column `j₀` lies outside the columns `c` of a chosen
non-`I` minor (rows `r`). Put `c' = j₀ :: c` and let `u k` be the signed cofactor
`(-1)^k det M[r, c' \ c' k]`. The vector with `u k` at position `c' k` is an integer polynomial
expression in the entries of `M`. Its product with row `i` is the Laplace expansion of
`det M[i :: r, c']`, which is `0` when `i` is one of the rows `r` and a `(t+1)`-minor (so in `I`)
otherwise. Its entry at `j₀` is the chosen minor, which is not in `I`. Enumerating expressions,
the first good one exists by `Nat.find`.
-/

-- Problem: Finding a polynomial null vector modulo an ideal
-- Credit: @SulkBash

namespace MO153865

open Matrix

variable {R : Type*} [CommRing R]

/-- The generic `n × n` matrix over `ℤ[X_ij]`. -/
noncomputable def genMat (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  fun i j => MvPolynomial.X (i, j)

/-- Some `t × t` minor of `M` is not in `I`. -/
def P (I : Ideal R) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (t : ℕ) : Prop :=
  ∃ r c : Fin t → Fin n, Function.Injective r ∧ Function.Injective c ∧ (M.submatrix r c).det ∉ I

lemma det_submatrix_perm_mem (I : Ideal R) {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hdet : M.det ∈ I) (r c : Fin n → Fin n) (hr : Function.Injective r)
    (hc : Function.Injective c) : (M.submatrix r c).det ∈ I := by
  let σ := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  let τ := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)
  have h : M.submatrix r c = (M.submatrix σ id).submatrix id τ := by ext i j; rfl
  rw [h, Matrix.det_permute', Matrix.det_permute]
  exact I.mul_mem_left _ (I.mul_mem_left _ hdet)

theorem exists_null {n : ℕ} (I : Ideal R) (hI : I ≠ ⊤) (M : Matrix (Fin n) (Fin n) R)
    (hdet : M.det ∈ I) :
    ∃ w : Fin n → MvPolynomial (Fin n × Fin n) ℤ,
      (∃ i, MvPolynomial.eval₂Hom (Int.castRingHom R)
          (fun ij : Fin n × Fin n => M ij.1 ij.2) (w i) ∉ I) ∧
      ∀ i, (M *ᵥ (MvPolynomial.eval₂Hom (Int.castRingHom R)
          (fun ij : Fin n × Fin n => M ij.1 ij.2) ∘ w)) i ∈ I := by
  classical
  set ev := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij : Fin n × Fin n => M ij.1 ij.2)
    with hev
  have hP0 : P I M 0 := ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by
    rw [Matrix.det_isEmpty]
    intro h
    exact hI ((Ideal.eq_top_iff_one I).mpr h)⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.findGreatest (P I M) n := ⟨_, rfl⟩
  have hPt : P I M t := ht ▸ Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have htn : t ≤ n := ht ▸ Nat.findGreatest_le n
  have hmax : ∀ s, t < s → s ≤ n → ¬ P I M s := fun s h1 h2 =>
    Nat.findGreatest_is_greatest (ht ▸ h1) h2
  obtain ⟨r, c, hr, hc, hrc⟩ := hPt
  have htlt : t < n := by
    rcases lt_or_eq_of_le htn with h | h
    · exact h
    · exfalso
      subst h
      exact hrc (det_submatrix_perm_mem I M hdet r c hr hc)
  -- a column outside the chosen minor
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ Set.range c := by
    by_contra h
    push Not at h
    have hs : Function.Surjective c := fun j => h j
    have := Fintype.card_le_of_surjective c hs
    simp only [Fintype.card_fin] at this
    omega
  set c' : Fin (t + 1) → Fin n := Fin.cons j0 c with hc'def
  have hc' : Function.Injective c' := Fin.cons_injective_iff.mpr ⟨hj0, hc⟩
  -- signed cofactors, generically and evaluated
  set U : Fin (t + 1) → MvPolynomial (Fin n × Fin n) ℤ := fun k =>
    (-1) ^ (k : ℕ) * ((genMat n).submatrix r (c' ∘ k.succAbove)).det with hU
  set u : Fin (t + 1) → R := fun k =>
    (-1) ^ (k : ℕ) * (M.submatrix r (c' ∘ k.succAbove)).det with hu
  have hevU : ∀ k, ev (U k) = u k := by
    intro k
    simp only [hU, hu, map_mul, map_pow, map_neg, map_one]
    rw [RingHom.map_det]
    congr 2
    ext a b
    simp [genMat, hev]
  set w : Fin n → MvPolynomial (Fin n × Fin n) ℤ := fun j =>
    ∑ k : Fin (t + 1), if c' k = j then U k else 0 with hw
  have hevw : ∀ j, ev (w j) = ∑ k : Fin (t + 1), if c' k = j then u k else 0 := by
    intro j
    simp only [hw, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · exact hevU k
    · exact map_zero ev
  have hmv : ∀ i, (M *ᵥ (ev ∘ w)) i = ∑ k : Fin (t + 1), M i (c' k) * u k := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Function.comp, hevw]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_ite_eq]
    simp
  have hlap : ∀ i, (M.submatrix (Fin.cons i r : Fin (t + 1) → Fin n) c').det =
      ∑ k : Fin (t + 1), M i (c' k) * u k := by
    intro i
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hcr : (Fin.cons i r : Fin (t + 1) → Fin n) ∘ Fin.succ = r := by
      funext a
      simp
    simp only [hu, Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hcr]
    ring
  have hdetI : ∀ i, (M.submatrix (Fin.cons i r : Fin (t + 1) → Fin n) c').det ∈ I := by
    intro i
    by_cases hi : i ∈ Set.range r
    · obtain ⟨k, hk⟩ := hi
      have h0 : (M.submatrix (Fin.cons i r : Fin (t + 1) → Fin n) c').det = 0 := by
        apply Matrix.det_zero_of_row_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm
        funext b
        simp [hk]
      rw [h0]
      exact I.zero_mem
    · by_contra hnot
      exact hmax (t + 1) (Nat.lt_succ_self t) htlt
        ⟨Fin.cons i r, c', Fin.cons_injective_iff.mpr ⟨hi, hr⟩, hc', hnot⟩
  refine ⟨w, ⟨j0, ?_⟩, fun i => ?_⟩
  · rw [hevw]
    rw [Finset.sum_eq_single (0 : Fin (t + 1))]
    · have h0 : c' 0 = j0 := by simp [hc'def]
      rw [if_pos h0]
      have hc0 : c' ∘ (0 : Fin (t + 1)).succAbove = c := by
        funext a
        simp [hc'def, Fin.succAbove_zero]
      simp only [hu, Fin.val_zero, pow_zero, one_mul, hc0]
      exact hrc
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
      have : c' k'.succ ≠ j0 := by
        simp only [hc'def, Fin.cons_succ]
        exact fun h => hj0 ⟨k', h⟩
      rw [if_neg this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hmv, ← hlap]
    exact hdetI i

theorem countable_mvPoly (n : ℕ) : Countable (MvPolynomial (Fin n × Fin n) ℤ) := by
  have h : Countable ((Fin n × Fin n →₀ ℕ) →₀ ℤ) := inferInstance
  exact Function.Surjective.countable
    (f := (AddMonoidAlgebra.ofCoeff :
      ((Fin n × Fin n →₀ ℕ) →₀ ℤ) → AddMonoidAlgebra ℤ (Fin n × Fin n →₀ ℕ)))
    (fun x => ⟨AddMonoidAlgebra.coeff x, rfl⟩)

end MO153865

theorem OMA.solution : type_of% @OMA.S_mo_153865.main := by
  intro K _ d n I M hI hdet ev good
  have := MO153865.countable_mvPoly n
  refine ⟨exists_surjective_nat _, ?_⟩
  intro enum henum
  classical
  obtain ⟨w, hw⟩ := MO153865.exists_null I hI M hdet
  have hex : ∃ k, good (enum k) := by
    obtain ⟨k, hk⟩ := henum w
    exact ⟨k, by rw [hk]; exact hw⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
