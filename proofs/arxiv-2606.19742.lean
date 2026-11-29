import OMAStatements.S_arxiv_2606_19742

namespace Proof_S_arxiv_2606_19742

open OMA.S_arxiv_2606_19742
open scoped BigOperators

variable {n : ℕ}

/- The proof uses the vertex localization of Bartmann and Keller (arXiv:2608.11170).
   On the full simplex, insertion and deletion of a vertex give adjoint operators.
   Expanding the restricted coboundary of each vertex slice gives an energy
   inequality for every cochain supported on one layer of the complex. -/

abbrev Cube (n : ℕ) := Finset (Fin n) → ℝ

noncomputable def orientation (s : Finset (Fin n)) (v : Fin n) : ℝ :=
  (-1) ^ (s.filter (· < v)).card

lemma orientation_sq (s : Finset (Fin n)) (v : Fin n) : orientation s v ^ 2 = 1 := by
  unfold orientation
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma orientation_insert {s : Finset (Fin n)} {v w : Fin n} (hw : w ∉ s) :
    orientation (insert w s) v = (if w < v then -1 else 1) * orientation s v := by
  classical
  by_cases h : w < v
  · rw [orientation, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
    · simp [orientation, h, pow_succ, mul_comm]
    · exact fun hm => hw (Finset.mem_filter.mp hm).1
  · simp [orientation, Finset.filter_insert, h]

noncomputable def wedge (v : Fin n) (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  if v ∈ s then orientation (s.erase v) v * f (s.erase v) else 0

noncomputable def contract (v : Fin n) (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  if v ∈ s then 0 else orientation s v * f (insert v s)

noncomputable def coboundary (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  ∑ v, wedge v f s

noncomputable def down (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  ∑ v, contract v f s

lemma wedge_contract (v w : Fin n) (f : Cube n) (s : Finset (Fin n)) :
    wedge w (contract v f) s + contract v (wedge w f) s = if v = w then f s else 0 := by
  classical
  by_cases hvw : v = w
  · subst w
    by_cases hv : v ∈ s
    · simp [wedge, contract, hv, Finset.insert_erase hv, ← mul_assoc, ← pow_two,
        orientation_sq]
    · simp [wedge, contract, hv, Finset.erase_insert hv, ← mul_assoc, ← pow_two,
        orientation_sq]
  · rw [if_neg hvw]
    by_cases hv : v ∈ s
    · simp [wedge, contract, hv, hvw]
    by_cases hw : w ∈ s
    · have hve : v ∉ s.erase w := fun h => hv (Finset.mem_of_mem_erase h)
      have hwe : w ∉ s.erase w := Finset.notMem_erase _ _
      have hw' : w ∈ insert v s := Finset.mem_insert_of_mem hw
      have he : (insert v s).erase w = insert v (s.erase w) := by
        rw [Finset.erase_insert_of_ne hvw]
      simp only [wedge, contract, hw, hv, hve, hw', if_true, if_false, he]
      have h₁ := orientation_insert (v := v) hwe
      rw [Finset.insert_erase hw] at h₁
      rw [h₁, orientation_insert (v := w) hve]
      rcases lt_or_gt_of_ne hvw with h | h
      · simp only [if_pos h, if_neg (not_lt_of_gt h)]
        ring
      · simp only [if_pos h, if_neg (not_lt_of_gt h)]
        ring
    · simp [wedge, contract, hv, hw, Ne.symm hvw]

lemma coboundary_contract (v : Fin n) (f : Cube n) (s : Finset (Fin n)) :
    coboundary (contract v f) s + contract v (coboundary f) s = f s := by
  classical
  have h : contract v (coboundary f) s = ∑ w, contract v (wedge w f) s := by
    by_cases hv : v ∈ s <;> simp [contract, hv, coboundary, Finset.mul_sum]
  rw [coboundary, h, ← Finset.sum_add_distrib]
  simp [wedge_contract]

lemma down_coboundary (f : Cube n) (s : Finset (Fin n)) :
    down (coboundary f) s + coboundary (down f) s = (n : ℝ) * f s := by
  classical
  have h (w : Fin n) : wedge w (down f) s = ∑ v, wedge w (contract v f) s := by
    by_cases hw : w ∈ s <;> simp [wedge, hw, down, Finset.mul_sum]
  rw [down, coboundary]
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  change (∑ v, (contract v (coboundary f) s + coboundary (contract v f) s)) = _
  simp_rw [add_comm (contract _ (coboundary _) _), coboundary_contract]
  simp [nsmul_eq_mul]

lemma sum_erase_insert (v : Fin n) (F : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ s ∈ Finset.univ.filter (v ∈ ·), F (s.erase v) s =
      ∑ s ∈ Finset.univ.filter (v ∉ ·), F s (insert v s) := by
  classical
  apply Finset.sum_bij (fun s _ => s.erase v)
  · intro s hs
    simp
  · intro s hs t ht he
    have hs' : v ∈ s := by simpa using hs
    have ht' : v ∈ t := by simpa using ht
    rw [← Finset.insert_erase hs', ← Finset.insert_erase ht', he]
  · intro s hs
    have hs' : v ∉ s := by simpa using hs
    exact ⟨insert v s, by simp, Finset.erase_insert hs'⟩
  · intro s hs
    have hs' : v ∈ s := by simpa using hs
    rw [Finset.insert_erase hs']

noncomputable def pairing (f g : Cube n) : ℝ := ∑ s, f s * g s

noncomputable def energy (f : Cube n) : ℝ := ∑ s, f s ^ 2

lemma wedge_adjoint (v : Fin n) (f g : Cube n) :
    pairing (wedge v f) g = pairing f (contract v g) := by
  classical
  have h := sum_erase_insert v (fun s t => f s * (orientation s v * g t))
  rw [Finset.sum_filter, Finset.sum_filter] at h
  simpa only [pairing, wedge, contract, ite_mul, mul_ite, zero_mul, mul_zero,
    mul_assoc, mul_left_comm, ite_not] using h

lemma coboundary_adjoint (f g : Cube n) :
    pairing (coboundary f) g = pairing f (down g) := by
  simp only [pairing, coboundary, down, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ v, pairing (wedge v f) g) = _
  simp_rw [wedge_adjoint, pairing]
  rw [Finset.sum_comm]

lemma energy_nonneg (f : Cube n) : 0 ≤ energy f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma full_energy (f : Cube n) :
    energy (coboundary f) + energy (down f) = (n : ℝ) * energy f := by
  have h₁ : energy (coboundary f) = pairing f (down (coboundary f)) := by
    rw [← coboundary_adjoint]
    simp [energy, pairing, pow_two]
  have h₂ : energy (down f) = pairing f (coboundary (down f)) := by
    simpa [energy, pairing, pow_two, mul_comm] using coboundary_adjoint (down f) f |>.symm
  rw [h₁, h₂, pairing, pairing, ← Finset.sum_add_distrib, energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_add, down_coboundary]
  ring

/-- Extending by zero after restricting to the complex. -/
noncomputable def mask (X : FaceFamily n) (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  if s ∈ X then f s else 0

def Supported (X : FaceFamily n) (m : ℕ) (f : Cube n) : Prop :=
  ∀ s, f s ≠ 0 → s ∈ X ∧ s.card = m

lemma contract_supported {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hX : IsSimplicial X) (hf : Supported X (m + 1) f) (v : Fin n) :
    Supported X m (contract v f) := by
  intro s hs
  have hv : v ∉ s := by
    intro h
    exact hs (by simp [contract, h])
  have hfs : f (insert v s) ≠ 0 := by
    intro h
    exact hs (by simp [contract, hv, h])
  obtain ⟨hmem, hcard⟩ := hf _ hfs
  rw [Finset.card_insert_of_notMem hv] at hcard
  exact ⟨hX _ hmem _ (Finset.subset_insert _ _), by omega⟩

lemma coboundary_support {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : Supported X m f) {s : Finset (Fin n)} (hs : coboundary f s ≠ 0) :
    s.card = m + 1 ∧ ∃ v ∈ s, s.erase v ∈ X := by
  classical
  have hex : ∃ v, wedge v f s ≠ 0 := by
    by_contra! h
    exact hs (by simp [coboundary, h])
  obtain ⟨v, hv⟩ := hex
  have hvs : v ∈ s := by
    by_contra h
    exact hv (by simp [wedge, h])
  have hfs : f (s.erase v) ≠ 0 := by
    intro h
    exact hv (by simp [wedge, hvs, h])
  obtain ⟨hmem, hcard⟩ := hf _ hfs
  have hh := Finset.card_erase_add_one hvs
  exact ⟨by omega, v, hvs, hmem⟩

lemma mask_supported {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : Supported X m f) : Supported X (m + 1) (mask X (coboundary f)) := by
  intro s hs
  by_cases h : s ∈ X
  · exact ⟨h, (coboundary_support hf (by simpa [mask, h] using hs)).1⟩
  · exact False.elim (hs (by simp [mask, h]))

lemma masked_contract_energy (X : FaceFamily n) (v : Fin n) (f : Cube n) :
    energy (mask X (contract v f)) =
    ∑ s, if v ∈ s then (if s.erase v ∈ X then f s ^ 2 else 0) else 0 := by
  classical
  have h := (sum_erase_insert v (fun s t => if s ∈ X then f t ^ 2 else 0)).symm
  rw [Finset.sum_filter, Finset.sum_filter] at h
  rw [← h, energy]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hv : v ∈ s <;> by_cases hx : s ∈ X <;>
    simp [mask, contract, hv, hx, mul_pow, orientation_sq]

lemma sum_masked_contract_energy (X : FaceFamily n) (f : Cube n) :
    ∑ v, energy (mask X (contract v f)) =
      ∑ s, ∑ v ∈ s, if s.erase v ∈ X then f s ^ 2 else 0 := by
  classical
  simp_rw [masked_contract_energy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  simp

lemma sum_contract_energy {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : Supported X m f) : ∑ v, energy (contract v f) = (m : ℝ) * energy f := by
  classical
  have h (v : Fin n) : mask Finset.univ (contract v f) = contract v f := by
    funext s
    simp [mask]
  have hh := sum_masked_contract_energy Finset.univ f
  simp only [h, Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul] at hh
  rw [hh, energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : f s = 0
  · simp [hs]
  · rw [(hf s hs).2]

lemma sum_masked_contract_coboundary {X : FaceFamily n} (hX : IsSimplicial X)
    {m : ℕ} {f : Cube n} (hf : Supported X m f) :
    energy (coboundary f) + (m : ℝ) * energy (mask X (coboundary f)) ≤
      ∑ v, energy (mask X (contract v (coboundary f))) := by
  classical
  rw [sum_masked_contract_energy, energy, energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : coboundary f s = 0
  · simp [hs, mask]
  obtain ⟨hc, v, hv, he⟩ := coboundary_support hf hs
  by_cases hx : s ∈ X
  · have h (w : Fin n) : s.erase w ∈ X := hX s hx _ (Finset.erase_subset _ _)
    simp [h, mask, hx, hc, Nat.cast_add, add_mul, add_comm]
  · simp only [mask, if_neg hx, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    have h := Finset.single_le_sum
      (f := fun w => if s.erase w ∈ X then coboundary f s ^ 2 else 0)
      (fun w (_ : w ∈ s) => by split <;> positivity) hv
    simpa only [if_pos he] using h

lemma localized_identity {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : Supported X m f) (v : Fin n) :
    energy (mask X (coboundary (contract v f))) =
      energy f - 2 * pairing f (contract v (coboundary f)) +
        energy (mask X (contract v (coboundary f))) := by
  classical
  simp only [energy, pairing, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have h := coboundary_contract v f s
  by_cases hs : s ∈ X
  · simp only [mask, if_pos hs]
    linear_combination h * (coboundary (contract v f) s + f s - contract v (coboundary f) s)
  · have hz : f s = 0 := not_not.mp (fun hne => hs (hf s hne).1)
    simp [mask, hs, hz]

lemma sum_pairing_contract (f : Cube n) :
    ∑ v, pairing f (contract v (coboundary f)) = energy (coboundary f) := by
  simp_rw [← wedge_adjoint, pairing]
  rw [Finset.sum_comm, energy]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, ← coboundary, pow_two]

/-- Summing the coboundary energies of the vertex slices bounds the original energy. -/
lemma localization {X : FaceFamily n} (hX : IsSimplicial X) {m : ℕ} {f : Cube n}
    (hf : Supported X m f) :
    (m : ℝ) * energy (mask X (coboundary f)) ≤
      ∑ v, energy (mask X (coboundary (contract v f))) := by
  have h := sum_masked_contract_coboundary hX hf
  have h' := full_energy f
  have hn := energy_nonneg (down f)
  simp_rw [localized_identity hf, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_pairing_contract]
  linarith

noncomputable def extend (X : FaceFamily n) (m : ℕ) (x : Faces X m → ℝ) :
    Cube n := fun s => if h : s ∈ X ∧ s.card = m then x ⟨s, h⟩ else 0

lemma extend_supported (X : FaceFamily n) (m : ℕ) (x : Faces X m → ℝ) :
    Supported X m (extend X m x) := by
  intro s hs
  by_contra h
  exact hs (by simp [extend, h])

lemma supported_extend {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : Supported X m f) :
    extend X m (fun a => f a.val) = f := by
  funext s
  by_cases h : s ∈ X ∧ s.card = m
  · simp [extend, h]
  · have hz : f s = 0 := not_not.mp (fun hs => h (hf s hs))
    simp [extend, h, hz]

lemma energy_faces (X : FaceFamily n) (m : ℕ) [Fintype (Faces X m)]
    {f : Cube n} (hf : Supported X m f) : energy f = ∑ a : Faces X m, f a.val ^ 2 := by
  classical
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s ∈ X ∧ s.card = m)
  have hs (s : Finset (Fin n)) : s ∈ S ↔ s ∈ X ∧ s.card = m := by simp [S]
  rw [← Finset.sum_subtype S hs (fun s => f s ^ 2)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ h
  have hz : f s = 0 := not_not.mp (fun hne => h ((hs s).mpr (hf s hne)))
  simp [hz]

lemma boundary_entry (X : FaceFamily n) (m : ℕ) (a : Faces X m) (b : Faces X (m + 1)) :
    boundaryMatrix X m a b =
      ∑ v ∈ b.val, if b.val.erase v = a.val then orientation (b.val.erase v) v else 0 := by
  classical
  by_cases hab : a.val ⊆ b.val
  · rw [boundaryMatrix, if_pos hab, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' : v ∉ b.val.erase v := Finset.notMem_erase _ _
    have hsign := orientation_insert (v := v) hv'
    rw [Finset.insert_erase hv, if_neg (lt_irrefl v), one_mul] at hsign
    have hiff : v ∉ a.val ↔ b.val.erase v = a.val := by
      constructor
      · intro h
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hw), hab hw⟩
        · rw [Finset.card_erase_of_mem hv, b.property.2, a.property.2]
          omega
      · intro h
        rw [← h]
        exact hv'
    change (if v ∉ a.val then orientation b.val v else 0) = _
    simp only [hiff, hsign]
  · rw [boundaryMatrix, if_neg hab]
    symm
    apply Finset.sum_eq_zero
    intro v _
    have h : b.val.erase v ≠ a.val := by
      intro he
      apply hab
      rw [← he]
      exact Finset.erase_subset _ _
    simp [h]

lemma coboundary_faces (X : FaceFamily n) (m : ℕ) [Fintype (Faces X m)]
    (x : Faces X m → ℝ) (b : Faces X (m + 1)) :
    coboundary (extend X m x) b.val = ∑ a : Faces X m, boundaryMatrix X m a b * x a := by
  classical
  have hfilter : Finset.univ.filter (· ∈ b.val) = b.val := by
    ext v
    simp
  rw [coboundary]
  simp only [wedge]
  rw [← Finset.sum_filter, hfilter]
  simp only [boundary_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : b.val.erase v ∈ X ∧ (b.val.erase v).card = m
  · let a : Faces X m := ⟨b.val.erase v, h⟩
    rw [Finset.sum_eq_single a]
    · simp [extend, h, a]
    · intro a' _ ha'
      have hne : b.val.erase v ≠ a'.val := fun he => ha' (Subtype.ext he.symm)
      simp [hne]
    · simp
  · rw [extend, dif_neg h, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hne : b.val.erase v ≠ a.val := fun he => h (he ▸ a.property)
    simp [hne]

noncomputable def coMap (X : FaceFamily n) (m : ℕ)
    [Fintype (Faces X m)] [Fintype (Faces X (m + 1))] :
    EuclideanSpace ℝ (Faces X m) →L[ℝ] EuclideanSpace ℝ (Faces X (m + 1)) := by
  classical
  exact (Matrix.toEuclideanLin (boundaryMatrix X m).conjTranspose).toContinuousLinearMap

lemma coMap_norm (X : FaceFamily n) (m : ℕ)
    [Fintype (Faces X m)] [Fintype (Faces X (m + 1))] :
    ‖coMap X m‖ = boundaryNorm X m := by
  classical
  have h₀ : ‹Fintype (Faces X m)› = Fintype.ofFinite (Faces X m) := Subsingleton.elim _ _
  have h₁ : ‹Fintype (Faces X (m + 1))› = Fintype.ofFinite (Faces X (m + 1)) := Subsingleton.elim _ _
  let B : EuclideanSpace ℝ (Faces X (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Faces X m) :=
    Matrix.toEuclideanLin (boundaryMatrix X m)
  have h : coMap X m = B.toContinuousLinearMap.adjoint := by
    dsimp only [coMap, B]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]
  rw [h, LinearIsometryEquiv.norm_map]
  cases h₀
  cases h₁
  rfl

lemma coMap_energy (X : FaceFamily n) (m : ℕ)
    [Fintype (Faces X m)] [Fintype (Faces X (m + 1))]
    (x : EuclideanSpace ℝ (Faces X m)) :
    ‖coMap X m x‖ ^ 2 = energy (mask X (coboundary (extend X m x.ofLp))) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq,
    energy_faces X (m + 1) (mask_supported (extend_supported X m x.ofLp))]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [mask, if_pos b.property.1, coboundary_faces]
  simp [coMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma extend_energy (X : FaceFamily n) (m : ℕ) [Fintype (Faces X m)]
    (x : EuclideanSpace ℝ (Faces X m)) : energy (extend X m x.ofLp) = ‖x‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, energy_faces X m (extend_supported X m x.ofLp)]
  apply Finset.sum_congr rfl
  intro a _
  simp [extend, a.property]

lemma localization_bound (X : FaceFamily n) (hX : IsSimplicial X) (k : ℕ) :
    boundaryNorm X (k + 1) ≤ boundaryNorm X k := by
  classical
  let := Fintype.ofFinite (Faces X k)
  let := Fintype.ofFinite (Faces X (k + 1))
  let := Fintype.ofFinite (Faces X (k + 1 + 1))
  rw [← coMap_norm X (k + 1), ← coMap_norm X k]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let f := extend X (k + 1) x.ofLp
  have hf : Supported X (k + 1) f := extend_supported _ _ _
  have hloc := localization hX hf
  have hslice (v : Fin n) :
      energy (mask X (coboundary (contract v f))) ≤
        ‖coMap X k‖ ^ 2 * energy (contract v f) := by
    let y : EuclideanSpace ℝ (Faces X k) := WithLp.toLp 2 (fun a => contract v f a.val)
    have hy : extend X k y.ofLp = contract v f :=
      supported_extend (contract_supported hX hf v)
    have h := (sq_le_sq₀ (norm_nonneg (coMap X k y))
      (mul_nonneg (norm_nonneg (coMap X k)) (norm_nonneg y))).mpr
        ((coMap X k).le_opNorm y)
    rw [mul_pow, coMap_energy, ← extend_energy X k y, hy] at h
    exact h
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hslice v)
  rw [← Finset.mul_sum, sum_contract_energy hf] at hsum
  rw [mul_left_comm] at hsum
  have h := le_of_mul_le_mul_left (hloc.trans hsum) (by positivity : (0 : ℝ) < ↑(k + 1))
  change energy (mask X (coboundary (extend X (k + 1) x.ofLp))) ≤
    ‖coMap X k‖ ^ 2 * energy (extend X (k + 1) x.ofLp) at h
  rw [← coMap_energy, extend_energy, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

end Proof_S_arxiv_2606_19742

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_19742.main := by
  intro n X hX k _
  exact Proof_S_arxiv_2606_19742.localization_bound X hX k
