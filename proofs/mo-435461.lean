import OMAStatements.S_mo_435461
import Mathlib

namespace OMA.P_mo_435461
open OMA.S_mo_435461

/-- The character `k ↦ i^k` of `ZMod 4`. -/
noncomputable def e (k : ZMod 4) : ℂ := Complex.I ^ k.val

lemma e_add (a b : ZMod 4) : e (a + b) = e a * e b := by
  unfold e
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma e_zero : e 0 = 1 := by simp [e]

lemma star_e_mul (c : ZMod 4) : star (e c) * e c = 1 := by
  unfold e
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow]

lemma e_eq_one {c : ZMod 4} (h : e c = 1) : c = 0 := by
  fin_cases c
  · rfl
  · exfalso; change Complex.I ^ 1 = 1 at h
    have := congrArg Complex.im h; simp at this
  · exfalso; change Complex.I ^ 2 = 1 at h; simp at h; norm_num at h
  · exfalso; change Complex.I ^ 3 = 1 at h
    rw [pow_succ, Complex.I_sq] at h
    have := congrArg Complex.im h; simp at this

lemma e_pow_four (c : ZMod 4) : e c ^ 4 = 1 := by
  unfold e
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

/-- The matrix of the Schroedinger-type representation of `H(ZMod 4)` on `ℂ^(ZMod 4)`:
`(M a b c) k j = [j = k + a] * i^(c + b k)`. -/
noncomputable def M (a b c : ZMod 4) : Matrix (ZMod 4) (ZMod 4) ℂ :=
  fun k j => if j = k + a then e (c + b * k) else 0

lemma M_mul (a b c a' b' c' : ZMod 4) :
    M a b c * M a' b' c' = M (a + a') (b + b') (c + c' + a * b') := by
  ext k l
  simp only [M, Matrix.mul_apply]
  rw [Finset.sum_eq_single (k + a)]
  · rw [if_pos rfl]
    by_cases h : l = k + (a + a')
    · rw [if_pos (by rw [h, add_assoc]), if_pos h, ← e_add]
      congr 1; ring
    · rw [if_neg (by rw [add_assoc]; exact h), if_neg h, mul_zero]
  · intro j _ hj; rw [if_neg hj, zero_mul]
  · simp

lemma M_unitary (a b c : ZMod 4) : M a b c ∈ Matrix.unitaryGroup (ZMod 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext k l
  simp only [M, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (k - a)]
  · have hk : k = k - a + a := by ring
    rw [if_pos hk]
    by_cases h : k = l
    · subst h; rw [if_pos hk, if_pos rfl]; exact star_e_mul _
    · rw [if_neg (fun h' => h (hk.trans h'.symm)), if_neg h, mul_zero]
  · intro j _ hj
    rw [if_neg (fun h1 => hj (by rw [h1]; ring)), star_zero, zero_mul]
  · simp

/-- The representation of `H(ZMod 4)`. -/
noncomputable def ρ0 : Heis (ZMod 4) →* Matrix.unitaryGroup (ZMod 4) ℂ where
  toFun g := ⟨M g.x g.y g.z, M_unitary _ _ _⟩
  map_one' := by
    apply Subtype.ext
    change M 0 0 0 = 1
    ext k l
    simp only [M, add_zero, zero_mul, e_zero, Matrix.one_apply]
    by_cases h : k = l
    · simp [h]
    · rw [if_neg (Ne.symm h), if_neg h]
  map_mul' g h := by
    apply Subtype.ext
    change M (g.x + h.x) (g.y + h.y) (g.z + h.z + g.x * h.y) = M g.x g.y g.z * M h.x h.y h.z
    rw [M_mul]

/-- The counterexample: the 4-dimensional representation of `H(ℤ)` in which the central element
`⟨0, 0, 1⟩` acts by the scalar `i`. -/
noncomputable def ρ : Heis ℤ →* Matrix.unitaryGroup (ZMod 4) ℂ :=
  ρ0.comp (Heis.map (Int.castRingHom (ZMod 4)))

lemma ρ_apply (g : Heis ℤ) :
    ((ρ g : Matrix.unitaryGroup (ZMod 4) ℂ) : Matrix (ZMod 4) (ZMod 4) ℂ)
      = M (g.x : ZMod 4) (g.y : ZMod 4) (g.z : ZMod 4) := rfl

lemma diag_mulVec (v : ZMod 4 → ℂ) (j : ZMod 4) :
    Matrix.mulVec (M 0 1 0) v j = e j * v j := by
  simp only [M, Matrix.mulVec, dotProduct, add_zero, zero_add, one_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma shift_mulVec (a k j : ZMod 4) :
    Matrix.mulVec (M a 0 0) (Pi.single k 1) j = if k = j + a then 1 else 0 := by
  simp only [M, Matrix.mulVec, dotProduct, zero_mul, add_zero, e_zero, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single k]
  · by_cases h : k = j + a <;> simp [h]
  · intro b _ hb; simp [hb]
  · simp

lemma irreducible : IsIrreducible ρ := by
  refine ⟨⟨0⟩, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  obtain ⟨k0, hk0⟩ : ∃ k0, v k0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  -- iterates of the diagonal matrix
  let u : ℕ → (ZMod 4 → ℂ) := fun m => Nat.rec v (fun _ w => Matrix.mulVec (M 0 1 0) w) m
  have hu : ∀ m, u m ∈ W := by
    intro m
    induction m with
    | zero => exact hvW
    | succ m ih =>
      have := hW ⟨0, 1, 0⟩ (u m) ih
      rw [ρ_apply] at this
      simpa using this
  have hu' : ∀ m j, u m j = e j ^ m * v j := by
    intro m
    induction m with
    | zero => intro j; simp [u]
    | succ m ih =>
      intro j
      change Matrix.mulVec (M 0 1 0) (u m) j = _
      rw [diag_mulVec, ih, pow_succ]; ring
  set P : ZMod 4 → ℂ := ∑ m ∈ Finset.range 4, (star (e k0)) ^ m • u m with hP
  have hPW : P ∈ W := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hu m)
  have hPval : ∀ j, P j = if j = k0 then 4 * v k0 else 0 := by
    intro j
    rw [hP, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hu']
    have : ∀ m, star (e k0) ^ m * (e j ^ m * v j) = (star (e k0) * e j) ^ m * v j := by
      intro m; rw [mul_pow]; ring
    simp only [this, ← Finset.sum_mul]
    by_cases hj : j = k0
    · subst hj
      rw [if_pos rfl, star_e_mul]
      simp
    · rw [if_neg hj]
      have hne : star (e k0) * e j ≠ 1 := by
        intro h1
        apply hj
        have h2 : e (j - k0) = 1 := by
          have h3 : e j = e (j - k0) * e k0 := by rw [← e_add]; ring_nf
          have h4 : e k0 * star (e k0) = 1 := by rw [mul_comm]; exact star_e_mul k0
          calc e (j - k0) = e (j - k0) * (e k0 * star (e k0)) := by rw [h4, mul_one]
            _ = star (e k0) * e j := by rw [h3]; ring
            _ = 1 := h1
        have := e_eq_one h2
        exact sub_eq_zero.mp this
      rw [geom_sum_eq hne, mul_pow, e_pow_four, mul_one]
      have : star (e k0) ^ 4 = 1 := by rw [← star_pow, e_pow_four, star_one]
      rw [this]; simp
  have hsingle : Pi.single k0 (1 : ℂ) ∈ W := by
    have : Pi.single k0 (1 : ℂ) = (4 * v k0)⁻¹ • P := by
      funext j
      rw [Pi.smul_apply, hPval, smul_eq_mul]
      by_cases hj : j = k0
      · subst hj
        rw [if_pos rfl, Pi.single_eq_same, inv_mul_cancel₀]
        exact mul_ne_zero (by norm_num) hk0
      · rw [if_neg hj, Pi.single_eq_of_ne hj, mul_zero]
    rw [this]; exact Submodule.smul_mem _ _ hPW
  have hall : ∀ j, Pi.single j (1 : ℂ) ∈ W := by
    intro j
    have hx : (((k0 - j : ZMod 4).val : ℤ) : ZMod 4) = k0 - j := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have := hW ⟨((k0 - j : ZMod 4).val : ℤ), 0, 0⟩ _ hsingle
    rw [ρ_apply] at this
    dsimp only at this
    rw [hx, Int.cast_zero] at this
    convert this using 1
    funext i
    rw [shift_mulVec]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Pi.single_eq_of_ne hij, if_neg]
      intro h; apply hij; linear_combination -h
  rw [Submodule.eq_top_iff']
  intro w
  rw [pi_eq_sum_univ w]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  convert hall j using 1
  funext i
  simp [Pi.single_apply, eq_comm]

end OMA.P_mo_435461

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435461.main) := by
  intro h
  obtain ⟨p, hp, σ, hσ⟩ := h (ZMod 4) OMA.P_mo_435461.ρ OMA.P_mo_435461.irreducible
  let c : OMA.S_mo_435461.Heis ℤ := ⟨0, 0, 1⟩
  have hcp : ∀ n : ℕ, c ^ n = ⟨0, 0, (n : ℤ)⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      change OMA.S_mo_435461.Heis.mk (0 + 0) (0 + 0) ((n : ℤ) + 1 + 0 * 0) = _
      congr 1
  have h1 : OMA.S_mo_435461.Heis.map (Int.castRingHom (ZMod p)) (c ^ p) = 1 := by
    rw [hcp]
    change OMA.S_mo_435461.Heis.mk _ _ _ = OMA.S_mo_435461.Heis.mk 0 0 0
    simp
  have h2 : OMA.P_mo_435461.ρ (c ^ p) = 1 := by
    rw [hσ, MonoidHom.comp_apply, h1, map_one]
  have h3 := congrArg
    (fun U : Matrix.unitaryGroup (ZMod 4) ℂ => (U : Matrix (ZMod 4) (ZMod 4) ℂ) 0 0) h2
  simp only [OMA.P_mo_435461.ρ_apply, hcp] at h3
  simp only [OMA.P_mo_435461.M, Int.cast_zero, add_zero, zero_mul, if_pos,
    Int.cast_natCast] at h3
  have h4 := OMA.P_mo_435461.e_eq_one (by simpa using h3)
  have h5 : 4 ∣ p := (ZMod.natCast_eq_zero_iff p 4).mp h4
  have h6 : 2 ∣ p := dvd_trans (by norm_num) h5
  have h7 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h6).symm
  rw [h7] at h5
  norm_num at h5
