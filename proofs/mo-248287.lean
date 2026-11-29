import OMAStatements.S_mo_248287
import Mathlib

open Matrix Polynomial

private def transvectionHom {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    {i j : ι} (hij : i ≠ j) : Multiplicative R →* SpecialLinearGroup ι R where
  toFun x := SpecialLinearGroup.transvection hij x.toAdd
  map_one' := SpecialLinearGroup.transvection_coeff_zero hij
  map_mul' x y := SpecialLinearGroup.transvection_add hij x.toAdd y.toAdd

private theorem transvectionHom_injective {ι R : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] {i j : ι} (hij : i ≠ j) :
    Function.Injective (transvectionHom (R := R) hij) := by
  intro a b h
  have he := congrArg (fun M : SpecialLinearGroup ι R => M.1 i j) h
  change (SpecialLinearGroup.transvection hij a.toAdd).1 i j =
    (SpecialLinearGroup.transvection hij b.toAdd).1 i j at he
  simpa [SpecialLinearGroup.transvection_coe, Matrix.one_apply, hij] using he

private theorem map_transvectionHom {ι R S : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] [CommRing S] {i j : ι} (hij : i ≠ j) (f : R →+* S) :
    (SpecialLinearGroup.map f).comp (transvectionHom hij) =
      (transvectionHom hij).comp f.toAddMonoidHom.toMultiplicative := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change ((SpecialLinearGroup.map f) (SpecialLinearGroup.transvection hij x.toAdd)).1 =
    (SpecialLinearGroup.transvection hij (f x.toAdd)).1
  rw [SpecialLinearGroup.map_apply_coe, SpecialLinearGroup.transvection_coe,
    SpecialLinearGroup.transvection_coe]
  ext a b
  change f (((1 : Matrix ι ι R) + Matrix.single i j x.toAdd) a b) =
    ((1 : Matrix ι ι S) + Matrix.single i j (f x.toAdd)) a b
  simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem fg_map_monoid {G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (f : G →* H) (h : K.FG) : (K.map f).FG := by
  rw [Subgroup.fg_iff_submonoid_fg] at h ⊢
  exact h.map f

private theorem fg_of_map_injective {G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (f : G →* H) (hf : Function.Injective f)
    (h : (K.map f).FG) : K.FG := by
  rw [Subgroup.fg_iff_submonoid_fg] at h ⊢
  exact Submonoid.FG.map_injective f hf h

private theorem fg_of_le_zpowers {G : Type*} [Group G] (K : Subgroup G) (g : G)
    (h : K ≤ Subgroup.zpowers g) : K.FG := by
  obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff g K).mp h
  exact ⟨{g ^ n}, by simpa only [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] using hn.symm⟩

private theorem scaledEvaluationIntegral (q : ℚ) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) =
      (q.den : ℚ) ^ q.den * (↑k.factorial * q) ^ k := by
  let d := q.den
  let a := q.num
  have hq : q = (a : ℚ) / d := (Rat.num_div_den q).symm
  have hd : 0 < d := q.den_pos
  have hden : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  change ∃ z : ℤ, (z : ℚ) = (d : ℚ) ^ d * (↑k.factorial * q) ^ k
  rw [hq]
  by_cases hk : d ≤ k
  · obtain ⟨t, ht⟩ := Nat.dvd_factorial hd hk
    refine ⟨(d : ℤ) ^ d * ((t : ℤ) * a) ^ k, ?_⟩
    push_cast
    have he : (k.factorial : ℚ) * ((a : ℚ) / d) = t * a := by
      rw [ht, Nat.cast_mul]
      field_simp
    rw [he]
  · have hkd : k ≤ d := le_of_lt (lt_of_not_ge hk)
    refine ⟨(d : ℤ) ^ (d - k) * ((k.factorial : ℤ) * a) ^ k, ?_⟩
    push_cast
    have hp : (d : ℚ) ^ d = (d : ℚ) ^ k * (d : ℚ) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkd]
    rw [hp, ← mul_div_assoc, div_pow]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_248287.main := by
  constructor
  · intro G
    have h : G = ⊥ := Subsingleton.elim _ _
    rw [h]
    exact Subgroup.FG.bot
  · intro n
    let gen (k : ℕ) : Multiplicative (Polynomial ℤ) :=
      Multiplicative.ofAdd (monomial k ((k.factorial : ℤ) ^ k))
    let A : Subgroup (Multiplicative (Polynomial ℤ)) := Subgroup.closure (Set.range gen)
    have hA : ¬ A.FG := by
      rintro ⟨s, hs⟩
      let k := s.sup (fun p => p.toAdd.natDegree) + 1
      let c : Multiplicative (Polynomial ℤ) →* Multiplicative ℤ :=
        (lcoeff ℤ k).toAddMonoidHom.toMultiplicative
      have hl : A ≤ c.ker := by
        rw [← hs, Subgroup.closure_le]
        intro p hp
        apply MonoidHom.mem_ker.mpr
        change p.toAdd.coeff k = 0
        exact coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (Finset.le_sup (f := fun p => p.toAdd.natDegree) hp) (Nat.lt_succ_self _))
      have h := MonoidHom.mem_ker.mp (hl (Subgroup.subset_closure (Set.mem_range_self k)))
      change (monomial k ((k.factorial : ℤ) ^ k)).coeff k = 0 at h
      rw [coeff_monomial, if_pos rfl] at h
      exact (by positivity : 0 < (k.factorial : ℤ) ^ k).ne' h
    let i : Fin (n + 2) := 0
    let j : Fin (n + 2) := 1
    have hij : i ≠ j := by
      intro h
      have he := congrArg Fin.val h
      simp [i, j] at he
    let T := transvectionHom (R := Polynomial ℤ) hij
    refine ⟨A.map T, fun h => hA (fg_of_map_injective A T (transvectionHom_injective hij) h), ?_, ?_⟩
    · intro m
      let f := Polynomial.evalRingHom m
      change ((A.map T).map (SpecialLinearGroup.map f)).FG
      rw [Subgroup.map_map, map_transvectionHom hij, ← Subgroup.map_map]
      apply fg_map_monoid
      apply fg_of_le_zpowers _ (Multiplicative.ofAdd (1 : ℤ))
      rw [Subgroup.map_le_iff_le_comap]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨k, rfl⟩
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨f (gen k).toAdd, ?_⟩
      change f (gen k).toAdd • (1 : ℤ) = f (gen k).toAdd
      simp
    · intro q
      let f := Polynomial.eval₂RingHom (Int.castRingHom ℚ) q
      let D := (q.den : ℚ) ^ q.den
      have hD : D ≠ 0 := by dsimp [D]; positivity
      change ((A.map T).map (SpecialLinearGroup.map f)).FG
      rw [Subgroup.map_map, map_transvectionHom hij, ← Subgroup.map_map]
      apply fg_map_monoid
      apply fg_of_le_zpowers _ (Multiplicative.ofAdd D⁻¹)
      rw [Subgroup.map_le_iff_le_comap]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨k, rfl⟩
      obtain ⟨z, hz⟩ := scaledEvaluationIntegral q k
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨z, ?_⟩
      change z • D⁻¹ = eval₂ (Int.castRingHom ℚ) q (monomial k ((k.factorial : ℤ) ^ k))
      rw [zsmul_eq_mul, eval₂_monomial, map_pow]
      change (z : ℚ) * D⁻¹ = ((↑(↑k.factorial : ℤ) : ℚ) ^ k) * q ^ k
      rw [Int.cast_natCast, ← mul_pow]
      have hz' : (z : ℚ) = D * (↑k.factorial * q) ^ k := hz
      rw [hz']
      field_simp
