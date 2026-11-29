import OMAStatements.S_oeis_a060164

open Function

theorem OMA.solution : type_of% @OMA.S_oeis_a060164.main := by
  classical
  intro X f h₁ h₃
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S := {x | minimalPeriod f x = 3}
  have heq : S = ptsOfPeriod f 3 \ fixedPoints f := by
    ext x
    exact minimalPeriod_eq_prime_iff
  have hsub : fixedPoints f ⊆ ptsOfPeriod f 3 :=
    fun x hx => IsFixedPt.isPeriodicPt hx 3
  have hcard : S.ncard = 60 := by
    rw [heq, Set.ncard_sdiff hsub (Set.finite_of_ncard_pos (by omega)), h₁, h₃]
  have hfin := Set.finite_of_ncard_pos (s := S) (by omega)
  let t := hfin.toFinset
  have ht {x} : x ∈ t ↔ minimalPeriod f x = 3 := hfin.mem_toFinset
  have hper {x} (hx : x ∈ t) : x ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [ht.mp hx]; decide)
  have hfiber (x) (hx : x ∈ t) :
      (t.filter fun y => periodicOrbit f y = periodicOrbit f x).card = 3 := by
    let g := fun i : ℕ => f^[i] x
    have himg : (t.filter fun y => periodicOrbit f y = periodicOrbit f x) =
        (Finset.range 3).image g := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyt, horb⟩ := Finset.mem_filter.mp hy
        have hm := self_mem_periodicOrbit (hper hyt)
        rw [horb, periodicOrbit_def, ht.mp hx, Cycle.mem_coe_iff] at hm
        obtain ⟨i, hi, hiy⟩ := List.mem_map.mp hm
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), hiy⟩
      · intro hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨ht.mpr ((minimalPeriod_apply_iterate (hper hx) i).trans
          (ht.mp hx)), periodicOrbit_apply_iterate_eq (hper hx) i⟩
    rw [himg, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    apply iterate_injOn_Iio_minimalPeriod (f := f) (x := x) _ _ hij
    · simpa [ht.mp hx] using hi
    · simpa [ht.mp hx] using hj
  have hs := Finset.card_eq_sum_card_image (periodicOrbit f) t
  rw [Finset.sum_const_nat (m := 3) (by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact hfiber x hx)] at hs
  have htcard : t.card = 60 := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
  have himage : (↑(t.image (periodicOrbit f)) : Set (Cycle X)) = periodicOrbit f '' S := by
    rw [Finset.coe_image]
    simp [t]
  change (periodicOrbit f '' S).ncard = 20
  rw [← himage, Set.ncard_coe_finset]
  omega
