import OMAStatements.S_oeis_a321482

open OMA.S_oeis_a321482

lemma kernel_bound (d t k : ℕ) (hd : Squarefree d) (hdpos : 0 < d) (ht : 0 < t)
    (hkn : d * t^2 < k) (hs : IsSquare (k * (d*t^2))) : d*(t+1)^2 ≤ k := by
  obtain ⟨w, hw⟩ := hs.exists_sq
  have htw : t ∣ w := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← hw]
    exact ⟨k*d, by ring⟩
  obtain ⟨u, rfl⟩ := htw
  have hku : k*d = u^2 := by nlinarith
  have hdu : d ∣ u := by
    apply (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [← hku]
    exact dvd_mul_left d k
  obtain ⟨v, rfl⟩ := hdu
  have hk : k = d*v^2 := by nlinarith
  rw [hk] at hkn ⊢
  have hsq : t^2 < v^2 := (Nat.mul_lt_mul_left hdpos).mp hkn
  have htv : t < v := by nlinarith
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) 2)
lemma witness_bounds (d t : ℕ) (hd : 2 ≤ d) (ht : 0 < t) :
    let n := d*t^2
    let x := t*(d*t+1)
    let y := (t+1)*(d*t+1)
    let z := d*t*(t+1)
    n < x ∧ x < y ∧ y < d*(t+1)^2 ∧ n < z ∧ z < d*(t+1)^2 ∧ x < z ∧ z < y := by
  dsimp
  have hdt : 2*t ≤ d*t := Nat.mul_le_mul_right t hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem OMA.solution : type_of% @OMA.S_oeis_a321482.main := by
  intro n hn
  classical
  obtain ⟨d,t,hd,ht,heq,hfree⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  have hn' : n = d*t^2 := by nlinarith [heq]
  have squareCase : d = 1 → 0 < a305677 n := by
    intro h
    have hs : IsSquare n := by simpa [hn', h] using IsSquare.sq t
    apply Finset.card_pos.mpr
    refine ⟨∅, ?_⟩
    simp [hs]
  by_cases hd1 : d = 1
  · exact squareCase hd1
  have hd2 : 2 ≤ d := by omega
  let x := t*(d*t+1)
  let y := (t+1)*(d*t+1)
  let z := d*t*(t+1)
  have hb := witness_bounds d t hd2 ht
  dsimp only at hb
  have hex : {k : ℕ | n < k ∧ IsSquare (k*n)}.Nonempty := by
    refine ⟨d*(t+1)^2, ?_, ?_⟩
    · rw [hn']; nlinarith [Nat.mul_le_mul_left d (show t^2 < (t+1)^2 by nlinarith)]
    · rw [hn']; apply (isSquare_iff_exists_sq _).mpr
      refine ⟨d*t*(t+1), ?_⟩
      ring
  have hmin := Nat.sInf_mem hex
  change n < a072905 n ∧ IsSquare (a072905 n*n) at hmin
  have hlo : d*(t+1)^2 ≤ a072905 n := by
    apply kernel_bound d t (a072905 n) hfree hd ht
    · simpa [hn'] using hmin.1
    · simpa [hn'] using hmin.2
  have hxy : x < y := hb.2.1
  have hxz : x < z := hb.2.2.2.2.2.1
  have hzy : z < y := hb.2.2.2.2.2.2
  apply Finset.card_pos.mpr
  refine ⟨{x,y,z}, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Ioo]
    dsimp [x,y,z] at *
    omega
  · have hxy' : x ≠ y := ne_of_lt hxy
    have hxz' : x ≠ z := ne_of_lt hxz
    have hyz' : y ≠ z := Ne.symm (ne_of_lt hzy)
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, hxy', hxz', hyz', or_self, not_false_eq_true, Finset.prod_singleton]
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨d*t^2*(t+1)*(d*t+1), ?_⟩
    dsimp [x,y,z]
    rw [hn']
    ring