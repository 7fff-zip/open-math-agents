import OMAStatements.S_oeis_a275011


private lemma local_residue (q x : ℕ) (hq : q.Prime) (h3 : q % 4 = 3) (hq5 : 5 ≤ q) :
    ∃ r : ℕ, r.Coprime q ∧ ¬ IsSquare ((r : ZMod q) - (x : ZMod q)) := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hn : ¬ IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    simp [h3]
  have ht : (2 : ZMod q) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hthree : (3 : ZMod q) ≠ 0 := by
    change (↑(3 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn4 : ¬ IsSquare (-4 : ZMod q) := by
    rintro ⟨u, hu⟩
    apply hn
    refine ⟨u / 2, ?_⟩
    field_simp
    linear_combination hu
  let z : ZMod q := if (x : ZMod q) = 1 then (x : ZMod q) - 4 else (x : ZMod q) - 1
  have hz : z ≠ 0 := by
    dsimp [z]
    split_ifs with h
    · rw [h]
      have he : (1 : ZMod q) - 4 = -3 := by ring
      rw [he]
      exact neg_ne_zero.mpr hthree
    · exact sub_ne_zero.mpr h
  have hzs : ¬ IsSquare (z - (x : ZMod q)) := by
    dsimp [z]
    split_ifs with h
    · have he : ((x : ZMod q) - 4) - x = -4 := by ring
      rw [he]; exact hn4
    · have he : ((x : ZMod q) - 1) - x = -1 := by ring
      rw [he]; exact hn
  refine ⟨z.val, ?_, ?_⟩
  · apply (hq.coprime_iff_not_dvd).2 ?_ |>.symm
    have hv : 0 < z.val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hz)
    exact Nat.not_dvd_of_pos_of_lt hv (ZMod.val_lt z)
  · simpa only [ZMod.natCast_zmod_val] using hzs

private lemma moduli (L : List ℕ) : ∃ M r : ℕ, 0 < M ∧ r.Coprime M ∧
    ∀ x ∈ L, ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ ¬ IsSquare ((r : ZMod q) - (x : ZMod q)) := by
  induction L with
  | nil => exact ⟨1, 0, by decide, by decide, by simp⟩
  | cons x L ih =>
    obtain ⟨M, r, hM, hr, hL⟩ := ih
    obtain ⟨q, hqgt, hq, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (M + 5) (q := 4) (a := 3) (by decide) (by decide)
    have hq3 : q % 4 = 3 := by simpa [Nat.ModEq] using hqmod
    obtain ⟨s, hs, hns⟩ := local_residue q x hq hq3 (by omega)
    have hMq : M.Coprime q := ((hq.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hM (by omega))).symm
    let R := Nat.chineseRemainder hMq r s
    have hRm : (R : ℕ) ≡ r [MOD M] := R.property.1
    have hRq : (R : ℕ) ≡ s [MOD q] := R.property.2
    have hcM : (R : ℕ).Coprime M := by
      rw [Nat.coprime_iff_gcd_eq_one, hRm.gcd_eq]
      exact hr.gcd_eq_one
    have hcq : (R : ℕ).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, hRq.gcd_eq]
      exact hs.gcd_eq_one
    refine ⟨M * q, R, Nat.mul_pos hM hq.pos, hcM.mul_right hcq, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨q, hq, dvd_mul_left q M, ?_⟩
      have he : ((R : ℕ) : ZMod q) = (s : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 hRq
      rw [he]
      exact hns
    · obtain ⟨d, hd, hdM, hnot⟩ := hL y hy
      refine ⟨d, hd, dvd_trans hdM (dvd_mul_right M q), ?_⟩
      have he : ((R : ℕ) : ZMod d) = (r : ZMod d) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 (hRm.of_dvd hdM)
      rw [he]
      exact hnot

open OMA.S_oeis_a275011

private lemma exists_admissible (L : List ℕ) : ∃ p : ℕ, Admissible L p := by
  classical
  obtain ⟨M, r, hM, hr, hL⟩ := moduli L
  obtain ⟨p, hpgt, hp, hpr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (L.toFinset.sup id) (q := M) (a := r) (by omega) hr
  have hlarge : ∀ x ∈ L, x < p := by
    intro x hx
    have hx' : x ∈ L.toFinset := List.mem_toFinset.mpr hx
    have hxle : x ≤ L.toFinset.sup id := Finset.le_sup (f := id) hx'
    omega
  refine ⟨p, hp, hlarge, ?_⟩
  intro x hx hs
  obtain ⟨q, hq, hqM, hnot⟩ := hL x hx
  have he : (p : ZMod q) = (r : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hpr.of_dvd hqM)
  have hcast : IsSquare ((p : ZMod q) - (x : ZMod q)) := by
    have hcast' := hs.map (Nat.castRingHom (ZMod q))
    change IsSquare ((↑(p - x) : ZMod q)) at hcast'
    rw [Nat.cast_sub (le_of_lt (hlarge x hx))] at hcast'
    exact hcast'
  rw [he] at hcast
  exact hnot hcast

theorem OMA.solution : type_of% @OMA.S_oeis_a275011.main := by
  intro t ht n
  exact exists_admissible (terms t n)