import OMAStatements.S_mo_293337

/-!
# mo-293337: the truncated p-adic valuation on `ZMod (p ^ M)`

For `k ≤ M`, `p ^ k` divides `(y : ZMod (p^M)).val = y % p ^ M` iff it divides `y`, iff
`k ≤ emultiplicity p y` (`pow_dvd_iff_le_emultiplicity`). Hence the truncated valuation of the image of
`y` is `min M (emultiplicity p y)`; everything else follows by taking the lift `x.val`, the lift
`p ^ M` of `0`, and the lift `p ^ m * u.val` of `p ^ m * u`.
-/

-- Problem: MathOverflow 293337 (truncated p-adic valuation)
-- Credit: @SulkBash

open OMA.S_mo_293337

namespace MO293337

lemma dvd_val_iff {p M : ℕ} (hp : p.Prime) (y : ℤ) {k : ℕ} (hk : k ≤ M) :
    p ^ k ∣ ((y : ZMod (p ^ M))).val ↔ (p : ℤ) ^ k ∣ y := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (((y : ZMod (p ^ M))).val : ℤ) = y % ((p ^ M : ℕ) : ℤ) := ZMod.val_intCast y
  have hdvd : (p : ℤ) ^ k ∣ (p : ℤ) ^ M := pow_dvd_pow _ hk
  rw [← Int.natCast_dvd_natCast, hv]
  push_cast
  constructor
  · intro h
    have e : y = y % ((p : ℤ) ^ M) + (p : ℤ) ^ M * (y / (p : ℤ) ^ M) := by
      rw [Int.emod_def]; ring
    rw [e]
    exact dvd_add h (dvd_mul_of_dvd_left hdvd _)
  · intro h
    rw [Int.emod_def]
    exact dvd_sub h (dvd_mul_of_dvd_left hdvd _)

lemma tv_intCast {p M : ℕ} (hp : p.Prime) (y : ℤ) :
    ((truncatedPadicVal p M (y : ZMod (p ^ M))).val : ℕ∞) =
      min (M : ℕ∞) (emultiplicity (p : ℤ) y) := by
  show ((Nat.findGreatest (fun k => p ^ k ∣ ((y : ZMod (p ^ M))).val) M : ℕ) : ℕ∞) = _
  have hP : ∀ k, k ≤ M → (p ^ k ∣ ((y : ZMod (p ^ M))).val ↔
      (k : ℕ∞) ≤ emultiplicity (p : ℤ) y) := fun k hk =>
    (dvd_val_iff hp y hk).trans pow_dvd_iff_le_emultiplicity
  by_cases hM : (M : ℕ∞) ≤ emultiplicity (p : ℤ) y
  · rw [min_eq_left hM, show Nat.findGreatest (fun k => p ^ k ∣ ((y : ZMod (p ^ M))).val) M = M from
      Nat.findGreatest_eq ((hP M le_rfl).mpr hM)]
  · push Not at hM
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hM)
    rw [← hn] at hM hP ⊢
    have hnM : n < M := by exact_mod_cast hM
    rw [min_eq_right (le_of_lt hM)]
    have hfg : Nat.findGreatest (fun k => p ^ k ∣ ((y : ZMod (p ^ M))).val) M = n := by
      rw [Nat.findGreatest_eq_iff]
      refine ⟨hnM.le, fun _ => (hP n hnM.le).mpr le_rfl, fun k hk hkM hPk => ?_⟩
      have h1 := (hP k hkM).mp hPk
      have h2 : k ≤ n := by exact_mod_cast h1
      omega
    rw [hfg]

lemma lift_val {p M : ℕ} (hp : p.Prime) (x : ZMod (p ^ M)) : (((x.val : ℤ)) : ZMod (p ^ M)) = x := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma tv_eq {p M : ℕ} (hp : p.Prime) (x : ZMod (p ^ M)) :
    ((truncatedPadicVal p M x).val : ℕ∞) = min (M : ℕ∞) (emultiplicity (p : ℤ) (x.val : ℤ)) := by
  have h := tv_intCast (M := M) hp (x.val : ℤ)
  rw [lift_val hp] at h
  exact h

end MO293337

open MO293337 in
theorem OMA.solution : type_of% @OMA.S_mo_293337.main := by
  intro p M hp
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the value at zero
    show Nat.findGreatest (fun k => p ^ k ∣ (0 : ZMod (p ^ M)).val) M = M
    rw [ZMod.val_zero]
    exact Nat.findGreatest_eq (dvd_zero _)
  · -- fibres are the unit layers
    intro x m
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · subst hM0
      have hsub : Subsingleton (ZMod (p ^ 0)) := by
        rw [pow_zero]; infer_instance
      constructor
      · intro _
        exact ⟨1, Subsingleton.elim _ _⟩
      · intro _
        apply Fin.ext
        have h1 := m.is_lt
        have h2 := (truncatedPadicVal p 0 x).is_lt
        omega
    constructor
    · intro hx
      have hfg : Nat.findGreatest (fun k => p ^ k ∣ x.val) M = m.val := by
        rw [← hx]; rfl
      rw [Nat.findGreatest_eq_iff] at hfg
      obtain ⟨hmM, hPm, hgt⟩ := hfg
      have hPm' : p ^ m.val ∣ x.val := by
        rcases Nat.eq_zero_or_pos m.val with h0 | h0
        · rw [h0, pow_zero]; exact one_dvd _
        · exact hPm (by omega)
      rcases lt_or_eq_of_le hmM with hlt | heq
      · -- m < M: write x.val = p^m * w with p ∤ w
        obtain ⟨w, hw⟩ := hPm'
        have hpw : ¬ p ∣ w := by
          intro hd
          apply hgt (Nat.lt_succ_self _) (by omega)
          rw [hw, pow_succ]
          exact Nat.mul_dvd_mul_left _ hd
        have hcop : Nat.Coprime w (p ^ M) :=
          Nat.Coprime.pow_right M (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpw))
        refine ⟨ZMod.unitOfCoprime w hcop, ?_⟩
        rw [ZMod.coe_unitOfCoprime]
        conv_lhs => rw [← ZMod.natCast_zmod_val x, hw]
        push_cast
        rfl
      · -- m = M: x = 0
        have hdvd : p ^ M ∣ x.val := by
          have h' := hPm'
          rwa [heq] at h'
        have hlt : x.val < p ^ M := ZMod.val_lt x
        have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        refine ⟨1, ?_⟩
        rw [ZMod.val_eq_zero] at hval
        rw [hval, Units.val_one, mul_one, heq, ← Nat.cast_pow, ZMod.natCast_self]
    · rintro ⟨u, hu⟩
      apply Fin.ext
      have hcop := ZMod.val_coe_unit_coprime u
      set w := (u : ZMod (p ^ M)).val with hwdef
      have hpw : ¬ (p : ℤ) ∣ (w : ℤ) := by
        intro hd
        have hd' : p ∣ w := Int.natCast_dvd_natCast.mp hd
        have : p ∣ Nat.gcd w (p ^ M) :=
          Nat.dvd_gcd hd' (dvd_pow_self p (by omega))
        rw [hcop] at this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      have hx : x = (((p : ℤ) ^ m.val * (w : ℤ) : ℤ) : ZMod (p ^ M)) := by
        rw [hu]
        push_cast
        rw [hwdef, ZMod.natCast_zmod_val]
      have h := tv_intCast (M := M) hp ((p : ℤ) ^ m.val * (w : ℤ))
      rw [← hx, emultiplicity_mul hpZ, emultiplicity_pow_self_of_prime hpZ,
        emultiplicity_eq_zero.mpr hpw, add_zero, min_eq_right (by exact_mod_cast m.is_le)] at h
      exact_mod_cast h
  · -- values on integer lifts
    intro y
    exact tv_intCast hp y
  · -- the minimum over lifts
    intro x
    constructor
    · by_cases hM : (M : ℕ∞) ≤ emultiplicity (p : ℤ) (x.val : ℤ)
      · refine ⟨(p : ℤ) ^ M, ?_, ?_⟩
        · have hdvd : p ^ M ∣ x.val := by
            have := pow_dvd_iff_le_emultiplicity.mpr hM
            exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
          have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
          rw [ZMod.val_eq_zero] at hval
          rw [hval]
          push_cast
          rw [← Nat.cast_pow, ZMod.natCast_self]
        · rw [emultiplicity_pow_self_of_prime hpZ, tv_eq hp, min_eq_left hM]
      · push Not at hM
        refine ⟨(x.val : ℤ), lift_val hp x, ?_⟩
        rw [tv_eq hp, min_eq_right hM.le]
    · rintro v ⟨y, hy, rfl⟩
      rw [← hy, tv_intCast hp]
      exact min_le_right _ _
