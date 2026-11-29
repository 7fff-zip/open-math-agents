import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R1.H1 := by
  intro n p x hp hp3 hpn he
  haveI : Fact p.Prime := ⟨hp⟩
  have hd8 : 8 ∣ n.factorial := dvd_trans (by decide : 8 ∣ (4:ℕ).factorial) (Nat.factorial_dvd_factorial (by omega))
  have h8 := congrArg (· % 8) he
  change (n.factorial+p)%8 = x^2%8 at h8
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd8, zero_add, Nat.mod_mod, Nat.pow_mod x 2 8] at h8
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hr : p%8=1 := by
    have hz : x%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases x%8 <;> norm_num at h8 <;> omega
  have hevery (q : ℕ) (hq : q < p) : IsSquare (q : ZMod p) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases hsmall : q < 2
      · interval_cases q <;> simp
      by_cases hprime : q.Prime
      · haveI : Fact q.Prime := ⟨hprime⟩
        by_cases htwo : q=2
        · subst q; simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inl hr)
        · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=q) (by omega) htwo).mpr
          have hd := Nat.dvd_factorial hprime.pos (hq.le.trans hpn)
          have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
          have he' := congrArg (fun k : ℕ => (k : ZMod q)) he
          push_cast at he'
          exact ⟨(x : ZMod q), by simpa [hz,pow_two] using he'⟩
      · obtain ⟨u,v,hu,hv,h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ q)).mp hprime
        rw [← h,Nat.cast_mul]; exact (ih u hu (hu.trans hq)).mul (ih v hv (hv.trans hq))
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  exact hz (by simpa using hevery z.val z.val_lt)

