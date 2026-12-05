import OMAReductions.R_oeis_a251865_R1
import Mathlib

/-! Lifting of primitive roots: a primitive root modulo `p ^ 2` (`p` an odd prime) has
maximal order modulo every `p ^ j`, `j ≥ 2`. Uses `ZMod.orderOf_one_add_mul_prime` and
`ZMod.isCyclic_units_of_prime_pow` from Mathlib. -/

namespace OMA.A251865R1H1

theorem lift_root (p m j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hord : orderOf (m : ZMod (p ^ 2)) = p * (p - 1)) (hj : 2 ≤ j) :
    orderOf (m : ZMod (p ^ j)) = Monoid.exponent (ZMod (p ^ j))ˣ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  -- the exponent of the cyclic unit group
  have hexp : Monoid.exponent (ZMod (p ^ (n + 1)))ˣ = p ^ n * (p - 1) := by
    have := ZMod.isCyclic_units_of_prime_pow p hp hp2 (n + 1)
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
  rw [hexp]
  -- `m` is coprime to `p`
  have hcop2 : Nat.Coprime m (p ^ 2) := by
    have hne : orderOf (m : ZMod (p ^ 2)) ≠ 0 := by
      rw [hord]; exact Nat.mul_ne_zero hp.ne_zero hp1.ne'
    exact (ZMod.isUnit_iff_coprime m (p ^ 2)).mp (orderOf_ne_zero_iff.mp hne).isUnit
  have hcop : Nat.Coprime m p := (Nat.coprime_pow_right_iff (by norm_num) _ _).mp hcop2
  have hcopj : Nat.Coprime m (p ^ (n + 1)) := Nat.Coprime.pow_right _ hcop
  set o := orderOf (m : ZMod (p ^ (n + 1))) with ho
  -- upper bound: Euler
  have hup : o ∣ p ^ n * (p - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    have h := ZMod.pow_totient (ZMod.unitOfCoprime m hcopj)
    rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel] at h
    have h2 := congrArg (fun u : (ZMod (p ^ (n + 1)))ˣ => (u : ZMod (p ^ (n + 1)))) h
    simpa using h2
  -- `p * (p - 1)` divides the order, by reduction modulo `p ^ 2`
  have hlow1 : p * (p - 1) ∣ o := by
    have hd : p ^ 2 ∣ p ^ (n + 1) := pow_dvd_pow p (by omega)
    have := orderOf_map_dvd (ZMod.castHom hd (ZMod (p ^ 2))).toMonoidHom
      (m : ZMod (p ^ (n + 1)))
    simpa [hord] using this
  -- `m ^ (p - 1) = 1 + p * a` with `p ∤ a`
  have hic : IsCoprime (m : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd : (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 :=
    (Int.ModEq.pow_card_sub_one_eq_one hp hic).symm.dvd
  set a : ℤ := ((m : ℤ) ^ (p - 1) - 1) / p with ha
  have hma : (m : ℤ) ^ (p - 1) = 1 + p * a := by
    rw [ha, Int.mul_ediv_cancel' hdvd]; ring
  have hna : ¬ (p : ℤ) ∣ a := by
    intro hpa
    have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
      rw [hma]; push_cast
      obtain ⟨c, hc⟩ := hpa
      exact ⟨c, by rw [hc]; ring⟩
    have h3 : (m : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr h2
      push_cast at this
      exact sub_eq_zero.mp this
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [hord] at h4
    have h5 := Nat.le_of_dvd hp1 h4
    have := hp.two_le
    nlinarith
  -- the order of `m ^ (p - 1)` modulo `p ^ (n + 1)` is `p ^ n`
  have hpow : orderOf ((m : ZMod (p ^ (n + 1))) ^ (p - 1)) = p ^ n := by
    have hcast : ((m : ZMod (p ^ (n + 1))) ^ (p - 1)) = 1 + p * (a : ZMod (p ^ (n + 1))) := by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ (n + 1)))) hma
      push_cast at this
      exact this
    rw [hcast]
    exact ZMod.orderOf_one_add_mul_prime hp hp2 a hna n
  have hlow2 : p ^ n ∣ o := hpow ▸ orderOf_pow_dvd (p - 1)
  have hlow : p ^ n * (p - 1) ∣ o := by
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hlow2 (dvd_trans (dvd_mul_left _ _) hlow1)
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_self_sub_right hp.one_lt.le]
    simp
  exact Nat.dvd_antisymm hup hlow

end OMA.A251865R1H1

theorem OMA.solution : OMA.R_oeis_a251865_R1.H1 := by
  intro p m j hp hp2 hord hj
  exact OMA.A251865R1H1.lift_root p m j hp hp2 hord hj
