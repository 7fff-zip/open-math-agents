import OMAStatements.S_mo_508509
import Mathlib

namespace OMA.P_mo_508509

theorem dvd_of_pow_eq_one {p a k : ℕ} (ha : 0 < a) (h : (a : ZMod (p ^ 2)) ^ k = 1) :
    p ^ 2 ∣ a ^ k - 1 := by
  have h' : ((a ^ k : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by
    push_cast
    exact h
  rw [ZMod.natCast_eq_natCast_iff] at h'
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow k a ha)).1 h'.symm

theorem not_dvd_small {p a : ℕ} (hp : p.Prime) (h1 : 1 < a) (h2 : a < p - 1) :
    ∀ k, 0 < k → k ≤ 4 → ¬ p ^ 2 ∣ a ^ k - 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hbp : b + 3 < p := by omega
  have hc1 : Nat.Coprime (p ^ 2) (b + 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc3 : Nat.Coprime (p ^ 2) (b + 3) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hsq : (b + 4) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hp1 : p ^ 2 ≠ 1 := by
    intro h
    have : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
    omega
  intro k hk0 hk4 hd
  interval_cases k
  · rw [pow_one, show b + 2 - 1 = b + 1 by omega] at hd
    have := Nat.le_of_dvd (by omega) hd
    nlinarith
  · have e : (b + 2) ^ 2 - 1 = (b + 1) * (b + 3) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [e] at hd
    exact hp1 (Nat.Coprime.eq_one_of_dvd (hc1.mul_right hc3) hd)
  · have e : (b + 2) ^ 3 - 1 = (b + 1) * ((b + 2) ^ 2 + (b + 2) + 1) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [e, hc1.dvd_mul_left] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  · have e : (b + 2) ^ 4 - 1 = ((b + 1) * (b + 3)) * ((b + 2) ^ 2 + 1) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [e, (hc1.mul_right hc3).dvd_mul_left] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith

theorem order_ge {p a : ℕ} (hp : p.Prime) (h1 : 1 < a) (h2 : a < p - 1) :
    5 ≤ orderOf (a : ZMod (p ^ 2)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero (p ^ 2) := ⟨by positivity⟩
  have hcop : Nat.Coprime a (p ^ 2) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hu : ((ZMod.unitOfCoprime a hcop : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = (a : ZMod (p ^ 2)) :=
    ZMod.coe_unitOfCoprime a hcop
  have hpos : 0 < orderOf (a : ZMod (p ^ 2)) := by
    rw [← hu, orderOf_units]
    exact orderOf_pos _
  by_contra hlt
  rw [not_le] at hlt
  exact not_dvd_small hp h1 h2 _ hpos (by omega)
    (dvd_of_pow_eq_one (by omega) (pow_orderOf_eq_one _))

end OMA.P_mo_508509

theorem OMA.solution : type_of% @OMA.S_mo_508509.main := by
  refine ⟨⟨11, 3, by norm_num, by norm_num, by norm_num, ?_⟩, fun p a hp h1 h2 =>
    OMA.P_mo_508509.order_ge hp h1 h2⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  show orderOf ((3 : ℕ) : ZMod 121) = 5
  exact orderOf_eq_prime (by decide) (by decide)
