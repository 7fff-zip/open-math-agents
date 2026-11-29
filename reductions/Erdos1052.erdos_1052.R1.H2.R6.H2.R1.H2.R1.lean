import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

/-! A Wieferich component yields a square divisor at half the multiplicative order.
At half-order one the source lies in an explicit residue class. At larger
half-order its prime square also divides the unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R1

-- The lifting argument adapts the square-shift calculation by @cubejod.
/-- Raising to the odd prime q lifts minus one modulo q to minus one
modulo its square. The Wieferich congruence makes this power fix r^e. -/
private lemma lift_shift {q r e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ r ^ e + 1) (hw : r ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    (r : ZMod (q ^ 2)) ^ e = -1 := by
  let : Fact q.Prime := ⟨hq⟩
  let x := r ^ e
  have hx : q ∣ x + 1 := hd
  have hx' : ¬ q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hx)
  have hodd := hq.odd_of_ne_two hq2
  have hval := padicValNat.pow_add_pow (x := x) (y := 1) hodd hx hx' hodd
  rw [one_pow, padicValNat_self] at hval
  have hpos := one_le_padicValNat_of_dvd (by omega : x + 1 ≠ 0) hx
  have hsq : q ^ 2 ∣ x ^ q + 1 :=
    (padicValNat_dvd_iff_le (by omega : x ^ q + 1 ≠ 0)).mpr (by omega)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
  have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hw
  push_cast at hz hf
  have hfix : (x : ZMod (q ^ 2)) ^ (q - 1) = 1 := by
    dsimp [x]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul, hf, one_pow]
  have hstep : (x : ZMod (q ^ 2)) ^ q = x := calc
    _ = (x : ZMod (q ^ 2)) ^ ((q - 1) + 1) :=
      congrArg (fun k : ℕ => (x : ZMod (q ^ 2)) ^ k) (Nat.sub_add_cancel hq.one_le).symm
    _ = x := by rw [pow_succ (x : ZMod (q ^ 2)) (q - 1), hfix, one_mul]
  rw [hstep] at hz
  simpa [x] using eq_neg_iff_add_eq_zero.mpr hz

private lemma half_order {q r e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ r ^ e + 1) (hw : r ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    ∃ d : ℕ, 0 < d ∧ 2 * d ∣ q - 1 ∧ e % (2 * d) = d ∧ q ^ 2 ∣ r ^ d + 1 := by
  let x : ZMod (q ^ 2) := r
  let m := orderOf x
  let d := e % m
  have hw' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hw
  push_cast at hw'
  have hm : m ∣ q - 1 := orderOf_dvd_of_pow_eq_one hw'
  have hmpos := Nat.pos_of_dvd_of_pos hm (by have := hq.two_le; omega)
  have hdm : d < m := Nat.mod_lt _ hmpos
  have hneg : x ^ d = -1 := (pow_mod_orderOf x e).trans (lift_shift hq hq2 hd hw)
  have hdp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, pow_zero] at hneg
    have hz : ((2 : ℕ) : ZMod (q ^ 2)) = 0 := by push_cast; linear_combination hneg
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    nlinarith
  have hdiv : m ∣ 2 * d := orderOf_dvd_of_pow_eq_one (by
    change x ^ (2 * d) = 1
    rw [mul_comm, pow_mul, hneg]
    norm_num)
  have heq : 2 * d = m := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
  refine ⟨d, hdp, heq ▸ hm, heq ▸ rfl, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  exact eq_neg_iff_add_eq_zero.mp hneg

/-- At order two, the source prime itself lies in the class minus one
modulo twice the square of the receiving prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → ∀ r ∈ n.primeFactors,
      Odd (n.factorization r) → 2 * q ^ 2 ∣ r + 1 → padicValNat 2 n ≤ A

/-- At higher order, both primes occur repeatedly in n. The square divides
the shift already at half the order, an exponent at most (q - 1) / 2. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q r : ℕ, q.Prime → q ≠ 2 → r.Prime → q ^ 2 ∣ n → r ^ 2 ∣ n →
    ∀ d : ℕ, 1 < d → 2 * d ∣ q - 1 → n.factorization r % (2 * d) = d →
      q ^ 2 ∣ r ^ d + 1 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hcop q hq hq2 r hr hd hw
  have hshift : q ∣ r ^ n.factorization r + 1 := by simpa [add_comm] using hd
  obtain ⟨d, hdp, hperiod, hrem, hsmall⟩ := half_order hq hq2 hshift hw
  have hfull : q ^ 2 ∣ 1 + r ^ n.factorization r := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [lift_shift hq hq2 hshift hw]
    simp
  have hprod := hfull.trans
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hr)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have hcop2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn := (hcop2.pow_left 2).dvd_of_dvd_mul_left hprod
  have hrp := Nat.prime_of_mem_primeFactors hr
  by_cases hone : d = 1
  · subst d
    simp only [mul_one, pow_one] at hrem hsmall
    have hr2 : r ≠ 2 := by
      rintro rfl
      have h := Nat.le_of_dvd (by decide : 0 < 2 + 1) hsmall
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      nlinarith
    have heven : 2 ∣ r + 1 := by
      obtain ⟨k, hk⟩ := hrp.odd_of_ne_two hr2
      exact ⟨k + 1, by omega⟩
    exact (hA n hn hcop q hq hq2 hqn r hr (Nat.odd_iff.mpr hrem)
      ((hcop2.pow_left 2).symm.mul_dvd_of_dvd_of_dvd heven hsmall)).trans (le_max_left _ _)
  · have hdle := Nat.mod_le (n.factorization r) (2 * d)
    have hrn := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (show 2 ≤ n.factorization r by omega)
    exact (hB n hn hcop q r hq hq2 hrp hqn hrn d (by omega) hperiod hrem hsmall).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R1
