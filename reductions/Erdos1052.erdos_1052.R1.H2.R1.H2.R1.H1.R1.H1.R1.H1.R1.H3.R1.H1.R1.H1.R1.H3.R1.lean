import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3
-- Credit: @Nutcasey

/-!
# The source of the second Fermat factor

Write `Q` for the larger factor of `2^128+1`. If the binary seed fully
accounts for its exponent, the exponent congruence forces a high
valuation at `Q` for the binary exponent. Otherwise the ledger gives an
odd component whose shift is divisible by `Q`. Since `v₂(Q-1)=9`, the
exponent of this component cannot be divisible by 512.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1

private theorem not_q_donor {p e : ℕ} (he : 512 ∣ e) :
    ¬ 5704689200685129054721 ∣ p^e+1 := by
  let Q : ℕ := 5704689200685129054721
  let j := (Q-1)/512
  let : Fact (Nat.Prime Q) := ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F7_2⟩
  obtain ⟨k,rfl⟩ := he
  intro hd
  have hzero := (ZMod.natCast_eq_zero_iff (p^(512*k)+1) Q).mpr hd
  push_cast at hzero
  have neg : (p : ZMod Q)^(512*k) = -1 := by
    apply add_right_cancel (b := (1 : ZMod Q))
    simpa using hzero
  have vone : (1 : ZMod Q) ≠ -1 := by decide
  have exponent_nonzero : 512*k ≠ 0 := by
    intro hz
    exact vone (by simpa [hz] using neg)
  have base_nonzero : (p : ZMod Q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow exponent_nonzero] at neg
    exact (neg_ne_zero.mpr one_ne_zero) neg.symm
  have oddj : Odd j := by decide
  have expn : 512*k*j = (Q-1)*k := by
    calc
      512*k*j = (512*j)*k := by ring
      _ = (Q-1)*k := by rw [show 512*j=Q-1 by decide]
  have raised := congrArg (fun x : ZMod Q => x^j) neg
  change ((p : ZMod Q)^(512*k))^j = (-1 : ZMod Q)^j at raised
  rw [← pow_mul,expn,pow_mul,ZMod.pow_card_sub_one_eq_one base_nonzero,one_pow,
    oddj.neg_one_pow] at raised
  exact vone raised

def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 3676 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) = (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    59932673 ∈ S → (169093633 ∈ S ∨ 84546817 ∈ S) →
    32 ∣ n.factorization 59932673 →
    n.factorization 59932673 % 128 ≠ 64 →
    n.factorization 59932673 % 256 ≠ 128 →
    e = (1 + a.factorization P) + (1 + f.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    f = 1 + a.factorization Q → (P-1)/2-1 ≤ a.factorization Q → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 3676 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) = (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    59932673 ∈ S → (169093633 ∈ S ∨ 84546817 ∈ S) →
    32 ∣ n.factorization 59932673 →
    n.factorization 59932673 % 128 ≠ 64 →
    n.factorization 59932673 % 256 ≠ 128 →
    e = (1 + a.factorization P) + (1 + f.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    (∃ z ∈ T, ¬ 512 ∣ n.factorization z ∧ Q ∣ z^n.factorization z+1) → a ≤ A

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  classical
  intro ⟨A, bound_binary⟩ ⟨B,bound_odd⟩
  refine ⟨max A B, ?_⟩
  intro n S
  dsimp only
  intro hn hS hshape hrat h3 h5 h7 h19 hN h31 hsmall h223 h607 hprod hcardL hcardU
    hfloor hexSmall ha hP hEmod128 hQ hFmod128 hEq hFp hEmod256 hFmod256 hS599
    hS16 hD32 hD128 hD256 ledgerP ledgerQ
  let a := padicValNat 2 n
  let Q : ℕ := 5704689200685129054721
  let T := ((n.primeFactors.erase 2).erase 59649589127497217).erase Q
  have qprime : Q.Prime := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F7_2
  by_cases binary : n.factorization Q = 1+a.factorization Q
  · have lower : (59649589127497217-1)/2 ≤ n.factorization Q := by
      calc
        (59649589127497217-1)/2 = n.factorization Q % (59649589127497217-1) := hFp.symm
        _ ≤ n.factorization Q := Nat.mod_le _ _
    have exponent : (59649589127497217-1)/2-1 ≤ a.factorization Q := by
      apply Nat.sub_le_iff_le_add.mpr
      rw [binary] at lower
      simpa only [Nat.add_comm] using lower
    exact (bound_binary n S hn hS hshape hrat h3 h5 h7 h19 hN h31 hsmall h223 h607
      hprod hcardL hcardU hfloor hexSmall ha hP hEmod128 hQ hFmod128 hEq hFp
      hEmod256 hFmod256 hS599 hS16 hD32 hD128 hD256 ledgerP ledgerQ binary exponent).trans (le_max_left A B)
  · have donor : ∃ z ∈ T, 0 < (z^n.factorization z+1).factorization Q := by
      by_contra! none
      have zero : (∑ z ∈ T, (z^n.factorization z+1).factorization Q)=0 :=
        Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (none z hz)
      apply binary
      change n.factorization Q = (1+a.factorization Q) +
        (∑ z ∈ T, (z^n.factorization z+1).factorization Q) at ledgerQ
      simpa only [zero,add_zero] using ledgerQ
    obtain ⟨z,hz,zpos⟩ := donor
    have hnonzero : z^n.factorization z+1 ≠ 0 := Nat.succ_ne_zero _
    have power_divides : Q^1 ∣ z^n.factorization z+1 :=
      (qprime.pow_dvd_iff_le_factorization hnonzero).mpr zpos
    have div : Q ∣ z^n.factorization z+1 := by simpa only [pow_one] using power_divides
    have oddDonor : ¬ 512 ∣ n.factorization z := fun hd => not_q_donor hd div
    exact (bound_odd n S hn hS hshape hrat h3 h5 h7 h19 hN h31 hsmall h223 h607
      hprod hcardL hcardU hfloor hexSmall ha hP hEmod128 hQ hFmod128 hEq hFp
      hEmod256 hFmod256 hS599 hS16 hD32 hD128 hD256 ledgerP ledgerQ ⟨z,hz,oddDonor,div⟩).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
