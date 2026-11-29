import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1

/-!
# Half-order Fermat 2-part bound and unitary odd-part split for R1.H2.R1.H1.R3.H1.R1.H3

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3` separating the provable
half-order Fermat 2-part prime ceiling (`H1`) and unitary odd-part partition (`H2`)
from the remaining uniform bound (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Any prime `q` with `q ^ 2 ∣ n` (`n ≠ 0`) lies in `n.primeFactors` with `2 ≤ n.factorization q`. -/
theorem mem_primeFactors_and_two_le_of_sq_dvd {n q : ℕ} (hn0 : n ≠ 0)
    (hq : q.Prime) (hdvd : q ^ 2 ∣ n) :
    q ∈ n.primeFactors ∧ 2 ≤ n.factorization q := by
  have hqn : q ∣ n := dvd_trans ⟨q, by ring⟩ hdvd
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, ?_⟩
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) hn0).mpr hdvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same] at hle
  exact hle

/-- For an odd prime `z`, `2 * d ∣ z - 1` implies `2 * d + 1 ≤ z`. -/
theorem two_mul_add_one_le_of_dvd_sub {z d : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (h2d : 2 * d ∣ z - 1) : 2 * d + 1 ≤ z := by
  have hz3 : 3 ≤ z := by
    have := hz.two_le
    omega
  have hle := Nat.le_of_dvd (by omega) h2d
  omega

/-- For even `n ≠ 0`, the product over `n.primeFactors.erase 2` equals `n / 2 ^ padicValNat 2 n`. -/
theorem odd_part_eq_prod_erase_two {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n / 2 ^ padicValNat 2 n := by
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hprod := prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
    hfac2] at hprod
  have hdiv : (2 ^ padicValNat 2 n * ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x) /
      2 ^ padicValNat 2 n = ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x :=
    Nat.mul_div_cancel_left _ (by positivity)
  rw [hprod] at hdiv
  exact hdiv.symm

/-- Half-order Fermat divisibility, 2-adic valuation matching, and 2-part prime lower bound. -/
def H1 : Prop :=
  ∀ a z : ℕ, 1 ≤ a → z.Prime → z ≠ 2 →
    let d := orderOf (2 : ZMod z) / 2
    0 < d → Even (orderOf (2 : ZMod z)) → d ∣ a → Odd (a / d) →
    2 * d ∣ z - 1 ∧
    2 * d + 1 ≤ z ∧
    d.factorization 2 = a.factorization 2 ∧
    2 ^ (a.factorization 2 + 1) + 1 ≤ z

/-- Partition of `n.primeFactors.erase 2` into `S` and `P` and unitary odd-part equality. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := padicValNat 2 n
    1 ≤ a →
    2 ^ a + 1 ∣ n / 2 ^ a →
    Disjoint S P ∧
    S ∪ P = n.primeFactors.erase 2 ∧
    (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a ∧
    2 ^ a + 1 ≤ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p)

/-- Uniform bound on `padicValNat 2 n` carrying half-order 2-part bounds and the `S ∪ P` partition. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧
      d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
      2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
    Disjoint S P →
    S ∪ P = n.primeFactors.erase 2 →
    (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ≤ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) →
    padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA⟩ := h3
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 hcnt hodd hcross => ?_⟩
  obtain ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd⟩ := hseed
  obtain ⟨hzpr, hz2, _⟩ := (hS z).mp hzS
  obtain ⟨h2ddvd, h2dle, hv2, h2pow⟩ :=
    h1 (padicValNat 2 n) z ha1 hzpr hz2 hd0 hord_ev hda hqodd
  obtain ⟨hdisj, hunion, hpart, hle⟩ := h2 n hn S hS ha1 hodd
  exact hA n hn hnsq S hS hnot ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd⟩
    ha1 hcnt hodd hcross ⟨z, hzS, hzdvd, h2ddvd, h2dle, hv2, h2pow⟩
    hdisj hunion hpart hle

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2
