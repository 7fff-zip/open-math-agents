import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R3
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

-- Credit: @MacChan1203

/-!
# Suppliers of the repeated prime in the second step of reduction 59833

Let a and e be the exponents of 2 and the unique repeated odd prime z in n.
Write P for the simple odd prime divisors and S for the p in P with z dividing
p + 1. The positive valuations v_z(p + 1) sum to e.

If one successor supplies at least two copies of z, then 2 ≤ |S| < e and each
contribution is at most e + 1 - |S|. Otherwise |S| = e ≥ 32. In the latter
case, when z is 2 modulo 3, each supplier is 3 modulo 4. The power of 2
in the product identity then gives a ≥ 2e + 6. Moreover the largest supplier
p has 4ze ≤ p + 1 and divides q + 1 for a nonsupplier q with 2p ≤ q + 1.

The product identity and simple-prime multiplicity facts are theorems of the
merged ancestor reductions. The two remaining hypotheses ask for uniform
upper bounds on a under the respective restrictions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23,37,41,53,61,71,79,83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let S := P.filter (fun p => z ∣ p+1)
    e % 32 = 0 → a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 →
    (¬ z ∣ 2^a+1) → (∀ r : ℕ, r.Prime → ¬ r*r ∣ 2^a+1) →
    (∀ p ∈ P, ¬ z^e ∣ p+1) → 32 ≤ e →
    (∑ p ∈ S, (p+1).factorization z) = e →
    (∀ p ∈ P, p % 4 = 3 → ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1) →
    2 ≤ S.card → S.card < e →
    (∀ p ∈ S, (p+1).factorization z + S.card ≤ e+1) →
    (∀ p ∈ S, Odd ((p+1).factorization 2 +
      if z % 3 = 2 then (p+1).factorization z else 0)) →
    (∃ p ∈ S, z^2 ∣ p+1) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23,37,41,53,61,71,79,83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    let a := padicValNat 2 n
    let e := n.factorization z
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let S := P.filter (fun p => z ∣ p+1)
    e % 32 = 0 → a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 →
    (¬ z ∣ 2^a+1) → (∀ r : ℕ, r.Prime → ¬ r*r ∣ 2^a+1) →
    (∀ p ∈ P, ¬ z^e ∣ p+1) → 32 ≤ e →
    (∑ p ∈ S, (p+1).factorization z) = e →
    (∀ p ∈ P, p % 4 = 3 → ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1) →
    S.card = e →
    (∀ p ∈ S, (p+1).factorization z = 1) →
    (z % 3 = 2 → ∀ p ∈ S, p % 4 = 3 ∧
      ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1) →
    (z % 3 = 2 → P.card + e + 1 ≤ a ∧ 2*e+6 ≤ a) →
    (z % 3 = 2 → ∃ p ∈ S, ∃ q ∈ P, q ∉ S ∧ p ∣ q+1 ∧
      (∀ r ∈ S, r ≤ p) ∧ 4*z*e ≤ p+1 ∧ 2*p ≤ q+1) → a ≤ A

theorem no_even_power {p x m : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hm : Even m) :
    ¬ p ∣ x^m+1 := by
  rintro he
  obtain ⟨k, rfl⟩ := hm
  have : Fact p.Prime := ⟨hp⟩
  have heq : ((x ^ (k+k)+1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr he
  push_cast at heq
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (x : ZMod p)^k) _ h3
  rw [sq, ← pow_add]
  linear_combination heq

theorem unique_parent {p z e a : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (bal : (2^a+1)*(1+z^e)*∏ r ∈ P, (r+1) = 2^(a+1)*z^e*∏r ∈ P,r)
    (hp : p ∈ P) (hmod : p % 4 = 3) (ha : Even a) (he : Even e)
    (uniq : ∀ q ∈ P, ∀ r ∈ P, p ∣ q+1 → p ∣ r+1 → q=r) :
    ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1 := by
  have hpp := (hP _ hp).1
  have d := Finset.dvd_prod_of_mem (fun r : ℕ => r) hp
  have dh := d.mul_left (2^(a+1)*z^e)
  rw [← bal] at dh
  rcases hpp.dvd_mul.mp dh with hu|hv
  · rcases hpp.dvd_mul.mp hu with h1|h2
    · exact (no_even_power hpp hmod ha h1).elim
    · exact (no_even_power hpp hmod he (by simpa only [Nat.add_comm 1] using h2)).elim
  · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hv
    refine ⟨q,⟨hq,hd,?_⟩,fun r hr => uniq _ hr.1 _ hq hr.2.1 hd⟩
    have hoc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm (hP _ hp).2)
    have h2q : 2 ∣ q+1 := by have := ((hP _ hq).1.eq_two_or_odd.resolve_left (hP _ hq).2); omega
    exact Nat.le_of_dvd (by omega) (hoc.mul_dvd_of_dvd_of_dvd h2q hd)

theorem total {P : Finset ℕ} {z a e : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hzP : z ∉ P) (he : 0 < e) (hseed : ¬ z ∣ 2^a+1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(a+1)*z^e*∏p ∈ P,p) :
    (∑ p ∈ P.filter (fun p => z ∣ p+1), (p+1).factorization z) = e := by
  classical
  have hzn : ¬ z ∣ 1+z^e := by
    intro h
    have := Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_pow_self z he.ne')).mp h)
    exact hz.ne_one this
  have hzt : ¬ z ∣ 2^(a+1) := fun hd => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd))
  have hzp : ¬ z ∣ ∏p ∈ P,p := by
    intro hd
    obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
    exact hzP (((Nat.prime_dvd_prime_iff_eq hz (hP p hp).1).mp hd).symm ▸ hp)
  have lef : (∏p ∈ P,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have rig : (∏p ∈ P,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have h := congrArg (fun t : ℕ => t.factorization z) E
  simp only [Nat.factorization_mul (by positivity : (2^a+1)*(1+z^e) ≠ 0) lef,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by positivity : 1+z^e ≠ 0),
    Nat.factorization_mul (mul_ne_zero (by positivity : (2:ℕ)^(a+1) ≠ 0) (pow_ne_zero e hz.ne_zero)) rig,
    Nat.factorization_mul (by positivity : (2:ℕ)^(a+1) ≠ 0) (pow_ne_zero e hz.ne_zero),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hseed,
    Nat.factorization_eq_zero_of_not_dvd hzn, Nat.factorization_eq_zero_of_not_dvd hzt,
    Nat.factorization_eq_zero_of_not_dvd hzp, Nat.factorization_pow_self hz, zero_add, add_zero] at h
  rw [Nat.factorization_prod_apply (by simp)] at h
  rw [← h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hd
  · rfl
  · exact (Nat.factorization_eq_zero_of_not_dvd hd).symm

theorem flat_count {P : Finset ℕ} {z e : ℕ} (hz : z.Prime)
    (ht : (∑ p ∈ P.filter (fun p => z ∣ p+1), (p+1).factorization z) = e)
    (hflat : ∀ p ∈ P, ¬ z^2 ∣ p+1) :
    (P.filter (fun p => z ∣ p+1)).card = e := by
  rw [← ht]
  calc
    (P.filter (fun p => z ∣ p+1)).card = ∑ _p ∈ P.filter (fun p => z ∣ p+1), 1 := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpm,hd⟩ := Finset.mem_filter.mp hp
      have hlo := hz.factorization_pos_of_dvd (by omega) hd
      have hup := mt (hz.pow_dvd_iff_le_factorization (by omega)).mpr (hflat p hpm)
      omega


theorem part_bound {S : Finset ℕ} {f : ℕ → ℕ} {p e : ℕ} (hp : p ∈ S)
    (hpos : ∀ r ∈ S, 0 < f r) (hsum : ∑ r ∈ S, f r = e) :
    f p + S.card ≤ e + 1 := by
  classical
  have hl : (S.erase p).card ≤ ∑ r ∈ S.erase p, f r := by
    calc
      (S.erase p).card = ∑ _r ∈ S.erase p, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun r hr => hpos r (Finset.mem_of_mem_erase hr))
  have hh := Finset.add_sum_erase S f hp
  rw [hsum] at hh
  have hc := Finset.card_erase_add_one hp
  omega

theorem residue_parity {m z : ℕ} (hm : m % 3 = 2) (hz : z.Prime) (hz2 : z ≠ 2)
    (hz3 : z % 3 = 1 ∨ z % 3 = 2) (htwo : 2 ∣ m) (hzd : z ∣ m)
    (hother : ∀ q ∈ m.primeFactors, q ≠ 2 → q ≠ z → q % 3 = 1) :
    Odd (m.factorization 2 + if z % 3 = 2 then m.factorization z else 0) := by
  have hm0 : m ≠ 0 := by omega
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,hm0⟩
  have hz' := Finset.mem_erase.mpr ⟨hz2, Nat.mem_primeFactors.mpr ⟨hz,hzd,hm0⟩⟩
  have hfac := Nat.prod_primeFactors_pow_factorization hm0
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ hz'] at hfac
  have castmod (x : ℕ) : (↑x : ZMod 3) = (↑(x%3) : ZMod 3) := by simp
  have hcast : (m : ZMod 3) = -1 := by rw [castmod m, hm]; decide
  have hrest : ∏ q ∈ (m.primeFactors.erase 2).erase z, ((q : ZMod 3) ^ m.factorization q) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨hqz,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq2,hq⟩ := Finset.mem_erase.mp hq
    rw [castmod q, hother q hq hq2 hqz]
    simp
  have HH := congrArg (fun a : ℕ => (a : ZMod 3)) hfac
  push_cast at HH
  rw [hcast,hrest,mul_one] at HH
  have ht : (2 : ZMod 3) = -1 := by decide
  rw [ht] at HH
  rcases hz3 with h1|h2
  · rw [castmod z,h1] at HH
    simp at HH
    simp [show z % 3 ≠ 2 by omega]
    by_contra! he
    rw [show (-1 : ZMod 3) ^ m.factorization 2 = 1 from (Nat.not_odd_iff_even.mp he).neg_one_pow] at HH
    exact (by decide : (-1 : ZMod 3) ≠ 1) HH
  · rw [castmod z,h2] at HH
    norm_num only [Nat.cast_ofNat] at HH
    rw [ht, ← pow_add] at HH
    simp [h2]
    by_contra! he
    rw [show (-1 : ZMod 3) ^ (m.factorization 2 + m.factorization z) = 1 from (Nat.not_odd_iff_even.mp he).neg_one_pow] at HH
    exact (by decide : (-1 : ZMod 3) ≠ 1) HH

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem supplier_parity {a z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hzlarge : 5 < z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2)
    {p : ℕ} (hp : p ∈ P) (hsup : z ∣ p+1) :
    Odd ((p+1).factorization 2 + if z % 3 = 2 then (p+1).factorization z else 0) := by
  obtain ⟨close, seed, uniqueP, free, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) hz) E
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by simp; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by simp; omega
  have hseed : 5 ∣ 2^a+1 := five_dvd_two_pow_add_one ha
  have h5 : 5 ∈ P := seed 5 (by decide) (by decide) h5z hseed
  have mod_one (q : ℕ) (hq : q ∈ P) (hq3 : q ≠ 3) (hq5 : q ≠ 5) : q % 3 = 1 := by
    have nod3 : ¬ 3 ∣ q := fun hd =>
      hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) (hP q hq).1).mp hd).symm
    have nod3s : ¬ 3 ∣ q+1 := fun hd =>
      hq5 (uniqueP 3 (by decide) (by decide) h3z q hq 5 h5 hd (by decide))
    omega
  have hzp : z ≤ p+1 := Nat.le_of_dvd (by omega) hsup
  have hzp6 : z ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hz
  have hpmod := mod_one p hp (by omega) (by omega)
  have hoddp := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hznot3 : ¬ 3 ∣ z := fun hd =>
    (show (3 : ℕ) ≠ z by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) hz).mp hd)
  apply residue_parity (by omega) hz (by omega) (by omega) (by obtain ⟨v,hv⟩ := hoddp; omega) hsup
  intro q hq hq2 hqz
  have hqP := close q (Nat.prime_of_mem_primeFactors hq) hq2 (by simpa using hqz) p hp (Nat.dvd_of_mem_primeFactors hq)
  apply mod_one q hqP
  · intro eq
    subst q
    have := Nat.dvd_of_mem_primeFactors hq
    omega
  · intro eq
    subst q
    exact free 5 (by decide) (by decide) h5z hseed p hp (Nat.dvd_of_mem_primeFactors hq)

theorem binary_cost_cap {P : Finset ℕ} {a z e : ℕ}
    (hz : z.Prime) (hz2 : z ≠ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+z^e)*∏ r ∈ P, (r+1) = 2^(a+1)*z^e*∏r ∈ P,r) :
    (∑ p ∈ P, (p+1).factorization 2) ≤ a := by
  have hze : ¬ 2 ∣ z ^ e := fun hd =>
    hz2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
  have hprod : ¬ 2 ∣ ∏ p ∈ P,p := by
    intro hd
    obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm
  have hl : (∏p ∈ P,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have hr : (∏p ∈ P,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have h := congrArg (fun t : ℕ => t.factorization 2) bal
  simp only [Nat.factorization_mul (by positivity : (2^a+1)*(1+z^e) ≠ 0) hl,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by positivity : 1+z^e ≠ 0),
    Nat.factorization_mul (mul_ne_zero (by positivity : (2:ℕ)^(a+1) ≠ 0) (pow_ne_zero e hz.ne_zero)) hr,
    Nat.factorization_mul (by positivity : (2:ℕ)^(a+1) ≠ 0) (pow_ne_zero e hz.ne_zero),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hze,
    Nat.factorization_eq_zero_of_not_dvd hprod, Nat.factorization_pow_self Nat.prime_two, add_zero] at h
  rw [Nat.factorization_prod_apply (by simp)] at h
  have hd : 2 ∣ 1+z^e := by omega
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+z^e ≠ 0) hd
  omega

theorem diffuse_card_budget {P S : Finset ℕ} {a : ℕ}
    (sub : S ⊆ P) (h3 : 3 ∈ P) (ns3 : 3 ∉ S)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (cost : ∀ p ∈ S, 2 ≤ (p+1).factorization 2)
    (cap : (∑ p ∈ P, (p+1).factorization 2) ≤ a) :
    P.card + S.card + 1 ≤ a := by
  classical
  let T := insert 3 S
  have hT : T ⊆ P := Finset.insert_subset h3 sub
  have bound (p : ℕ) (hp : p ∈ P) : 1 + (if p ∈ T then 1 else 0) ≤ (p+1).factorization 2 := by
    split_ifs with hm
    · rcases Finset.mem_insert.mp hm with rfl | hm
      · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (3+1:ℕ) ≠ 0)).mp (by decide)
      · exact cost p hm
    · have odd := (hP p hp).1.odd_of_ne_two (hP p hp).2
      have hd : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := odd; omega
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) hd
  have hh := Finset.sum_le_sum bound
  have heq : P.filter (fun p => p ∈ T) = T := Finset.filter_mem_eq_inter .. |>.trans (Finset.inter_eq_right.mpr hT)
  rw [Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, heq] at hh
  have hcard : T.card = S.card+1 := Finset.card_insert_of_notMem ns3
  change P.card + T.card ≤ ∑ x ∈ P, (x+1).factorization 2 at hh
  omega




theorem last_supplier {P S : Finset ℕ} {z : ℕ} (hz : 0 < z) (hS : S.Nonempty)
    (hsub : S ⊆ P) (h4 : ∀ p ∈ S, p % 4 = 3)
    (hsize : ∀ p ∈ S, 4*z ∣ p+1)
    (parents : ∀ p ∈ P, p % 4 = 3 → ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1) :
    ∃ p ∈ S, ∃ q ∈ P, q ∉ S ∧ p ∣ q+1 ∧
      (∀ r ∈ S, r ≤ p) ∧ 4*z*S.card ≤ p+1 ∧ 2*p ≤ q+1 := by
  classical
  let p := S.max' hS
  have hp : p ∈ S := S.max'_mem hS
  have hmax : ∀ r ∈ S, r ≤ p := fun r hr => S.le_max' r hr
  obtain ⟨q, ⟨hq, hd, hlarge⟩, _⟩ := parents p (hsub hp) (h4 p hp)
  have pone := h4 p hp
  have hnot : q ∉ S := by
    intro hh
    have := hmax q hh
    omega
  let c : ℕ := 4*z
  have hc : 0 < c := by dsimp [c]; omega
  let j := fun r : ℕ => (r+1)/c - 1
  have restore (r : ℕ) (hr : r ∈ S) : (j r + 1)*c = r+1 := by
    obtain ⟨k,hk⟩ := hsize r hr
    change r+1 = c*k at hk
    have hkpos : 0 < k := by by_contra! hn; simp [show k=0 by omega] at hk
    dsimp [j]
    rw [hk, Nat.mul_div_cancel_left k hc]
    rw [Nat.sub_add_cancel hkpos, Nat.mul_comm]
  have inj : Set.InjOn j (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := restore x hx
    have h2 := restore y hy
    rw [hxy] at h1
    omega
  have contained : S.image j ⊆ Finset.range ((p+1)/c) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    have hv := hmax r hr
    have hd := Nat.div_le_div_right (show r+1 ≤ p+1 by omega) (c := c)
    have hpdiv : 0 < (r+1)/c := by
      obtain ⟨k,hk⟩ := hsize r hr
      change r+1 = c*k at hk
      rw [hk, Nat.mul_div_cancel_left k hc]
      by_contra! hn
      simp [show k=0 by omega] at hk
    dsimp [j]
    omega
  have card := Finset.card_le_card contained
  rw [Finset.card_image_of_injOn inj, Finset.card_range] at card
  have key := Nat.mul_le_mul_right c card
  have low : 4*z*S.card ≤ p+1 := by
    change c*S.card ≤ p+1
    rw [Nat.mul_comm]
    exact key.trans (Nat.div_mul_le_self _ _)
  exact ⟨p,hp,q,hq,hnot,hd,hmax,low,hlarge⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R3.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h z hz hzset hS he h20 h28 h4 hseed hsquare _ hfull hpair
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  have hzlo : 23 ≤ z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hzset; omega
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let S := P.filter (fun p => z ∣ p+1)
  let a := padicValNat 2 n
  let e := n.factorization z
  change (2^a+1)*(1+z^e)*∏p ∈ P,(p+1) = 2^(a+1)*z^e*∏p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change e % 32 = 0 at he
  change a % 4 = 2 at h4
  have hepos : 0 < e := hz.factorization_pos_of_dvd h.2.ne' hzn
  have he32 : 32 ≤ e := by omega
  have hzP : z ∉ P := fun hh => (Finset.mem_filter.mp hh).2 (Finset.mem_singleton_self z)
  have hsum := total hz hz2 hzP hepos hseed hP E
  have heven : Even e := Nat.even_iff.mpr (by omega)
  have haven : Even a := Nat.even_iff.mpr (by omega)
  obtain ⟨hclose,hbin,hun,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have owner : ∀ p ∈ P, p % 4 = 3 → ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1 := by
    intro p hp hm
    have hpz : p ∉ ({z} : Finset ℕ) := (Finset.mem_filter.mp hp).2
    exact unique_parent hP E hp hm haven heven (hun p (hP p hp).1 (hP p hp).2 hpz)
  have positive : ∀ p ∈ S, 0 < (p+1).factorization z := fun p hp =>
    hz.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
  have parity : ∀ p ∈ S, Odd ((p+1).factorization 2 +
      if z % 3 = 2 then (p+1).factorization z else 0) := by
    intro p hp
    obtain ⟨hpm, hd⟩ := Finset.mem_filter.mp hp
    exact supplier_parity hz (by omega) hP E h4 hpm hd
  by_cases hheavy : ∃ p ∈ S, z^2 ∣ p+1
  · obtain ⟨p,hp,hd⟩ := hheavy
    have hbnd : ∀ r ∈ S, (r+1).factorization z + S.card ≤ e+1 := fun r hr =>
      part_bound (f := fun t : ℕ => (t+1).factorization z) (p := r) hr positive hsum
    have h2 := (hz.pow_dvd_iff_le_factorization (by omega)).mp hd
    have hlt : S.card < e := by have := hbnd p hp; omega
    obtain ⟨x,hx,y,hy,hxy,dx,dy⟩ := hpair
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx,dx⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy,dy⟩
    have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨x,hxS,y,hyS,hxy⟩
    exact (hA n h z hz hzset hS he h20 h28 h4 hseed hsquare hfull he32 hsum owner
      hcard hlt hbnd parity ⟨p,hp,hd⟩).trans (le_max_left _ _)
  · have hflat : ∀ p ∈ P, ¬ z^2 ∣ p+1 := by
      intro p hp hd
      have hd' : z ∣ p+1 := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hd
      exact hheavy ⟨p,Finset.mem_filter.mpr ⟨hp,hd'⟩,hd⟩
    have ones : ∀ p ∈ S, (p+1).factorization z = 1 := by
      intro p hp
      have hpos := positive p hp
      have hup := mt (hz.pow_dvd_iff_le_factorization (by omega)).mpr (hflat p (Finset.mem_filter.mp hp).1)
      omega
    have layers : z % 3 = 2 → ∀ p ∈ S, p % 4 = 3 ∧
        ∃! q, q ∈ P ∧ p ∣ q+1 ∧ 2*p ≤ q+1 := by
      intro hz3 p hp
      have hr := parity p hp
      rw [if_pos hz3, ones p hp] at hr
      have hpp := hP p (Finset.mem_filter.mp hp).1
      have hodd := hpp.1.odd_of_ne_two hpp.2
      have dh : 2 ∣ p+1 := by obtain ⟨t,ht⟩ := hodd; omega
      have vt := Nat.prime_two.factorization_pos_of_dvd (by omega) dh
      have h2 : 2 ≤ (p+1).factorization 2 := by obtain ⟨t,ht⟩ := hr; omega
      have hfour : 4 ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2
      have hm : p % 4 = 3 := by omega
      exact ⟨hm,owner p (Finset.mem_filter.mp hp).1 hm⟩
    have cardeq : S.card = e := flat_count hz hsum hflat
    have lb : z % 3 = 2 → P.card + e + 1 ≤ a ∧ 2*e+6 ≤ a := by
      intro hz3
      have h5d : 5 ∣ 2^a+1 := five_dvd_two_pow_add_one h4
      have h5 : 5 ∈ P := hbin 5 (by decide) (by decide) (by simp; omega) h5d
      have h3 : 3 ∈ P := hclose 3 (by decide) (by decide) (by simp; omega) 5 h5 (by decide)
      have ns3 : 3 ∉ S := fun hs3 => by
        have := Nat.le_of_dvd (by decide : 0 < 3+1) (Finset.mem_filter.mp hs3).2
        omega
      have ns5 : 5 ∉ S := fun hs5 => by
        have := Nat.le_of_dvd (by decide : 0 < 5+1) (Finset.mem_filter.mp hs5).2
        omega
      have not3 : 3 ∉ insert 5 S := by simpa using ns3
      have sub : insert 3 (insert 5 S) ⊆ P :=
        Finset.insert_subset h3 (Finset.insert_subset h5 (Finset.filter_subset _ _))
      have sz := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem not3,Finset.card_insert_of_notMem ns5,cardeq] at sz
      have cost : ∀ p ∈ S, 2 ≤ (p+1).factorization 2 := by
        intro p hp
        have := (layers hz3 p hp).1
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
      have full := diffuse_card_budget (S := S) (Finset.filter_subset _ _) h3 ns3 hP cost
        (binary_cost_cap hz hz2 hP E)
      rw [cardeq] at full
      exact ⟨full,by omega⟩
    have gap : z % 3 = 2 → ∃ p ∈ S, ∃ q ∈ P, q ∉ S ∧ p ∣ q+1 ∧
        (∀ r ∈ S, r ≤ p) ∧ 4*z*e ≤ p+1 ∧ 2*p ≤ q+1 := by
      intro hmod
      have cop : Nat.Coprime 4 z := ((Nat.coprime_primes Nat.prime_two hz).mpr hz2.symm).pow_left 2
      have step : ∀ p ∈ S, 4*z ∣ p+1 := by
        intro p hp
        have hm := (layers hmod p hp).1
        exact cop.mul_dvd_of_dvd_of_dvd (by omega) (Finset.mem_filter.mp hp).2
      have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
      have last := last_supplier hz.pos nonempty (Finset.filter_subset _ _)
        (fun p hp => (layers hmod p hp).1) step owner
      simpa only [cardeq] using last
    exact (hB n h z hz hzset hS he h20 h28 h4 hseed hsquare hfull he32 hsum owner
      cardeq ones layers lb gap).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R3_H2_R1
