import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1

/-! The two estimates compare contributions to the unitary divisor product at 2
and at 354689. The odd prime divisors of the 354689 component each contribute one
factor of 2. The multiplicities at 113 and 1501720415371049 control how much
their own components can return to 354689. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R2.H2.R1.H2
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1 (big_prime)

/-- The binary component supplies exactly one copy of 354689 beyond those in its exponent. -/
theorem binary_source {a : ℕ} (ha : a % 8 = 4) (h17 : 17 ∣ a) :
    padicValNat 354689 (2 ^ a + 1) = 1 + padicValNat 354689 a := by
  let : Fact (Nat.Prime 354689) := ⟨by norm_num⟩
  have h68 : 68 ∣ a :=
    (show Nat.Coprime 4 17 by decide).mul_dvd_of_dvd_of_dvd (show 4 ∣ a by omega) h17
  obtain ⟨m, hm⟩ := h68
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have val : padicValNat 354689 (2 ^ 68 + 1) = 1 := by
    have nz : (2 : ℕ) ^ 68 + 1 ≠ 0 := by positivity
    have lower := (padicValNat_dvd_iff_le (p := 354689) (n := 1) nz).mp (by decide)
    have upper : ¬ 2 ≤ padicValNat 354689 (2 ^ 68 + 1) :=
      fun h => (by decide : ¬ (354689 : ℕ)^2 ∣ 2^68+1) ((padicValNat_dvd_iff_le nz).mpr h)
    omega
  have lift := padicValNat.pow_add_pow (p := 354689) (x := 2 ^ 68) (y := 1)
    (by decide) (by decide) (by decide) hmOdd
  rw [hm, pow_mul, padicValNat.mul (by decide : 68 ≠ 0) hmOdd.pos.ne',
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ (354689 : ℕ) ∣ 68), zero_add]
  simpa only [one_pow, val] using lift

/-- An odd prime divisor of the 354689 component is 1 modulo 8. -/
theorem prime_divisor_mod_eight {p e : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h4 : 4 ∣ e) (hd : p ∣ 354689 ^ e + 1) : p % 8 = 1 := by
  obtain ⟨m, rfl⟩ := h4
  let : Fact p.Prime := ⟨hp⟩
  let y := (354689 : ZMod p) ^ m
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  have hy : y ^ 4 = -1 := by
    dsimp [y]
    rw [← pow_mul, Nat.mul_comm]
    exact eq_neg_of_add_eq_zero_left hz
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have hy4 : y ^ 4 ≠ 1 := by
    intro h
    apply htwo
    linear_combination hy - h
  have hy8 : y ^ 8 = 1 := by
    rw [show 8 = 4*2 by decide, pow_mul, hy]
    norm_num
  have ord : orderOf y = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) hy4 hy8
  have ynz : y ≠ 0 := fun h => by simp [h] at hy8
  have div := ZMod.orderOf_dvd_card_sub_one ynz
  rw [ord] at div
  have := hp.two_le
  omega

private theorem weight_one {p : ℕ} (h : p % 8 = 1) (k : ℕ) :
    (1 + p ^ k).factorization 2 = 1 := by
  have hmod : (1 + p ^ k) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod, show p % 4 = 1 by omega]
    simp
  have nz : 1 + p ^ k ≠ 0 := by positivity
  have lo := (Nat.prime_two.pow_dvd_iff_le_factorization nz (k := 1)).mp (by
    simp only [pow_one]
    omega)
  have hi : ¬ 2 ≤ (1 + p ^ k).factorization 2 := by
    intro h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr h
    change 4 ∣ 1 + p ^ k at hd
    omega
  omega

private theorem sum_valuations {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (r : ℕ) :
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r) =
      (2 * n).factorization r := by
  rw [← prod_eq_two_mul hn, Nat.factorization_prod_apply (fun _ _ => by positivity)]

/-- The odd prime divisors of the 354689 component all occur in n, and each
contributes exactly one to the valuation at 2. Their number is at most 5e. -/
theorem component_support {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 354689 = e) (he8 : e % 8 = 4) :
    let T := (354689 ^ e + 1).primeFactors.erase 2
    T ⊆ n.primeFactors ∧
    (∀ p ∈ T, (1 + p ^ n.factorization p).factorization 2 = 1) ∧ T.card ≤ 5 * e := by
  classical
  let T := (354689 ^ e + 1).primeFactors.erase 2
  have hq : Nat.Prime 354689 := by norm_num
  have hqe : 354689 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨hq, (hq.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩
  have info {p : ℕ} (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ p ∣ 354689 ^ e + 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne, Nat.dvd_of_mem_primeFactors hmem⟩
  have res {p : ℕ} (hp : p ∈ T) : p % 8 = 1 :=
    prime_divisor_mod_eight (info hp).1 (info hp).2.1 (by omega : 4 ∣ e) (info hp).2.2
  refine ⟨?_, fun p hp => weight_one (res hp) _, ?_⟩
  · intro p hp
    obtain ⟨pr, pne, hd⟩ := info hp
    have src := dvd_two_mul_of_src hn hqe (show p ∣ 1 + 354689 ^ n.factorization 354689 by
      simpa only [he, Nat.add_comm 1] using hd)
    exact Nat.mem_primeFactors.mpr ⟨pr,
      ((Nat.coprime_primes pr Nat.prime_two).mpr pne).dvd_of_dvd_mul_left src, hn.2.ne'⟩
  · have large (p : ℕ) (hp : p ∈ T) : 16 ≤ p := by
      have h := res hp
      have pr := (info hp).1
      have hnine : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ pr)
      have := pr.two_le
      omega
    have size : 16 ^ T.card ≤ 354689 ^ e + 1 := calc
      16 ^ T.card = ∏ _p ∈ T, 16 := by simp
      _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' large
      _ ≤ 354689 ^ e + 1 := Nat.le_of_dvd (by positivity) <|
        (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset _ _)).trans
          (Nat.prod_primeFactors_dvd _)
    have power : 354689 ^ e + 1 ≤ 2 ^ (19 * e + 1) := by
      have hpow := Nat.pow_le_pow_left (by decide : 354689 ≤ 2^19) e
      rw [← pow_mul] at hpow
      rw [pow_succ]
      have : 0 < 2 ^ (19 * e) := by positivity
      omega
    have top := size.trans power
    change (2^4)^T.card ≤ 2^(19*e+1) at top
    rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at top
    change T.card ≤ 5 * e
    omega

private theorem valuation_of_power_add_one_le {r b d : ℕ} (hr : r.Prime) (hb : b ≤ r ^ d)
    (k : ℕ) : (1 + b ^ k).factorization r ≤ d * k + 1 := by
  have nz : 1 + b ^ k ≠ 0 := by positivity
  apply (Nat.pow_le_pow_iff_right hr.one_lt).mp
  calc
    r ^ (1 + b ^ k).factorization r ≤ 1 + b ^ k :=
      Nat.le_of_dvd (by positivity) ((hr.pow_dvd_iff_le_factorization nz).mpr le_rfl)
    _ ≤ 1 + r ^ (d * k) := by rw [pow_mul]; exact Nat.add_le_add_left (Nat.pow_le_pow_left hb k) _
    _ ≤ r ^ (d * k + 1) := by
      rw [pow_succ]
      have hpos : 0 < r ^ (d * k) := pow_pos hr.pos _
      have hdouble := Nat.mul_le_mul_left (r ^ (d * k)) hr.two_le
      omega

private theorem valuation_square_le {p x : ℕ} (pr : p.Prime) (hp : 4 ≤ p) (hx : 0 < x) :
    (padicValNat p x) ^ 2 ≤ x := by
  let : Fact p.Prime := ⟨pr⟩
  let t := padicValNat p x
  calc
    t ^ 2 ≤ (2 ^ t) ^ 2 :=
      Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2) |>.le) 2
    _ = 4 ^ t := by rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ p ^ t := Nat.pow_le_pow_left hp t
    _ ≤ x := Nat.le_of_dvd hx pow_padicValNat_dvd

/-- All components other than 2, 113 and 1501720415371049 account for the
multiplicity at 354689 up to three valuations of the exponents and a constant. -/
theorem remaining_sources {n a e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (he : n.factorization 354689 = e)
    (ha8 : a % 8 = 4) (h17 : 17 ∣ a)
    (hu : n.factorization 113 = 1 + padicValNat 113 e)
    (hv : n.factorization 1501720415371049 = 1 + padicValNat 1501720415371049 e) :
    let V := ∑ p ∈ n.primeFactors \ {2, 113, 1501720415371049},
      (1 + p ^ n.factorization p).factorization 354689
    e ≤ V + 7 + padicValNat 354689 a + padicValNat 113 e + 3 * padicValNat 1501720415371049 e := by
  classical
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 354689
  let E : Finset ℕ := {2, 113, 1501720415371049}
  have hq : Nat.Prime 354689 := by norm_num
  have mem_of_pos {p : ℕ} (pr : p.Prime) (pos : 1 ≤ n.factorization p) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr, (pr.dvd_iff_one_le_factorization hn.2.ne').mpr pos, hn.2.ne'⟩
  have sub : E ⊆ n.primeFactors := by
    intro p hp
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_of_pos Nat.prime_two (by rw [Nat.factorization_def n Nat.prime_two, ha]; omega)
    · exact mem_of_pos (by decide) (by omega)
    · exact mem_of_pos big_prime (by omega)
  have total : ∑ p ∈ n.primeFactors, f p = e := by
    rw [show (∑ p ∈ n.primeFactors, f p) = (2 * n).factorization 354689 from sum_valuations hn _,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (354689 : ℕ) ∣ 2), zero_add, he]
  have binary : f 2 = 1 + padicValNat 354689 a := by
    dsimp [f]
    rw [Nat.factorization_def n Nat.prime_two, ha, Nat.factorization_def _ hq,
      Nat.add_comm 1, binary_source ha8 h17]
  have small : f 113 ≤ 1 * n.factorization 113 + 1 :=
    valuation_of_power_add_one_le hq (by decide : 113 ≤ 354689 ^ 1) _
  have large : f 1501720415371049 ≤ 3 * n.factorization 1501720415371049 + 1 :=
    valuation_of_power_add_one_le hq (by decide : 1501720415371049 ≤ 354689 ^ 3) _
  have parts := Finset.sum_sdiff sub (f := f)
  have fixed : ∑ p ∈ E, f p = f 2 + (f 113 + f 1501720415371049) := by
    simp [E]
  rw [fixed, total] at parts
  change e ≤ (∑ p ∈ n.primeFactors \ E, f p) + 7 + _ + _ + _
  omega

private theorem outside_two_bound {n e M B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 354689 = e) (he8 : e % 8 = 4)
    (h : let T := (354689 ^ e + 1).primeFactors.erase 2
         (∑ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p).factorization 2) ≤ M * T.card + B) :
    padicValNat 2 n ≤ 5 * (M + 1) * e + B := by
  classical
  let T := (354689 ^ e + 1).primeFactors.erase 2
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  obtain ⟨sub, each, card⟩ := component_support hn he he8
  have within : ∑ p ∈ T, f p = T.card := by
    calc
      _ = ∑ _p ∈ T, 1 := Finset.sum_congr rfl (fun p hp => each p hp)
      _ = T.card := by simp
  have parts := Finset.sum_sdiff (show T ⊆ n.primeFactors from sub) (f := f)
  have total : (∑ p ∈ n.primeFactors, f p) = 1 + padicValNat 2 n := by
    rw [show (∑ p ∈ n.primeFactors, f p) = (2 * n).factorization 2 from sum_valuations hn _,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two]
  rw [within, total] at parts
  change (∑ p ∈ n.primeFactors \ T, f p) ≤ M * T.card + B at h
  have left : padicValNat 2 n ≤ (M + 1) * T.card + B := by
    rw [Nat.add_mul, one_mul]
    omega
  calc
    _ ≤ _ := left
    _ ≤ (M + 1) * (5 * e) + B := Nat.add_le_add_right (Nat.mul_le_mul_left _ card) _
    _ = _ := by ring

private theorem combine_bounds {a e V M B C : ℕ} (ha : 0 < a) (he : 0 < e)
    (first : a ≤ 5 * (M + 1) * e + B)
    (pieces : e ≤ V + 7 + padicValNat 354689 a + padicValNat 113 e +
      3 * padicValNat 1501720415371049 e)
    (small : 4 * (5 * (M + 1) + 1) * V ≤ a + e + C) :
    let J := 5 * (M + 1) + 1
    a ≤ C + 28 * J + (10 * J) ^ 2 + 4 * B := by
  let J := 5 * (M + 1) + 1
  let t := (a + e).sqrt
  have total : a + e ≤ J * e + B := by
    dsimp only [J]
    rw [Nat.add_mul, one_mul]
    omega
  have s : padicValNat 354689 a ≤ t := Nat.le_sqrt'.mpr <|
    (valuation_square_le (by norm_num : Nat.Prime 354689) (by decide) ha).trans (Nat.le_add_right a e)
  have u : padicValNat 113 e ≤ t := Nat.le_sqrt'.mpr <|
    (valuation_square_le (by decide : Nat.Prime 113) (by decide) he).trans (Nat.le_add_left e a)
  have v : padicValNat 1501720415371049 e ≤ t := Nat.le_sqrt'.mpr <|
    (valuation_square_le big_prime (by decide) he).trans (Nat.le_add_left e a)
  have eBound : e ≤ V + 7 + 5 * t := by omega
  have comparison : a + e ≤ J * V + 7 * J + 5 * J * t + B := calc
    _ ≤ J * e + B := total
    _ ≤ J * (V + 7 + 5 * t) + B := Nat.add_le_add_right (Nat.mul_le_mul_left J eBound) B
    _ = _ := by ring
  have square : t ^ 2 ≤ a + e := Nat.sqrt_le' _
  have cross := two_mul_le_add_sq (10 * J) t
  change 4 * J * V ≤ a + e + C at small
  change a ≤ C + 28 * J + (10 * J) ^ 2 + 4 * B
  linarith only [comparison, small, square, cross, Nat.zero_le a, Nat.zero_le e]

/-- The two-adic contributions from outside the odd prime divisors of
354689^e + 1 grow at most linearly in the number of those divisors. -/
def H1 : Prop :=
  ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    let a := padicValNat 2 n
    let e := n.factorization 354689
    a % 8 = 4 → 17 ∣ a → e % 8 = 4 → 678777627747714148 ∣ e →
    n.factorization 113 = 1 + padicValNat 113 e →
    n.factorization 1501720415371049 = 1 + padicValNat 1501720415371049 e →
    let T := (354689 ^ e + 1).primeFactors.erase 2
    (∑ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p).factorization 2) ≤ M * T.card + B

/-- The contribution to 354689 from primes other than 2, 113 and
1501720415371049 is sublinear in the combined exponents a + e. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    let a := padicValNat 2 n
    let e := n.factorization 354689
    a % 8 = 4 → 17 ∣ a → e % 8 = 4 → 678777627747714148 ∣ e →
    n.factorization 113 = 1 + padicValNat 113 e →
    n.factorization 1501720415371049 = 1 + padicValNat 1501720415371049 e →
    k * (∑ p ∈ n.primeFactors \ {2, 113, 1501720415371049},
      (1 + p ^ n.factorization p).factorization 354689) ≤ a + e + C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  rintro ⟨M, B, boundTwo⟩ boundOdd
  let J := 5 * (M + 1) + 1
  obtain ⟨C, residual⟩ := boundOdd (4 * J)
  refine ⟨C + 28 * J + (10 * J) ^ 2 + 4 * B, ?_⟩
  intro n hn _S _hS _hcard _hprod h3 _heven hlower _hsimple _hparity _hseed _hcount _hsources
    ha8 _h17mem h17 _hsquare _hlayers _hprimes he8 _huMem _hvMem hu hv hdiv
  let a := padicValNat 2 n
  let e := n.factorization 354689
  let V := ∑ p ∈ n.primeFactors \ {2, 113, 1501720415371049},
    (1 + p ^ n.factorization p).factorization 354689
  have outside := boundTwo n hn h3 ha8 h17 he8 hdiv hu hv
  have first := outside_two_bound hn rfl he8 outside
  have pieces := remaining_sources hn (a := a) (e := e) rfl rfl ha8 h17 hu hv
  have small : 4 * J * V ≤ a + e + C := residual n hn h3 ha8 h17 he8 hdiv hu hv
  have apos : 0 < a := lt_of_lt_of_le (by decide : 0 < 125) hlower
  have epos : 0 < e := by
    change e % 8 = 4 at he8
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at he8)
  exact combine_bounds apos epos first pieces small

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1
