import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3

/-! # Fermat-7 / Fermat-8 repeated-kernel forcing and `40961` dyadic seed cutoff for `R3.H3`

Splits `128 ∣ padicValNat 2 n` across two further Fermat levels and upgrades the high dyadic seed:
* `H1`: isolates the arithmetic Fermat-7 / Fermat-8 kernel-forcing lemma (`m % 256 = 128` forces
  `59649589127497217 ∈ N`, and `m % 512 = 256` forces `1238926361552897 ∈ N` when `5 ∈ P`).
* `H2` (`padicValNat 2 n % 256 = 128`): records `59649589127497217 ∈ S`, even exponent, and
  exponent-successor overlap `gcd` inside `S.erase 59649589127497217`.
* `H3` (`padicValNat 2 n % 512 = 256`): records `1238926361552897 ∈ S`, even exponent, and
  exponent-successor overlap `gcd` inside `S.erase 1238926361552897`.
* `H4` (`512 ∣ padicValNat 2 n`): upgrades any residue-two seed `z ∈ S` to `40961 ≤ z` and
  `2048 ∣ z - 1`, with `Even (n.factorization z)` and overlap `gcd` inside `S.erase z`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H3
-- Credit: @ALavault
-- uses note #293804
-- uses note #293807
-- uses note #293828

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)

-- uses note #293804
theorem source_exact {p x e : ℕ} (hp : p.Prime) (po : Odd p) (h : p ∣ x ^ e + 1) :
    (x ^ e + 1).factorization p =
      (x ^ (ordCompl[p] e) + 1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  let u := e.factorization p
  let b := ordCompl[p] e
  let y := x ^ b
  have eb : b * p ^ u = e := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self e p)
  have eq : y ^ (p ^ u) = x ^ e := by dsimp only [y]; rw [← pow_mul, eb]
  have h' : p ∣ y ^ (p ^ u) + 1 := eq ▸ h
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr h'
  push_cast at cast
  rw [ZMod.pow_card_pow] at cast
  have base : p ∣ y + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact cast)
  have notbase := fun (dv : p ∣ y) => hp.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr base)
  have H := padicValNat.pow_add_pow po base notbase (show Odd (p ^ u) from po.pow)
  simp only [one_pow, ← Nat.factorization_def _ hp, hp.factorization_pow, Finsupp.single_eq_same, eq] at H
  exact H

theorem source_charge {p x e : ℕ} (hp : p.Prime) (po : Odd p) (h : p ∣ x ^ e + 1) :
    1 + e.factorization p ≤ (x ^ e + 1).factorization p := by
  have exactVal := source_exact hp po h
  have hd : p ∣ x ^ (ordCompl[p] e) + 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have eb := Nat.ordProj_mul_ordCompl_eq_self e p
    have cast := (ZMod.natCast_eq_zero_iff _ _).mpr h
    conv at cast => lhs; rw [← eb, Nat.mul_comm (p ^ e.factorization p), pow_mul]
    push_cast at cast
    rw [ZMod.pow_card_pow] at cast
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact cast)
  have := hp.factorization_pos_of_dvd (by positivity : x ^ (ordCompl[p] e) + 1 ≠ 0) hd
  omega

-- uses note #293828
theorem repeated_target {n x p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x ∈ n.primeFactors) (hp : p.Prime) (gt : 2 < p)
    (dx : p ∣ x ^ (n.factorization x) + 1) (de : p ∣ n.factorization x) :
    p ≠ x ∧ p ^ 2 ∣ n ∧ 1 + (n.factorization x).factorization p ≤ n.factorization p := by
  have non := (Nat.prime_of_mem_primeFactors hx).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors hx)
  have p2 : p ≠ 2 := by omega
  have no2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) gt
  have bound := source_charge hp (hp.odd_of_ne_two p2) dx
  have hd := Finset.dvd_prod_of_mem (fun y : ℕ => 1 + y ^ (n.factorization y)) hx
  rw [prod_eq_two_mul hn, add_comm 1] at hd
  have le := (Nat.factorization_le_iff_dvd (by positivity) (mul_ne_zero (by norm_num) hn.2.ne')).mpr hd p
  rw [Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no2, zero_add] at le
  have paid := bound.trans le
  have ep := hp.factorization_pos_of_dvd non.ne' de
  have ne : p ≠ x := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self _ non.ne')).mpr dx)
  exact ⟨ne, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega), paid⟩

theorem exponent_overlap {n x : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) (hx : x ∈ S) :
    ((x ^ n.factorization x + 1).gcd (ordCompl[2] (n.factorization x))).primeFactors ⊆ S.erase x := by
  obtain ⟨xp, _, xdv⟩ := (hs x).mp hx
  have xe : 2 ≤ n.factorization x := (xp.pow_dvd_iff_le_factorization hn.2.ne').mp xdv
  have xn := Nat.mem_primeFactors.mpr ⟨xp, (dvd_pow_self x (by norm_num : 2 ≠ 0)).trans xdv, hn.2.ne'⟩
  have oddpart := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : n.factorization x ≠ 0))
  intro p hm
  have pp := Nat.prime_of_mem_primeFactors hm
  have dv := Nat.dvd_of_mem_primeFactors hm
  have d1 := dv.trans (Nat.gcd_dvd_left _ _)
  have d2 := dv.trans (Nat.gcd_dvd_right _ _)
  have oddp := oddpart.of_dvd_nat d2
  have gt : 2 < p := by have := pp.two_le; have := Nat.odd_iff.mp oddp; omega
  have de : p ∣ n.factorization x := d2.trans ((dvd_mul_left (ordCompl[2] (n.factorization x))
    (2 ^ (n.factorization x).factorization 2)).trans
    (Nat.ordProj_mul_ordCompl_eq_self (n.factorization x) 2).dvd)
  have H := repeated_target hn xn pp gt d1 de
  exact mem_erase.mpr ⟨H.1, (hs p).mpr ⟨pp, by omega, H.2.1⟩⟩

lemma primeNoSmallDivisor {z d : ℕ} (hz : z.Prime)
    (hd : 2 ≤ d) (hlt : d < z) (hdvd : d ∣ z) : False :=
  (ne_of_lt hlt) ((Nat.dvd_prime_two_le hz hd).mp hdvd)

theorem seedUpperDyadic512 {a z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (ha : 512 ∣ a) (hmod : z % 3 = 2) (hseed : z ∣ 2 ^ a + 1) :
    40961 ≤ z ∧ 2048 ∣ z - 1 := by
  have hdiv : 2048 ∣ z - 1 := by
    obtain ⟨m, rfl⟩ := ha
    exact seed_prime_dvd_sub_one (t := 9) hz hz2 (by norm_num) hseed
  refine ⟨?_, hdiv⟩
  by_contra! hsmall
  obtain ⟨j, hj⟩ := hdiv
  have hp := hz.two_le
  have hshape : z = 6144 * (j / 3) + 4097 := by omega
  generalize j / 3 = i at hshape
  have hi : i ≤ 5 := by omega
  subst z
  interval_cases i
  · exact primeNoSmallDivisor (d := 17) hz (by norm_num) (by norm_num) (by norm_num)
  · exact primeNoSmallDivisor (d := 7) hz (by norm_num) (by norm_num) (by norm_num)
  · exact primeNoSmallDivisor (d := 5) hz (by norm_num) (by norm_num) (by norm_num)
  · exact primeNoSmallDivisor (d := 13) hz (by norm_num) (by norm_num) (by norm_num)
  · exact primeNoSmallDivisor (d := 53) hz (by norm_num) (by norm_num) (by norm_num)
  · exact primeNoSmallDivisor (d := 37) hz (by norm_num) (by norm_num) (by norm_num)

lemma dyadicSplit128 {a : ℕ} (h128 : 128 ∣ a) :
    a % 256 = 128 ∨ a % 512 = 256 ∨ 512 ∣ a := by
  omega

lemma mod3_f7 : 59649589127497217 % 3 = 2 := by norm_num

lemma mod3_f8 : 1238926361552897 % 3 = 2 := by norm_num

def H1 : Prop :=
  ∀ m K K' : ℕ, ∀ N P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) →
    (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p →
    (∀ z ∈ N, 2100 ≤ z) → 5 ∈ P →
    (m % 256 = 128 → 59649589127497217 ∈ N) ∧
    (m % 512 = 256 → 1238926361552897 ∈ N)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → Even (n.factorization 59649589127497217) →
    ((59649589127497217 ^ n.factorization 59649589127497217 + 1).gcd
      (ordCompl[2] (n.factorization 59649589127497217))).primeFactors ⊆
      S.erase 59649589127497217 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 512 = 256 →
    1238926361552897 ∈ S → Even (n.factorization 1238926361552897) →
    ((1238926361552897 ^ n.factorization 1238926361552897 + 1).gcd
      (ordCompl[2] (n.factorization 1238926361552897))).primeFactors ⊆
      S.erase 1238926361552897 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → 512 ∣ padicValNat 2 n →
    (∃ z ∈ S, 40961 ≤ z ∧ 2048 ∣ z - 1 ∧ z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z) ∧
      ((z ^ n.factorization z + 1).gcd (ordCompl[2] (n.factorization z))).primeFactors ⊆ S.erase z) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H3 := by
  rintro h1 ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A2 (max A3 A4), ?_⟩
  intro n hn hns S hS hsize hupper h4n h3n h5n h7n h19n hres h16 h32 h31 hlow h223 h128 hseed_ex
  by_cases hzero : padicValNat 2 n = 0
  · rw [hzero]; exact Nat.zero_le _
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hzero)
  obtain ⟨hNS, hNb, K, K', P, hP, hK, _, E, hmem⟩ := core_setup hn hS hsize hupper h2n
  have hm5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by norm_num, h5n, big_notMem hNb (by norm_num)⟩
  obtain ⟨hf7, hf8⟩ := h1 (padicValNat 2 n) K K' S P hP hK E hNb hm5
  have hS_res := hres S Finset.Subset.rfl hNS hupper
  rcases dyadicSplit128 h128 with hc256 | hc512 | hd512
  · have hmS : 59649589127497217 ∈ S := hf7 hc256
    have hev : Even (n.factorization 59649589127497217) := hS_res.2 _ hmS mod3_f7
    have hov := exponent_overlap hn hS hmS
    exact (h2 n hn hns S hS hsize hupper h4n h3n h5n h7n h19n hres h16 h32 h31 hlow h223
      hc256 hmS hev hov).trans (le_max_left _ _)
  · have hmS : 1238926361552897 ∈ S := hf8 hc512
    have hev : Even (n.factorization 1238926361552897) := hS_res.2 _ hmS mod3_f8
    have hov := exponent_overlap hn hS hmS
    exact (h3 n hn hns S hS hsize hupper h4n h3n h5n h7n h19n hres h16 h32 h31 hlow h223
      hc512 hmS hev hov).trans ((le_max_left A3 A4).trans (le_max_right _ _))
  · obtain ⟨z, hzS, _, _, hmod, hseed⟩ := hseed_ex
    have hzfacts := (hS z).mp hzS
    obtain ⟨hz40961, hz2048⟩ := seedUpperDyadic512 hzfacts.1 hzfacts.2.1 hd512 hmod hseed
    have hev : Even (n.factorization z) := hS_res.2 z hzS hmod
    have hov := exponent_overlap hn hS hzS
    exact (h4 n hn hns S hS hsize hupper h4n h3n h5n h7n h19n hres h16 h32 h31 hlow h223
      hd512 ⟨z, hzS, hz40961, hz2048, hmod, hseed, hev, hov⟩).trans
      ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H3_R1
