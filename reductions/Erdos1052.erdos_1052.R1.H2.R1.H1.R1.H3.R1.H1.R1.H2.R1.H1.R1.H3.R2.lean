import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Partition the exponent-seven-divisible branch by the share of the ternary
valuation contributed by the binary component. For a binary contribution
of at least half, a bound on the nonsupplying components suffices by itself.

The support-counting lemmas and finite prime-count assembly below use the
argument of the accepted reduction in pull request 50291.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_two_mul_of_src fact2_eq fact_pos)

-- Use import Mathlib.NumberTheory.Multiplicity after the prescribed reduction import.
-- The parity and LTE argument specializes @bennybuoy's contribution lemma in
-- reductions/Erdos1052.erdos_1052.R4.H1.R3.H2.R1.lean to the binary prime.
lemma binary_supply_le {a : ℕ} (_ha : 0 < a)
    (hpos : 0 < (2 ^ a + 1).factorization 3) :
    Odd a ∧ (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
  have hd : 3 ∣ 2 ^ a + 1 := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hpos
    omega
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | h
    · have hr : 2 ^ (k + k) % 3 = 2 := by omega
      rw [pow_add, Nat.mul_mod] at hr
      have hk := Nat.mod_lt (2 ^ k) (by decide : 0 < 3)
      interval_cases 2 ^ k % 3 <;> contradiction
    · exact h
  refine ⟨haodd, ?_⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) haodd
  rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three]
  simpa only [one_pow, show (2 + 1 : ℕ) = 3 by decide, padicValNat_self] using h

/-- Odd multiples of exponents preserve divisibility of binary plus factors. -/
lemma ladder_dvd {i j : ℕ} (hi : 0 < i) (hj : Odd j) (hd : i ∣ j) :
    2 ^ i + 1 ∣ 2 ^ j + 1 := by
  have hm := Erdos1052H1H2H1R1.odd_div_mod hj hi hd
  simpa only [Nat.add_comm 1] using
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 2) hm)

/-- The previous binary layer has residue 8 modulo 9, including the initial layer. -/
lemma ladder_residue (k : ℕ) : ∃ m : ℕ, 2 ^ (3 ^ (k + 1)) = 9 * m + 8 := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨81 * m^3 + 216 * m^2 + 192 * m + 56, ?_⟩
    rw [show 3 ^ (k.succ + 1) = 3 ^ (k + 1) * 3 by rw [pow_succ], pow_mul, hm]
    ring

/-- Each new cubic layer gives a prime absent from the preceding layer.
The cube root of unity modulo this prime makes its residue class explicit. -/
lemma ladder_step (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 3 ∣ q - 1 ∧
      q ∣ 2 ^ (3 ^ (k + 2)) + 1 ∧ ¬ q ∣ 2 ^ (3 ^ (k + 1)) + 1 := by
  let T : ℕ := 2 ^ (3 ^ (k + 1))
  obtain ⟨m, hm⟩ := ladder_residue k
  change T = 9 * m + 8 at hm
  let D := 27 * m^2 + 45 * m + 19
  have hD : D ≠ 1 := by dsimp [D]; omega
  obtain ⟨q, hq, hqD⟩ := Nat.exists_prime_and_dvd hD
  have hq3 : q ≠ 3 := by
    rintro rfl
    dsimp [D] at hqD
    omega
  have hD3 : q ∣ 3 * D := dvd_mul_of_dvd_right hqD _
  have hcube_factor : T^3 + 1 = (3*D) * (T+1) := by
    rw [hm]; dsimp [D]; ring
  have hcube : q ∣ T^3+1 := by
    rw [hcube_factor]
    exact dvd_mul_of_dvd_left hD3 _
  have hprev : ¬ q ∣ T + 1 := by
    intro hd
    have hid : 3 * D = (T + 1) * (9 * m + 6) + 3 := by rw [hm]; dsimp [D]; ring
    rw [hid] at hD3
    have h3 : q ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (9 * m + 6))).mp hD3
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
  let _ : Fact q.Prime := ⟨hq⟩
  let x := -(T : ZMod q)
  have hZ : (T : ZMod q)^3 + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (T^3+1) q).mpr hcube
  have hroot : x^3 = 1 := by dsimp [x]; linear_combination -hZ
  have hnontriv : x ≠ 1 := by
    intro hx
    apply hprev
    apply (ZMod.natCast_eq_zero_iff (T+1) q).mp
    push_cast
    change -(T : ZMod q) = 1 at hx
    linear_combination -hx
  have horder : orderOf x = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hroot)).resolve_left
      (fun h => hnontriv (orderOf_eq_one_iff.mp h))
  have hx0 : x ≠ 0 := by intro hx; rw [hx] at hroot; norm_num at hroot
  have hclass : 3 ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hx0
  refine ⟨q, hq, hclass, ?_, hprev⟩
  rw [show 3 ^ (k + 2) = 3 ^ (k + 1) * 3 by rw [pow_succ], pow_mul]
  exact hcube

/-- An odd binary seed pays one distinct odd nonsupplier of 3 for each full
power of 3 in its exponent after the exceptional first layer. -/
lemma binary_ladder_avoiding {n a : ℕ} (hn : 0 < n) (ha : Odd a) (hseed : 2 ^ a + 1 ∣ 2 * n)
    (F : Finset ℕ) (avoid : ∀ q ∈ F, ∀ k : ℕ, ¬ q ∣ 2 ^ (3 ^ (k + 2)) + 1) :
    a.factorization 3 ≤
      ((((n.primeFactors.erase 2).erase 3).filter (fun q => ¬ 3 ∣ 1 + q ^ n.factorization q)) \ F).card + 1 := by
  classical
  let J := Finset.range (a.factorization 3 - 1)
  let U := (((n.primeFactors.erase 2).erase 3).filter (fun q => ¬ 3 ∣ 1 + q ^ n.factorization q)) \ F
  have witness : ∀ k ∈ J, ∃ q ∈ U, q ∣ 2 ^ (3 ^ (k + 2)) + 1 ∧ ¬ q ∣ 2 ^ (3 ^ (k + 1)) + 1 := by
    intro k hk
    obtain ⟨q, hq, hclass, hhi, hlo⟩ := ladder_step k
    have hq2 := hq.two_le
    have hmod : q % 3 = 1 := by omega
    have hn2 : q ≠ 2 := by omega
    have hn3 : q ≠ 3 := by omega
    have hklt : k < a.factorization 3 - 1 := Finset.mem_range.mp hk
    have hda : 3 ^ (k + 2) ∣ a :=
      (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr (by omega)
    have hdn : q ∣ n :=
      (hq.coprime_iff_not_dvd.mpr (fun h => hn2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).dvd_of_dvd_mul_left
        ((hhi.trans (ladder_dvd (by positivity) ha hda)).trans hseed)
    have hres : q ^ n.factorization q % 3 = 1 := by
      rw [Nat.pow_mod, hmod, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)]
    have hnever : ¬ 3 ∣ 1 + q ^ n.factorization q := by omega
    have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdn, hn.ne'⟩
    exact ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hn3, Finset.mem_erase.mpr ⟨hn2, hmem⟩⟩, hnever⟩,
      fun hqF => avoid q hqF k hhi⟩,
      hhi, hlo⟩
  choose! f hf hhi hlo using witness
  have separate {i j : ℕ} (hi : i ∈ J) (hj : j ∈ J) (hij : i < j) : f i ≠ f j := by
    intro he
    have hearly := hhi i hi
    rw [he] at hearly
    apply hlo j hj
    exact hearly.trans (ladder_dvd (by positivity) (show Odd ((3 : ℕ) ^ (j + 1)) from (by decide : Odd (3 : ℕ)).pow)
      (pow_dvd_pow 3 (by omega : i + 2 ≤ j + 1)))
  have card := Finset.card_le_card_of_injOn f (s := J) (t := U) (fun k hk => hf k hk) (by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | heq | hji
    · exact False.elim (separate hi hj hij he)
    · exact heq
    · exact False.elim (separate hj hi hji he.symm))
  change (Finset.range (a.factorization 3 - 1)).card ≤ U.card at card
  rw [Finset.card_range] at card
  change a.factorization 3 ≤ U.card + 1
  omega

-- The element 2^78 modulo 547 has order seven. Raising a signed
-- binary ladder value to the even exponent 78 would kill that element.
lemma binary_ladder_ne_547 (j : ℕ) : ¬ 547 ∣ 2 ^ (3 ^ j) + 1 := by
  intro hd
  have hmod : (2 : ZMod 547) ^ (3 ^ j) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ (3 ^ j) + 1) 547).mpr hd
  have hneg : (2 : ZMod 547) ^ (3 ^ j) = -1 := by
    linear_combination hmod
  have hcycle : ((2 : ZMod 547) ^ 78) ^ 7 = 1 := by decide +kernel
  have hne : (2 : ZMod 547) ^ 78 ≠ 1 := by decide +kernel
  have horder : orderOf ((2 : ZMod 547) ^ 78) = 7 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hcycle)).resolve_left
      (fun he => hne (orderOf_eq_one_iff.mp he))
  have hkill : ((2 : ZMod 547) ^ 78) ^ (3 ^ j) = 1 := by
    rw [← pow_mul, Nat.mul_comm 78 (3 ^ j), pow_mul, hneg] <;> norm_num
  have h7 : 7 ∣ 3 ^ j := by
    simpa only [horder] using orderOf_dvd_of_pow_eq_one hkill
  exact (by decide : ¬ (7 : ℕ) ∣ 3) ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7)

/-- The forced prime 547 uses another non-supplying slot outside the binary ladder. -/
lemma binary_ladder_547 {n a : ℕ} (hn : 0 < n) (ha : Odd a)
    (hseed : 2 ^ a + 1 ∣ 2 * n) (h547 : 547 ∣ n) :
    a.factorization 3 ≤
      (((n.primeFactors.erase 2).erase 3).filter (fun q => ¬ 3 ∣ 1 + q ^ n.factorization q)).card := by
  classical
  let U := ((n.primeFactors.erase 2).erase 3).filter (fun q => ¬ 3 ∣ 1 + q ^ n.factorization q)
  have avoid : ∀ q ∈ ({547} : Finset ℕ), ∀ k : ℕ, ¬ q ∣ 2 ^ (3 ^ (k + 2)) + 1 := by
    intro q hq k
    obtain rfl := Finset.mem_singleton.mp hq
    exact binary_ladder_ne_547 (k + 2)
  have cap := binary_ladder_avoiding hn ha hseed {547} avoid
  change a.factorization 3 ≤ (U \ {547}).card + 1 at cap
  have hpf : 547 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h547, hn.ne'⟩
  have hres : 547 ^ n.factorization 547 % 3 = 1 := by
    rw [Nat.pow_mod, show 547 % 3 = 1 by decide, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  have hU : 547 ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hpf⟩⟩, by omega⟩
  have heq : U \ {547} = U.erase 547 := by ext q; simp [and_comm]
  rw [heq, Finset.card_erase_add_one hU] at cap
  exact cap


lemma binary_supply_cap {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h547 : 547 ∣ n) :
    (2 ^ padicValNat 2 n + 1).factorization 3 ≤
      (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬ 3 ∣ 1 + q ^ n.factorization q)).card + 1 := by
  have mem2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have ha : 0 < padicValNat 2 n := by
    have hpos := fact_pos mem2
    rw [fact2_eq] at hpos
    omega
  have seed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n :=
    dvd_two_mul_of_src h mem2 (by
      simpa only [fact2_eq, Nat.add_comm 1] using dvd_refl (2 ^ padicValNat 2 n + 1))
  by_cases pos : 0 < (2 ^ padicValNat 2 n + 1).factorization 3
  · obtain ⟨odd, val⟩ := binary_supply_le ha pos
    have count := binary_ladder_547 h.2 odd seed h547
    omega
  · omega

theorem source_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)).card ≤ n.factorization 3 := by
  have dv : 3^(((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)).card ∣ 2*n := by
    rw [← prod_eq_two_mul h,← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun q hq ↦ (mem_filter.mp hq).2)).trans
      (Finset.prod_dvd_prod_of_subset (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)) n.primeFactors (fun q ↦ 1+q^n.factorization q)
        (fun q hq ↦ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hq).1)))
  exact (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp
    (((cop2 Nat.prime_three (by decide)).pow_left _).dvd_of_dvd_mul_left dv)

theorem support_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card+n.factorization 3+2 := by
  have part : (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)).card+(((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card=((n.primeFactors.erase 2).erase 3).card :=
    Finset.card_filter_add_card_filter_not ..
  have a := Finset.pred_card_le_card_erase (s:=n.primeFactors) (a:=2)
  have b := Finset.pred_card_le_card_erase (s:=n.primeFactors.erase 2) (a:=3)
  have cap := source_budget h
  omega


/-- When the binary component supplies at least half the ternary valuation,
bound the number of odd primes other than three that supply none of it. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.factorization 3 ≤ 2 * (2 ^ padicValNat 2 n + 1).factorization 3 →
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬ 3 ∣ 1 + q ^ n.factorization q)).card ≤ B

/-- Bound the binary exponent when the binary component supplies less than
half the ternary valuation. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    2 * (2 ^ padicValNat 2 n + 1).factorization 3 < n.factorization 3 →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨B, heavyBound⟩ ⟨L, lightBound⟩
  let W := 3 * B + 4
  have fin := (Set.finite_Iic W).biUnion fun k _ ↦
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, cap⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨max A L, ?_⟩
  intro n hn S hs size three excludes five seven nt nf shift forced follows omegaBound covering
  by_cases heavy : n.factorization 3 ≤ 2 * (2 ^ padicValNat 2 n + 1).factorization 3
  · have count := heavyBound n hn S hs size three excludes five seven nt nf shift forced follows omegaBound covering heavy
    have binary := binary_supply_cap hn forced
    have support := support_budget hn
    have bound : n.primeFactors.card ≤ W := by dsimp [W]; omega
    refine le_trans ?_ (le_max_left A L)
    apply cap
    exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr bound) ⟨hn, rfl⟩, rfl⟩
  · exact (lightBound n hn S hs size three excludes five seven nt nf shift forced follows omegaBound covering
      (Nat.lt_of_not_ge heavy)).trans (le_max_right A L)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R2

