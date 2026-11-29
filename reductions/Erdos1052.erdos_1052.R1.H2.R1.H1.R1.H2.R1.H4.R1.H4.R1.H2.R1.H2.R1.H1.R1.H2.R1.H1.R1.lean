import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Split the repeated-23 core by the surviving half-periods of its exponent. -/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- The modular Lucas verifier is adapted from the merged 65537 supplier reduction.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

private def powMod (m base : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun bit _ val => (if bit then base * (val * val) else val * val) % m)

private theorem powMod_cast (m base n : ℕ) :
    (powMod m base n : ZMod m) = (base : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [powMod, Nat.binaryRec_zero, ZMod.natCast_mod]
  | bit b n ih =>
    unfold powMod
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then base * (powMod m base n * powMod m base n)
      else powMod m base n * powMod m base n) % m : ℕ) : ZMod m) =
        (base : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modular_seed {q d : ℕ} (hq : 0 < q) (hc : powMod q 23 d = q - 1) :
    q ∣ 1 + 23 ^ d := by
  have hCast : (powMod q 23 d : ZMod q) = (((23 : ℕ) ^ d : ℕ) : ZMod q) := by
    simpa only [Nat.cast_pow] using powMod_cast q 23 d
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hCast
  change powMod q 23 d ≡ 23 ^ d [MOD q] at h
  rw [hc] at h
  apply Nat.modEq_zero_iff_dvd.mp
  have hq' : 1 + (q - 1) = q := by omega
  exact (h.symm.add_left 1).trans (by rw [hq']; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))

private theorem odd_multiple_seed {q e d : ℕ} (hq : 0 < q)
    (hc : powMod q 23 d = q - 1) (he : e % (2 * d) = d) : q ∣ 1 + 23 ^ e :=
  (modular_seed hq hc).trans (one_add_pow_dvd_of_odd_mul (z := 23) (e0 := d) he)

private theorem prime_seed : Nat.Prime 725041153 := by
  apply prime_of_cert _ 13 (List.replicate 14 2 ++ [3, 3, 3, 11, 149]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 149 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl | rfl <;> norm_num

private theorem residue4096_forbidden {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 23 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q) : e % 8192 ≠ 4096 := by
  intro he
  obtain ⟨hStep, _, _, _, _, hSquare, hSeed, _⟩ :=
    facts (m := a) (K := 23 ^ e) (K' := 1 + 23 ^ e) hP (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 23)) hE
  have hd : 725041153 ∣ 1 + 23 ^ e :=
    odd_multiple_seed (d := 4096) (by decide) (by decide +kernel) he
  have hRoot := hSeed 725041153 prime_seed (by decide) (by decide) hd
  have h211 := hStep 211 (by norm_num) (by decide) (by decide) 725041153 hRoot (by decide)
  have h53 := hStep 53 (by norm_num) (by decide) (by decide) 211 h211 (by decide)
  exact hSquare 3 (by norm_num) (by decide) (by decide) 53 h53 (by decide)

private theorem three_not_dvd_half {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 23 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2) (h103 : 103 ∈ P) : ¬ 3 ∣ a / 2 := by
  intro h3
  have ha6 : a % 12 = 6 := by omega
  have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6) ha6
  have h13 : 13 ∣ 2 ^ a + 1 := by
    rw [add_comm]
    exact (by decide : 13 ∣ 1 + 2 ^ (6 : ℕ)).trans hd
  obtain ⟨_, _, _, hUnique, _, _, _, _⟩ :=
    facts (m := a) (K := 23 ^ e) (K' := 1 + 23 ^ e) hP (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 23)) hE
  exact hUnique 13 (by norm_num) (by decide) (by decide) h13 103 h103 (by decide)

private theorem prime_12289 : Nat.Prime 12289 := by
  apply prime_of_cert _ 11 (List.replicate 12 2 ++ [3]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 3 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl <;> norm_num

private theorem prime_286721 : Nat.Prime 286721 := by
  apply prime_of_cert _ 11 (List.replicate 13 2 ++ [5, 7]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 5 ∨ q = 7 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl <;> norm_num

private theorem prime_86017 : Nat.Prime 86017 := by
  apply prime_of_cert _ 5 (List.replicate 12 2 ++ [3, 7]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 3 ∨ q = 7 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl <;> norm_num

private theorem prime_799444993 : Nat.Prime 799444993 := by
  apply prime_of_cert _ 5 (List.replicate 12 2 ++ [3, 17, 43, 89]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 43 ∨ q = 89 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_188417 : Nat.Prime 188417 := by
  apply prime_of_cert _ 3 (List.replicate 13 2 ++ [23]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 23 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl <;> norm_num

private theorem prime_350617601 : Nat.Prime 350617601 := by
  apply prime_of_cert _ 6 (List.replicate 17 2 ++ [5, 5, 107]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 5 ∨ q = 107 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl <;> norm_num

private theorem prime_10715137 : Nat.Prime 10715137 := by
  apply prime_of_cert _ 5 (List.replicate 15 2 ++ [3, 109]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 3 ∨ q = 109 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl <;> norm_num

private theorem prime_163841 : Nat.Prime 163841 := by
  apply prime_of_cert _ 3 (List.replicate 15 2 ++ [5]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 5 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl <;> norm_num

private theorem prime_114689 : Nat.Prime 114689 := by
  apply prime_of_cert _ 3 (List.replicate 14 2 ++ [7]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 7 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl <;> norm_num

private theorem prime_1376257 : Nat.Prime 1376257 := by
  apply prime_of_cert _ 5 (List.replicate 16 2 ++ [3, 7]) (by decide +kernel)
  intro q hq
  have hq' : q = 2 ∨ q = 3 ∨ q = 7 := by simpa [or_assoc] using hq
  rcases hq' with rfl | rfl | rfl <;> norm_num

private theorem extra_half_periods {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 23 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2) (h13 : 13 ∈ P) (h103 : 103 ∈ P) :
    e % 12288 ≠ 6144 ∧
    e % 20480 ≠ 10240 ∧
    e % 28672 ≠ 14336 ∧
    e % 69632 ≠ 34816 ∧
    e % 94208 ≠ 47104 ∧
    e % 102400 ≠ 51200 ∧
    e % 49152 ≠ 24576 ∧
    e % 81920 ≠ 40960 ∧
    e % 114688 ≠ 57344 ∧
    e % 98304 ≠ 49152 := by
  obtain ⟨hStep, _, hUnique, hBinary, _, hSquare, hSeed, _⟩ :=
    facts (m := a) (K := 23 ^ e) (K' := 1 + 23 ^ e) hP (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 23)) hE
  have h5 := five_dvd_two_pow_add_one ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hs : 12289 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 6144) (by decide) (by decide +kernel) he
    have hq := hSeed 12289 prime_12289 (by decide) (by decide) hs
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 12289 hq (by decide)
  · intro he
    have hs : 286721 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 10240) (by decide) (by decide +kernel) he
    have hq := hSeed 286721 prime_286721 (by decide) (by decide) hs
    exact hSquare 3 (by norm_num) (by decide) (by decide) 286721 hq (by decide)
  · intro he
    have hs : 86017 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 14336) (by decide) (by decide +kernel) he
    have hq := hSeed 86017 prime_86017 (by decide) (by decide) hs
    have h1049 := hStep 1049 (by norm_num) (by decide) (by decide) 86017 hq (by decide)
    exact hSquare 5 (by norm_num) (by decide) (by decide) 1049 h1049 (by decide)
  · intro he
    have hs : 799444993 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 34816) (by decide) (by decide +kernel) he
    have hq := hSeed 799444993 prime_799444993 (by decide) (by decide) hs
    have h37699 := hStep 37699 (by norm_num) (by decide) (by decide) 799444993 hq (by decide)
    exact hSquare 5 (by norm_num) (by decide) (by decide) 37699 h37699 (by decide)
  · intro he
    have hs : 188417 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 47104) (by decide) (by decide +kernel) he
    have hq := hSeed 188417 prime_188417 (by decide) (by decide) hs
    have h1013 := hStep 1013 (by norm_num) (by decide) (by decide) 188417 hq (by decide)
    exact hSquare 13 (by norm_num) (by decide) (by decide) 1013 h1013 (by decide)
  · intro he
    have hs : 350617601 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 51200) (by decide) (by decide +kernel) he
    have hq := hSeed 350617601 prime_350617601 (by decide) (by decide) hs
    have h19 := hStep 19 (by norm_num) (by decide) (by decide) 350617601 hq (by decide)
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 19 h19 (by decide)
  · intro he
    have hs : 10715137 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 24576) (by decide) (by decide +kernel) he
    have hq := hSeed 10715137 prime_10715137 (by decide) (by decide) hs
    exact (by decide : (10715137 : ℕ) ≠ 13)
      (hUnique 7 (by norm_num) (by decide) (by decide) 10715137 hq 13 h13 (by decide) (by decide))
  · intro he
    have hs : 163841 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 40960) (by decide) (by decide +kernel) he
    have hq := hSeed 163841 prime_163841 (by decide) (by decide) hs
    exact (by decide : (163841 : ℕ) ≠ 13)
      (hUnique 7 (by norm_num) (by decide) (by decide) 163841 hq 13 h13 (by decide) (by decide))
  · intro he
    have hs : 114689 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 57344) (by decide) (by decide +kernel) he
    have hq := hSeed 114689 prime_114689 (by decide) (by decide) hs
    exact hBinary 5 (by norm_num) (by decide) (by decide) h5 114689 hq (by decide)
  · intro he
    have hs : 1376257 ∣ 1 + 23 ^ e := odd_multiple_seed (d := 49152) (by decide) (by decide +kernel) he
    have hq := hSeed 1376257 prime_1376257 (by decide) (by decide) hs
    exact (by decide : (1376257 : ℕ) ≠ 103)
      (hUnique 13 (by norm_num) (by decide) (by decide) 1376257 hq 103 h103 (by decide) (by decide))

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 23) → n.factorization 23 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) →
    n.factorization 23 % 4096 ≠ 0 →
    n.factorization 23 % 12288 ≠ 6144 →
    n.factorization 23 % 20480 ≠ 10240 →
    n.factorization 23 % 28672 ≠ 14336 →
    n.factorization 23 % 69632 ≠ 34816 →
    n.factorization 23 % 94208 ≠ 47104 →
    n.factorization 23 % 102400 ≠ 51200 →
    (padicValNat 2 n / 2).minFac % 8 = 3 → (padicValNat 2 n / 2).minFac ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 23) → n.factorization 23 % 8192 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) →
    n.factorization 23 % 49152 ≠ 24576 →
    n.factorization 23 % 81920 ≠ 40960 →
    n.factorization 23 % 114688 ≠ 57344 →
    n.factorization 23 % 98304 ≠ 49152 →
    (padicValNat 2 n / 2).minFac % 8 = 3 → (padicValNat 2 n / 2).minFac ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro n hn hs he h20 h28 h4 hCore
  obtain ⟨h23, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h23P : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h23P (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at hE
  have h103 : 103 ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({23} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, hCore 103 (by decide), hn.2.ne'⟩⟩, by decide⟩
  have h13 : 13 ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({23} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, hCore 13 (by decide), hn.2.ne'⟩⟩, by decide⟩
  obtain ⟨h6144, h10240, h14336, h34816, h47104, h51200, h24576, h40960, h57344, h49152⟩ :=
    extra_half_periods (a := padicValNat 2 n) (e := n.factorization 23) hP hE h4 h13 h103
  have h3 := three_not_dvd_half (a := padicValNat 2 n) (e := n.factorization 23) hP hE h4 h103
  dsimp only
  rw [if_neg h3]
  intro hp
  by_cases h4096 : n.factorization 23 % 4096 = 0
  · have h8192 : n.factorization 23 % 8192 = 0 := by
      have hf := residue4096_forbidden (a := padicValNat 2 n) (e := n.factorization 23) hP hE
      omega
    exact (h₂ n hn hs h8192 h20 h28 h4 hCore h24576 h40960 h57344 h49152 hp).trans (le_max_right _ _)
  · exact (h₁ n hn hs he h20 h28 h4 hCore h4096 h6144 h10240 h14336 h34816 h47104 h51200 hp).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
