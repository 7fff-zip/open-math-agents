import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @AndreaCicca

/-!
# Case split on 16447 and 19423 in the 7933-supplied 257-branch

Starting from the 7933-positive packet of the 3967-positive branch (`z = 257`),
the weight product of the forced nine primes `{3, 5, 7, 19, 31, 223, 607, 3967, 7933}`
already exceeds `1.99985`, leaving a margin below `1 / 13946`. This prunes the
classified support below one million to at most 17 primes, proves unconditionally
via `master_gen` and a 14-prime weight table that either `16447 ∣ n` or `19423 ∣ n`,
rules out their simultaneous presence, and separates the `63463`-absent and
`63463`-present subcases together with finite cofactor exclusions.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen zleaf_bound fiber_bound
   two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-- Branch 1: `16447 ∣ n`, with `19423` and `63463` absent and `7933` supplied above one million. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → 7933∣n → 16447∣n →
  (¬19423∣n) → (¬63463∣n) → ¬(131071∣n ∧ 263167∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 →
    q∈([2,3,5,7,19,31,223,257,607,3967,7933,16447,131071,263167,524287,528391]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q∣n → q ∈ ({2,257,3,5,7,19,31,223,607,3967,7933,16447}:Finset ℕ) ∨ 91747 ≤ q) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 7933∣r+1) →
    padicValNat 2 n ≤ A

/-- Branch 2: `19423 ∣ n`, with `16447` and `63463` absent and `7933` supplied above one million. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → 7933∣n → 19423∣n →
  (¬16447∣n) → (¬63463∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 →
    q∈([2,3,5,7,19,31,223,257,607,3967,7933,19423,131071,155383,263167,524287,528391]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q∣n → q ∈ ({2,257,3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ) ∨ 49468 ≤ q) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 7933∣r+1) →
    padicValNat 2 n ≤ A

/-- Branch 3: `19423 ∣ n` and `63463 ∣ n`, with `63463` supplied above one million. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → 7933∣n → 19423∣n → 63463∣n →
  (¬16447∣n) → (¬131071∣n) → (¬155383∣n) →
  ¬(263167∣n ∧ 524287∣n) → ¬(263167∣n ∧ 528391∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 →
    q∈([2,3,5,7,19,31,223,257,607,3967,7933,19423,63463,263167,524287,528391]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q∣n → q ∈ ({2,257,3,5,7,19,31,223,607,3967,7933,19423,63463}:Finset ℕ) ∨ 224320 ≤ q) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 63463∣r+1) →
    padicValNat 2 n ≤ A

section Helpers

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors_list {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors_list hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

private def validCert (known : List ℕ) (c : ℕ × ℕ × List ℕ) : Bool :=
  decide (1 < c.1 ∧ c.2.2.prod = c.1 - 1 ∧ modPower c.2.1 (c.1 - 1) c.1 = 1 ∧
    c.2.2.all (fun d => decide (d ∈ known ∧ modPower c.2.1 ((c.1 - 1) / d) c.1 ≠ 1)) = true)

private def verifyCerts : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | known, c :: rest => validCert known c && verifyCerts (c.1 :: known) rest

private theorem validCert_prime {known : List ℕ} {c : ℕ × ℕ × List ℕ}
    (pr : ∀ p ∈ known, Nat.Prime p) (v : validCert known c = true) : c.1.Prime := by
  have h := of_decide_eq_true (show decide _ = true from v)
  have each := fun d hd => of_decide_eq_true (List.all_eq_true.mp h.2.2.2 d hd)
  exact prime_from_factors c.1 c.2.1 c.2.2 h.1 h.2.1
    (fun d hd => pr d (each d hd).1) h.2.2.1 (fun d hd => (each d hd).2)

private theorem verifyCerts_sound {known : List ℕ} {l : List (ℕ × ℕ × List ℕ)}
    (pr : ∀ p ∈ known, Nat.Prime p) (ok : verifyCerts known l = true) : ∀ c ∈ l, c.1.Prime := by
  induction l generalizing known with
  | nil => simp
  | cons c rest ih =>
    simp only [verifyCerts, Bool.and_eq_true] at ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact validCert_prime pr ok.1
    · refine ih (fun p hp => ?_) ok.2 x hrest
      rcases List.mem_cons.mp hp with rfl | hk
      · exact validCert_prime pr ok.1
      · exact pr p hk

private def baseSmallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 73, 83, 103, 137, 151]

private def largePrimeCerts : List (ℕ × ℕ × List ℕ) :=
  [(257, 3, [2, 2, 2, 2, 2, 2, 2, 2]),
   (661, 2, [2, 2, 3, 5, 11]),
   (953, 3, [2, 2, 2, 7, 17]),
   (1511, 11, [2, 5, 151]),
   (1693, 2, [2, 2, 3, 3, 47]),
   (1907, 2, [2, 953]),
   (2741, 2, [2, 2, 5, 137]),
   (3967, 6, [2, 3, 661]),
   (4111, 12, [2, 3, 5, 137]),
   (7933, 2, [2, 2, 3, 661]),
   (8191, 17, [2, 3, 3, 5, 7, 13]),
   (8221, 2, [2, 2, 3, 5, 137]),
   (8737, 5, [2, 2, 2, 2, 2, 3, 7, 13]),
   (16447, 3, [2, 3, 2741]),
   (19423, 3, [2, 3, 3, 13, 83]),
   (63463, 5, [2, 3, 7, 1511]),
   (131071, 3, [2, 3, 5, 17, 257]),
   (155383, 6, [2, 3, 19, 29, 47]),
   (253951, 3, [2, 3, 5, 5, 1693]),
   (262111, 13, [2, 3, 5, 8737]),
   (263167, 6, [2, 3, 23, 1907]),
   (524287, 3, [2, 3, 3, 3, 7, 19, 73]),
   (528391, 3, [2, 3, 3, 3, 5, 19, 103])]

private theorem baseSmallPrimes_prime : ∀ p ∈ baseSmallPrimes, Nat.Prime p := by
  intro p hp
  simp only [baseSmallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem largePrimeCerts_ok : verifyCerts baseSmallPrimes largePrimeCerts = true := by
  decide +kernel

private theorem cert_prime (p : ℕ) (h : p ∈ largePrimeCerts.map Prod.fst) : Nat.Prime p := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact verifyCerts_sound baseSmallPrimes_prime largePrimeCerts_ok c hc

private theorem core_257 (e c : ℕ) (cp : c.Prime) (cd : c ∣ 257 ^ e) : c ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp (cert_prime 257 (by decide))).mp (cp.dvd_of_dvd_pow cd))

private theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  have hz : z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := (hu z).mpr rfl
  refine ⟨dvd_trans (dvd_pow_self z (by decide : 2 ≠ 0)) hz.2.2, fun r hr r2 rz => ?_⟩
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hpos : 1 ≤ n.factorization r := hrp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
  have hlt : n.factorization r < 2 := by
    by_contra! hge
    exact rz ((hu r).mp ⟨hrp, r2, (hrp.pow_dvd_iff_le_factorization hn).mpr hge⟩)
  omega

private theorem prod_P_lt_two {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hzpos : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
  have hPpos : ∀ p ∈ P, (0 : ℚ) < (p : ℚ) := fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hprodpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos hPpos
  have hE : ((2 : ℚ) ^ a + 1) * (1 + (257 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      (2 : ℚ) ^ a * (257 : ℚ) ^ e * (2 * ∏ p ∈ P, (p : ℚ)) := by
    have hE' := congrArg (Nat.cast (R := ℚ)) E
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      Finset.prod_natCast, pow_succ'] at hE'
    linarith
  have hstrict : (2 : ℚ) ^ a * (257 : ℚ) ^ e < ((2 : ℚ) ^ a + 1) * (1 + (257 : ℚ) ^ e) := by
    nlinarith
  have hpos_prod1 : (0 : ℚ) < ∏ p ∈ P, ((p : ℚ) + 1) :=
    Finset.prod_pos (fun p hp => by linarith [hPpos p hp])
  have hnum_lt : (2 : ℚ) ^ a * (257 : ℚ) ^ e * ∏ p ∈ P, ((p : ℚ) + 1) <
      (2 : ℚ) ^ a * (257 : ℚ) ^ e * (2 * ∏ p ∈ P, (p : ℚ)) := by
    calc
      (2 : ℚ) ^ a * (257 : ℚ) ^ e * ∏ p ∈ P, ((p : ℚ) + 1)
          < ((2 : ℚ) ^ a + 1) * (1 + (257 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) :=
        mul_lt_mul_of_pos_right hstrict hpos_prod1
      _ = (2 : ℚ) ^ a * (257 : ℚ) ^ e * (2 * ∏ p ∈ P, (p : ℚ)) := hE
  have hprod_lt : ∏ p ∈ P, ((p : ℚ) + 1) < 2 * ∏ p ∈ P, (p : ℚ) :=
    lt_of_mul_lt_mul_left hnum_lt (by positivity)
  rw [Finset.prod_div_distrib]
  exact (div_lt_iff₀ hprodpos).mpr hprod_lt

private theorem prod_subset_lt_two {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hSP : S ⊆ P) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
  have h1 : ∀ p ∈ P, (1 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ) := fun p hp => by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    exact (one_le_div hp0).mpr (by linarith)
  have h0 : ∀ p ∈ S, (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ) := fun p hp =>
    le_trans (by norm_num) (h1 p (hSP hp))
  exact (Finset.prod_le_prod_of_subset_of_one_le hSP h0 (fun p hp _ => h1 p hp)).trans_lt
    (prod_P_lt_two hP E)

private theorem gap_outside {a e : ℕ} {P S : Finset ℕ} {R : ℚ} {M : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hSP : S ⊆ P) (hR : ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) = R)
    (hRpos : 0 < R) (hM : 2 ≤ R * (((M : ℚ) + 1) / (M : ℚ))) (hMpos : 1 ≤ M) :
    ∀ q ∈ P, q ∉ S → M + 1 ≤ q := by
  intro q hqP hqS
  by_contra! hlt
  have hsub : insert q S ⊆ P := Finset.insert_subset hqP hSP
  have hlt2 := prod_subset_lt_two hP E hsub
  rw [Finset.prod_insert hqS, hR] at hlt2
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (hP q hqP).1.pos
  have hM0 : (0 : ℚ) < M := by exact_mod_cast hMpos
  have hmono : ((M : ℚ) + 1) / (M : ℚ) ≤ ((q : ℚ) + 1) / (q : ℚ) := by
    rw [div_le_div_iff₀ hM0 hq0]
    have hqM : (q : ℚ) ≤ (M : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    nlinarith
  have hge : 2 ≤ (((q : ℚ) + 1) / (q : ℚ)) * R := by
    rw [mul_comm]
    exact hM.trans (mul_le_mul_of_nonneg_left hmono hRpos.le)
  linarith

private theorem prod_lb_kill_list {a e : ℕ} {P : Finset ℕ} (L : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hnd : L.Nodup) (hLP : ∀ p ∈ L, p ∈ P)
    (hge : 2 ≤ (L.map (fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ))).prod) : False := by
  have hSP : L.toFinset ⊆ P := fun x hx => hLP x (List.mem_toFinset.mp hx)
  have hlt := prod_subset_lt_two hP E hSP
  rw [List.prod_toFinset (fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ)) hnd] at hlt
  linarith

private theorem gap_outside_list {a e : ℕ} {P : Finset ℕ} (L : List ℕ) (R : ℚ) (M : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hnd : L.Nodup) (hLP : ∀ p ∈ L, p ∈ P)
    (hR : (L.map (fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ))).prod = R)
    (hRpos : 0 < R) (hM : 2 ≤ R * (((M : ℚ) + 1) / (M : ℚ))) (hMpos : 1 ≤ M) :
    ∀ q ∈ P, q ∉ L.toFinset → M + 1 ≤ q :=
  gap_outside hP E (fun x hx => hLP x (List.mem_toFinset.mp hx))
    (by rw [List.prod_toFinset _ hnd, hR]) hRpos hM hMpos

private theorem pruned_support {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hbase : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) ⊆ P)
    (hgap : ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) → 13947 ≤ q)
    (hsupp : ∀ q ∈ P, q ≤ 1000000 → q ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 4111, 7933,
      8191, 8221, 16381, 16447, 19423, 32887, 37633, 63463, 63487, 126943, 131071, 155383,
      253951, 262111, 263071, 263167, 507901, 524221, 524287, 528391, 602143] : List ℕ)) :
    ∀ q ∈ P, q ≤ 1000000 → q ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933,
      16447, 19423, 63463, 131071, 155383, 263167, 524287, 528391] : List ℕ) := by
  obtain ⟨hchild, _, huniq, _⟩ := facts hP (core_257 e) E
  have h31 : 31 ∈ P := hbase (by decide)
  have h3967 : 3967 ∈ P := hbase (by decide)
  have h7933 : 7933 ∈ P := hbase (by decide)
  have n4111 : 4111 ∉ P := fun h => by have := hgap 4111 h (by decide); omega
  have n8191 : 8191 ∉ P := fun h => by have := hgap 8191 h (by decide); omega
  have n8221 : 8221 ∉ P := fun h => by have := hgap 8221 h (by decide); omega
  have n16381 : 16381 ∉ P := fun h => n8191 (hchild 8191 (cert_prime 8191 (by decide)) (by decide) (by decide) 16381 h (by decide))
  have n32887 : 32887 ∉ P := fun h => n4111 (hchild 4111 (cert_prime 4111 (by decide)) (by decide) (by decide) 32887 h (by decide))
  have n37633 : 37633 ∉ P := fun h => by
    have := huniq 31 (by norm_num) (by decide) (by decide) 37633 h 3967 h3967 (by decide) (by decide)
    omega
  have n63487 : 63487 ∉ P := fun h => by
    have := huniq 31 (by norm_num) (by decide) (by decide) 63487 h 3967 h3967 (by decide) (by decide)
    omega
  have n126943 : 126943 ∉ P := fun h => by
    have := huniq 3967 (cert_prime 3967 (by decide)) (by decide) (by decide) 126943 h 7933 h7933 (by decide) (by decide)
    omega
  have n253951 : 253951 ∉ P := fun h => by
    have := huniq 31 (by norm_num) (by decide) (by decide) 253951 h 3967 h3967 (by decide) (by decide)
    omega
  have n262111 : 262111 ∉ P := fun h => n8191 (hchild 8191 (cert_prime 8191 (by decide)) (by decide) (by decide) 262111 h (by decide))
  have n263071 : 263071 ∉ P := fun h => n8221 (hchild 8221 (cert_prime 8221 (by decide)) (by decide) (by decide) 263071 h (by decide))
  have n507901 : 507901 ∉ P := fun h => n253951 (hchild 253951 (cert_prime 253951 (by decide)) (by decide) (by decide) 507901 h (by decide))
  have n524221 : 524221 ∉ P := fun h => n262111 (hchild 262111 (cert_prime 262111 (by decide)) (by decide) (by decide) 524221 h (by decide))
  have n602143 : 602143 ∉ P := fun h => by
    have := huniq 31 (by norm_num) (by decide) (by decide) 602143 h 3967 h3967 (by decide) (by decide)
    omega
  intro q hq hle
  have hmem := hsupp q hq hle
  have hchk : ([3, 5, 7, 19, 31, 223, 607, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 19423, 32887,
      37633, 63463, 63487, 126943, 131071, 155383, 253951, 262111, 263071, 263167, 507901, 524221,
      524287, 528391, 602143] : List ℕ).all (fun x => decide (
        x ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463, 131071, 155383, 263167, 524287, 528391] : List ℕ) ∨
        x ∈ ([4111, 8191, 8221, 16381, 32887, 37633, 63487, 126943, 253951, 262111, 263071, 507901, 524221, 602143] : List ℕ))) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hchk q hmem) with hkeep | hdrop
  · exact hkeep
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdrop
    rcases hdrop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact False.elim (n4111 hq)
      | exact False.elim (n8191 hq)
      | exact False.elim (n8221 hq)
      | exact False.elim (n16381 hq)
      | exact False.elim (n32887 hq)
      | exact False.elim (n37633 hq)
      | exact False.elim (n63487 hq)
      | exact False.elim (n126943 hq)
      | exact False.elim (n253951 hq)
      | exact False.elim (n262111 hq)
      | exact False.elim (n263071 hq)
      | exact False.elim (n507901 hq)
      | exact False.elim (n524221 hq)
      | exact False.elim (n602143 hq)

private theorem truncated_fiber {u d : ℕ} (hu : 0 < u) (hd : 3 ≤ 2 ^ d * u)
    (Q S : Finset ℕ) (β : ℕ → ℚ) (hprime : ∀ p ∈ Q, p.Prime)
    (hshape : ∀ p ∈ Q, ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * u)
    (hb : ∀ p ∈ Q, 0 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h1 : ∀ p ∈ S, 1 ≤ β p)
    (table : ∀ k : Fin (d + 1), 1 ≤ k.val → (2 ^ k.val * u - 1).Prime → 2 ^ k.val * u - 1 ∈ S) :
    ∏ p ∈ Q, β p ≤ (∏ p ∈ S, β p) * ((2 ^ d * u : ℕ) : ℚ) / (((2 ^ d * u : ℕ) : ℚ) - 2) := by
  classical
  let X := Q.filter (fun p => p < 2 ^ d * u)
  let Y := Q.filter (fun p => ¬ p < 2 ^ d * u)
  have hx : X ⊆ S := by
    intro q hq
    obtain ⟨hqQ, hl⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk, qe⟩ := hshape q hqQ
    have hle : k ≤ d := by
      by_contra! bad
      have hp : 2 ^ d < (2 : ℕ) ^ k := Nat.pow_lt_pow_right (by decide) bad
      have := Nat.mul_lt_mul_of_pos_right hp hu
      omega
    have eq : 2 ^ k * u - 1 = q := by omega
    simpa only [eq] using table ⟨k, by omega⟩ hk (eq.symm ▸ hprime q hqQ)
  have small := Finset.prod_le_prod_of_subset_of_one_le (f := β) hx
    (fun p hp => (h1 p (hx hp)).trans' (by norm_num)) (fun p hp _ => h1 p hp)
  have big : ∏ p ∈ Y, β p ≤ ((2 ^ d * u : ℕ) : ℚ) / (((2 ^ d * u : ℕ) : ℚ) - 2) := by
    refine (Finset.prod_le_prod (g := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1))
      (fun p hp => (hb p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hb p (Finset.mem_filter.mp hp).1).2)).trans (fiber_bound hd Y ?_)
    intro q hq
    obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, _, qe⟩ := hshape q hqQ
    have hh : d < k := by
      by_contra! bad
      have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) bad)
      omega
    refine ⟨k - d, by omega, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hh.le, qe]
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun p => p < 2 ^ d * u), mul_div_assoc]
  exact mul_le_mul small big (Finset.prod_nonneg (fun p hp => (hb p (Finset.mem_filter.mp hp).1).1))
    (Finset.prod_nonneg (fun p hp => le_trans (by norm_num) (h1 p hp)))

private theorem prime_table {n : ℕ} {S W : Finset ℕ} (hp : n.Prime)
    (hc : n ∈ S ∨ n < 2 ∨ ∃ b ∈ W, 1 < b ∧ b < n ∧ b ∣ n) : n ∈ S := by
  rcases hc with h | lo | ⟨b, _, lo, hi, db⟩
  · exact h
  · exact (not_lt_of_ge hp.two_le lo).elim
  · have := (Nat.dvd_prime hp).mp db
    omega

set_option maxHeartbeats 2000000 in
private theorem small_0 : ∀ k : Fin 27, 1 ≤ k.val → (2 ^ k.val * 1 - 1).Prime →
    2 ^ k.val * 1 - 1 ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
  have cert : ∀ k : Fin 27, 1 ≤ k.val →
      2 ^ k.val * 1 - 1 ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) ∨ 2 ^ k.val * 1 - 1 < 2 ∨
      ∃ b ∈ ({3, 7, 23, 47, 31} : Finset ℕ), 1 < b ∧ b < 2 ^ k.val * 1 - 1 ∧ b ∣ 2 ^ k.val * 1 - 1 := by
    decide +kernel
  exact fun k hk hp => prime_table hp (cert k hk)

set_option maxHeartbeats 2000000 in
private theorem small_1 : ∀ k : Fin 16, 1 ≤ k.val → (2 ^ k.val * 257 - 1).Prime →
    2 ^ k.val * 257 - 1 ∈ ({4111, 16447, 263167} : Finset ℕ) := by
  have cert : ∀ k : Fin 16, 1 ≤ k.val →
      2 ^ k.val * 257 - 1 ∈ ({4111, 16447, 263167} : Finset ℕ) ∨ 2 ^ k.val * 257 - 1 < 2 ∨
      ∃ b ∈ ({3, 13, 11, 29} : Finset ℕ), 1 < b ∧ b < 2 ^ k.val * 257 - 1 ∧ b ∣ 2 ^ k.val * 257 - 1 := by
    decide +kernel
  exact fun k hk hp => prime_table hp (cert k hk)

set_option maxHeartbeats 2000000 in
private theorem small_2 : ∀ k : Fin 13, 1 ≤ k.val → (2 ^ k.val * 66049 - 1).Prime →
    2 ^ k.val * 66049 - 1 ∈ ({528391, 2113567} : Finset ℕ) := by
  have cert : ∀ k : Fin 13, 1 ≤ k.val →
      2 ^ k.val * 66049 - 1 ∈ ({528391, 2113567} : Finset ℕ) ∨ 2 ^ k.val * 66049 - 1 < 2 ∨
      ∃ b ∈ ({7, 3, 41, 743} : Finset ℕ), 1 < b ∧ b < 2 ^ k.val * 66049 - 1 ∧ b ∣ 2 ^ k.val * 66049 - 1 := by
    decide +kernel
  exact fun k hk hp => prime_table hp (cert k hk)

private theorem leaf_envelope (L : Finset ℕ) (β : ℕ → ℚ) (hp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (pure : ∀ p ∈ L, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 257)
    (hb : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h1 : ∀ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 4111, 16447, 263167, 528391, 2113567} : Finset ℕ), 1 ≤ β p) :
    ∏ p ∈ L, β p ≤
      ((∏ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β p) * 67108864 / 67108862) *
      (((∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p) * 8421376 / 8421374) *
       (((∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) * 270536704 / 270536702) * (16974593 / 16974590))) := by
  classical
  have forms (p : ℕ) (h : p ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 257 ^ j := by
    obtain ⟨k, j, eq⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 257) (M := p + 1) (by omega) (pure p h)
    refine ⟨k, j, ?_, eq⟩
    by_contra! bad
    have hk : k = 0 := by omega
    rw [hk, pow_zero, one_mul] at eq
    have oddp := (hp p h).1.odd_of_ne_two (hp p h).2
    have oddpow : Odd (257 ^ j) := Odd.pow (by decide)
    rw [← eq] at oddpow
    rcases oddp with ⟨u, hu⟩
    rcases oddpow with ⟨v, hv⟩
    omega
  let L0 := L.filter (fun p => ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 1)
  let L1 := L.filter (fun p => ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 257)
  let L2 := L.filter (fun p => ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 66049)
  let L3 := L.filter (fun p => ∃ k j : ℕ, 1 ≤ k ∧ 3 ≤ j ∧ p + 1 = 2 ^ k * 257 ^ j)
  have hmem0 : L0 ⊆ L := Finset.filter_subset _ _
  have hmem1 : L1 ⊆ L := Finset.filter_subset _ _
  have hmem2 : L2 ⊆ L := Finset.filter_subset _ _
  have hmem3 : L3 ⊆ L := Finset.filter_subset _ _
  have hb0 : ∏ p ∈ L0, β p ≤ (∏ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β p) *
      67108864 / 67108862 := by
    have h := truncated_fiber (u := 1) (d := 26) (by decide) (by decide) L0
      ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) β (fun p hpL => (hp p (hmem0 hpL)).1)
      (fun p hpL => (Finset.mem_filter.mp hpL).2)
      (fun p hpL => hb p (hmem0 hpL))
      (fun p hpS => h1 p (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS ⊢
        rcases hpS with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto))
      small_0
    norm_num at h ⊢
    exact h
  have hb1 : ∏ p ∈ L1, β p ≤ (∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p) *
      8421376 / 8421374 := by
    have h := truncated_fiber (u := 257) (d := 15) (by decide) (by decide) L1
      ({4111, 16447, 263167} : Finset ℕ) β (fun p hpL => (hp p (hmem1 hpL)).1)
      (fun p hpL => (Finset.mem_filter.mp hpL).2)
      (fun p hpL => hb p (hmem1 hpL))
      (fun p hpS => h1 p (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS ⊢
        rcases hpS with rfl|rfl|rfl <;> tauto))
      small_1
    norm_num at h ⊢
    exact h
  have hb2 : ∏ p ∈ L2, β p ≤ (∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) *
      270536704 / 270536702 := by
    have h := truncated_fiber (u := 66049) (d := 12) (by decide) (by decide) L2
      ({528391, 2113567} : Finset ℕ) β (fun p hpL => (hp p (hmem2 hpL)).1)
      (fun p hpL => (Finset.mem_filter.mp hpL).2)
      (fun p hpL => hb p (hmem2 hpL))
      (fun p hpS => h1 p (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS ⊢
        rcases hpS with rfl|rfl <;> tauto))
      small_2
    norm_num at h ⊢
    exact h
  have hb3 : ∏ p ∈ L3, β p ≤ 16974593 / 16974590 := by
    have hle : ∏ p ∈ L3, β p ≤ ∏ p ∈ L3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_le_prod (fun p hpL => (hb p (hmem3 hpL)).1) (fun p hpL => (hb p (hmem3 hpL)).2)
    have hzb := zleaf_bound (z := 257) (by decide) 3 (by decide) L3 (fun p hpL => (Finset.mem_filter.mp hpL).2)
    exact hle.trans (hzb.trans (by norm_num))
  have hdisj01 : Disjoint L0 L1 := Finset.disjoint_left.mpr fun p h0 h1' => by
    obtain ⟨k0, _, eq0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨k1, _, eq1⟩ := (Finset.mem_filter.mp h1').2
    rw [mul_one] at eq0
    have h257 : 257 ∣ 2 ^ k0 := by rw [← eq0, eq1]; exact dvd_mul_left 257 _
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
      ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
    omega
  have hdisj2 : Disjoint (L0 ∪ L1) L2 := Finset.disjoint_left.mpr fun p h01 h2' => by
    obtain ⟨k2, _, eq2⟩ := (Finset.mem_filter.mp h2').2
    rcases Finset.mem_union.mp h01 with h0 | h1'
    · obtain ⟨k0, _, eq0⟩ := (Finset.mem_filter.mp h0).2
      rw [mul_one] at eq0
      have h257 : 257 ∣ 2 ^ k0 := by
        rw [← eq0, eq2, show (66049 : ℕ) = 257 * 257 by decide]
        exact ⟨2 ^ k2 * 257, by ring⟩
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
      omega
    · obtain ⟨k1, _, eq1⟩ := (Finset.mem_filter.mp h1').2
      have hsq : 257 * 257 ∣ 2 ^ k1 * 257 := by
        rw [← eq1, eq2, show (66049 : ℕ) = 257 * 257 by decide]
        exact dvd_mul_left _ _
      have h257 : 257 ∣ 2 ^ k1 := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
      omega
  have hdisj3 : Disjoint ((L0 ∪ L1) ∪ L2) L3 := Finset.disjoint_left.mpr fun p h012 h3' => by
    obtain ⟨k3, j3, _, hj3, eq3⟩ := (Finset.mem_filter.mp h3').2
    have hcube : 257 ^ 3 ∣ p + 1 := by
      rw [eq3]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 hj3) _
    rcases Finset.mem_union.mp h012 with h01 | h2'
    · rcases Finset.mem_union.mp h01 with h0 | h1'
      · obtain ⟨k0, _, eq0⟩ := (Finset.mem_filter.mp h0).2
        rw [eq0, mul_one] at hcube
        have h257 : 257 ∣ 2 ^ k0 := (pow_dvd_pow 257 (by decide : 1 ≤ 3)).trans hcube
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
        omega
      · obtain ⟨k1, _, eq1⟩ := (Finset.mem_filter.mp h1').2
        rw [eq1, show 257 ^ 3 = 257 ^ 2 * 257 by ring] at hcube
        have h257 : 257 ∣ 2 ^ k1 := (pow_dvd_pow 257 (by decide : 1 ≤ 2)).trans
          (Nat.dvd_of_mul_dvd_mul_right (by norm_num) hcube)
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
        omega
    · obtain ⟨k2, _, eq2⟩ := (Finset.mem_filter.mp h2').2
      rw [eq2, show (66049 : ℕ) = 257 ^ 2 by decide, show 257 ^ 3 = 257 * 257 ^ 2 by ring] at hcube
      have h257 : 257 ∣ 2 ^ k2 := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hcube
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow h257)
      omega
  have hunion : L = ((L0 ∪ L1) ∪ L2) ∪ L3 := by
    ext p
    simp only [Finset.mem_union, L0, L1, L2, L3, Finset.mem_filter]
    constructor
    · intro hpL
      obtain ⟨k, j, hk, eq⟩ := forms p hpL
      by_cases hj : 3 ≤ j
      · exact Or.inr ⟨hpL, k, j, hk, hj, eq⟩
      · have hjlt : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjlt with rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl ⟨hpL, k, hk, by simpa using eq⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hpL, k, hk, by simpa using eq⟩))
        · exact Or.inl (Or.inr ⟨hpL, k, hk, by simpa [show (257 : ℕ) ^ 2 = 66049 by decide] using eq⟩)
    · rintro (((⟨hpL, _⟩ | ⟨hpL, _⟩) | ⟨hpL, _⟩) | ⟨hpL, _⟩) <;> exact hpL
  rw [hunion, Finset.prod_union hdisj3, Finset.prod_union hdisj2, Finset.prod_union hdisj01]
  have hnonneg0 : 0 ≤ ∏ p ∈ L0, β p := Finset.prod_nonneg (fun p hpL => (hb p (hmem0 hpL)).1)
  have hnonneg1 : 0 ≤ ∏ p ∈ L1, β p := Finset.prod_nonneg (fun p hpL => (hb p (hmem1 hpL)).1)
  have hnonneg2 : 0 ≤ ∏ p ∈ L2, β p := Finset.prod_nonneg (fun p hpL => (hb p (hmem2 hpL)).1)
  have hnonneg3 : 0 ≤ ∏ p ∈ L3, β p := Finset.prod_nonneg (fun p hpL => (hb p (hmem3 hpL)).1)
  have hrhs1 : 0 ≤ (∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p) * 8421376 / 8421374 := by
    have := Finset.prod_nonneg (fun p (hpS : p ∈ ({4111, 16447, 263167} : Finset ℕ)) =>
      (by linarith [h1 p (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS ⊢
        rcases hpS with rfl|rfl|rfl <;> tauto)] : 0 ≤ β p))
    positivity
  have hrhs2 : 0 ≤ (∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) * 270536704 / 270536702 := by
    have := Finset.prod_nonneg (fun p (hpS : p ∈ ({528391, 2113567} : Finset ℕ)) =>
      (by linarith [h1 p (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS ⊢
        rcases hpS with rfl|rfl <;> tauto)] : 0 ≤ β p))
    positivity
  have hstep23 : (∏ p ∈ L2, β p) * ∏ p ∈ L3, β p ≤
      ((∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) * 270536704 / 270536702) * (16974593 / 16974590) :=
    mul_le_mul hb2 hb3 hnonneg3 hrhs2
  have hstep123 : (∏ p ∈ L1, β p) * ((∏ p ∈ L2, β p) * ∏ p ∈ L3, β p) ≤
      ((∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p) * 8421376 / 8421374) *
        (((∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) * 270536704 / 270536702) * (16974593 / 16974590)) :=
    mul_le_mul hb1 hstep23 (mul_nonneg hnonneg2 hnonneg3) hrhs1
  calc
    (∏ p ∈ L0, β p) * (∏ p ∈ L1, β p) * (∏ p ∈ L2, β p) * (∏ p ∈ L3, β p)
        = (∏ p ∈ L0, β p) * ((∏ p ∈ L1, β p) * ((∏ p ∈ L2, β p) * (∏ p ∈ L3, β p))) := by ring
    _ ≤ ((∏ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β p) * 67108864 / 67108862) *
          (((∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p) * 8421376 / 8421374) *
           (((∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) * 270536704 / 270536702) * (16974593 / 16974590))) :=
      mul_le_mul hb0 hstep123 (mul_nonneg hnonneg1 (mul_nonneg hnonneg2 hnonneg3)) (by
        have := Finset.prod_nonneg (fun p (hpS : p ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ)) =>
          (by linarith [h1 p (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpS ⊢
            rcases hpS with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto)] : 0 ≤ β p))
        positivity)

set_option maxHeartbeats 2400000 in
private theorem forced_16447_or_19423 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 4 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hbase : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) ⊆ P)
    (hgap : ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) → 13947 ≤ q)
    (hpruned : ∀ q ∈ P, q ≤ 1000000 → q ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933,
      16447, 19423, 63463, 131071, 155383, 263167, 524287, 528391] : List ℕ))
    (hn16447 : 16447 ∉ P) (hn19423 : 19423 ∉ P) : False := by
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 16000032 / 9484375 else
    if p = 5 then 12000024 / 9484375 else
    if p = 7 then 4000008 / 3484375 else
    if p = 19 then 2000004 / 1896875 else
    if p = 31 then 1024002048 / 991609375 else
    if p = 127 then 1 else
    if p = 223 then 3500007 / 3484375 else
    if p = 607 then 9500019 / 9484375 else
    if p = 3967 then 992001984 / 991609375 else
    if p = 4111 then 1 else
    if p = 7933 then 1983503967 / 1983218750 else
    if p = 8191 then 1 else
    if p = 16447 then 1 else
    if p = 63463 then 3966507933 / 3966437500 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hn127 : 127 ∉ P := fun h => by have := hgap 127 h (by decide); omega
  have hn4111 : 4111 ∉ P := fun h => by have := hgap 4111 h (by decide); omega
  have hn8191 : 8191 ∉ P := fun h => by have := hgap 8191 h (by decide); omega
  obtain ⟨hchild, _, huniq, _⟩ := facts hP (core_257 e) E
  have h19 : 19 ∈ P := hbase (by decide)
  have h5 : 5 ∈ P := hbase (by decide)
  have h223 : 223 ∈ P := hbase (by decide)
  have h607 : 607 ∈ P := hbase (by decide)
  have h3967 : 3967 ∈ P := hbase (by decide)
  have h7933 : 7933 ∈ P := hbase (by decide)
  have hn155383 : 155383 ∉ P := fun h => hn19423 (hchild 19423 (cert_prime 19423 (by decide)) (by decide) (by decide) 155383 h (by decide))
  have hb : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p; norm_num [β]
    by_cases h5' : p = 5
    · subst p; norm_num [β]
    by_cases h7 : p = 7
    · subst p; norm_num [β]
    by_cases h19' : p = 19
    · subst p; norm_num [β]
    by_cases h31 : p = 31
    · subst p; norm_num [β]
    by_cases h127 : p = 127
    · subst p; exact (hn127 hp).elim
    by_cases h223' : p = 223
    · subst p; norm_num [β]
    by_cases h607' : p = 607
    · subst p; norm_num [β]
    by_cases h3967' : p = 3967
    · subst p; norm_num [β]
    by_cases h4111 : p = 4111
    · subst p; exact (hn4111 hp).elim
    by_cases h7933' : p = 7933
    · subst p; norm_num [β]
    by_cases h8191 : p = 8191
    · subst p; exact (hn8191 hp).elim
    by_cases h16447 : p = 16447
    · subst p; exact (hn16447 hp).elim
    by_cases h63463 : p = 63463
    · subst p; norm_num [β]
    simp only [β, if_neg h3, if_neg h5', if_neg h7, if_neg h19', if_neg h31, if_neg h127,
      if_neg h223', if_neg h607', if_neg h3967', if_neg h4111, if_neg h7933', if_neg h8191,
      if_neg h16447, if_neg h63463]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have p_large (hnot : ∀ q ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463,
        131071, 155383, 263167, 524287, 528391] : List ℕ), q ∈ P → ¬ c ∣ q + 1) :
        1000001 ≤ p := by
      by_contra! hle
      exact hnot p (hpruned p hp (by omega)) hp hd
    by_cases hc3 : c = 3
    · subst c
      have hp5 := huniq 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p; norm_num [β]
    by_cases hc5 : c = 5
    · subst c
      have hp19 := huniq 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hd (by decide)
      subst p; norm_num [β]
    by_cases hc7 : c = 7
    · subst c
      have hp223 := huniq 7 (by norm_num) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p; norm_num [β]
    by_cases hc19 : c = 19
    · subst c
      have hp607 := huniq 19 (by norm_num) (by decide) (by decide) p hp 607 h607 hd (by decide)
      subst p; norm_num [β]
    by_cases hc31 : c = 31
    · subst c
      have hp3967 := huniq 31 (by norm_num) (by decide) (by decide) p hp 3967 h3967 hd (by decide)
      subst p; norm_num [β]
    by_cases hc127 : c = 127
    · exact (hn127 (hc127 ▸ hc)).elim
    by_cases hc223 : c = 223
    · subst c
      have hchk : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463,
          131071, 155383, 263167, 524287, 528391] : List ℕ).all (fun q => decide (¬ 223 ∣ q + 1)) = true := by
        decide +kernel
      have hcut : 1000001 ≤ p := p_large (fun q hq _ => of_decide_eq_true (List.all_eq_true.mp hchk q hq))
      have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 1000001) hcut)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 223)).trans (by norm_num [β])
    by_cases hc607 : c = 607
    · subst c
      have hchk : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463,
          131071, 155383, 263167, 524287, 528391] : List ℕ).all
          (fun q => decide (q = 19423 ∨ ¬ 607 ∣ q + 1)) = true := by
        decide +kernel
      have hcut : 1000001 ≤ p := p_large (fun q hq hqP hdvd => by
        rcases of_decide_eq_true (List.all_eq_true.mp hchk q hq) with rfl | hnd
        · exact hn19423 hqP
        · exact hnd hdvd)
      have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 1000001) hcut)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 607)).trans (by norm_num [β])
    by_cases hc3967 : c = 3967
    · subst c
      have hp7933 := huniq 3967 (cert_prime 3967 (by decide)) (by decide) (by decide) p hp 7933 h7933 hd (by decide)
      subst p; norm_num [β]
    by_cases hc4111 : c = 4111
    · exact (hn4111 (hc4111 ▸ hc)).elim
    by_cases hc7933 : c = 7933
    · subst c
      by_cases hp63 : p = 63463
      · subst p; norm_num [β]
      · have hchk : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463,
            131071, 155383, 263167, 524287, 528391] : List ℕ).all
            (fun q => decide (q = 63463 ∨ ¬ 7933 ∣ q + 1)) = true := by
          decide +kernel
        have hcut : 1000001 ≤ p := by
          by_contra! hle
          rcases of_decide_eq_true (List.all_eq_true.mp hchk p (hpruned p hp (by omega))) with h63 | hnd
          · exact hp63 h63
          · exact hnd hd
        have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 1000001) hcut)
        exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 7933)).trans (by norm_num [β])
    by_cases hc8191 : c = 8191
    · exact (hn8191 (hc8191 ▸ hc)).elim
    by_cases hc16447 : c = 16447
    · exact (hn16447 (hc16447 ▸ hc)).elim
    by_cases hc63463 : c = 63463
    · subst c
      have hchk : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463,
          131071, 155383, 263167, 524287, 528391] : List ℕ).all (fun q => decide (¬ 63463 ∣ q + 1)) = true := by
        decide +kernel
      have hcut : 1000001 ≤ p := p_large (fun q hq _ => of_decide_eq_true (List.all_eq_true.mp hchk q hq))
      have hB := (hb p hp).2.trans (B_anti (by decide : 2 ≤ 1000001) hcut)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 63463)).trans (by norm_num [β])
    exfalso
    apply hne
    simp [β, hc3, hc5, hc7, hc19, hc31, hc127, hc223, hc607, hc3967, hc4111, hc7933, hc8191, hc16447, hc63463]
  obtain ⟨L, hLP, hleaf, hmaster⟩ := master_gen hP (core_257 e) (by positivity) E β hb hstep
  have hpos (x : ℕ) (hx : x ∈ L) : 0 ≤ β x := le_trans (by positivity) (hb x (hLP hx)).1
  have h1 : ∀ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287, 4111, 16447, 263167, 528391, 2113567} : Finset ℕ), 1 ≤ β p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [β]
  have henv := leaf_envelope L β (fun p hpL => hP p (hLP hpL))
    (fun p hpL r hr hr2 hrd => Finset.mem_singleton.mp (hleaf p hpL r hr hr2 hrd))
    (fun p hpL => ⟨hpos p hpL, (hb p (hLP hpL)).2⟩) h1
  have h2pow : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 24)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha)
    linarith
  have hzpow : ((1 + (257 : ℕ) ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ) ≤
      ((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ) := by
    have hle : (257 : ℚ) ^ 4 ≤ (257 : ℚ) ^ e := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) he
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hfac : (1 + 1 / (2 : ℚ) ^ a) * (((1 + (257 : ℕ) ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) :=
    mul_le_mul h2pow hzpow (by positivity) (by positivity)
  have hL0 : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg hpos
  have htot : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      (((∏ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β p) * 67108864 / 67108862) *
       (((∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p) * 8421376 / 8421374) *
        (((∏ p ∈ ({528391, 2113567} : Finset ℕ), β p) * 270536704 / 270536702) * (16974593 / 16974590)))) :=
    hmaster.trans (mul_le_mul hfac henv hL0 (by positivity))
  have hm0 : ∏ p ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β p =
      β 3 * (β 7 * (β 31 * (β 127 * (β 8191 * (β 131071 * β 524287))))) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
  have hm1 : ∏ p ∈ ({4111, 16447, 263167} : Finset ℕ), β p = β 4111 * (β 16447 * β 263167) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have hm2 : ∏ p ∈ ({528391, 2113567} : Finset ℕ), β p = β 528391 * β 2113567 := by
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [hm0, hm1, hm2] at htot
  have hβ3 : β 3 = 16000032 / 9484375 := by norm_num [β]
  have hβ7 : β 7 = 4000008 / 3484375 := by norm_num [β]
  have hβ31 : β 31 = 1024002048 / 991609375 := by norm_num [β]
  have hβ127 : β 127 = 1 := by norm_num [β]
  have hβ8191 : β 8191 = 1 := by norm_num [β]
  have hβ131071 : β 131071 = 131072 / 131070 := by norm_num [β]
  have hβ524287 : β 524287 = 524288 / 524286 := by norm_num [β]
  have hβ4111 : β 4111 = 1 := by norm_num [β]
  have hβ16447 : β 16447 = 1 := by norm_num [β]
  have hβ263167 : β 263167 = 263168 / 263166 := by norm_num [β]
  have hβ528391 : β 528391 = 528392 / 528390 := by norm_num [β]
  have hβ2113567 : β 2113567 = 2113568 / 2113566 := by norm_num [β]
  rw [hβ3, hβ7, hβ31, hβ127, hβ8191, hβ131071, hβ524287, hβ4111, hβ16447, hβ263167, hβ528391, hβ2113567] at htot
  norm_num at htot

end Helpers

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hu he1024 hforb ha16 ha1336 d5 d19 d7 d31 d223 d607 d3967 _ hsupp hroots hodd hsmall d7933 hsup
  have nz := hn.2.ne'
  have hpz : Nat.Prime 257 := cert_prime 257 (by decide)
  obtain ⟨dz, hs⟩ := simple_of_unique_repeated nz hu
  have zmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpz, dz, nz⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn zmem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 257 ^ n.factorization 257) * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * 257 ^ n.factorization 257 * ∏ p ∈ P, p at E
  have memP {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, nz⟩⟩,
      by simpa using hqz⟩
  have dvdP {q : ℕ} (hqP : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hqP).1).2
  have h5P : 5 ∈ P := memP (by norm_num) (by decide) (by decide) d5
  have h3P : 3 ∈ P := (facts hP (core_257 (n.factorization 257)) E).1
    3 Nat.prime_three (by decide) (by decide) 5 h5P (by decide)
  have h7P : 7 ∈ P := memP (by norm_num) (by decide) (by decide) d7
  have h19P : 19 ∈ P := memP (by norm_num) (by decide) (by decide) d19
  have h31P : 31 ∈ P := memP (by norm_num) (by decide) (by decide) d31
  have h223P : 223 ∈ P := memP (by norm_num) (by decide) (by decide) d223
  have h607P : 607 ∈ P := memP (by norm_num) (by decide) (by decide) d607
  have h3967P : 3967 ∈ P := memP (cert_prime 3967 (by decide)) (by decide) (by decide) d3967
  have h7933P : 7933 ∈ P := memP (cert_prime 7933 (by decide)) (by decide) (by decide) d7933
  have hbase : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) ⊆ P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have ha24 : 24 ≤ padicValNat 2 n := (by decide : 24 ≤ 1336).trans ha1336
  have he2 : 2 ≤ n.factorization 257 :=
    (hpz.pow_dvd_iff_le_factorization nz).mp ((hu 257).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 257 := by
    have hmod : 1024 ∣ n.factorization 257 := Nat.dvd_of_mod_eq_zero he1024
    have hpos : 0 < n.factorization 257 := lt_of_lt_of_le (by decide) he2
    have hle := Nat.le_of_dvd hpos hmod
    exact (by decide : 4 ≤ 1024).trans hle
  have hgap13947 : ∀ q ∈ P, q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933} : Finset ℕ) → 13947 ≤ q := by
    have hL := gap_outside_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933] (2147483648 / 1073818813) 13946 hP E
      (by decide) (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
      (by norm_num) (by norm_num) (by decide)
    intro q hqP hqS
    exact hL q hqP (fun hqL => hqS (by
      have := List.mem_toFinset.mp hqL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hsuppP : ∀ q ∈ P, q ≤ 1000000 → q ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 4111, 7933,
      8191, 8221, 16381, 16447, 19423, 32887, 37633, 63463, 63487, 126943, 131071, 155383,
      253951, 262111, 263071, 263167, 507901, 524221, 524287, 528391, 602143] : List ℕ) := by
    intro q hqP hle
    have hq_mem := hsupp q (hP q hqP).1 (dvdP hqP) hle
    have hq2 := (hP q hqP).2
    have hq257 : q ≠ 257 := fun h => (Finset.mem_filter.mp hqP).2 (by simpa using h)
    have hchk : ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 4111, 7933, 8191, 8221, 16381, 16447,
        19423, 32887, 37633, 63463, 63487, 126943, 131071, 155383, 253951, 262111, 263071,
        263167, 507901, 524221, 524287, 528391, 602143] : List ℕ).all (fun x => decide (
          x = 2 ∨ x = 257 ∨ x ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 4111, 7933, 8191, 8221, 16381,
            16447, 19423, 32887, 37633, 63463, 63487, 126943, 131071, 155383, 253951, 262111,
            263071, 263167, 507901, 524221, 524287, 528391, 602143] : List ℕ))) = true := by
      decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp hchk q hq_mem) with rfl | rfl | h
    · exact (hq2 rfl).elim
    · exact (hq257 rfl).elim
    · exact h
  have hpruned := pruned_support hP E hbase hgap13947 hsuppP
  have h16_or_19 : 16447 ∈ P ∨ 19423 ∈ P := by
    by_contra! hboth
    exact forced_16447_or_19423 hP ha24 he4 E hbase hgap13947 hpruned hboth.1 hboth.2
  have pruned_supp_n {S : List ℕ} (hPS : ∀ q ∈ P, q ≤ 1000000 → q ∈ S) :
      ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ [2, 257] ++ S := by
    intro q pq qn hle
    by_cases h2 : q = 2
    · simp [h2]
    by_cases hz : q = 257
    · simp [hz]
    exact List.mem_append_right _ (hPS q (memP pq h2 hz qn) hle)
  have gap_n {K : Finset ℕ} {M : ℕ} (hK : ∀ q ∈ P, q ∉ K → M ≤ q) :
      ∀ q : ℕ, q.Prime → q ∣ n → q ∈ insert 2 (insert 257 K) ∨ M ≤ q := by
    intro q pq qn
    by_cases h2 : q = 2
    · exact Or.inl (by simp [h2])
    by_cases hz : q = 257
    · exact Or.inl (by simp [hz])
    by_cases hqK : q ∈ K
    · exact Or.inl (by simp [hqK])
    exact Or.inr (hK q (memP pq h2 hz qn) hqK)
  have huniq_7933 : 63463 ∈ P → ¬ (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ 7933 ∣ r + 1) := by
    rintro h63 ⟨r, rp, rn, rbig, r79⟩
    have rP := memP rp (ne_of_gt (lt_trans (by decide) rbig)) (ne_of_gt (lt_trans (by decide) rbig)) rn
    have eq := (facts hP (core_257 (n.factorization 257)) E).2.2.1
      7933 (cert_prime 7933 (by decide)) (by decide) (by decide) r rP 63463 h63 r79 (by decide)
    clear * - rbig eq
    omega
  rcases h16_or_19 with h16 | h19P
  · have hn19 : ¬ 19423 ∣ n := fun d19423 => by
      have h19' := memP (cert_prime 19423 (by decide)) (by decide) (by decide) d19423
      exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423] hP E
        (by decide) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
    have hn63 : ¬ 63463 ∣ n := fun d63 => by
      have h63 := memP (cert_prime 63463 (by decide)) (by decide) (by decide) d63
      exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 63463] hP E
        (by decide) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
    have hn131_263 : ¬ (131071 ∣ n ∧ 263167 ∣ n) := fun ⟨d131, d263⟩ => by
      have h131 := memP (cert_prime 131071 (by decide)) (by decide) (by decide) d131
      have h263 := memP (cert_prime 263167 (by decide)) (by decide) (by decide) d263
      exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 131071, 263167] hP E
        (by decide) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
    have h63nP : 63463 ∉ P := fun h => hn63 (dvdP h)
    have h19nP : 19423 ∉ P := fun h => hn19 (dvdP h)
    have h155nP : 155383 ∉ P := fun h =>
      h19nP ((facts hP (core_257 (n.factorization 257)) E).1 19423 (cert_prime 19423 (by decide)) (by decide) (by decide) 155383 h (by decide))
    have hsupp1 : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 →
        q ∈ ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 7933, 16447, 131071, 263167, 524287, 528391] : List ℕ) := by
      have hchk1 : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463, 131071, 155383,
          263167, 524287, 528391] : List ℕ).all (fun x => decide (x = 19423 ∨ x = 63463 ∨ x = 155383 ∨
            x ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 131071, 263167, 524287, 528391] : List ℕ))) = true := by
        decide +kernel
      have hchk2 : ([2, 257] ++ [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 131071, 263167, 524287, 528391] : List ℕ).all
          (fun x => decide (x ∈ ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 7933, 16447, 131071, 263167, 524287, 528391] : List ℕ))) = true := by
        decide +kernel
      intro q pq qn hle
      have hm := pruned_supp_n (S := [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 131071, 263167, 524287, 528391])
        (fun x hx hxl => by
          rcases of_decide_eq_true (List.all_eq_true.mp hchk1 x (hpruned x hx hxl)) with rfl | rfl | rfl | h
          · exact (h19nP hx).elim
          · exact (h63nP hx).elim
          · exact (h155nP hx).elim
          · exact h) q pq qn hle
      exact of_decide_eq_true (List.all_eq_true.mp hchk2 q hm)
    have hgap1 : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447} : Finset ℕ) ∨ 91747 ≤ q := by
      have hK := gap_outside_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447] (35321811042304 / 17661098017411) 91746 hP E
        (by decide) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
        (by norm_num) (by norm_num) (by decide)
      intro q pq qn
      rcases gap_n hK q pq qn with h | h
      · exact Or.inl (Finset.mem_insert.mp h |>.elim (fun h => by simp [h]) fun h =>
          Finset.mem_insert.mp h |>.elim (fun h => by simp [h]) fun h => by
            have := List.mem_toFinset.mp h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      · exact Or.inr h
    have hsup1 : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ 7933 ∣ r + 1 :=
      hsup.elim id (fun ⟨d63, _⟩ => (hn63 d63).elim)
    have hbound := h1 n hn hu he1024 hforb ha16 ha1336 d5 d19 d7 d31 d223 d607 d3967 d7933 (dvdP h16)
      hn19 hn63 hn131_263 hsupp1 hgap1 hroots hodd hsmall hsup1
    exact hbound.trans (le_max_left _ _)
  · have hn16 : ¬ 16447 ∣ n := fun d16 => by
      have h16 := memP (cert_prime 16447 (by decide)) (by decide) (by decide) d16
      exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423] hP E
        (by decide) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
    have h16nP : 16447 ∉ P := fun h => hn16 (dvdP h)
    by_cases d63 : 63463 ∣ n
    · have h63P := memP (cert_prime 63463 (by decide)) (by decide) (by decide) d63
      have hn131 : ¬ 131071 ∣ n := fun d131 => by
        have h131 := memP (cert_prime 131071 (by decide)) (by decide) (by decide) d131
        exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 131071] hP E
          (by decide) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
          (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
      have hn155 : ¬ 155383 ∣ n := fun d155 => by
        have h155 := memP (cert_prime 155383 (by decide)) (by decide) (by decide) d155
        exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 155383] hP E
          (by decide) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
          (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
      have hn263_524 : ¬ (263167 ∣ n ∧ 524287 ∣ n) := fun ⟨d263, d524⟩ => by
        have h263 := memP (cert_prime 263167 (by decide)) (by decide) (by decide) d263
        have h524 := memP (cert_prime 524287 (by decide)) (by decide) (by decide) d524
        exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 263167, 524287] hP E
          (by decide) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
          (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
      have hn263_528 : ¬ (263167 ∣ n ∧ 528391 ∣ n) := fun ⟨d263, d528⟩ => by
        have h263 := memP (cert_prime 263167 (by decide)) (by decide) (by decide) d263
        have h528 := memP (cert_prime 528391 (by decide)) (by decide) (by decide) d528
        exact prod_lb_kill_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 263167, 528391] hP E
          (by decide) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
          (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
      have h131nP : 131071 ∉ P := fun h => hn131 (dvdP h)
      have h155nP : 155383 ∉ P := fun h => hn155 (dvdP h)
      have hsupp3 : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 →
          q ∈ ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 7933, 19423, 63463, 263167, 524287, 528391] : List ℕ) := by
        have hchk1 : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463, 131071, 155383,
            263167, 524287, 528391] : List ℕ).all (fun x => decide (x = 16447 ∨ x = 131071 ∨ x = 155383 ∨
              x ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 263167, 524287, 528391] : List ℕ))) = true := by
          decide +kernel
        have hchk2 : ([2, 257] ++ [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 263167, 524287, 528391] : List ℕ).all
            (fun x => decide (x ∈ ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 7933, 19423, 63463, 263167, 524287, 528391] : List ℕ))) = true := by
          decide +kernel
        intro q pq qn hle
        have hm := pruned_supp_n (S := [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463, 263167, 524287, 528391])
          (fun x hx hxl => by
            rcases of_decide_eq_true (List.all_eq_true.mp hchk1 x (hpruned x hx hxl)) with rfl | rfl | rfl | h
            · exact (h16nP hx).elim
            · exact (h131nP hx).elim
            · exact (h155nP hx).elim
            · exact h) q pq qn hle
        exact of_decide_eq_true (List.all_eq_true.mp hchk2 q hm)
      have hgap3 : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463} : Finset ℕ) ∨ 224320 ≤ q := by
        have hK := gap_outside_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463] (549755813888 / 274879132327) 224319 hP E
          (by decide) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
          (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
          (by norm_num) (by norm_num) (by decide)
        intro q pq qn
        rcases gap_n hK q pq qn with h | h
        · exact Or.inl (Finset.mem_insert.mp h |>.elim (fun h => by simp [h]) fun h =>
            Finset.mem_insert.mp h |>.elim (fun h => by simp [h]) fun h => by
              have := List.mem_toFinset.mp h
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · exact Or.inr h
      have hsup3 : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ 63463 ∣ r + 1 :=
        hsup.elim (fun h => (huniq_7933 h63P h).elim) And.right
      have hbound := h3 n hn hu he1024 hforb ha16 ha1336 d5 d19 d7 d31 d223 d607 d3967 d7933 (dvdP h19P) d63
        hn16 hn131 hn155 hn263_524 hn263_528 hsupp3 hgap3 hroots hodd hsmall hsup3
      exact hbound.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h63nP : 63463 ∉ P := fun h => d63 (dvdP h)
      have hsupp2 : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 →
          q ∈ ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 7933, 19423, 131071, 155383, 263167, 524287, 528391] : List ℕ) := by
        have hchk1 : ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 16447, 19423, 63463, 131071, 155383,
            263167, 524287, 528391] : List ℕ).all (fun x => decide (x = 16447 ∨ x = 63463 ∨
              x ∈ ([3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 131071, 155383, 263167, 524287, 528391] : List ℕ))) = true := by
          decide +kernel
        have hchk2 : ([2, 257] ++ [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 131071, 155383, 263167, 524287, 528391] : List ℕ).all
            (fun x => decide (x ∈ ([2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 7933, 19423, 131071, 155383, 263167, 524287, 528391] : List ℕ))) = true := by
          decide +kernel
        intro q pq qn hle
        have hm := pruned_supp_n (S := [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 131071, 155383, 263167, 524287, 528391])
          (fun x hx hxl => by
            rcases of_decide_eq_true (List.all_eq_true.mp hchk1 x (hpruned x hx hxl)) with rfl | rfl | h
            · exact (h16nP hx).elim
            · exact (h63nP hx).elim
            · exact h) q pq qn hle
        exact of_decide_eq_true (List.all_eq_true.mp hchk2 q hm)
      have hgap2 : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423} : Finset ℕ) ∨ 49468 ≤ q := by
        have hK := gap_outside_list [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423] (68719476736 / 34360432957) 49467 hP E
          (by decide) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
          (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num)
          (by norm_num) (by norm_num) (by decide)
        intro q pq qn
        rcases gap_n hK q pq qn with h | h
        · exact Or.inl (Finset.mem_insert.mp h |>.elim (fun h => by simp [h]) fun h =>
            Finset.mem_insert.mp h |>.elim (fun h => by simp [h]) fun h => by
              have := List.mem_toFinset.mp h
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · exact Or.inr h
      have hsup2 : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ 7933 ∣ r + 1 :=
        hsup.elim id (fun ⟨h63', _⟩ => (d63 h63').elim)
      have hbound := h2 n hn hu he1024 hforb ha16 ha1336 d5 d19 d7 d31 d223 d607 d3967 d7933 (dvdP h19P)
        hn16 d63 hsupp2 hgap2 hroots hodd hsmall hsup2
      exact hbound.trans ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
