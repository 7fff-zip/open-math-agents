import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1
-- Credit: @OjusSinghal

/-! Orthogonal three-way prime-support reduction of the 23-or-31 branch for exponent 13:
1. Unconditionally excludes 23 further odd-multiple exponent classes via Pocklington/Proth primality certificates and core collisions, including all 15 Fermat powers F_7..F_13, F_15..F_19, F_21, F_23, F_36 and 8 classes of the form 8*m (notably d = 40), forcing Even a -> a % 16 = 8 \/ 16384 | a.
2. When both 23 and 31 divide n (H1), proves from the exact stripped balance that 43 and 257 cannot divide n, ruling out a % 14 = 7 and a % 16 = 8 and forcing Even a -> 16384 | a.
3. When exactly one of 23, 31 divides n (H2 and H3), proves via a cutoff-3000 Graham chain-budget certificate that 43 | n \/ 47 | n \/ 53 | n \/ 71 | n is forced. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R2

/-- Branch where both 23 and 31 divide n: 43 and 257 are excluded, a % 14 /= 7, a % 16 /= 8, and every even a is divisible by 16384. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → 23 ∣ n → 31 ∣ n → ¬ 43 ∣ n → ¬ 257 ∣ n →
    padicValNat 2 n % 14 ≠ 7 → padicValNat 2 n % 16 ≠ 8 →
    (Even (padicValNat 2 n) → 16384 ∣ padicValNat 2 n) →
    (∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({40,128,256,376,512,520,536,712,776,808,824,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,68719476736} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

/-- Branch where 23 divides n and 31 does not: at least one of 43, 47, 53, 71 divides n, and even a satisfies a % 16 = 8 or 16384 | a. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → 23 ∣ n → ¬ 31 ∣ n → (43 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) →
    (Even (padicValNat 2 n) → padicValNat 2 n % 16 = 8 ∨ 16384 ∣ padicValNat 2 n) →
    (∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({40,128,256,376,512,520,536,712,776,808,824,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,68719476736} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

/-- Branch where 31 divides n and 23 does not: at least one of 43, 47, 53, 71 divides n, and even a satisfies a % 16 = 8 or 16384 | a. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → ¬ 23 ∣ n → 31 ∣ n → (43 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) →
    (Even (padicValNat 2 n) → padicValNat 2 n % 16 = 8 ∨ 16384 ∣ padicValNat 2 n) →
    (∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({40,128,256,376,512,520,536,712,776,808,824,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,68719476736} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

section

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- Part 1: Pocklington/Proth primality certificates and 23 new unconditional exponent exclusions. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem fermat_and_eight_exclusions {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    ∀ d ∈ ({40,128,256,376,512,520,536,712,776,808,824,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,68719476736} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
  let powModAux : ℕ → ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (fun _ _ m => 1 % m)
      (fun _ prev b e m =>
        if e == 0 then 1 % m
        else if e % 2 == 1 then ((b % m) * prev ((b * b) % m) (e / 2) m) % m
        else prev ((b * b) % m) (e / 2) m)
  have powModAux_eq : ∀ k b e m, e < 2 ^ k → powModAux k b e m = b ^ e % m := by
    intro k
    induction k with
    | zero =>
      intro b e m hlt
      have he0 : e = 0 := by simp at hlt; omega
      subst he0
      rfl
    | succ k ih =>
      intro b e m hlt
      change (if e == 0 then 1 % m
        else if e % 2 == 1 then ((b % m) * powModAux k ((b * b) % m) (e / 2) m) % m
        else powModAux k ((b * b) % m) (e / 2) m) = b ^ e % m
      by_cases he0 : e = 0
      · subst he0; simp
      · have hne : (e == 0) = false := beq_false_of_ne he0
        have hhalf : e / 2 < 2 ^ k := by rw [pow_succ'] at hlt; omega
        have hih := ih ((b * b) % m) (e / 2) m hhalf
        have hsq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
          rw [← Nat.pow_mod, ← sq, ← pow_mul]
        rw [hsq] at hih
        by_cases hodd : e % 2 = 1
        · have hodd' : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
          simp only [hne, hodd', Bool.false_eq_true, ↓reduceIte, hih]
          rw [← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        · have hodd' : (e % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hne, hodd', Bool.false_eq_true, ↓reduceIte, hih]
          rw [show 2 * (e / 2) = e by omega]
  let sqMod : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (fun b m => b % m) (fun _ prev b m => prev ((b * b) % m) m)
  have sqMod_eq : ∀ k b m, sqMod k b m = b ^ (2 ^ k) % m := by
    intro k
    induction k with
    | zero => intro b m; simp [sqMod]
    | succ k ih =>
      intro b m
      change sqMod k ((b * b) % m) m = b ^ (2 ^ (k + 1)) % m
      rw [ih, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']
  have pocklington_order : ∀ {p q a r e : ℕ}, 2 ≤ p → 1 ≤ e → q.Prime → q ∣ p →
      r.Prime → r ^ e ∣ p - 1 → a ^ (p - 1) % p = 1 →
      0 < a ^ ((p - 1) / r) % p → Nat.gcd (a ^ ((p - 1) / r) % p - 1) p = 1 →
      r ^ e ∣ q - 1 := by
    intro p q a r e hp2 he1 hq hqp hr hre hfermat hpos hgcd
    have : Fact q.Prime := ⟨hq⟩
    have hp1_ne : p - 1 ≠ 0 := by omega
    have hq_cast : (p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).mpr hqp
    have hfermat_z : (a : ZMod q) ^ (p - 1) = 1 := by
      have hdiv := Nat.div_add_mod (a ^ (p - 1)) p
      rw [hfermat] at hdiv
      have hz := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
      push_cast at hz
      rw [hq_cast, zero_mul, zero_add] at hz
      exact hz.symm
    have ha0 : (a : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp1_ne] at hfermat_z
      exact zero_ne_one hfermat_z
    let u : (ZMod q)ˣ := Units.mk0 (a : ZMod q) ha0
    have hu_pow : u ^ (p - 1) = 1 := by
      apply Units.ext
      simpa [u] using hfermat_z
    have hord_dvd_p1 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_dvd_q1 : orderOf u ∣ q - 1 := by
      have hc := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hc
    have hnot_dvd : ¬ (orderOf u ∣ (p - 1) / r) := by
      intro hd
      have hu_sub : u ^ ((p - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      have hz_sub : (a : ZMod q) ^ ((p - 1) / r) = 1 := by
        simpa [u] using congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) hu_sub
      set v := a ^ ((p - 1) / r) % p
      have hdiv := Nat.div_add_mod (a ^ ((p - 1) / r)) p
      have hz := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
      push_cast at hz
      rw [hq_cast, zero_mul, zero_add, hz_sub] at hz
      have hvm1 : ((v - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hpos, Nat.cast_one, hz, sub_self]
      have hqv : q ∣ v - 1 := (ZMod.natCast_eq_zero_iff (v - 1) q).mp hvm1
      have hq1 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hqv hqp
      exact hq.not_dvd_one hq1
    have hord_ne : orderOf u ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hord_dvd_p1
      exact hp1_ne hord_dvd_p1
    have hr_dvd_p1 : r ∣ p - 1 := (dvd_pow_self r (by omega)).trans hre
    have hquot_ne : (p - 1) / r ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hr_dvd_p1
      rw [h0, mul_zero] at this
      exact hp1_ne this.symm
    have hval_ge : (p - 1).factorization r ≤ (orderOf u).factorization r := by
      by_contra! hlt
      apply hnot_dvd
      rw [← Nat.factorization_le_iff_dvd hord_ne hquot_ne]
      intro s
      have hmul : p - 1 = r * ((p - 1) / r) := (Nat.mul_div_cancel' hr_dvd_p1).symm
      have hf := congrArg (fun x : ℕ => x.factorization s) hmul
      rw [Nat.factorization_mul hr.ne_zero hquot_ne, Finsupp.add_apply] at hf
      have hle_all := (Nat.factorization_le_iff_dvd hord_ne hp1_ne).mpr hord_dvd_p1 s
      by_cases hs : s = r
      · subst hs
        rw [hr.factorization_self] at hf
        omega
      · have hr0 : r.factorization s = 0 := by
          rw [hr.factorization]; simp [hs]
        omega
    have he_le : e ≤ (p - 1).factorization r :=
      (hr.pow_dvd_iff_le_factorization hp1_ne).mp hre
    have hre_ord : r ^ e ∣ orderOf u :=
      (hr.pow_dvd_iff_le_factorization hord_ne).mpr (he_le.trans hval_ge)
    exact hre_ord.trans hord_dvd_q1
  have pock_single : ∀ {p r e a k : ℕ}, 2 ≤ p → 1 ≤ e → r.Prime →
      r ^ e ∣ p - 1 → p < (r ^ e) ^ 2 → p - 1 < 2 ^ k →
      powModAux k a (p - 1) p = 1 →
      0 < powModAux k a ((p - 1) / r) p →
      Nat.gcd (powModAux k a ((p - 1) / r) p - 1) p = 1 →
      p.Prime := by
    intro p r e a k hp2 he1 hr hre hsq hbits h1 hpos hgcd
    have hdiv_lt : (p - 1) / r < 2 ^ k := (Nat.div_le_self _ _).trans_lt hbits
    rw [powModAux_eq k a (p - 1) p hbits] at h1
    rw [powModAux_eq k a ((p - 1) / r) p hdiv_lt] at hpos hgcd
    by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hqsq : p.minFac ^ 2 ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hre_q : r ^ e ∣ p.minFac - 1 :=
      pocklington_order hp2 he1 hq hqp hr hre h1 hpos hgcd
    have hq1_pos : 0 < p.minFac - 1 := by have := hq.two_le; omega
    have hle : r ^ e ≤ p.minFac - 1 := Nat.le_of_dvd hq1_pos hre_q
    have hlt_q : r ^ e < p.minFac := by omega
    have hsq_lt : (r ^ e) ^ 2 < p.minFac ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
    omega
  have pock_pair : ∀ {p r1 e1 r2 e2 a k : ℕ}, 2 ≤ p → 1 ≤ e1 → 1 ≤ e2 →
      r1.Prime → r2.Prime → r1 ≠ r2 →
      r1 ^ e1 ∣ p - 1 → r2 ^ e2 ∣ p - 1 →
      p < (r1 ^ e1 * r2 ^ e2) ^ 2 → p - 1 < 2 ^ k →
      powModAux k a (p - 1) p = 1 →
      0 < powModAux k a ((p - 1) / r1) p →
      Nat.gcd (powModAux k a ((p - 1) / r1) p - 1) p = 1 →
      0 < powModAux k a ((p - 1) / r2) p →
      Nat.gcd (powModAux k a ((p - 1) / r2) p - 1) p = 1 →
      p.Prime := by
    intro p r1 e1 r2 e2 a k hp2 he1 he2 hr1 hr2 hne hre1 hre2 hsq hbits h1 hpos1 hgcd1 hpos2 hgcd2
    have hlt1 : (p - 1) / r1 < 2 ^ k := (Nat.div_le_self _ _).trans_lt hbits
    have hlt2 : (p - 1) / r2 < 2 ^ k := (Nat.div_le_self _ _).trans_lt hbits
    rw [powModAux_eq k a (p - 1) p hbits] at h1
    rw [powModAux_eq k a ((p - 1) / r1) p hlt1] at hpos1 hgcd1
    rw [powModAux_eq k a ((p - 1) / r2) p hlt2] at hpos2 hgcd2
    by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hqsq : p.minFac ^ 2 ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hd1 : r1 ^ e1 ∣ p.minFac - 1 :=
      pocklington_order hp2 he1 hq hqp hr1 hre1 h1 hpos1 hgcd1
    have hd2 : r2 ^ e2 ∣ p.minFac - 1 :=
      pocklington_order hp2 he2 hq hqp hr2 hre2 h1 hpos2 hgcd2
    have hcop : (r1 ^ e1).Coprime (r2 ^ e2) :=
      ((Nat.coprime_primes hr1 hr2).mpr hne).pow e1 e2
    have hmul : r1 ^ e1 * r2 ^ e2 ∣ p.minFac - 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hq1_pos : 0 < p.minFac - 1 := by have := hq.two_le; omega
    have hle : r1 ^ e1 * r2 ^ e2 ≤ p.minFac - 1 := Nat.le_of_dvd hq1_pos hmul
    have hlt_q : r1 ^ e1 * r2 ^ e2 < p.minFac := by omega
    have hsq_lt : (r1 ^ e1 * r2 ^ e2) ^ 2 < p.minFac ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
    omega
  -- Certify all large primes via Pocklington/Proth
  have hp_65537 : Nat.Prime 65537 :=
    pock_single (r := 2) (e := 16) (a := 3) (k := 17)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_75403 : Nat.Prime 75403 :=
    pock_pair (r1 := 71) (e1 := 1) (r2 := 59) (e2 := 1) (a := 2) (k := 18)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_291271 : Nat.Prime 291271 :=
    pock_pair (r1 := 73) (e1 := 1) (r2 := 19) (e2 := 1) (a := 2) (k := 20)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_752107 : Nat.Prime 752107 :=
    pock_single (r := 1217) (e := 1) (a := 2) (k := 22)
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_2821517 : Nat.Prime 2821517 :=
    pock_pair (r1 := 1571) (e1 := 1) (r2 := 449) (e2 := 1) (a := 2) (k := 23)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_3495253 : Nat.Prime 3495253 :=
    pock_single (r := 291271) (e := 1) (a := 2) (k := 23)
      (by decide) (by decide) hp_291271 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_6939437 : Nat.Prime 6939437 :=
    pock_pair (r1 := 1783) (e1 := 1) (r2 := 139) (e2 := 1) (a := 2) (k := 24)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_13981013 : Nat.Prime 13981013 :=
    pock_single (r := 3495253) (e := 1) (a := 2) (k := 25)
      (by decide) (by decide) hp_3495253 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_27962027 : Nat.Prime 27962027 :=
    pock_single (r := 13981013) (e := 1) (a := 2) (k := 26)
      (by decide) (by decide) hp_13981013 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_55515497 : Nat.Prime 55515497 :=
    pock_single (r := 6939437) (e := 1) (a := 2) (k := 27)
      (by decide) (by decide) hp_6939437 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_611065913 : Nat.Prime 611065913 :=
    pock_single (r := 75403) (e := 1) (a := 2) (k := 31)
      (by decide) (by decide) hp_75403 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_3853149761 : Nat.Prime 3853149761 :=
    pock_pair (r1 := 16747) (e1 := 1) (r2 := 719) (e2 := 1) (a := 2) (k := 33)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_733803839347 : Nat.Prime 733803839347 :=
    pock_single (r := 55515497) (e := 1) (a := 2) (k := 41)
      (by decide) (by decide) hp_55515497 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  -- Primary Fermat and 8*m prime factors
  have hp_5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
    pock_single (r := 733803839347) (e := 1) (a := 3) (k := 74)
      (by decide) (by decide) hp_733803839347 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_1238926361552897 : Nat.Prime 1238926361552897 :=
    pock_single (r := 3853149761) (e := 1) (a := 3) (k := 52)
      (by decide) (by decide) hp_3853149761 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_206487726925483 : Nat.Prime 206487726925483 :=
    pock_single (r := 611065913) (e := 1) (a := 2) (k := 49)
      (by decide) (by decide) hp_611065913 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_2424833 : Nat.Prime 2424833 :=
    pock_single (r := 2) (e := 16) (a := 3) (k := 23)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_6487031809 : Nat.Prime 6487031809 :=
    pock_pair (r1 := 2) (e1 := 14) (r2 := 41) (e2 := 1) (a := 7) (k := 34)
      (by decide) (by decide) (by decide) Nat.prime_two (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_319489 : Nat.Prime 319489 :=
    pock_single (r := 2) (e := 13) (a := 23) (k := 20)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_114689 : Nat.Prime 114689 :=
    pock_single (r := 2) (e := 14) (a := 3) (k := 18)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_2710954639361 : Nat.Prime 2710954639361 :=
    pock_pair (r1 := 752107) (e1 := 1) (r2 := 2) (e2 := 16) (a := 3) (k := 43)
      (by decide) (by decide) (by decide) hp_752107 Nat.prime_two (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_1214251009 : Nat.Prime 1214251009 :=
    pock_single (r := 2) (e := 21) (a := 7) (k := 32)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_825753601 : Nat.Prime 825753601 :=
    pock_single (r := 2) (e := 19) (a := 11) (k := 31)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_31065037602817 : Nat.Prime 31065037602817 :=
    pock_pair (r1 := 2821517) (e1 := 1) (r2 := 2) (e2 := 19) (a := 5) (k := 46)
      (by decide) (by decide) (by decide) hp_2821517 Nat.prime_two (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_13631489 : Nat.Prime 13631489 :=
    pock_single (r := 2) (e := 20) (a := 3) (k := 25)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_70525124609 : Nat.Prime 70525124609 :=
    pock_single (r := 2) (e := 21) (a := 3) (k := 38)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_4485296422913 : Nat.Prime 4485296422913 :=
    pock_single (r := 2) (e := 23) (a := 3) (k := 44)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_167772161 : Nat.Prime 167772161 :=
    pock_single (r := 2) (e := 25) (a := 3) (k := 29)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_2748779069441 : Nat.Prime 2748779069441 :=
    pock_single (r := 2) (e := 39) (a := 3) (k := 43)
      (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_4278255361 : Nat.Prime 4278255361 :=
    pock_single (r := 65537) (e := 1) (a := 3) (k := 34)
      (by decide) (by decide) hp_65537 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_2139127681 : Nat.Prime 2139127681 :=
    pock_single (r := 65537) (e := 1) (a := 2) (k := 33)
      (by decide) (by decide) hp_65537 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_3308801 : Nat.Prime 3308801 :=
    pock_pair (r1 := 2) (e1 := 8) (r2 := 47) (e2 := 1) (a := 3) (k := 23)
      (by decide) (by decide) (by decide) Nat.prime_two (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_290497 : Nat.Prime 290497 :=
    pock_pair (r1 := 89) (e1 := 1) (r2 := 2) (e2 := 6) (a := 5) (k := 20)
      (by decide) (by decide) (by decide) (by norm_num) Nat.prime_two (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_782209 : Nat.Prime 782209 :=
    pock_pair (r1 := 2) (e1 := 7) (r2 := 97) (e2 := 1) (a := 11) (k := 21)
      (by decide) (by decide) (by decide) Nat.prime_two (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp_203617 : Nat.Prime 203617 :=
    pock_pair (r1 := 101) (e1 := 1) (r2 := 2) (e2 := 5) (a := 5) (k := 19)
      (by decide) (by decide) (by decide) (by norm_num) Nat.prime_two (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  -- Set up kernel balance and core primes
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hr3 ((unique r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨child, seed, uniq, _, _, _, core, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 13) Nat.prime_three) bal
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 103 h103 (by decide)
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  -- Helper: from p | 2^d + 1 and a % (2*d) = d, get p ∈ P
  have seed_of_fermat : ∀ {k p : ℕ}, 1 < p → p.Prime → p ≠ 2 → p ≠ 3 →
      sqMod k 2 p = p - 1 → padicValNat 2 n % (2 * 2 ^ k) = 2 ^ k → p ∈ P := by
    intro k p hp1 hp hp2 hp3 hsq ha
    have hmod : 2 ^ (2 ^ k) % p = p - 1 := by rwa [sqMod_eq] at hsq
    have hd0 : p ∣ 1 + 2 ^ (2 ^ k) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hp1, show 1 + (p - 1) = p by omega, Nat.mod_self]
    have hd : p ∣ 2 ^ (padicValNat 2 n) + 1 := by
      simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z := 2) ha)
    exact seed p hp hp2 (by simp [hp3]) hd
  have seed_of_pow : ∀ {d p : ℕ}, d < 2 ^ 12 → 1 < p → p.Prime → p ≠ 2 → p ≠ 3 →
      powModAux 12 2 d p = p - 1 → padicValNat 2 n % (2 * d) = d → p ∈ P := by
    intro d p hdlt hp1 hp hp2 hp3 hpm ha
    have hmod : 2 ^ d % p = p - 1 := by rwa [powModAux_eq 12 2 d p hdlt] at hpm
    have hd0 : p ∣ 1 + 2 ^ d := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hp1, show 1 + (p - 1) = p by omega, Nat.mod_self]
    have hd : p ∣ 2 ^ (padicValNat 2 n) + 1 := by
      simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z := 2) ha)
    exact seed p hp hp2 (by simp [hp3]) hd
  -- Core collision helpers
  have hit5 : ∀ {p}, p ∈ P → p ≠ 19 → 5 ∣ p + 1 → False := fun hp hne hd =>
    hne (uniq 5 (by norm_num) (by decide) (by decide) 19 h19 _ hp (by decide) hd).symm
  have hit7 : ∀ {p}, p ∈ P → p ≠ 13 → 7 ∣ p + 1 → False := fun hp hne hd =>
    hne (uniq 7 (by norm_num) (by decide) (by decide) 13 h13 _ hp (by decide) hd).symm
  have hit13 : ∀ {p}, p ∈ P → p ≠ 103 → 13 ∣ p + 1 → False := fun hp hne hd =>
    hne (uniq 13 (by norm_num) (by decide) (by decide) 103 h103 _ hp (by decide) hd).symm
  have hit17 : ∀ {p}, p ∈ P → p ≠ 398581 → 17 ∣ p + 1 → False := fun hp hne hd =>
    hne (uniq 17 (by norm_num) (by decide) (by decide) 398581 h398581 _ hp (by decide) hd).symm
  have hit19 : ∀ {p}, p ∈ P → p ≠ 398581 → 19 ∣ p + 1 → False := fun hp hne hd =>
    hne (uniq 19 (by norm_num) (by decide) (by decide) 398581 h398581 _ hp (by decide) hd).symm
  have hit103 : ∀ {p}, p ∈ P → p ≠ 617 → 103 ∣ p + 1 → False := fun hp hne hd =>
    hne (uniq 103 (by norm_num) (by decide) (by decide) 617 h617 _ hp (by decide) hd).symm
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 40: 4278255361 -> 2139127681 -> 101 -> 17
    intro ha
    have h0 := seed_of_pow (d := 40) (p := 4278255361) (by decide) (by decide) hp_4278255361 (by decide) (by decide) (by decide +kernel) ha
    have h1 := child 2139127681 hp_2139127681 (by decide) (by decide) _ h0 (by decide)
    have h2 := child 101 (by norm_num) (by decide) (by decide) _ h1 (by decide)
    exact hit17 h2 (by decide) (by decide)
  · -- d = 128 (F_7): 5704689200685129054721 -> 7
    intro ha
    have h0 := seed_of_fermat (k := 7) (p := 5704689200685129054721) (by decide) hp_5704689200685129054721 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit7 h0 (by decide) (by decide)
  · -- d = 256 (F_8): 1238926361552897 -> 206487726925483 -> 11621 -> 13
    intro ha
    have h0 := seed_of_fermat (k := 8) (p := 1238926361552897) (by decide) hp_1238926361552897 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 206487726925483 hp_206487726925483 (by decide) (by decide) _ h0 (by decide)
    have h2 := child 11621 (by norm_num) (by decide) (by decide) _ h1 (by decide)
    exact hit13 h2 (by decide) (by decide)
  · -- d = 376: 3308801 -> 7
    intro ha
    have h0 := seed_of_pow (d := 376) (p := 3308801) (by decide) (by decide) hp_3308801 (by decide) (by decide) (by decide +kernel) ha
    exact hit7 h0 (by decide) (by decide)
  · -- d = 512 (F_9): 2424833 -> 1259 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 9) (p := 2424833) (by decide) hp_2424833 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 1259 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit5 h1 (by decide) (by decide)
  · -- d = 520: 2081 -> 347 -> 29 -> 5
    intro ha
    have h0 := seed_of_pow (d := 520) (p := 2081) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel) ha
    have h1 := child 347 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    have h2 := child 29 (by norm_num) (by decide) (by decide) _ h1 (by decide)
    exact hit5 h2 (by decide) (by decide)
  · -- d = 536: 4289 -> 5
    intro ha
    have h0 := seed_of_pow (d := 536) (p := 4289) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel) ha
    exact hit5 h0 (by decide) (by decide)
  · -- d = 712: 290497 -> 13
    intro ha
    have h0 := seed_of_pow (d := 712) (p := 290497) (by decide) (by decide) hp_290497 (by decide) (by decide) (by decide +kernel) ha
    exact hit13 h0 (by decide) (by decide)
  · -- d = 776: 782209 -> 5
    intro ha
    have h0 := seed_of_pow (d := 776) (p := 782209) (by decide) (by decide) hp_782209 (by decide) (by decide) (by decide +kernel) ha
    exact hit5 h0 (by decide) (by decide)
  · -- d = 808: 203617 -> 1669 -> 5
    intro ha
    have h0 := seed_of_pow (d := 808) (p := 203617) (by decide) (by decide) hp_203617 (by decide) (by decide) (by decide +kernel) ha
    have h1 := child 1669 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit5 h1 (by decide) (by decide)
  · -- d = 824: 19777 -> 29 -> 5
    intro ha
    have h0 := seed_of_pow (d := 824) (p := 19777) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel) ha
    have h1 := child 29 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit5 h1 (by decide) (by decide)
  · -- d = 1024 (F_10): 6487031809 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 10) (p := 6487031809) (by decide) hp_6487031809 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit5 h0 (by decide) (by decide)
  · -- d = 2048 (F_11): 319489 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 11) (p := 319489) (by decide) hp_319489 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit5 h0 (by decide) (by decide)
  · -- d = 4096 (F_12): 114689 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 12) (p := 114689) (by decide) hp_114689 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit5 h0 (by decide) (by decide)
  · -- d = 8192 (F_13): 2710954639361 -> 59 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 13) (p := 2710954639361) (by decide) hp_2710954639361 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 59 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit5 h1 (by decide) (by decide)
  · -- d = 32768 (F_15): 1214251009 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 15) (p := 1214251009) (by decide) hp_1214251009 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit5 h0 (by decide) (by decide)
  · -- d = 65536 (F_16): 825753601 -> 113 -> 19
    intro ha
    have h0 := seed_of_fermat (k := 16) (p := 825753601) (by decide) hp_825753601 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 113 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit19 h1 (by decide) (by decide)
  · -- d = 131072 (F_17): 31065037602817 -> 67 -> 17
    intro ha
    have h0 := seed_of_fermat (k := 17) (p := 31065037602817) (by decide) hp_31065037602817 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 67 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit17 h1 (by decide) (by decide)
  · -- d = 262144 (F_18): 13631489 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 18) (p := 13631489) (by decide) hp_13631489 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit5 h0 (by decide) (by decide)
  · -- d = 524288 (F_19): 70525124609 -> 5
    intro ha
    have h0 := seed_of_fermat (k := 19) (p := 70525124609) (by decide) hp_70525124609 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit5 h0 (by decide) (by decide)
  · -- d = 2097152 (F_21): 4485296422913 -> 10487 -> 19
    intro ha
    have h0 := seed_of_fermat (k := 21) (p := 4485296422913) (by decide) hp_4485296422913 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 10487 (by norm_num) (by decide) (by decide) _ h0 (by decide)
    exact hit19 h1 (by decide) (by decide)
  · -- d = 8388608 (F_23): 167772161 -> 27962027 -> 103
    intro ha
    have h0 := seed_of_fermat (k := 23) (p := 167772161) (by decide) hp_167772161 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    have h1 := child 27962027 hp_27962027 (by decide) (by decide) _ h0 (by decide)
    exact hit103 h1 (by decide) (by decide)
  · -- d = 68719476736 (F_36): 2748779069441 -> 7
    intro ha
    have h0 := seed_of_fermat (k := 36) (p := 2748779069441) (by decide) hp_2748779069441 (by decide) (by decide) (by decide +kernel) (by simpa using ha)
    exact hit7 h0 (by decide) (by decide)

/- Part 2: Even exponent dichotomy a % 16 = 8 \/ 16384 | a. -/

set_option maxRecDepth 20000 in
private theorem even_mod16_or_16384 {a : ℕ} (ha_ne : a ≠ 0) (heven : Even a)
    (h1 : ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), a % (2 * d) ≠ d)
    (h2 : ∀ d ∈ ({2, 4, 16} : Finset ℕ), a % (2 * d) ≠ d)
    (hnew : ∀ d ∈ ({40,128,256,376,512,520,536,712,776,808,824,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,68719476736} : Finset ℕ), a % (2 * d) ≠ d) :
    a % 16 = 8 ∨ 16384 ∣ a := by
  let k := padicValNat 2 a
  have h2a : 2 ∣ a := even_iff_two_dvd.mp heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd ha_ne h2a
  have hpow_dvd : 2 ^ k ∣ a := pow_padicValNat_dvd
  by_cases hk14 : 14 ≤ k
  · right
    have h14 : (16384 : ℕ) ∣ 2 ^ k := by
      simpa using Nat.pow_dvd_pow 2 hk14
    exact h14.trans hpow_dvd
  · have hnot_succ : ¬ 2 ^ (k + 1) ∣ a := by
      intro hd
      have := (Nat.prime_two.pow_dvd_iff_le_factorization ha_ne).mp hd
      rw [Nat.factorization_def a Nat.prime_two] at this
      omega
    obtain ⟨m, hm⟩ := hpow_dvd
    have hm_odd : m % 2 = 1 := by
      by_contra h
      have h2m : 2 ∣ m := by omega
      obtain ⟨r, hr⟩ := h2m
      apply hnot_succ
      refine ⟨r, ?_⟩
      rw [hm, hr, pow_succ]
      ring
    have hmod_k : a % (2 * 2 ^ k) = 2 ^ k := by
      let q := m / 2
      have hm2 : m = 2 * q + 1 := by omega
      have ha_eq : a = (2 * 2 ^ k) * q + 2 ^ k := by rw [hm, hm2]; ring
      rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.one_le_pow k 2 (by decide); omega)]
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases hk_cases with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exfalso; rw [h] at hmod_k; exact h2 2 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact h2 4 (by decide) hmod_k
    · left; rw [h] at hmod_k; exact hmod_k
    · exfalso; rw [h] at hmod_k; exact h2 16 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact h1 32 (by simp) hmod_k
    · exfalso; rw [h] at hmod_k; exact h1 64 (by simp) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 128 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 256 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 512 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 1024 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 2048 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 4096 (by decide) hmod_k
    · exfalso; rw [h] at hmod_k; exact hnew 8192 (by decide) hmod_k

/- Part 3: Branch 23 | n /\ 31 | n excludes 43, 257, a % 14 = 7, and a % 16 = 8. -/

private theorem both_23_31_consequences {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13)
    (h11 : 11 ∣ n) (h23 : 23 ∣ n) (h31 : 31 ∣ n) :
    ¬ 43 ∣ n ∧ ¬ 257 ∣ n ∧ padicValNat 2 n % 14 ≠ 7 ∧ padicValNat 2 n % 16 ≠ 8 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hr3 ((unique r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨child, seed, _, _, _, _, core, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 13) Nat.prime_three) bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let forced : Finset ℕ := {5, 7, 13, 17, 19, 103, 617, 398581}
  have hforced : forced ⊆ P := by
    have p398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
    have p17 := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
    have p19 := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
    have p617 := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
    have p103 := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
    have p13 := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
    have p7 := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
    have p5 := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
    simp only [forced, insert_subset_iff, singleton_subset_iff]
    exact ⟨p5, p7, p13, p17, p19, p103, p617, p398581⟩
  let R := P \ forced
  have hE : (2 ^ padicValNat 2 n + 1) * 2 ^ 15 * (∏ p ∈ R, (p + 1)) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ 9 * (∏ p ∈ R, p) := by
    rw [← prod_sdiff (f := fun p : ℕ => p + 1) hforced, ← prod_sdiff (f := fun p : ℕ => p) hforced] at bal
    have num : (∏ p ∈ forced, (p + 1)) = 6197424864583680 := by decide +kernel
    have den : (∏ p ∈ forced, p) = 3722655948517415 := by decide +kernel
    rw [num, den] at bal
    change (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 13) * ((∏ p ∈ R, (p + 1)) * 6197424864583680) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ 13 * ((∏ p ∈ R, p) * 3722655948517415) at bal
    nlinarith only [bal]
  have mem_P : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ n → p ∈ P := by
    intro p hp hp2 hp3 hpn
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩,
      by simp [hp3]⟩
  have mem_R : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → p ∉ forced → p ∣ n → p ∈ R :=
    fun hp hp2 hp3 hnf hpn => mem_sdiff.mpr ⟨mem_P hp hp2 hp3 hpn, hnf⟩
  have hnot43 : ¬ 43 ∣ n := by
    intro h43
    let S : Finset ℕ := {11, 23, 31, 43}
    have hSR : S ⊆ R := by
      simp only [S, insert_subset_iff, singleton_subset_iff]
      refine ⟨mem_R (by norm_num) (by decide) (by decide) (by decide) h11,
              mem_R (by norm_num) (by decide) (by decide) (by decide) h23,
              mem_R (by norm_num) (by decide) (by decide) (by decide) h31,
              mem_R (by norm_num) (by decide) (by decide) (by decide) h43⟩
    rw [← prod_sdiff (f := fun p : ℕ => p + 1) hSR, ← prod_sdiff (f := fun p : ℕ => p) hSR] at hE
    have hS1 : (∏ p ∈ S, (p + 1)) = 405504 := by decide +kernel
    have hS2 : (∏ p ∈ S, p) = 337249 := by decide +kernel
    rw [hS1, hS2] at hE
    have hprod_le : (∏ p ∈ R \ S, p) ≤ ∏ p ∈ R \ S, (p + 1) :=
      Finset.prod_le_prod' fun p _ => Nat.le_succ p
    have hprod_pos : 0 < ∏ p ∈ R \ S, p :=
      Finset.prod_pos fun p hp => (hP p (sdiff_subset (sdiff_subset hp))).1.pos
    have h2pos : 0 < 2 ^ padicValNat 2 n := Nat.pow_pos (by decide)
    have hpow : 2 ^ (padicValNat 2 n + 1) = 2 * 2 ^ padicValNat 2 n := by rw [pow_succ']
    rw [hpow] at hE
    nlinarith only [hE, hprod_le, hprod_pos, h2pos]
  have h43_notP : 43 ∉ P := fun h =>
    hnot43 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1))
  have hnot257 : ¬ 257 ∣ n := by
    intro h257
    have h257P : 257 ∈ P := mem_P (by norm_num) (by decide) (by decide) h257
    exact h43_notP (child 43 (by norm_num) (by decide) (by decide) 257 h257P (by decide))
  have h257_notP : 257 ∉ P := fun h =>
    hnot257 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1))
  have hmod14 : padicValNat 2 n % 14 ≠ 7 := by
    intro ha
    have hd0 : 43 ∣ 1 + 2 ^ 7 := by decide
    have hd : 43 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7) (show padicValNat 2 n % (2 * 7) = 7 from ha))
    exact h43_notP (seed 43 (by norm_num) (by decide) (by decide) hd)
  have hmod16 : padicValNat 2 n % 16 ≠ 8 := by
    intro ha
    have hd0 : 257 ∣ 1 + 2 ^ 8 := by decide
    have hd : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) (show padicValNat 2 n % (2 * 8) = 8 from ha))
    exact h257_notP (seed 257 (by norm_num) (by decide) (by decide) hd)
  exact ⟨hnot43, hnot257, hmod14, hmod16⟩

/- Part 4: Cutoff-3000 Graham chain-budget certificate forcing 43 | n \/ 47 | n \/ 53 | n \/ 71 | n
   whenever either 23 or 31 does not divide n, plus 14 <= padicValNat 2 n. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem forced_43_47_53_71_and_lower {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    14 ≤ padicValNat 2 n ∧
    (¬ 31 ∣ n → 43 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) ∧
    (¬ 23 ∣ n → 43 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) := by
  let bestLevel (raw : ℕ → ℕ → ℕ → ℚ) (k p b : ℕ) : ℚ :=
    Nat.rec (raw 0 p b) (fun i prev => min prev (raw (i + 1) p b)) k
  have bestLevel_le (raw : ℕ → ℕ → ℕ → ℚ) (k p b : ℕ) :
      bestLevel raw k p b ≤ raw k p b := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have le_bestLevel (raw : ℕ → ℕ → ℕ → ℚ) {x : ℚ} {p b : ℕ}
      (h : ∀ k, x ≤ raw k p b) (k : ℕ) : x ≤ bestLevel raw k p b := by
    induction k with
    | zero => exact h 0
    | succ k ih => exact le_min ih (h _)
  have bestLevel_step (raw : ℕ → ℕ → ℕ → ℚ) {x : ℚ} (hx : 0 ≤ x)
      {p c b d : ℕ} (base : x * raw 0 p b ≤ raw 0 c d)
      (step : ∀ k, x * raw k p b ≤ raw (k + 1) c d) (k : ℕ) :
      x * bestLevel raw k p b ≤ bestLevel raw k c d := by
    induction k with
    | zero => exact base
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left
        (min_le_left (bestLevel raw k p b) (raw (k + 1) p b)) hx
      exact le_min (h.trans ih) (h.trans ((mul_le_mul_of_nonneg_left
        (bestLevel_le raw k p b) hx).trans (step k)))
  let cutoff : Nat := 3000
  let scale : Nat := 1000000000000
  let fixedProduct : Nat := 5 * 7 * 13 * 17 * 19 * 103 * 617 * 398581
  let ceilDiv (x d : Nat) : Nat := (x + d - 1) / d
  let universalWeight (p : Nat) : Nat := ceilDiv ((p + 1) * scale) (p - 1)
  let candidates (absent p : Nat) : Bool :=
    decide (3 < p) &&
    (Nat.gcd (p * (p + 1)) (fixedProduct * absent) == 1) &&
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all (fun d => p == d || p % d != 0)
  let costAux (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev m => if m % 3 == 0 then 1 + prev (m / 3) else 0) k
  let maxBelow (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
      (fun i prev v => prev (max v (f i))) m
  let chain (absent depth : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun p _ => universalWeight p)
      (fun (_ : ℕ) (prev : ℕ → ℕ → ℕ) (p budget : ℕ) =>
        let charge : ℕ := costAux 10 (p + 1)
        @ite ℕ (budget < charge) (Nat.decLt budget charge) 0 $
        let count : ℕ := (cutoff + 1) / (2 * p)
        let boundary : ℕ := 2 * p * (count + 1) - 1
        let best : ℕ := maxBelow (fun k =>
          let r := 2 * p * (k + 1) - 1
          if candidates absent r then prev r (budget - charge) else 0)
          count (universalWeight boundary)
        ceilDiv ((p + 1) * best) p) depth
  let leaves (absent : Nat) : List Nat :=
    ((List.range 10).flatMap fun j =>
      (List.range 12).map fun i => 2 ^ (i + 1) * 3 ^ j - 1).filter
      (fun q => decide (q ≤ cutoff) && candidates absent q)
  let rowFor (absent p : Nat) : List Nat :=
    (List.range 10).map (chain absent 8 p)
  let extend (old row : List Nat) : List Nat :=
    (List.range 10).map fun b =>
      maxBelow (fun h => ceilDiv (old[b - h]! * row[h]!) scale) (b + 1) old[b]!
  let largeLeaves (table : List ℕ) (m : ℕ) : ℕ :=
    Nat.rec table[0]! (fun b prev => max table[b + 1]! (ceilDiv (prev * (cutoff + 2)) cutoff)) m
  let bound (absent : Nat) : Nat :=
    let table := (leaves absent).foldl (fun old p => extend old (rowFor absent p))
      (List.replicate 10 scale)
    let tail := ceilDiv (largeLeaves table 9 * 1024) 1023
    ceilDiv (tail * 2 ^ 15 * (2 ^ 14 + 1)) (3 ^ 9 * 2 ^ 14)
  have maxBelow_seed (f : ℕ → ℕ) (m v : ℕ) : v ≤ maxBelow f m v := by
    induction m generalizing v with
    | zero => exact le_rfl
    | succ m ih => exact (le_max_left _ _).trans (ih _)
  have maxBelow_at (f : ℕ → ℕ) {i m : ℕ} (hi : i < m) (v : ℕ) :
      f i ≤ maxBelow f m v := by
    induction m generalizing v with
    | zero => omega
    | succ m ih =>
      by_cases h : i = m
      · subst i
        exact (le_max_right _ _).trans (maxBelow_seed _ _ _)
      · exact ih (by omega) _
  have ceilDiv_upper (x : ℕ) {d : ℕ} (hd : 0 < d) : x ≤ ceilDiv x d * d := by
    have h := Nat.mod_add_div (x + d - 1) d
    have hlt := Nat.mod_lt (x + d - 1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega
  have costAux_dvd (k m : ℕ) : 3 ^ costAux k m ∣ m := by
    induction k generalizing m with
    | zero => simp [costAux]
    | succ k ih =>
      by_cases h : m % 3 = 0
      · simp only [costAux, h, beq_self_eq_true, ↓reduceIte]
        obtain ⟨d, hd⟩ := ih (m / 3)
        refine ⟨d, ?_⟩
        calc
          m = 3 * (m / 3) := by omega
          _ = 3 * (3 ^ costAux k (m / 3) * d) := congrArg (3 * ·) hd
          _ = 3 ^ (1 + costAux k (m / 3)) * d := by rw [pow_add, pow_one, Nat.mul_assoc]
      · simp [costAux, h]
  have candidate_of_prime {p absent : ℕ} (hp : p.Prime) (h3 : 3 < p)
      (cop : Nat.gcd (p * (p + 1)) (fixedProduct * absent) = 1) : candidates absent p := by
    simp only [candidates, decide_eq_true h3, cop, beq_self_eq_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro d hd
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases eq : p = d
    · simp [eq]
    · have hmod : p % d ≠ 0 := by
        intro h
        exact eq ((Nat.dvd_prime_two_le hp hd2).mp (Nat.dvd_of_mod_eq_zero h)).symm
      simp [hmod]
  let scaled (m : ℕ) : ℚ := (m : ℚ) / scale
  let factor (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
  let tailRatio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have scaled_mono {x y : ℕ} (h : x ≤ y) : scaled x ≤ scaled y :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le
  have ceilDiv_mono {x y : ℕ} (h : x ≤ y) (d : ℕ) : ceilDiv x d ≤ ceilDiv y d :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)
  have factor_bound {p : ℕ} (hp : 0 < p) (m : ℕ) :
      factor p * scaled m ≤ scaled (ceilDiv ((p + 1) * m) p) := by
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have h : ((p : ℚ) + 1) * m ≤ (ceilDiv ((p + 1) * m) p : ℚ) * p := by
      exact_mod_cast ceilDiv_upper ((p + 1) * m) hp
    calc
      _ = (((p : ℚ) + 1) * m / p) / scale := by unfold factor scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hp').mpr h) scale_pos.le
  have tail_bound_scaled {p : ℕ} (hp : 2 ≤ p) :
      tailRatio p ≤ scaled (universalWeight p) := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    have hd : 0 < p - 1 := by omega
    have ht := ceilDiv_upper ((p + 1) * scale) hd
    have h : ((p : ℚ) + 1) * scale ≤ (universalWeight p : ℚ) * ((p : ℚ) - 1) := by
      have eq : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      unfold universalWeight
      rw [← eq]
      exact_mod_cast ht
    exact (div_le_div_iff₀ (by linarith : (0 : ℚ) < p - 1) scale_pos).mpr h
  have small_parent {absent p c k b : ℕ} (hc : 0 < c) (hpp : p ≤ cutoff)
      (hd : 2 * c ∣ p + 1) (eligible : candidates absent p = true) :
      ceilDiv ((c + 1) * chain absent k p b) c ≤
      chain absent (k + 1) c (costAux 10 (c + 1) + b) := by
    obtain ⟨m, hm⟩ := hd
    cases m with
    | zero => simp at hm
    | succ i =>
      have hden : 0 < 2 * c := by omega
      have hi : i < (cutoff + 1) / (2 * c) := by
        apply (Nat.le_div_iff_mul_le hden).mpr
        rw [Nat.mul_comm, ← hm]
        omega
      have eq : 2 * c * (i + 1) - 1 = p := by omega
      dsimp only [chain, Nat.rec]
      simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
      apply ceilDiv_mono
      apply Nat.mul_le_mul_left
      have h := maxBelow_at (fun j =>
        let r := 2 * c * (j + 1) - 1
        if candidates absent r then chain absent k r b else 0) hi
        (universalWeight (2 * c * ((cutoff + 1) / (2 * c) + 1) - 1))
      simpa only [eq, eligible, ↓reduceIte] using h
  have large_parent_seed (absent k b c : ℕ) :
      ceilDiv ((c + 1) * universalWeight (2 * c * ((cutoff + 1) / (2 * c) + 1) - 1)) c ≤
      chain absent (k + 1) c (costAux 10 (c + 1) + b) := by
    dsimp only [chain, Nat.rec]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
    exact ceilDiv_mono (Nat.mul_le_mul_left _ (maxBelow_seed _ _ _)) _
  let rawLevel (absent depth p b : ℕ) : ℚ :=
    if p ≤ cutoff ∧ depth ≠ 0 then scaled (chain absent depth p b) else tailRatio p
  have factor_nonneg (p : ℕ) : 0 ≤ factor p := by unfold factor; positivity
  have factor_le_tail {p : ℕ} (hp : 2 ≤ p) : factor p ≤ tailRatio p := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold factor tailRatio
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have tail_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : tailRatio y ≤ tailRatio x := by
    have hx' : (1 : ℚ) < x := by exact_mod_cast hx
    have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
    unfold tailRatio
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have factor_tail_step {p c : ℕ} (hc : 2 ≤ c) (grow : 2 * c ≤ p + 1) :
      factor c * tailRatio p ≤ tailRatio c := by
    have hc' : (1 : ℚ) < c := by exact_mod_cast hc
    have grow' : 2 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast grow
    have hp' : (1 : ℚ) < p := by linarith
    unfold factor tailRatio
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
    have h : ((p : ℚ) + 1) * ((c : ℚ) - 1) ≤ (c : ℚ) * ((p : ℚ) - 1) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (c : ℚ) + 1)]
  have raw_small {absent k p b : ℕ} (hp : 2 ≤ p) (hT : p ≤ cutoff) :
      rawLevel absent k p b ≤ scaled (chain absent k p b) := by
    cases k with
    | zero => simpa [rawLevel, chain] using tail_bound_scaled hp
    | succ k => simp [rawLevel, hT]
  have raw_nonneg {absent k p b : ℕ} (hp : 2 ≤ p) : 0 ≤ rawLevel absent k p b := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold rawLevel
    split
    · exact div_nonneg (Nat.cast_nonneg _) scale_pos.le
    · exact div_nonneg (by positivity : 0 ≤ (p : ℚ) + 1) (by linarith)
  have raw_step {absent p c b : ℕ} (hc : 2 ≤ c) (hpc : 2 * c ≤ p + 1)
      (hd : 2 * c ∣ p + 1) (eligible : candidates absent p = true) (k : ℕ) :
      factor c * rawLevel absent k p b ≤
        rawLevel absent (k + 1) c (costAux 10 (c + 1) + b) := by
    have hp : 2 ≤ p := by omega
    by_cases csmall : c ≤ cutoff
    · conv_rhs => simp only [rawLevel, if_pos (show c ≤ cutoff ∧ k + 1 ≠ 0 from ⟨csmall, Nat.succ_ne_zero k⟩)]
      by_cases psmall : p ≤ cutoff
      · exact (mul_le_mul_of_nonneg_left (raw_small hp psmall) (factor_nonneg c)).trans
          ((factor_bound (by omega) _).trans
            (scaled_mono (small_parent (by omega) psmall hd eligible)))
      · have large : cutoff < p := by omega
        obtain ⟨m, hm⟩ := hd
        have hden : 0 < 2 * c := by omega
        have hlt : (cutoff + 1) / (2 * c) < m := by
          apply (Nat.div_lt_iff_lt_mul hden).mpr
          rw [Nat.mul_comm, ← hm]
          omega
        let t := 2 * c * ((cutoff + 1) / (2 * c) + 1) - 1
        have ht : 2 ≤ t := by dsimp [t]; rw [Nat.mul_add_one]; omega
        have ht_le : t ≤ p := by
          have h := Nat.mul_le_mul_left (2 * c) (show (cutoff + 1) / (2 * c) + 1 ≤ m by omega)
          dsimp [t]; omega
        rw [show rawLevel absent k p b = tailRatio p by simp [rawLevel, psmall]]
        exact (mul_le_mul_of_nonneg_left ((tail_anti ht ht_le).trans (tail_bound_scaled ht)) (factor_nonneg c)).trans
          ((factor_bound (p := c) (by omega) (universalWeight t)).trans
            (scaled_mono (large_parent_seed absent k b c)))
    · have plarge : ¬ p ≤ cutoff := by omega
      simpa [rawLevel, plarge, csmall] using factor_tail_step hc hpc
  have raw_single {absent p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
      factor p ≤ rawLevel absent k p (costAux 10 (p + 1)) := by
    by_cases hT : p ≤ cutoff
    · cases k with
      | zero => simpa [rawLevel] using factor_le_tail hp
      | succ k =>
        let t := 2 * p * ((cutoff + 1) / (2 * p) + 1) - 1
        have ht : 2 ≤ t := by dsimp [t]; rw [Nat.mul_add_one]; omega
        have ht' : (1 : ℚ) < t := by exact_mod_cast ht
        have h1 : 1 ≤ tailRatio t := by
          apply (le_div_iff₀ (by linarith : (0 : ℚ) < t - 1)).mpr; linarith
        have hbase := mul_le_mul_of_nonneg_left (h1.trans (tail_bound_scaled ht)) (factor_nonneg p)
        rw [mul_one] at hbase
        simp only [rawLevel, hT, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hseed := large_parent_seed absent k 0 p
        rw [Nat.add_zero] at hseed
        exact hbase.trans ((factor_bound (p := p) (by omega) (universalWeight t)).trans
          (scaled_mono hseed))
    · simpa [rawLevel, hT] using factor_le_tail hp
  have allocated_product (absent depth : ℕ) (P : Finset ℕ) (g : ℕ → ℕ)
      (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2 * g p ∣ p + 1)
      (grow : ∀ p ∈ P, g p ∈ P → 2 * g p ≤ p + 1)
      (uniq_g : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r) :
      ∃ b : ℕ → ℕ, (∑ q ∈ P.filter (fun q => g q ∉ P), b q) =
          ∑ p ∈ P, costAux 10 (p + 1) ∧
        (∀ q ∈ P.filter (fun q => g q ∉ P), costAux 10 (q + 1) ≤ b q) ∧
        (∏ p ∈ P, factor p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), rawLevel absent depth q (b q) := by
    let R := rawLevel absent
    obtain ⟨b, heq, hown, hm⟩ := OMA.ChainBudget.path_bound_with_leaf_cost g (fun p => costAux 10 (p + 1))
      factor (bestLevel R depth) P
      (fun p hp hgp => by have := grow p hp hgp; have := lower _ hgp; omega)
      uniq_g (fun p _ => factor_nonneg p)
      (fun p hp b => le_bestLevel R (fun _ => raw_nonneg (lower p hp)) depth)
      (fun p hp => le_bestLevel R (raw_single (lower p hp)) depth)
      (fun p hp hgp b => bestLevel_step R (factor_nonneg _)
        (by simpa [R, rawLevel] using factor_tail_step (lower _ hgp) (grow p hp hgp))
        (raw_step (lower _ hgp) (grow p hp hgp) (dvd p hp hgp) (elig p hp)) depth)
    refine ⟨b, heq, hown, hm.trans ?_⟩
    apply Finset.prod_le_prod
    · intro q hq
      exact le_bestLevel R
        (fun _ => raw_nonneg (lower q (Finset.mem_filter.mp hq).1)) depth
    · exact fun q _ => bestLevel_le R depth q (b q)
  have rowFor_at {absent p h : ℕ} (hh : h < 10) :
      (rowFor absent p)[h]! = chain absent 8 p h := by
    simp [rowFor, getElem!_pos, hh]
  have extend_keep (old row : List ℕ) {b : ℕ} (hb : b < 10) :
      old[b]! ≤ (extend old row)[b]! := by
    simpa [extend, getElem!_pos, hb] using
      (maxBelow_seed (fun h => ceilDiv (old[b - h]! * row[h]!) scale) (b + 1) old[b]!)
  have extend_pick (old row : List ℕ) {b h : ℕ} (hh : h ≤ b) (hb : b < 10) :
      ceilDiv (old[b - h]! * row[h]!) scale ≤ (extend old row)[b]! := by
    simpa [extend, getElem!_pos, hb] using
      (maxBelow_at (fun h => ceilDiv (old[b - h]! * row[h]!) scale)
        (show h < b + 1 by omega) old[b]!)
  have scaled_nonneg (m : ℕ) : 0 ≤ scaled m := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  have scaled_mul (x y : ℕ) :
      scaled x * scaled y ≤ scaled (ceilDiv (x * y) scale) := by
    have h : (x : ℚ) * y ≤ (ceilDiv (x * y) scale : ℚ) * scale := by
      exact_mod_cast ceilDiv_upper (x * y) (show 0 < scale by decide)
    calc
      _ = ((x : ℚ) * y / scale) / scale := by unfold scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ scale_pos).mpr h) scale_pos.le
  have small_leaf_product (absent : ℕ) (b : ℕ → ℕ) (todo : List ℕ) (Q : Finset ℕ)
      (old : List ℕ) (r : ℕ) (sub : ∀ p ∈ Q, p ∈ todo) (cap : r + ∑ q ∈ Q, b q < 10) :
      scaled old[r]! * (∏ q ∈ Q, scaled (chain absent 8 q (b q))) ≤
        scaled ((todo.foldl (fun t p => extend t (rowFor absent p)) old)[r + ∑ q ∈ Q, b q]!) := by
    classical
    induction todo generalizing Q old r with
    | nil =>
      have : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by simpa using sub q hq)
      subst Q; simp
    | cons p todo ih =>
      let t := extend old (rowFor absent p)
      change _ ≤ scaled ((todo.foldl (fun a q => extend a (rowFor absent q)) t)[_]!)
      by_cases hp : p ∈ Q
      · have hs := Finset.add_sum_erase Q b hp
        have sub' : ∀ q ∈ Q.erase p, q ∈ todo := by
          intro q hq
          exact (List.mem_cons.mp (sub q (Finset.mem_of_mem_erase hq))).resolve_left
            (Finset.ne_of_mem_erase hq)
        have hcap : r + b p + ∑ q ∈ Q.erase p, b q < 10 := by omega
        have hr : r + b p < 10 := by omega
        have hd := extend_pick old (rowFor absent p) (show b p ≤ r + b p by omega) hr
        rw [Nat.add_sub_cancel, rowFor_at (show b p < 10 by omega)] at hd
        have hfirst := (scaled_mul old[r]! (chain absent 8 p (b p))).trans (scaled_mono hd)
        have hrest := ih (Q.erase p) t (r + b p) sub' hcap
        rw [← Finset.mul_prod_erase Q (fun q => scaled (chain absent 8 q (b q))) hp, ← mul_assoc]
        have hnon : 0 ≤ ∏ q ∈ Q.erase p, scaled (chain absent 8 q (b q)) :=
          Finset.prod_nonneg fun _ _ => scaled_nonneg _
        exact (mul_le_mul_of_nonneg_right hfirst hnon).trans
          ((by simpa only [Nat.add_assoc, hs] using hrest) : _)
      · have sub' : ∀ q ∈ Q, q ∈ todo := by
          intro q hq
          exact (List.mem_cons.mp (sub q hq)).resolve_left (fun e => hp (e ▸ hq))
        have hnon : 0 ≤ ∏ q ∈ Q, scaled (chain absent 8 q (b q)) :=
          Finset.prod_nonneg fun _ _ => scaled_nonneg _
        exact (mul_le_mul_of_nonneg_right (scaled_mono
          (extend_keep old (rowFor absent p) (show r < 10 by omega))) hnon).trans
          (ih Q t r sub' cap)
  let smallTable (absent : ℕ) : List ℕ :=
    (leaves absent).foldl (fun t p => extend t (rowFor absent p)) (List.replicate 10 scale)
  have small_at_budget {absent : ℕ} (Q : Finset ℕ) (b : ℕ → ℕ) {u : ℕ}
      (hu : u < 10) (hcost : ∑ q ∈ Q, b q ≤ u) (sub : ∀ p ∈ Q, p ∈ leaves absent) :
      (∏ q ∈ Q, scaled (chain absent 8 q (b q))) ≤ scaled (smallTable absent)[u]! := by
    let r := u - ∑ q ∈ Q, b q
    have heq : r + ∑ q ∈ Q, b q = u := Nat.sub_add_cancel hcost
    have hr : r < 10 := by omega
    have h := small_leaf_product absent b (leaves absent) Q (List.replicate 10 scale) r sub (by omega)
    rw [heq] at h
    have hv : (List.replicate 10 scale)[r]! = scale := by
      rw [getElem!_pos (List.replicate 10 scale) r (by simpa only [List.length_replicate] using hr)]
      exact List.getElem_replicate _
    rw [hv, show scaled scale = 1 by exact div_self scale_pos.ne', one_mul] at h
    exact h
  have leaf_in_list {q absent i j : ℕ} (pos : 0 < i) (hsize : q ≤ cutoff)
      (hp : candidates absent q = true) (shape : q + 1 = 2 ^ i * 3 ^ j) : q ∈ leaves absent := by
    have h2 : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h3 : 0 < 3 ^ j := Nat.pow_pos (by decide)
    have hi : i ≤ 12 := by
      by_contra! nope
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ i by omega)
      have hle := Nat.le_mul_of_pos_right (2 ^ i) h3
      norm_num [cutoff] at hpow hsize
      omega
    have hj : j < 10 := by
      by_contra! nope
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) nope
      have hle := Nat.le_mul_of_pos_left (3 ^ j) h2
      norm_num [cutoff] at hpow hsize
      omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩, by simp [hsize, hp]⟩
    apply List.mem_map.mpr
    exact ⟨i - 1, List.mem_range.mpr (by omega), by rw [show i - 1 + 1 = i by omega, ← shape]; omega⟩
  have scaled_mul_ratio (m a : ℕ) {d : ℕ} (hd : 0 < d) :
      scaled m * ((a : ℚ) / d) ≤ scaled (ceilDiv (m * a) d) := by
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have h : (m : ℚ) * a ≤ (ceilDiv (m * a) d : ℚ) * d := by exact_mod_cast ceilDiv_upper (m * a) hd
    calc
      _ = ((m : ℚ) * a / d) / scale := by unfold scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hd').mpr h) scale_pos.le
  have large_leaf_product (table : List ℕ) (u m : ℕ) :
      scaled table[u]! * tailRatio (cutoff + 1) ^ m ≤ scaled (largeLeaves table (u + m)) := by
    induction m with
    | zero =>
      simp only [pow_zero, mul_one, Nat.add_zero]
      cases u with
      | zero => exact le_rfl
      | succ u => exact scaled_mono (le_max_left _ _)
    | succ m ih =>
      have hT : tailRatio (cutoff + 1) = ((cutoff + 2 : ℕ) : ℚ) / cutoff := by norm_num [tailRatio, cutoff]
      have hnn : 0 ≤ tailRatio (cutoff + 1) := by rw [hT]; positivity
      rw [pow_succ, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right ih hnn).trans
      rw [hT]
      exact (scaled_mul_ratio _ _ (by decide : 0 < cutoff)).trans
        (scaled_mono (le_max_right _ _))
  let tailEnvelope (a : ℕ) : ℚ := ((a : ℚ) + 1) / ((a : ℚ) - 3)
  have spaced_tail (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a) (floor : ∀ q ∈ Q, a ≤ q)
      (gap : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 2 * q + 1 ≤ r) :
      (∏ q ∈ Q, tailRatio q) ≤ tailEnvelope a := by
    classical
    induction Q using Finset.strongInductionOn generalizing a with
    | _ Q ih =>
      have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
      by_cases hQ : Q = ∅
      · subst Q; rw [Finset.prod_empty]
        exact (le_div_iff₀ (by linarith : (0 : ℚ) < a - 3)).mpr (by linarith)
      let q := Q.min' (Finset.nonempty_iff_ne_empty.mpr hQ)
      have hq : q ∈ Q := Q.min'_mem _
      have hqa := floor q hq
      have hq' : (a : ℚ) ≤ q := by exact_mod_cast hqa
      have hbnd := ih (Q.erase q) (Finset.erase_ssubset hq) (2 * q + 1) (by omega)
        (fun r hr => gap q hq r (Finset.mem_of_mem_erase hr)
          (lt_of_le_of_ne (Q.min'_le r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm))
        (fun x hx y hy h => gap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) h)
      rw [← Finset.mul_prod_erase Q tailRatio hq]
      have pos : 0 ≤ tailRatio q := div_nonneg (by positivity : 0 ≤ (q : ℚ) + 1) (by linarith)
      apply (mul_le_mul_of_nonneg_left hbnd pos).trans
      calc
        _ ≤ tailEnvelope q := by
          unfold tailEnvelope tailRatio
          push_cast
          rw [div_mul_div_comm]
          apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
          nlinarith
        _ ≤ tailEnvelope a := by
          unfold tailEnvelope
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          nlinarith
  have mersenne_tail (M : Finset ℕ) (large : ∀ p ∈ M, cutoff < p)
      (shape : ∀ p ∈ M, ∃ k : ℕ, p + 1 = 2 ^ k) :
      (∏ p ∈ M, tailRatio p) ≤ (1024 : ℚ) / 1023 := by
    apply (spaced_tail M 4095 (by decide) ?_ ?_).trans (by norm_num [tailEnvelope])
    · intro p hp
      obtain ⟨k, eq⟩ := shape p hp
      have hk : 12 ≤ k := by
        by_contra! nope
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 11 by omega)
        have hbig := large p hp
        norm_num [cutoff] at h hbig
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      norm_num at h; omega
    · intro p hp r hr hpr
      obtain ⟨i, hi⟩ := shape p hp
      obtain ⟨j, hj⟩ := shape r hr
      have hij : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ j by omega)
      rw [pow_succ] at h
      omega
  let finalMass (absent : ℕ) : ℕ := ceilDiv (largeLeaves (smallTable absent) 9 * 1024) 1023
  have cost_pos_of_three {m : ℕ} (hd : 3 ∣ m) : 1 ≤ costAux 10 m := by
    change 1 ≤ if m % 3 == 0 then 1 + costAux 9 (m / 3) else 0
    simp [Nat.mod_eq_zero_of_dvd hd]
  have terminal_product (absent : ℕ) (L : Finset ℕ) (b : ℕ → ℕ)
      (hp : ∀ q ∈ L, 2 ≤ q) (eligible : ∀ q ∈ L, candidates absent q = true)
      (shape : ∀ q ∈ L, ∃ i j : ℕ, 0 < i ∧ q + 1 = 2 ^ i * 3 ^ j)
      (own : ∀ q ∈ L, costAux 10 (q + 1) ≤ b q) (budget : ∑ q ∈ L, b q ≤ 9) :
      (∏ q ∈ L, rawLevel absent 8 q (b q)) ≤ scaled (finalMass absent) := by
    classical
    let S := L.filter (fun q => q ≤ cutoff)
    let G := L.filter (fun q => ¬ q ≤ cutoff)
    let mers (q : ℕ) := ∃ k : ℕ, q + 1 = 2 ^ k
    let M := G.filter mers
    let U := G.filter (fun q => ¬ mers q)
    let T := smallTable absent
    have sL : S ⊆ L := Finset.filter_subset _ _
    have gL : G ⊆ L := Finset.filter_subset _ _
    have mG : M ⊆ G := Finset.filter_subset _ _
    have uG : U ⊆ G := Finset.filter_subset _ _
    have gross : U.card ≤ ∑ q ∈ G, b q := by
      calc U.card = ∑ _q ∈ U, 1 := by simp
           _ ≤ ∑ q ∈ U, b q := by
             apply Finset.sum_le_sum
             intro q hq
             have hqL := gL (uG hq)
             obtain ⟨i, j, hi, heq⟩ := shape q hqL
             cases j with
             | zero => exact False.elim ((Finset.mem_filter.mp hq).2 ⟨i, by simpa using heq⟩)
             | succ j =>
               apply (cost_pos_of_three ?_).trans (own q hqL)
               rw [heq, pow_succ, ← Nat.mul_assoc]
               exact Nat.dvd_mul_left _ _
           _ ≤ ∑ q ∈ G, b q := Finset.sum_le_sum_of_subset_of_nonneg uG (by simp)
    have splitCost : (∑ q ∈ S, b q) + ∑ q ∈ G, b q = ∑ q ∈ L, b q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hu : U.card ≤ 9 := by omega
    have small : (∏ q ∈ S, rawLevel absent 8 q (b q)) ≤ scaled T[9 - U.card]! := by
      apply (Finset.prod_le_prod ?_ ?_).trans
        (small_at_budget S b (by omega) (by omega) ?_)
      · exact fun q hq => raw_nonneg (hp q (sL hq))
      · exact fun q hq => raw_small (hp q (sL hq)) (Finset.mem_filter.mp hq).2
      · intro q hq
        obtain ⟨i, j, hi, heq⟩ := shape q (sL hq)
        exact leaf_in_list hi (Finset.mem_filter.mp hq).2 (eligible q (sL hq)) heq
    have raw_eq (q : ℕ) (hq : q ∈ G) : rawLevel absent 8 q (b q) = tailRatio q := by
      simp [rawLevel, (Finset.mem_filter.mp hq).2]
    have mBound : (∏ q ∈ M, rawLevel absent 8 q (b q)) ≤ (1024 : ℚ) / 1023 := by
      rw [Finset.prod_congr rfl (fun q hq => raw_eq q (mG hq))]
      exact mersenne_tail _ (fun q hq => lt_of_not_ge (Finset.mem_filter.mp (mG hq)).2)
        (fun _ hq => (Finset.mem_filter.mp hq).2)
    have uBound : (∏ q ∈ U, rawLevel absent 8 q (b q)) ≤ tailRatio (cutoff + 1) ^ U.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · exact fun q hq => raw_nonneg (hp q (gL (uG hq)))
      · intro q hq
        rw [raw_eq q (uG hq)]
        exact tail_anti (by decide) (Nat.lt_of_not_ge (Finset.mem_filter.mp (uG hq)).2)
    have uPos : 0 ≤ ∏ q ∈ U, rawLevel absent 8 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (uG hq)))
    have mPos : 0 ≤ ∏ q ∈ M, rawLevel absent 8 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (mG hq)))
    have su := (mul_le_mul small uBound uPos (scaled_nonneg _)).trans
      (large_leaf_product T (9 - U.card) U.card)
    rw [Nat.sub_add_cancel hu] at su
    have all := (mul_le_mul su mBound mPos (scaled_nonneg _)).trans
      (scaled_mul_ratio (largeLeaves T 9) 1024 (by decide : 0 < 1023))
    have parts (f : ℕ → ℚ) : (∏ q ∈ L, f q) =
        ((∏ q ∈ S, f q) * (∏ q ∈ U, f q)) * (∏ q ∈ M, f q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ≤ cutoff) f]
      change (∏ q ∈ S, f q) * (∏ q ∈ G, f q) = _
      rw [← Finset.prod_filter_mul_prod_filter_not G mers f]
      change (∏ q ∈ S, f q) * ((∏ q ∈ M, f q) * (∏ q ∈ U, f q)) = _
      ac_rfl
    rw [parts]
    exact all
  have normalized_obstruction (absent a : ℕ) (P : Finset ℕ) (g : ℕ → ℕ)
      (ha : 14 ≤ a) (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2 * g p ∣ p + 1)
      (grow : ∀ p ∈ P, g p ∈ P → 2 * g p ≤ p + 1)
      (uniq_g : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
      (shape : ∀ q ∈ P, g q ∉ P → ∃ i j : ℕ, 0 < i ∧ q + 1 = 2 ^ i * 3 ^ j)
      (budget : ∑ p ∈ P, costAux 10 (p + 1) ≤ 9)
      (num : bound absent < 2 * scale) :
      (1 + 1 / (2 : ℚ) ^ a) * (2 ^ 15 / 3 ^ 9) * (∏ p ∈ P, factor p) < 2 := by
    obtain ⟨b, hs, hown, hm⟩ := allocated_product absent 8 P g lower elig dvd grow uniq_g
    let L := P.filter (fun q => g q ∉ P)
    have sub : L ⊆ P := Finset.filter_subset _ _
    have terminal := terminal_product absent L b (fun q hq => lower q (sub hq))
      (fun q hq => elig q (sub hq)) (fun q hq => shape q (sub hq) (Finset.mem_filter.mp hq).2)
      hown (hs.le.trans budget)
    have hp := hm.trans terminal
    let D : ℚ := ((2 ^ 15 * (2 ^ 14 + 1) : ℕ) : ℚ) / ((3 ^ 9 * 2 ^ 14 : ℕ) : ℚ)
    have hd : (1 + 1 / (2 : ℚ) ^ a) * (2 ^ 15 / 3 ^ 9) ≤ D := by
      have inv := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 14)
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha)
      calc _ ≤ (1 + 1 / (2 : ℚ) ^ 14) * (2 ^ 15 / 3 ^ 9) :=
              mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℚ)) inv) (by norm_num)
           _ = D := by norm_num [D]
    have hpos : 0 ≤ ∏ p ∈ P, factor p := Finset.prod_nonneg (fun p _ => factor_nonneg p)
    have hmass := mul_le_mul hd hp hpos (by norm_num [D] : 0 ≤ D)
    have end_eq : bound absent = ceilDiv (finalMass absent * (2 ^ 15 * (2 ^ 14 + 1))) (3 ^ 9 * 2 ^ 14) := by
      change ceilDiv ((finalMass absent * 2 ^ 15) * (2 ^ 14 + 1)) _ = _
      rw [Nat.mul_assoc]
    have hout : D * scaled (finalMass absent) ≤ scaled (bound absent) := by
      rw [end_eq, mul_comm]
      exact scaled_mul_ratio (finalMass absent) (2 ^ 15 * (2 ^ 14 + 1)) (by decide : 0 < 3 ^ 9 * 2 ^ 14)
    apply (hmass.trans hout).trans_lt
    apply (div_lt_iff₀ scale_pos).mpr
    exact_mod_cast num
  have no31_numeric : bound (31 * 43 * 47 * 53 * 71) = 1992012739559 := by decide +kernel
  have no23_numeric : bound (23 * 43 * 47 * 53 * 71) = 1992636103654 := by decide +kernel
  obtain ⟨P, sub, prime, E, budget⟩ := OMA.E1052.Thirteen.saturated hn unique he
  have ha14 : 14 ≤ padicValNat 2 n := by
    have cp : (2 ^ 15 : ℕ).Coprime (3 ^ 9 * (∏ p ∈ P, p)) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right (by decide : Nat.Coprime 2 (3 ^ 9))
      exact Nat.Coprime.prod_right (fun p hp =>
        (Nat.coprime_primes Nat.prime_two (prime p hp).1).mpr (prime p hp).2.1.symm)
    have dv : 2 ^ 15 ∣ 2 ^ (padicValNat 2 n + 1) * (3 ^ 9 * (∏ p ∈ P, p)) := by
      rw [← mul_assoc, ← E]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    have val := Nat.le_of_dvd (by positivity : 0 < 2 ^ (padicValNat 2 n + 1)) (cp.dvd_of_dvd_mul_right dv)
    by_contra! low
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show padicValNat 2 n + 1 ≤ 14 by omega)
    omega
  have saturated_impossible : ∀ {absent : ℕ},
      (fixedProduct * absent).Coprime 2 → (fixedProduct * absent).Coprime 3 →
      (∀ p ∈ P, ¬ p ∣ absent) → bound absent < 2 * scale → False := by
    intro absent c2 c3 avoid num
    classical
    have pr (p : ℕ) (hp : p ∈ P) := (prime p hp).1
    have odd (p : ℕ) (hp : p ∈ P) : p % 2 = 1 :=
      ((pr p hp).eq_two_or_odd).resolve_left (prime p hp).2.1
    have even (p : ℕ) (hp : p ∈ P) : 2 ∣ p + 1 := by have := odd p hp; omega
    have lower (p : ℕ) (hp : p ∈ P) : 3 < p := by
      have h := (prime p hp).2.2
      have h2 := (prime p hp).2.1
      have h3 : p ≠ 3 := fun e => h (mem_insert.mpr (Or.inl e))
      have := (pr p hp).two_le
      omega
    have cp (p : ℕ) (hp : p ∈ P) : (fixedProduct * absent).Coprime p := by
      apply Nat.Coprime.symm
      apply (pr p hp).coprime_iff_not_dvd.mpr
      intro hd
      rcases (pr p hp).dvd_mul.mp hd with hd | hd
      · have h := (prime p hp).2.2
        simp only [mem_insert, mem_singleton] at h
        simp only [fixedProduct, (pr p hp).dvd_mul,
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 5),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 7),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 13),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 17),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 19),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 103),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 617),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 398581)] at hd
        tauto
      · exact avoid p hp hd
    have balanceCop : (fixedProduct * absent).Coprime (2 ^ (padicValNat 2 n + 1) * 3 ^ 9 * (∏ p ∈ P, p)) :=
      ((c2.pow_right _).mul_right (c3.pow_right _)).mul_right (Nat.Coprime.prod_right cp)
    have eligible (p : ℕ) (hp : p ∈ P) : candidates absent p = true := by
      apply candidate_of_prime (pr p hp) (lower p hp)
      have dv : p + 1 ∣ 2 ^ (padicValNat 2 n + 1) * 3 ^ 9 * (∏ p ∈ P, p) := by
        rw [← E]
        exact (dvd_prod_of_mem (fun x : ℕ => x + 1) hp).mul_left _
      exact ((cp p hp).mul_right (balanceCop.of_dvd_right dv)).symm.gcd_eq_one
    obtain ⟨closed, _, inject, _, _, _, _, _⟩ := facts (fun p hp => ⟨pr p hp, (prime p hp).2.1⟩)
      (prime_dvd_prime_pow (e := 9) Nat.prime_three) E
    obtain ⟨g, hg⟩ := exists_child {3}
    have mem (p : ℕ) (hp : p ∈ P) (h1 : g p ≠ 1) : g p ∈ P := by
      obtain ⟨hc, h2, h3⟩ := (hg p).2.2.1 h1
      exact closed _ hc h2 h3 p hp (hg p).1
    have edges (p : ℕ) (hp : p ∈ P) (hgP : g p ∈ P) : 2 * g p ∣ p + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two (pr _ hgP)).mpr (prime _ hgP).2.1.symm)
        (even p hp) (hg p).1
    have inj (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (hgP : g p ∈ P) (heq : g p = g r) :
        p = r := by
      have nc : g p ≠ 1 := fun e => Nat.not_prime_one (e ▸ pr _ hgP)
      obtain ⟨hc, h2, h3⟩ := (hg p).2.2.1 nc
      exact inject _ hc h2 h3 p hp r hr (hg p).1 (heq ▸ (hg r).1)
    have shape (p : ℕ) (hp : p ∈ P) (terminal : g p ∉ P) :
        ∃ i j : ℕ, 0 < i ∧ p + 1 = 2 ^ i * 3 ^ j := by
      have eq : g p = 1 := by_contra fun h => terminal (mem p hp h)
      obtain ⟨i, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 3) (by omega)
        (fun c hc h2 hd => mem_singleton.mp ((hg p).2.1 eq c hc h2 hd))
      refine ⟨i, j, ?_, heq⟩
      by_contra! hi
      have iz : i = 0 := by omega
      rw [iz, pow_zero, one_mul] at heq
      have hd := even p hp
      rw [heq] at hd
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
    have charge : (∑ p ∈ P, costAux 10 (p + 1)) ≤ 9 :=
      (sum_le_sum (fun p hp => (Nat.prime_three.pow_dvd_iff_le_factorization
          (show p + 1 ≠ 0 by omega)).mp (costAux_dvd 10 (p + 1)))).trans budget
    have lt := normalized_obstruction absent (padicValNat 2 n) P g ha14 (fun p hp => (pr p hp).two_le)
      eligible edges (fun p hp hm => Nat.le_of_dvd (by omega) (edges p hp hm)) inj shape charge num
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
    have castE := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at castE
    rw [pow_succ (2 : ℚ) (padicValNat 2 n)] at castE
    have bad : (1 + 1 / (2 : ℚ) ^ (padicValNat 2 n)) * (2 ^ 15 / 3 ^ 9) * (∏ p ∈ P, factor p) = 2 := by
      simp only [factor, prod_div_distrib]
      field_simp
      linarith only [castE]
    exact (ne_of_lt lt) bad
  have hit : ∀ {k : ℕ}, (fixedProduct * k).Coprime 2 → (fixedProduct * k).Coprime 3 →
      bound k < 2 * scale → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ k := by
    intro k c2 c3 num
    by_contra! h
    exact saturated_impossible c2 c3
      (fun p hp hpk => h p (prime p hp).1 (Nat.dvd_of_mem_primeFactors (sub hp)) hpk) num
  refine ⟨ha14, ?_, ?_⟩
  · intro hno31
    obtain ⟨p, hp, hpn, hpk⟩ := hit (k := 31 * 43 * 47 * 53 * 71) (by decide) (by decide) (by rw [no31_numeric]; decide)
    simp only [hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 53),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 71)] at hpk
    rcases hpk with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact False.elim (hno31 hpn)
    · exact Or.inl hpn
    · exact Or.inr (Or.inl hpn)
    · exact Or.inr (Or.inr (Or.inl hpn))
    · exact Or.inr (Or.inr (Or.inr hpn))
  · intro hno23
    obtain ⟨p, hp, hpn, hpk⟩ := hit (k := 23 * 43 * 47 * 53 * 71) (by decide) (by decide) (by rw [no23_numeric]; decide)
    simp only [hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 53),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 71)] at hpk
    rcases hpk with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact False.elim (hno23 hpn)
    · exact Or.inl hpn
    · exact Or.inr (Or.inl hpn)
    · exact Or.inr (Or.inr (Or.inl hpn))
    · exact Or.inr (Or.inr (Or.inr hpn))

end

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn unique he h1 h2 h3 h11 h2331 h4 => ?_⟩
  have hnew := fermat_and_eight_exclusions hn unique he
  obtain ⟨ha14, hno31, hno23⟩ := forced_43_47_53_71_and_lower hn unique he
  have heven_dich : Even (padicValNat 2 n) →
      padicValNat 2 n % 16 = 8 ∨ 16384 ∣ padicValNat 2 n :=
    fun hev => even_mod16_or_16384 (by omega) hev h1 h2 hnew
  by_cases h23 : 23 ∣ n
  · by_cases h31 : 31 ∣ n
    · obtain ⟨hnot43, hnot257, hm14, hm16⟩ := both_23_31_consequences hn unique he h11 h23 h31
      have hev16384 : Even (padicValNat 2 n) → 16384 ∣ padicValNat 2 n :=
        fun hev => (heven_dich hev).resolve_left hm16
      exact (hA1 n hn unique he h1 h2 h3 h11 h23 h31 hnot43 hnot257 hm14 hm16 hev16384 h4 hnew).trans
        (le_max_left _ _)
    · exact (hA2 n hn unique he h1 h2 h3 h11 h23 h31 (hno31 h31) heven_dich h4 hnew).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · have h31 : 31 ∣ n := h2331.resolve_left h23
    exact (hA3 n hn unique he h1 h2 h3 h11 h23 h31 (hno23 h23) heven_dich h4 hnew).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R2
