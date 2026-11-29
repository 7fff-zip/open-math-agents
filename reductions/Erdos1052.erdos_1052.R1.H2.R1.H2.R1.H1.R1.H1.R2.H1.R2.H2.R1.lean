import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1.R2.H2
-- Credit: @usjpin
--
-- Notation as in the parent files: n unitary perfect, a = padicValNat 2 n, S the set of repeated
-- odd primes of n (admissible, so every element is at least 2100 and every odd prime of n below
-- 2100 is simple).  The step already knows the source of 31 (a prime p >= 3967 with 31 | p + 1),
-- of 3 (5), of 5 (19), of 7 (223) and of 223 (1783).  This file classifies the SOURCE OF 19,
-- orthogonally to the 31-source (parent) and 1783-source (sibling) reductions.
--
-- PROVED BELOW, no hypothesis needed (donor_class19):
--   19 || n, so exactly one component x^e + 1 of the balance equation is divisible by 19
--   (collision2).  Then e is odd (-1 is a non-residue mod 19; for x = 2 this contradicts 4 | a),
--   19 does not divide e (lifting the exponent), x is not one of the known simple primes
--   3, 5, 19, 223, 1783, and x = 1 mod 3 (3 | x + 1 would give 3 a second source next to 5).
--   Linear case 19 | x + 1: every odd prime r of x + 1 other than 19 and 31 is at least 651:
--     r < 152 is excluded by the hypothesis on small primes and by the collisions of 3, 5, 7 with
--     the sources 5, 19, 223; r = 223 collides with 1783; any other simple r <= 650 is excluded by
--     the abundancy bound (abund651: the components of 3, 5, 7, 19, 31, 223, 1783 and r would give
--     a product of (q + 1)/q at least 2).  Since 19^2 cannot divide x + 1, x + 1 = 38 k with k
--     coprime to 19, and either k >= 651, or k has only the primes 2 and 31 (smooth_2_31); the
--     fifteen such k <= 650 give 37, 151 (excluded below 152), 607 (abundancy) and composites.
--     So x >= 38 * 651 - 1 = 24737 (linear_min19).
--   Nonlinear case: x is repeated (x in S), ord_19(x^2) is 3 or 9 and divides e.
--
-- Also proved, and passed on to both steps as two extra premises:
--   small2100: every prime of n below 2100 is 2, 3, 5, 7, 19, 31, 223 or 1783 (the sources of 19
--     and 31 are at least 2100; induction on r with collisions; 127 is excluded);
--   fermat_core: if a = 16 mod 32 then 65537 | 2^a + 1 | 2n, and the exponent of 65537 in n is
--     divisible by 16 (so 65537 is in S): an odd exponent gives 3 a second source next to 5,
--     2 mod 4 gives 5 a second source next to 19 (5 | 65537^2 + 1), 4 mod 8 puts 17 | 65537^4 + 1
--     into n, 8 mod 16 puts 257 | 65537^8 + 1 into n (excluded by abund651).
--
-- H1 (OPEN): the step with a linear source x >= 24737 of 19 (x = p, the source of 31, is allowed).
-- H2 (OPEN): the step with a repeated source x in S of 19, ord_19(x^2) in {3, 9} dividing e.
-- Proving both proves the step.  No known unitary perfect number is in either family.
-- Collision and lifting-the-exponent arguments adapted from @survexman (parent), @jaredwilder
-- and @Pixelstorm44 (PR 42807); the smooth-number table technique from @Pixelstorm44.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

-- Two distinct components of the balance equation cannot share a simple odd prime.
theorem collision2 {n z w q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hw : w ∈ n.primeFactors) (hne : z ≠ w) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqs : ¬ q^2 ∣ n) (hdz : q ∣ z^n.factorization z+1)
    (hdw : q ∣ w^n.factorization w+1) : False := by
  have sub : ({z,w} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hw
  have hprod := Finset.prod_dvd_prod_of_subset ({z,w} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hdz : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hdw : q ∣ 1+w^n.factorization w)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

-- The exponent of the source of 19, and the order of its square modulo 19.
theorem donor_order19 {p e : ℕ} (hd : 19 ∣ p^e+1) (hsq : ¬ 19^2 ∣ p^e+1) :
    Odd e ∧ ¬ 19 ∣ e ∧
    (¬ 19 ∣ p+1 → (orderOf ((p : ZMod 19)^2) ∈ ({3,9} : Finset ℕ)) ∧
      orderOf ((p : ZMod 19)^2) ∣ e) := by
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (p : ZMod 19)^e = -1 := eq_neg_of_add_eq_zero_left hz
  have he : Odd e := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((p : ZMod 19)^u)^2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have he19 : ¬ 19 ∣ e := by
    rintro ⟨u, rfl⟩
    let y := p^u
    have hy : 19 ∣ y+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [y]
      push_cast
      rw [Nat.mul_comm 19 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hy0 : ¬ 19 ∣ y := by omega
    have hp19 : Odd (19 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp19 hy hy0 hp19
    rw [one_pow, padicValNat.self (by decide : 1 < 19)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 19) (Nat.succ_ne_zero y)).mp hy
    have ht2 : 2 ≤ padicValNat 19 (y^19+1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 19^2 ∣ y^19+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [y, ← pow_mul, Nat.mul_comm u 19] using hpow
  refine ⟨he,he19,?_⟩
  intro hlin
  have hp0 : (p : ZMod 19) ≠ 0 := by
    intro h
    rw [h, zero_pow he.pos.ne'] at hn
    norm_num at hn
  have pe : ((p : ZMod 19)^2)^e = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 e, pow_mul, hn]; norm_num
  have pf : ((p : ZMod 19)^2)^9 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hp0
  have dl := orderOf_dvd_of_pow_eq_one pf
  have dm := Nat.mem_divisors.mpr ⟨dl, by decide⟩
  rw [show (9 : ℕ).divisors = {1,3,9} by decide] at dm
  refine ⟨?_,orderOf_dvd_of_pow_eq_one pe⟩
  rcases Finset.mem_insert.mp dm with h | h
  · have hsq' := orderOf_eq_one_iff.mp h
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 19) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  · exact h

-- Abundancy: a simple prime of n outside {3, 5, 7, 19, 31, 223, 1783} is at least 651, since
-- (r + 1) * 49104814080 < 2 * r * 24590128605 forces r > 650.88.
theorem abund651 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h1783 : 1783 ∣ n) {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) (hrl : r < 2100)
    (hrA : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 1783) :
    651 ≤ r := by
  obtain ⟨hNS, hNb, K, K', P, hP, hK, hKK, E, hmem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.core_setup h hS hadm1 hadm2 h2
  have mem : ∀ q, q.Prime → q ≠ 2 → q ∣ n → q < 2100 → q ∈ P := fun q qp q2 qn ql =>
    (hmem q).mpr ⟨qp, q2, qn, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.big_notMem hNb ql⟩
  have hA : ({3,5,7,19,31,223,1783} : Finset ℕ) ⊆ P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem 3 (by norm_num) (by norm_num) h3 (by norm_num)
    · exact mem 5 (by norm_num) (by norm_num) h5 (by norm_num)
    · exact mem 7 (by norm_num) (by norm_num) h7 (by norm_num)
    · exact mem 19 (by norm_num) (by norm_num) h19 (by norm_num)
    · exact mem 31 (by norm_num) (by norm_num) h31 (by norm_num)
    · exact mem 223 (by norm_num) (by norm_num) h223 (by norm_num)
    · exact mem 1783 (by norm_num) (by norm_num) h1783 (by norm_num)
  have hrP := mem r hr hrA.1 hrn hrl
  have hrnot : r ∉ ({3,5,7,19,31,223,1783} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    clear * - hrA
    omega
  have key := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.abund_gap hP hNS hK hKK E hA hrP hrnot
  rw [show ∏ p ∈ ({3,5,7,19,31,223,1783} : Finset ℕ), (p+1) = 49104814080 by
      first | decide | norm_num | rfl,
    show ∏ p ∈ ({3,5,7,19,31,223,1783} : Finset ℕ), p = 24590128605 by
      first | decide | norm_num | rfl] at key
  clear * - key
  omega

-- The positive integers up to 650 whose only primes are 2 and 31.
set_option maxRecDepth 4000 in
theorem smooth_2_31 {t : ℕ} (hpos : 0 < t) (hle : t ≤ 650)
    (hf : ∀ q, q.Prime → q ∣ t → q = 2 ∨ q = 31) :
    t ∈ ([1, 2, 4, 8, 16, 31, 32, 62, 64, 124, 128, 248, 256, 496, 512] : List ℕ) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t = 1
    · subst t; decide
    have qp : t.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨b, hb⟩ := Nat.minFac_dvd t
    have bp : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, mul_zero] at hb; omega
      · exact h
    have bl : b < t := by
      have h2 := qp.two_le
      calc b = 1 * b := (one_mul b).symm
        _ < t.minFac * b := Nat.mul_lt_mul_of_pos_right (by omega) bp
        _ = t := hb.symm
    have bd : b ∣ t := ⟨t.minFac, by rw [mul_comm]; exact hb⟩
    have qm := hf t.minFac qp (Nat.minFac_dvd t)
    have bm := ih b bl bp (bl.le.trans hle) (fun r rp rd => hf r rp (rd.trans bd))
    have table : ∀ r ∈ ([2, 31] : List ℕ),
        ∀ u ∈ ([1, 2, 4, 8, 16, 31, 32, 62, 64, 124, 128, 248, 256, 496, 512] : List ℕ),
        r * u ≤ 650 →
        r * u ∈ ([1, 2, 4, 8, 16, 31, 32, 62, 64, 124, 128, 248, 256, 496, 512] : List ℕ) := by
      decide
    have hr : t.minFac ∈ ([2, 31] : List ℕ) := by
      rcases qm with h | h <;> simp [h]
    have := table t.minFac hr b bm (by rw [← hb]; exact hle)
    rwa [← hb] at this

-- A linear source of 19 whose successor has no odd prime below 651 other than 19 and 31.
theorem linear_min19 {x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (h19x : 19 ∣ x+1)
    (hfac : ∀ r, r.Prime → r ∣ x+1 → r = 2 ∨ r = 19 ∨ r = 31 ∨ 651 ≤ r)
    (h19sq : ¬ 19^2 ∣ x+1) (h37 : x ≠ 37) (h151 : x ≠ 151) (h607 : x ≠ 607) :
    24737 ≤ x := by
  by_contra! hlt
  have ho := Nat.odd_iff.mp (hx.odd_of_ne_two hx2)
  obtain ⟨k, hk⟩ : 38 ∣ x+1 := by omega
  have kpos : 0 < k := by omega
  have kle : k ≤ 650 := by omega
  have kf : ∀ q, q.Prime → q ∣ k → q = 2 ∨ q = 31 := by
    intro q qp qd
    have qd' : q ∣ x+1 := by rw [hk]; exact Dvd.dvd.mul_left qd 38
    rcases hfac q qp qd' with h | h | h | h
    · exact Or.inl h
    · exfalso
      apply h19sq
      obtain ⟨j, hj⟩ := qd
      exact ⟨2*j, by rw [hk, hj, h]; ring⟩
    · exact Or.inr h
    · have := Nat.le_of_dvd kpos qd
      omega
  have ht := smooth_2_31 kpos kle kf
  have key : ∀ k ∈ ([1, 2, 4, 8, 16, 31, 32, 62, 64, 124, 128, 248, 256, 496, 512] : List ℕ),
      (38*k-1).Prime → 38*k-1 = 37 ∨ 38*k-1 = 151 ∨ 38*k-1 = 607 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have := key k ht (by rw [show 38*k-1 = x by omega]; exact hx)
  omega

-- The source of 19: a linear source at least 24737, or a repeated source of order 3 or 9.
theorem donor_class19 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hb : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h2 : 2 ∣ n) (h4 : 4 ∣ padicValNat 2 n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h1783 : 1783 ∣ n)
    (hlo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) :
    (∃ x ∈ n.primeFactors, 19 ∣ x^n.factorization x+1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ 19 ∣ x+1 ∧ 24737 ≤ x) ∨
    (∃ x ∈ S, 19 ∣ x^n.factorization x+1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ ¬ 19 ∣ x+1 ∧
      orderOf ((x : ZMod 19)^2) ∈ ({3,9} : Finset ℕ) ∧
      orderOf ((x : ZMod 19)^2) ∣ n.factorization x) := by
  have nz := hn.2.ne'
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1, ha z hz⟩) hb
  have simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp, q2, qs⟩))
  have one {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q qp q2 ql
    rw [qp.pow_dvd_iff_le_factorization nz] at hs
    have hp := qp.factorization_pos_of_dvd nz qd
    clear * - hs hp
    omega
  have mem {q : ℕ} (qp : q.Prime) (qd : q ∣ n) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨qp, qd, nz⟩
  have hprod : 19 ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact h19.mul_left _
  obtain ⟨x, xm, hd⟩ :=
    (Nat.Prime.prime (show Nat.Prime 19 by norm_num)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have xp := Nat.prime_of_mem_primeFactors xm
  have xn := Nat.dvd_of_mem_primeFactors xm
  have component : x^n.factorization x+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (x^n.factorization x) 1]
    exact Finset.dvd_prod_of_mem _ xm
  have hsq : ¬ 19^2 ∣ x^n.factorization x+1 := fun h =>
    simple 19 (by norm_num) (by decide) (by decide)
      ((show (19^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  obtain ⟨odd, ne19, nonlin⟩ := donor_order19 hd hsq
  have x2 : x ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at odd
    obtain ⟨u, hu⟩ := odd
    clear * - h4 hu
    omega
  have notsimple {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n)
      (hq : ¬ 19 ∣ q+1) : x ≠ q := by
    rintro rfl
    rw [one qp q2 ql qd, pow_one] at hd
    exact hq hd
  have x3 : x ≠ 3 := notsimple (by norm_num) (by decide) (by decide) h3 (by decide)
  have x5 : x ≠ 5 := notsimple (by norm_num) (by decide) (by decide) h5 (by decide)
  have x19 : x ≠ 19 := notsimple (by norm_num) (by decide) (by decide) h19 (by decide)
  have x223 : x ≠ 223 := notsimple (by norm_num) (by decide) (by decide) h223 (by decide)
  have x1783 : x ≠ 1783 := notsimple (by norm_num) (by decide) (by decide) h1783 (by decide)
  have suc : x+1 ∣ x^n.factorization x+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  have coll {q w : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (wp : w.Prime) (w2 : w ≠ 2)
      (wl : w < 2100) (wn : w ∣ n) (hxw : x ≠ w) (hqw : q ∣ w+1) : ¬ q ∣ x+1 := fun h =>
    collision2 hn xm (mem wp wn) hxw qp q2 (simple q qp q2 ql) (h.trans suc)
      (by rw [one wp w2 wl wn, pow_one]; exact hqw)
  have n3 : ¬ 3 ∣ x+1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h5 x5 (by decide)
  have n5 : ¬ 5 ∣ x+1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h19 x19 (by decide)
  have n7 : ¬ 7 ∣ x+1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h223 x223 (by decide)
  have n223 : ¬ 223 ∣ x+1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h1783 x1783 (by decide)
  have hx3 : ¬ 3 ∣ x := fun h => x3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) xp).mp h).symm
  have hmod3 : x % 3 = 1 := by clear * - hx3 n3; omega
  by_cases hlin : 19 ∣ x+1
  · left
    refine ⟨x, xm, hd, odd, ne19, hmod3, hlin, ?_⟩
    apply linear_min19 xp x2 hlin
    · intro r rp rd
      by_cases r2 : r = 2
      · exact Or.inl r2
      by_cases r19 : r = 19
      · exact Or.inr (Or.inl r19)
      by_cases r31 : r = 31
      · exact Or.inr (Or.inr (Or.inl r31))
      right; right; right
      have rn : r ∣ n := by
        have : r ∣ 2*n := (rd.trans suc).trans component
        exact ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left this
      by_contra! rl
      by_cases r152 : r < 152
      · rcases hlo r rp rn r152 with h | h | h | h | h | h
        · exact r2 h
        · subst h; exact n3 rd
        · subst h; exact n5 rd
        · subst h; exact n7 rd
        · exact r19 h
        · exact r31 h
      · have r223 : r ≠ 223 := by
          rintro rfl
          exact n223 rd
        have := abund651 hn hS ha hb h2 h3 h5 h7 h19 h31 h223 h1783 rp rn (by clear * - rl; omega)
          ⟨r2, by clear * - r152; omega, by clear * - r152; omega, by clear * - r152; omega, r19,
            r31, r223, by clear * - rl; omega⟩
        clear * - this rl
        omega
    · exact fun h => simple 19 (by norm_num) (by decide) (by decide)
        ((show (19^2).Coprime 2 by decide).dvd_of_dvd_mul_left ((h.trans suc).trans component))
    · rintro rfl
      have := hlo 37 xp xn (by decide)
      clear * - this
      omega
    · rintro rfl
      have := hlo 151 xp xn (by decide)
      clear * - this
      omega
    · rintro rfl
      have := abund651 hn hS ha hb h2 h3 h5 h7 h19 h31 h223 h1783 xp xn (by decide)
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      clear * - this
      omega
  · right
    have he : 2 ≤ n.factorization x := by
      have pos := xp.factorization_pos_of_dvd nz xn
      by_contra! h
      have he1 : n.factorization x = 1 := by clear * - pos h; omega
      exact hlin (by simpa [he1] using hd)
    exact ⟨x, (hS x).mpr ⟨xp, x2, (xp.pow_dvd_iff_le_factorization nz).mpr he⟩,
      hd, odd, ne19, hmod3, hlin, (nonlin hlin).1, (nonlin hlin).2⟩

-- Every prime of n below 2100 is 2, 3, 5, 7, 19, 31, 223 or 1783, once the sources x of 19 and
-- p of 31 are known to be at least 2100.  By strong induction on r: an odd prime c of r + 1 is a
-- smaller prime of n, so one of the list, and then r would be a second source of c (next to 5,
-- 19, 223, x, p, 1783 for c = 3, 5, 7, 19, 31, 223; c = 1783 would force r >= 3565).  So r + 1 is
-- a power of 2, r is 3, 7, 31 or 127, and 127 does not divide n.
theorem small2100 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hb : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h1783 : 1783 ∣ n)
    (hlo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    {x p : ℕ} (xm : x ∈ n.primeFactors) (hx : 19 ∣ x^n.factorization x+1) (hx2100 : 2100 ≤ x)
    (pm : p ∈ n.primeFactors) (hp : 31 ∣ p^n.factorization p+1) (hp2100 : 2100 ≤ p) :
    ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 1783 := by
  have nz := hn.2.ne'
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1, ha z hz⟩) hb
  have simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp, q2, qs⟩))
  have one {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q qp q2 ql
    rw [qp.pow_dvd_iff_le_factorization nz] at hs
    have hp := qp.factorization_pos_of_dvd nz qd
    clear * - hs hp
    omega
  have mem {q : ℕ} (qp : q.Prime) (qd : q ∣ n) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨qp, qd, nz⟩
  have coll {r w c : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 2100) (rn : r ∣ n)
      (wm : w ∈ n.primeFactors) (hrw : r ≠ w) (cp : c.Prime) (c2 : c ≠ 2) (cl : c < 2100)
      (hcr : c ∣ r+1) (hcw : c ∣ w^n.factorization w+1) : False :=
    collision2 hn (mem rp rn) wm hrw cp c2 (simple c cp c2 cl)
      (by rw [one rp r2 rl rn, pow_one]; exact hcr) hcw
  have simple_succ {w : ℕ} (wp : w.Prime) (w2 : w ≠ 2) (wl : w < 2100) (wn : w ∣ n) :
      w^n.factorization w+1 = w+1 := by
    rw [one wp w2 wl wn, pow_one]
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rp rn rl
    by_cases r2 : r = 2
    · exact Or.inl r2
    by_contra hnot
    have rsucc : r + 1 ∣ 2 * n := by
      have h1 : r^n.factorization r + 1 ∣ 2*n := by
        rw [← prod_eq_two_mul hn, Nat.add_comm (r^n.factorization r) 1]
        exact Finset.dvd_prod_of_mem _ (mem rp rn)
      rwa [one rp r2 rl rn, pow_one] at h1
    have nodd : ∀ c, c.Prime → c ∣ r+1 → c = 2 := by
      intro c cp cd
      by_contra c2
      have cn : c ∣ n :=
        ((Nat.coprime_primes cp Nat.prime_two).mpr c2).dvd_of_dvd_mul_left (cd.trans rsucc)
      have cle : 2 * c ≤ r + 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le cp c2 rp r2 cd
      have c2' := cp.two_le
      rcases ih c (by clear * - cle c2'; omega) cp cn (by clear * - cle c2' rl; omega) with h | h | h | h | h | h | h | h
      · exact c2 h
      · subst h
        exact coll rp r2 rl rn (mem (by norm_num) h5) (by clear * - hnot; omega) (by norm_num) (by norm_num)
          (by norm_num) cd (by rw [simple_succ (by norm_num) (by norm_num) (by norm_num) h5]; norm_num)
      · subst h
        exact coll rp r2 rl rn (mem (by norm_num) h19) (by clear * - hnot; omega) (by norm_num) (by norm_num)
          (by norm_num) cd (by rw [simple_succ (by norm_num) (by norm_num) (by norm_num) h19]; norm_num)
      · subst h
        exact coll rp r2 rl rn (mem (by norm_num) h223) (by clear * - hnot; omega) (by norm_num) (by norm_num)
          (by norm_num) cd (by rw [simple_succ (by norm_num) (by norm_num) (by norm_num) h223]; norm_num)
      · subst h
        exact coll rp r2 rl rn xm (by clear * - rl hx2100; omega) (by norm_num) (by norm_num) (by norm_num) cd hx
      · subst h
        exact coll rp r2 rl rn pm (by clear * - rl hp2100; omega) (by norm_num) (by norm_num) (by norm_num) cd hp
      · subst h
        exact coll rp r2 rl rn (mem (by norm_num) h1783) (by clear * - hnot; omega) (by norm_num) (by norm_num)
          (by norm_num) cd
          (by rw [simple_succ (by norm_num) (by norm_num) (by norm_num) h1783]; norm_num)
      · clear * - h cle rl
        omega
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (show r + 1 ≠ 0 from Nat.succ_ne_zero r)
    have m1 : m = 1 := by
      by_contra hm1
      have mp := Nat.minFac_prime hm1
      have md : m.minFac ∣ r + 1 := by rw [hkm]; exact Dvd.dvd.mul_left (Nat.minFac_dvd m) _
      have h2m := nodd _ mp md
      have m2 : 2 ∣ m := by rw [← h2m]; exact Nat.minFac_dvd m
      obtain ⟨j, hj⟩ := hm
      clear * - hj m2
      omega
    rw [m1, mul_one] at hkm
    rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_small rp hkm (by clear * - rl; omega) with h | h | h | h
    · clear * - h hnot
      omega
    · clear * - h hnot
      omega
    · clear * - h hnot
      omega
    · subst h
      have := hlo 127 rp rn (by norm_num)
      clear * - this
      omega

-- 65537 divides 2^m + 1 when m = 16 mod 32.
theorem dvd_65537 {m : ℕ} (h : m % 32 = 16) : 65537 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 32 * k + 16 := ⟨m / 32, by omega⟩
  have h1 : (2 ^ 32) ^ k % 65537 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

-- Small factors of 65537^e + 1 according to the 2-adic valuation of e.
theorem f3 {e : ℕ} (h : e % 2 = 1) : 3 ∣ 65537 ^ e + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  have h1 : (65537 ^ 2) ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

theorem f5 {e : ℕ} (h : e % 4 = 2) : 5 ∣ 65537 ^ e + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 4 * k + 2 := ⟨e / 4, by omega⟩
  have h1 : (65537 ^ 4) ^ k % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

theorem f17 {e : ℕ} (h : e % 8 = 4) : 17 ∣ 65537 ^ e + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 8 * k + 4 := ⟨e / 8, by omega⟩
  have h1 : (65537 ^ 8) ^ k % 17 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

theorem f257 {e : ℕ} (h : e % 16 = 8) : 257 ∣ 65537 ^ e + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 16 * k + 8 := ⟨e / 16, by omega⟩
  have h1 : (65537 ^ 16) ^ k % 257 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

-- If a = 16 mod 32 then 65537 | 2^a + 1, so 65537 | n; its exponent is even (else 3 would get a
-- second source next to 5), not 2 mod 4 (5 would get a second source next to 19), not 4 mod 8
-- (17 | 65537^4 + 1) and not 8 mod 16 (257 | 65537^8 + 1, excluded by abundancy).
theorem fermat_core {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hb : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h1783 : 1783 ∣ n)
    (hlo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h32 : padicValNat 2 n % 32 = 16) :
    65537 ∈ S ∧ 16 ∣ n.factorization 65537 := by
  have nz := hn.2.ne'
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1, ha z hz⟩) hb
  have simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp, q2, qs⟩))
  have one {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q qp q2 ql
    rw [qp.pow_dvd_iff_le_factorization nz] at hs
    have hp := qp.factorization_pos_of_dvd nz qd
    clear * - hs hp
    omega
  have mem {q : ℕ} (qp : q.Prime) (qd : q ∣ n) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨qp, qd, nz⟩
  have comp {q : ℕ} (qm : q ∈ n.primeFactors) : q^n.factorization q + 1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (q^n.factorization q) 1]
    exact Finset.dvd_prod_of_mem _ qm
  have p65537 : Nat.Prime 65537 := by norm_num
  have c2 := comp (mem Nat.prime_two h2)
  rw [Nat.factorization_def n Nat.prime_two] at c2
  have d65537 : 65537 ∣ n :=
    (show Nat.Coprime 65537 2 by norm_num).dvd_of_dvd_mul_left ((dvd_65537 h32).trans c2)
  have fm := mem p65537 d65537
  have dvdn {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (hq : q ∣ 65537^n.factorization 65537 + 1) :
      q ∣ n :=
    ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left (hq.trans (comp fm))
  have epos := p65537.factorization_pos_of_dvd nz d65537
  have e2 : n.factorization 65537 % 2 = 0 := by
    by_contra h
    exact collision2 hn fm (mem (by norm_num) h5) (by norm_num) (by norm_num) (by norm_num)
      (simple 3 (by norm_num) (by norm_num) (by norm_num)) (f3 (by clear * - h; omega))
      (by rw [one (by norm_num) (by norm_num) (by norm_num) h5]; norm_num)
  have e4 : n.factorization 65537 % 4 = 0 := by
    by_contra h
    exact collision2 hn fm (mem (by norm_num) h19) (by norm_num) (by norm_num) (by norm_num)
      (simple 5 (by norm_num) (by norm_num) (by norm_num)) (f5 (by clear * - h e2; omega))
      (by rw [one (by norm_num) (by norm_num) (by norm_num) h19]; norm_num)
  have e8 : n.factorization 65537 % 8 = 0 := by
    by_contra h
    have := hlo 17 (by norm_num) (dvdn (by norm_num) (by norm_num) (f17 (by clear * - h e4; omega)))
      (by norm_num)
    clear * - this
    omega
  have e16 : n.factorization 65537 % 16 = 0 := by
    by_contra h
    have := abund651 hn hS ha hb h2 h3 h5 h7 h19 h31 h223 h1783 (by norm_num)
      (dvdn (by norm_num) (by norm_num) (f257 (by clear * - h e8; omega))) (by norm_num)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num⟩
    clear * - this
    omega
  exact ⟨(hS 65537).mpr ⟨p65537, by norm_num,
    (p65537.pow_dvd_iff_le_factorization nz).mpr (by clear * - epos e2; omega)⟩, Nat.dvd_of_mod_eq_zero e16⟩

-- The step with a linear source x >= 24737 of 19 (19 | x + 1, odd exponent, x = 1 mod 3).
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p+1 ∧ 3967 ≤ p) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ 16 ∣ n.factorization 65537) →
    (∃ x ∈ n.primeFactors, 19 ∣ x^n.factorization x+1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ 19 ∣ x+1 ∧ 24737 ≤ x) → padicValNat 2 n ≤ A

-- The step with a repeated source x in S of 19 (ord_19(x^2) in {3, 9} divides its odd exponent).
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p+1 ∧ 3967 ≤ p) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ 16 ∣ n.factorization 65537) →
    (∃ x ∈ S, 19 ∣ x^n.factorization x+1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ ¬ 19 ∣ x+1 ∧
      orderOf ((x : ZMod 19)^2) ∈ ({3,9} : Finset ℕ) ∧
      orderOf ((x : ZMod 19)^2) ∣ n.factorization x) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31
  by_cases h0 : padicValNat 2 n = 0
  · rw [h0]; exact Nat.zero_le _
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by clear * - h0; omega)
  have h1783' : 1783 ∣ n := Nat.dvd_of_mem_primeFactors h1783.1
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1, ha z hz⟩) hb
  have f16 := fermat_core hn hS ha hb h2 h3 h5 h7 h19 h31 h223 h1783' hlo
  obtain ⟨p, pm, hpd, -, -, -, -, hpl⟩ := id hp31
  rcases donor_class19 hn hS ha hb h2 h4 h3 h5 h7 h19 h31 h223 h1783' hlo with h | h
  · obtain ⟨x, xm, hxd, -, -, -, -, hxl⟩ := id h
    have s2100 := small2100 hn hS ha hb h5 h19 h223 h1783' hlo xm hxd (by clear * - hxl; omega) pm hpd
      (by clear * - hpl; omega)
    exact (hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31 s2100 f16
      h).trans (le_max_left _ _)
  · obtain ⟨x, xS, hxd, -⟩ := id h
    have xm : x ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨((hS x).mp xS).1, (Nat.dvd_of_pow_dvd (by norm_num) ((hS x).mp xS).2.2), hn.2.ne'⟩
    have s2100 := small2100 hn hS ha hb h5 h19 h223 h1783' hlo xm hxd (big x xS) pm hpd
      (by clear * - hpl; omega)
    exact (hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31 s2100 f16
      h).trans (le_max_right _ _)

-- Conversely each H follows from the step itself (it only adds premises), so the split loses
-- nothing: the step holds exactly when both H1 and H2 hold.
theorem H1_of_step : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 → H1 := by
  rintro ⟨A, hA⟩
  exact ⟨A, fun n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31 _ _ _ =>
    hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31⟩

theorem H2_of_step : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 → H2 := by
  rintro ⟨A, hA⟩
  exact ⟨A, fun n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31 _ _ _ =>
    hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 hp31⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1
