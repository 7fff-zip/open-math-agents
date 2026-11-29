import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1
/-! Choose the largest prime power in the binary exponent supported at a prime
congruent to 2 modulo 3. Its cyclotomic quotient has a primitive prime divisor
of odd valuation. This divisor is too large to divide the binary exponent, so
its odd valuation survives in the binary component. Its valuation in n is even,
forcing a nonbinary source with odd valuation. The two remaining bounds concern
simple and repeated sources, respectively. -/

-- uses note #232378
-- uses note #276281
-- uses note #277562
-- uses note #277579
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_quot_mod three_dvd_two_pow_add_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
theorem seed_order_divisibilities {a r : ℕ} (ha : Odd a) (hr : r.Prime)
    (hseed : r ∣ 2^a+1) :
    orderOf (-2 : ZMod r) ∣ a ∧ 2 * orderOf (-2 : ZMod r) ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2^a := dvd_pow_self 2 ha.pos.ne'
    exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_iff_right hpow).mpr hseed)
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast hz)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hseed
  push_cast at hz
  have hpow : (-2 : ZMod r)^a = 1 := by
    rw [ha.neg_pow]
    linear_combination -hz
  have horder := orderOf_dvd_of_pow_eq_one hpow
  refine ⟨horder, ?_⟩
  have hordodd := ha.of_dvd_nat horder
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr hordodd.not_two_dvd_nat
  have hrOdd := (Nat.Prime.mod_two_eq_one_iff_ne_two hr).mpr hr2
  have h2 : 2 ∣ r-1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact hcop.mul_dvd_of_dvd_of_dvd h2 (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr htwo))

theorem seed_order_size {a r m : ℕ} (ha : Odd a) (hr : r.Prime) (hseed : r ∣ 2^a+1)
    (horder : orderOf (-2 : ZMod r) = m) : m ∣ a ∧ 2*m+1 ≤ r := by
  have h := seed_order_divisibilities ha hr hseed
  rw [horder] at h
  have hrmin := hr.two_le
  have hpos : 0 < r-1 := by omega
  have hle := Nat.le_of_dvd hpos h.2
  exact ⟨h.1, by omega⟩

theorem seed_valuation_stable {r d a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha : Odd a) (hd : d ∣ a) (hseed : r ∣ 2 ^ d + 1) (hra : ¬r ∣ a) :
    (2 ^ a + 1).factorization r = (2 ^ d + 1).factorization r := by
  obtain ⟨m, rfl⟩ := hd
  have hm := (Nat.odd_mul.mp ha).2
  have hrm : ¬r ∣ m := fun h => hra (h.mul_left d)
  have hrbase : ¬r ∣ 2 ^ d := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hseed)
  let : Fact r.Prime := ⟨hr⟩
  have hval := padicValNat.pow_add_pow (hr.odd_of_ne_two hr2) hseed hrbase hm
  rw [one_pow, ← pow_mul, padicValNat.eq_zero_of_not_dvd hrm, add_zero] at hval
  simpa only [Nat.factorization_def _ hr] using hval

theorem exists_odd_valuation_of_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r ∈ n.primeFactors, r % 3 = 2 ∧ Odd (n.factorization r) := by
  by_contra! h
  have hn0 : n ≠ 0 := by omega
  have hprod : (∏ r ∈ n.primeFactors, r ^ n.factorization r) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn0]
  have hall (r : ℕ) (hr : r ∈ n.primeFactors) : r ^ n.factorization r ≡ 1 [MOD 3] := by
    have hr0 : r % 3 ≠ 0 := by
      intro hzero
      have hd : 3 ∣ n := (Nat.dvd_of_mod_eq_zero hzero).trans (Nat.dvd_of_mem_primeFactors hr)
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    by_cases hr1 : r % 3 = 1
    · have hc : r ≡ 1 [MOD 3] := hr1
      simpa using hc.pow (n.factorization r)
    · have hr2 : r % 3 = 2 := by omega
      have hc : r ^ 2 ≡ 1 [MOD 3] := by
        change r ^ 2 % 3 = 1 % 3
        rw [Nat.pow_mod, hr2]
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (h r hr hr2)
      rw [hk, ← two_mul, pow_mul]
      simpa using hc.pow k
  have hs := Nat.ModEq.prod hall
  rw [hprod, Finset.prod_const_one] at hs
  exact (by decide : (2 : ℕ) ≠ 1) (hn.symm.trans hs)

theorem cyclotomic_seed_odd_valuation {r e d a Q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha : Odd a) (hd : d ∣ a) (hra : ¬r ∣ a) (hsmall : ¬r ∣ 2 ^ e + 1)
    (hprod : 2 ^ d + 1 = (2 ^ e + 1) * Q) (hQ : Odd (Q.factorization r)) :
    Odd ((2 ^ a + 1).factorization r) := by
  have hrQ : r ∣ Q := by
    by_contra hnot
    rw [Nat.factorization_eq_zero_of_not_dvd hnot] at hQ
    simp at hQ
  have hseed : r ∣ 2 ^ d + 1 := hprod ▸ hrQ.mul_left _
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hprod
  rw [seed_valuation_stable hr hr2 ha hd hseed hra, hprod,
    Nat.factorization_mul (by positivity) hQ0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hsmall, zero_add]
  exact hQ

theorem other_odd_sources {P : Finset ℕ} {f : ℕ → ℕ} {r seed target : ℕ}
    (hseed : seed ∈ P) (hf : ∀ b ∈ P, f b ≠ 0) (hprod : (∏ b ∈ P, f b) = target)
    (heven : Even (target.factorization r)) (hodd : Odd ((f seed).factorization r)) :
    Odd ((P.erase seed).filter (fun b => Odd ((f b).factorization r))).card := by
  rw [← Finset.odd_sum_iff_odd_card_odd]
  have hval := congrArg (fun x : ℕ => x.factorization r) hprod
  rw [Nat.factorization_prod_apply hf, ← Finset.sum_erase_add _ _ hseed] at hval
  have he := Nat.even_iff.mp heven
  have ho := Nat.odd_iff.mp hodd
  exact Nat.odd_iff.mpr (by omega)
theorem simple_source_quotient {r b : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hb : b.Prime) (hb3 : b % 3 = 1) (h : r ∣ b + 1) :
    ∃ t : ℕ, t % 3 = 2 ∧ b + 1 = 2 * r * t := by
  have hbodd := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have hrodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have htwo : 2 ∣ b + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo h
  have hres : (2 * r) % 3 = 1 := by rw [Nat.mul_mod, hr3]
  have hmod : (b + 1) % 3 = t % 3 := by
    rw [ht, Nat.mul_mod, hres, one_mul, Nat.mod_mod]
  exact ⟨t, by omega, ht⟩

theorem simple_source_ge {r b : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hb : b.Prime) (hb3 : b % 3 = 1) (h : r ∣ b + 1) : 4 * r ≤ b + 1 := by
  obtain ⟨t, htmod, ht⟩ := simple_source_quotient hr hr2 hr3 hb hb3 h
  rw [ht, show 4 * r = (2 * r) * 2 by omega]
  exact Nat.mul_le_mul_left _ (by omega)
theorem oddWitness {n p k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p % 3 = 2)
    (hd : p ^ (k+1) ∣ padicValNat 2 n) :
    (∀ r, r.Prime → r % 3 = 2 → p ^ (k+1) < r → ¬r ∣ padicValNat 2 n) →
    ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
      orderOf (-2 : ZMod r) = p ^ (k+1) ∧ ¬r ∣ padicValNat 2 n ∧
      Odd ((2^padicValNat 2 n+1).factorization r) := by
  intro terminal
  have hpodd : Odd p := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_succ] at ha
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp ha).1).2
  let z := 2 ^ (p ^ k)
  obtain ⟨Q, heq, hmod⟩ := exists_quot_mod (z := z) hpodd
  have hcon : Q ≡ p [MOD z+1] := hmod
  have hthree : 3 ∣ z+1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp (hpodd.pow))
  obtain ⟨r, hr_mem, hr3, hr_odd⟩ := exists_odd_valuation_of_mod_three
    (show Q % 3 = 2 from Eq.trans (hcon.of_dvd hthree) hp3)
  have hr := Nat.prime_of_mem_primeFactors hr_mem
  have hrQ := Nat.dvd_of_mem_primeFactors hr_mem
  have hlarge : r ∣ 2 ^ (p ^ (k+1)) + 1 := by
    rw [pow_succ, pow_mul, add_comm]
    change r ∣ 1 + z ^ p
    rw [heq]
    exact Dvd.dvd.mul_left hrQ _
  have hsmall : ¬ r ∣ z+1 := by
    intro hz
    have hrp : r ∣ p := ((hcon.of_dvd hz).dvd_iff dvd_rfl).mp hrQ
    have her := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst r
    let : Fact p.Prime := ⟨hp⟩
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    change ((2 ^ (p ^ k) + 1 : ℕ) : ZMod p) = 0 at hzero
    push_cast at hzero
    rw [ZMod.pow_card_pow] at hzero
    have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff (3 : ℕ) p).mp (by norm_num at hzero ⊢; exact hzero)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
    omega
  have hroot : r ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht] at ha ⊢
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ p ^ (k+1)) 1 (Nat.odd_mul.mp ha).2
    rw [one_pow, ← pow_mul] at h
    exact hlarge.trans h
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h := dvd_pow_self 2 (pow_ne_zero (k+1) hp.ne_zero)
    have := (Nat.dvd_add_right h).mp hlarge
    omega
  have hn0 := hn.2.ne'
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hdiv := dvd_two_mul_of_src hn htwo (c := r) (by rwa [fact2_eq, add_comm])
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) hdiv
  have hmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hpos := fact_pos hmem
  have hne : n.factorization r ≠ 1 := fun h => simple r hmem hr2 h hr3
  have hrS := (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  have horder : orderOf (-2 : ZMod r) = p ^ (k+1) := by
    let : Fact p.Prime := ⟨hp⟩
    apply orderOf_eq_prime_pow
    · rw [(hpodd.pow : Odd (p ^ k)).neg_pow]
      intro h
      apply hsmall
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change ((2 ^ (p ^ k) + 1 : ℕ) : ZMod r) = 0
      push_cast
      linear_combination -h
    · rw [(hpodd.pow : Odd (p ^ (k+1))).neg_pow]
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hlarge
      push_cast at h
      linear_combination -h
  have large := (seed_order_size ha hr hroot horder).2
  have absent := terminal r hr hr3 (by clear * - large; omega)
  have prod : 2^(p^(k+1))+1 = (2^(p^k)+1)*Q := by
    rw [pow_succ, pow_mul, Nat.add_comm _ 1]
    exact heq
  exact ⟨r,hrS,hr3,hroot,horder,absent,
    cyclotomic_seed_odd_valuation hr hr2 ha hd absent hsmall prod hr_odd⟩

/-- Every witnessed nontrivial prime power is dominated by a maximal one whose
selected repeated witness does not divide the binary exponent and has odd seed valuation. -/
theorem maximal_layer {n r p k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2∣n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n % 2=1)
    (rS : r∈S) (root : r∣2^padicValNat 2 n+1)
    (pp : p.Prime) (pc : p%3=2) (ho : orderOf (-2 : ZMod r)=p^(k+1)) :
    ∃ b j s, b.Prime ∧ b%3=2 ∧ b^(j+1)∣padicValNat 2 n ∧ p^(k+1)≤b^(j+1) ∧
      (∀ t i, t.Prime → t%3=2 → t^(i+1)∣padicValNat 2 n → t^(i+1)≤b^(j+1)) ∧
      s∈S ∧ s%3=2 ∧ s∣2^padicValNat 2 n+1 ∧ orderOf (-2 : ZMod s)=b^(j+1) ∧
      ¬ s∣padicValNat 2 n ∧ Odd ((2^padicValNat 2 n+1).factorization s) := by
  classical
  let a := padicValNat 2 n
  have an : a ≠ 0 := by dsimp [a]; omega
  let T := a.divisors.filter fun m => ∃ t i : ℕ, t.Prime ∧ t%3=2 ∧ m=t^(i+1)
  have mem {t i : ℕ} (tp : t.Prime) (tc : t%3=2) (td : t^(i+1)∣a) : t^(i+1) ∈ T :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨td,an⟩,t,i,tp,tc,rfl⟩
  have od := Nat.odd_iff.mpr ha
  have pd := (seed_order_size od ((hS r).mp rS).1 root ho).1
  have pm := mem pp pc pd
  let m := T.max' ⟨_,pm⟩
  have mm : m∈T := Finset.max'_mem ..
  obtain ⟨md, b,j,bp,bc,beq⟩ := Finset.mem_filter.mp mm
  have bm : b^(j+1)∣a := beq ▸ (Nat.mem_divisors.mp md).1
  have top (t i : ℕ) (tp : t.Prime) (tc : t%3=2) (td : t^(i+1)∣a) : t^(i+1)≤b^(j+1) := by
    rw [← beq]
    exact Finset.le_max' _ _ (mem tp tc td)
  have term (s : ℕ) (sp : s.Prime) (sc : s%3=2) (big : b^(j+1)<s) : ¬s∣a := by
    intro divides
    have bound := top s 0 sp sc (by simpa using divides)
    simp only [Nat.zero_add,pow_one,not_le.mpr big] at bound
  obtain ⟨s,sm,sc,ss,so,sa,sv⟩ := oddWitness hn hS (branch_odd hn hS h3 ha).2.1
    od bp bc bm term
  exact ⟨b,j,s,bp,bc,bm,top p k pp pc pd,top,sm,sc,ss,so,sa,sv⟩

private theorem source_count {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2∣n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n % 2=1)
    (rS : r∈S) (rc : r%3=2) (odd : Odd ((2^padicValNat 2 n+1).factorization r)) :
    Odd (((n.primeFactors.erase 2).filter (fun b => Odd ((1+b^n.factorization b).factorization r))).card) := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  obtain ⟨rp,r2,_⟩ := (hS r).mp rS
  have even := (branch_odd hn hS h3 ha).2.2.1 r rS rc
  have v2 : (2:ℕ).factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d))
  have ev : Even ((2*n).factorization r) := by
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne', Finsupp.add_apply,v2,zero_add]
    exact Nat.even_iff.mpr even
  exact other_odd_sources two (fun _ _ => by positivity) (prod_eq_two_mul hn) ev
    (by simpa only [fact2_eq, Nat.add_comm] using odd)

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ S, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p k : ℕ, p.Prime → p % 3 = 2 → orderOf (-2 : ZMod r) = p ^ k → p^k ∣ padicValNat 2 n →
    (∀ t i : ℕ, t.Prime → t%3=2 → t^(i+1)∣padicValNat 2 n → t^(i+1)≤p^k) →
    ¬r ∣ padicValNat 2 n → Odd ((2^padicValNat 2 n+1).factorization r) →
    let D := (n.primeFactors.erase 2).filter (fun d => Odd ((1+d^n.factorization d).factorization r))
    Odd D.card →
    ∀ d ∈ n.primeFactors, d ≠ 2 → n.factorization d=1 → d%3=1 →
      Odd ((1+d^n.factorization d).factorization r) → 4*r ≤ d+1 → p^k ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ S, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p k : ℕ, p.Prime → p % 3 = 2 → orderOf (-2 : ZMod r) = p ^ k → p^k ∣ padicValNat 2 n →
    (∀ t i : ℕ, t.Prime → t%3=2 → t^(i+1)∣padicValNat 2 n → t^(i+1)≤p^k) →
    ¬r ∣ padicValNat 2 n → Odd ((2^padicValNat 2 n+1).factorization r) →
    let D := (n.primeFactors.erase 2).filter (fun d => Odd ((1+d^n.factorization d).factorization r))
    Odd D.card →
    D ⊆ S → p^k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 1 (max B C), ?_⟩
  intro n hn S hS hcard hbad h3 ha original originalS _ root p k pp pc pow
  cases k with
  | zero => simpa only [pow_zero] using (le_max_left 1 (max B C))
  | succ k =>
    obtain ⟨b,j,r,bp,bc,bd,dominates,top,rs,rc,root',ord,terminal,odd⟩ :=
      maximal_layer hn hS h3 ha originalS root pp pc pow
    have count := source_count hn hS h3 ha rs rc odd
    let D := (n.primeFactors.erase 2).filter (fun d => Odd ((1+d^n.factorization d).factorization r))
    have od : Odd D.card := count
    obtain ⟨rp,r2,_⟩ := (hS r).mp rs
    have ex (d : ℕ) (dD : d∈D) :
        d ∈ n.primeFactors ∧ d≠2 ∧ Odd ((1+d^n.factorization d).factorization r) ∧
        r∣1+d^n.factorization d := by
      obtain ⟨de,ov⟩ := Finset.mem_filter.mp dD
      obtain ⟨d2,dm⟩ := Finset.mem_erase.mp de
      refine ⟨dm,d2,ov,?_⟩
      by_contra nd
      rw [Nat.factorization_eq_zero_of_not_dvd nd] at ov
      simp at ov
    have one := hB n hn S hS hcard hbad h3 ha r rs rc root' b (j+1) bp bc ord bd top terminal odd count
    have two := hC n hn S hS hcard hbad h3 ha r rs rc root' b (j+1) bp bc ord bd top terminal odd count
    by_cases simple : ∃ d∈D, n.factorization d=1
    · obtain ⟨d,dm,de⟩ := simple
      obtain ⟨dp,d2,ov,divide⟩ := ex d dm
      have pr := Nat.prime_of_mem_primeFactors dp
      have d3 : d%3=1 := by
        have no2 := (branch_odd hn hS h3 ha).2.1 d dp d2 de
        have no0 : d%3≠0 := by
          intro hx
          have eqq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero hx)
          subst d
          rw [h3,pow_one] at divide
          have small := Nat.le_of_dvd (by decide : 0<1+3) divide
          have high := (seed_order_size (Nat.odd_iff.mpr ha) rp root' ord).2
          have bp2 := bp.two_le
          have big : 2 ≤ b^(j+1) := le_trans bp2 (Nat.le_self_pow (by omega) b)
          clear * - high small big
          omega
        clear * - no0 no2
        omega
      rw [de,pow_one, Nat.add_comm] at divide
      have bound := one d dp d2 de d3 ov (simple_source_ge rp r2 rc pr d3 divide)
      exact dominates.trans (bound.trans ((le_max_left B C).trans (le_max_right ..)))
    · have allRep (d : ℕ) (dm : d∈D) : d∈S := by
        obtain ⟨dp,d2,_,_⟩ := ex d dm
        have pr := Nat.prime_of_mem_primeFactors dp
        have pos := fact_pos dp
        have neq : n.factorization d≠1 := fun h => simple ⟨d,dm,h⟩
        exact (hS d).mpr ⟨pr,d2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos neq; omega)⟩
      have bound := two allRep
      exact dominates.trans (bound.trans ((le_max_right B C).trans (le_max_right ..)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R2
