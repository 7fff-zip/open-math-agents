import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1
-- Credit: @sarrazola

/-!
Seed purity, unique suppliers and the 2-adic balance, for the primes of k = t/d that are
1 modulo 3, where t = a/2^r and d is the order of -2^(2^r) modulo the seed prime p.

The first step is seed purity. A simple odd prime of a unitary perfect number that divides
2^a+1 cannot divide a: Fermat would put it into 2^(a/q)+1 and lifting the exponent would
put its square into 2^a+1, which divides n. So every prime of k that divides the seed is
repeated, that is, lies in S.

The second step is the unique-source principle. An odd prime r that divides n at most
once divides at most one factor 1+b^e of the unitary divisor sum 2n, since r^2 would
otherwise divide 2n. In this branch 3, 5, 7 and 19 are simple and are supplied by the
simple primes 5, 19, 223 and 607, so none of them divides any other factor.

The third step is the 2-adic balance. Every odd factor 1+b^e is even and 1+2^a is odd, so
a+1 is the sum of the 2-adic valuations of the odd factors. The seven simple primes 3, 5,
7, 19, 31, 223 and 607 contribute 2+1+3+2+5+5+5 = 23, the repeated primes contribute
their own terms, and every other odd prime is simple.

The fourth step keeps the bound on the part of k that is 1 modulo 3, with these facts added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The seed 2^a+1 divides a unitary perfect number with a positive exponent of two. -/
theorem seed_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pos : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have prod := prod_eq_two_mul h
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat pos, h.2.ne'⟩
  have d : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    prod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) two
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at d
  have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
  have cop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
      have := (Nat.dvd_add_right even).mp h2
      omega)).symm
  exact cop.dvd_of_dvd_mul_left d

/-- Seed purity: a simple odd prime dividing the seed does not divide the exponent of two. -/
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 → n.factorization p = 1 →
    p ∣ 2 ^ padicValNat 2 n + 1 → ¬ p ∣ padicValNat 2 n

/-- Unique source: an odd prime dividing n at most once divides at most one factor. -/
def H2 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r ≤ 1 →
    ∀ b ∈ n.primeFactors, ∀ c ∈ n.primeFactors, b ≠ c →
      r ∣ 1 + b ^ n.factorization b → ¬ r ∣ 1 + c ^ n.factorization c

/-- The 2-adic balance of the unitary divisor sum when every repeated prime is at least 2100. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2

/-- The part of k that is 1 modulo 3, with purity, the unique suppliers and the 2-adic
balance. -/
def H4 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r →
    (∀ q : ℕ, q.Prime → q ∣ (a/2^r)/d → q ∣ 2^a+1 → q ∈ S) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
      let k := (a/2^r)/d
      let T := k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3=1), q^k.factorization q) ≤ K

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 z r p
  obtain ⟨K, bound⟩ := h4 z r p
  refine ⟨K, ?_⟩
  intro n hn a S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf seedp r19 d d1 dodd dp1 ddiv
  have n0 : n ≠ 0 := hn.2.ne'
  have big : ∀ q ∈ S, 2100 ≤ q := fun w hw => zlo.trans (zm w hw)
  have small (x : ℕ) (hx : x < 2100) : x ∉ S := fun xm => absurd hx (not_lt.mpr (big x xm))
  have once (x : ℕ) (hx : x.Prime) (x2 : x ≠ 2) (lo : x < 2100) : n.factorization x ≤ 1 := by
    have nsq : ¬ x ^ 2 ∣ n := fun sq => small x lo ((hS x).mpr ⟨hx, x2, sq⟩)
    by_contra hi
    push Not at hi
    exact nsq ((hx.pow_dvd_iff_le_factorization n0).mpr hi)
  have simple (x : ℕ) (hx : x.Prime) (x2 : x ≠ 2) (lo : x < 2100) (hd : x ∣ n) :
      n.factorization x = 1 :=
    le_antisymm (once x hx x2 lo) (hx.factorization_pos_of_dvd n0 hd)
  have mem (x : ℕ) (hx : x.Prime) (hd : x ∣ n) : x ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hx, hd, n0⟩
  have p223 : Nat.Prime 223 := by norm_num
  have p607 : Nat.Prime 607 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have e5 := simple 5 p5 (by decide) (by decide) h5
  have e19 := simple 19 p19 (by decide) (by decide) h19
  have e223 := simple 223 p223 (by decide) (by decide) h223
  have e607 := simple 607 p607 (by decide) (by decide) h607
  have sup3 : ∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1 + b ^ n.factorization b := fun b hb hbs =>
    h2 n 3 hn Nat.prime_three (by decide) (once 3 Nat.prime_three (by decide) (by decide))
      5 (mem 5 p5 h5) b hb (Ne.symm hbs) (by rw [e5]; decide)
  have sup5 : ∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1 + b ^ n.factorization b := fun b hb hbs =>
    h2 n 5 hn p5 (by decide) (once 5 p5 (by decide) (by decide))
      19 (mem 19 p19 h19) b hb (Ne.symm hbs) (by rw [e19]; decide)
  have sup7 : ∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1 + b ^ n.factorization b := fun b hb hbs =>
    h2 n 7 hn p7 (by decide) (once 7 p7 (by decide) (by decide))
      223 (mem 223 p223 h223) b hb (Ne.symm hbs) (by rw [e223]; decide)
  have sup19 : ∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1 + b ^ n.factorization b :=
    fun b hb hbs =>
    h2 n 19 hn p19 (by decide) (once 19 p19 (by decide) (by decide))
      607 (mem 607 p607 h607) b hb (Ne.symm hbs) (by rw [e607]; decide)
  have bal := h3 n hn S hS big h3' h5 h7 h19 h31 h223 h607 (le_trans (by norm_num) age)
  have pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by decide) age
  have pure : ∀ q : ℕ, q.Prime → q ∣ (padicValNat 2 n / 2 ^ r) / d →
      q ∣ 2 ^ padicValNat 2 n + 1 → q ∈ S := by
    intro q hq hk hs
    by_contra out
    have q2 : q ≠ 2 := by
      rintro rfl
      have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
      exact absurd ((Nat.dvd_add_right even).mp hs) (by decide)
    have qn : q ∣ n := hs.trans (seed_dvd hn pos)
    have nsq : ¬ q ^ 2 ∣ n := fun sq => out ((hS q).mpr ⟨hq, q2, sq⟩)
    have lo1 := hq.factorization_pos_of_dvd n0 qn
    have hi : ¬ 2 ≤ n.factorization q := fun le =>
      nsq ((hq.pow_dvd_iff_le_factorization n0).mpr le)
    have one : n.factorization q = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
    have ra : 2 ^ r ∣ padicValNat 2 n := by
      rw [← rank]
      exact pow_padicValNat_dvd
    exact h1 n q hn hq q2 one hs
      ((hk.trans (Nat.div_dvd_of_dvd ddiv)).trans (Nat.div_dvd_of_dvd ra))
  exact bound n hn S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf seedp r19 d1 dodd dp1 ddiv pure sup3 sup5 sup7 sup19 bal

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
