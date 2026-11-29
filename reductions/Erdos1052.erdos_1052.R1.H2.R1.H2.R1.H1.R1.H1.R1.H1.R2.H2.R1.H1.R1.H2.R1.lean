import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2
-- Credit: @sarrazola

/-!
Unique sources, the 2-adic balance and the sources of 31, 223 and 607, for the primes of
k = t/d that are not 1 modulo 3, where t = a/2^r and d is the order of -2^(2^r) modulo the
seed prime p.

The first step is the unique-source principle. An odd prime r that divides n at most
once divides at most one factor 1+b^e of the unitary divisor sum 2n, since r^2 would
otherwise divide 2n. In this branch 3, 5, 7 and 19 are simple and are supplied by the
simple primes 5, 19, 223 and 607, so none of them divides any other factor.

The second step is the 2-adic balance. Every odd factor 1+b^e is even and 1+2^a is odd, so
a+1 is the sum of the 2-adic valuations of the odd factors. The seven simple primes 3, 5,
7, 19, 31, 223 and 607 contribute 2+1+3+2+5+5+5 = 23, the repeated primes contribute
their own terms, and every other odd prime is simple.

The third step locates the sources of 31, 223 and 607. They are not 1+2^a, because 2 has
odd order 5, 37 and 303 modulo these primes, and not 1+p for a small simple prime. Every
other prime of n is at least 2100, so each source is a prime of n that is at least 2100,
and by the first step it is unique.

The fourth step keeps the bound on the part of k that is not 1 modulo 3, with these facts
added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-- Unique source: an odd prime dividing n at most once divides at most one factor. -/
def H1 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r ≤ 1 →
    ∀ b ∈ n.primeFactors, ∀ c ∈ n.primeFactors, b ≠ c →
      r ∣ 1 + b ^ n.factorization b → ¬ r ∣ 1 + c ^ n.factorization c

/-- The 2-adic balance of the unitary divisor sum when every repeated prime is at least 2100. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2

/-- The sources of 31, 223 and 607 are primes of n that are at least 2100. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    ∀ s ∈ ({31, 223, 607} : Finset ℕ), s ∣ n →
      ∃ b ∈ n.primeFactors, 2100 ≤ b ∧ s ∣ 1 + b ^ n.factorization b

/-- The part of k that is not 1 modulo 3, with the unique sources and the 2-adic balance. -/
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
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
    (∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c) →
      let k := (a/2^r)/d
      let T := k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3≠1), q^k.factorization q) ≤ K

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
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
    h1 n 3 hn Nat.prime_three (by decide) (once 3 Nat.prime_three (by decide) (by decide))
      5 (mem 5 p5 h5) b hb (Ne.symm hbs) (by rw [e5]; decide)
  have sup5 : ∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1 + b ^ n.factorization b := fun b hb hbs =>
    h1 n 5 hn p5 (by decide) (once 5 p5 (by decide) (by decide))
      19 (mem 19 p19 h19) b hb (Ne.symm hbs) (by rw [e19]; decide)
  have sup7 : ∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1 + b ^ n.factorization b := fun b hb hbs =>
    h1 n 7 hn p7 (by decide) (once 7 p7 (by decide) (by decide))
      223 (mem 223 p223 h223) b hb (Ne.symm hbs) (by rw [e223]; decide)
  have sup19 : ∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1 + b ^ n.factorization b :=
    fun b hb hbs =>
    h1 n 19 hn p19 (by decide) (once 19 p19 (by decide) (by decide))
      607 (mem 607 p607 h607) b hb (Ne.symm hbs) (by rw [e607]; decide)
  have bal := h2 n hn S hS big h3' h5 h7 h19 h31 h223 h607 (le_trans (by norm_num) age)
  have src : ∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c := by
    intro s hs
    have sp : s.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num
    have s2 : s ≠ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    have slo : s < 2100 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    have sn : s ∣ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact h31
      · exact h223
      · exact h607
    obtain ⟨b, bm, blo, bd⟩ := h3 n hn S hS big excl s hs sn
    exact ⟨b, bm, blo, bd, fun c cm cb =>
      h1 n s hn sp s2 (once s sp s2 slo) b bm c cm (Ne.symm cb) bd⟩
  exact bound n hn S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf seedp r19 d1 dodd dp1 ddiv sup3 sup5 sup7 sup19 bal src

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1
