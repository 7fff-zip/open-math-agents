import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
If the odd multiplier of the binary exponent is unbounded, it has arbitrarily
large prime divisors or it has unbounded valuation at a fixed prime along a
family with a fixed set of prime divisors. In both cases, a high layer of the
Fermat tower is squarefree. Its prime divisors are simple components with
known multiplicative order. The largest prime divisor of each order, together
with its valuation, identifies the source and the level. This counts the
valuations at negative-residue seed primes while reserving three members of
the repeated support.
-/

/- Fixed-support divergence for the odd part of an exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

private theorem cofinal_finite_color {α : Type*} (C : Finset α) (color : ℕ → α)
    (P : ℕ → Prop) (w : ℕ → ℕ) (cover : ∀ n, P n → color n ∈ C)
    (growth : ∀ B, ∃ n, P n ∧ B < w n) :
    ∃ c ∈ C, ∀ B, ∃ n, P n ∧ color n = c ∧ B < w n := by
  classical
  by_contra! all
  let b (c : α) := if h : c ∈ C then (all c h).choose else 0
  obtain ⟨n,hn,above⟩ := growth (C.sup b)
  have hc := cover n hn
  have below : w n ≤ b (color n) := by
    simpa [b,hc] using (all (color n) hc).choose_spec n hn rfl
  exact above.not_ge (below.trans (Finset.le_sup hc))

private theorem growing_valuation (P : ℕ → Prop) (w : ℕ → ℕ) (T : Finset ℕ)
    (growth : ∀ B, ∃ n, P n ∧ (w n).primeFactors = T ∧ B < w n) :
    ∃ p ∈ T, ∀ B, ∃ n, P n ∧ (w n).primeFactors = T ∧ B < (w n).factorization p := by
  classical
  by_contra! all
  let b (p : ℕ) := if h : p ∈ T then (all p h).choose else 0
  obtain ⟨n,hn,ht,above⟩ := growth (∏ p ∈ T, p^b p)
  have nz : w n ≠ 0 := by omega
  have bound (p : ℕ) (hp : p ∈ T) : (w n).factorization p ≤ b p := by
    simpa [b,hp] using (all p hp).choose_spec n hn ht
  apply above.not_ge
  calc
    w n = ∏ p ∈ T, p^(w n).factorization p := ht ▸ Nat.prod_primeFactors_pow_factorization nz
    _ ≤ ∏ p ∈ T, p^b p := by
      apply Finset.prod_le_prod'
      intro p hp
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (ht.symm ▸ hp)).pos (bound p hp)

/-- Either the largest prime factor grows without bound or one fixed prime has
unbounded valuation on a family with a single, fixed set of prime factors.
In the latter family the prime evades any condition with a uniform bound on
its valuation. -/
theorem growth_alternative (P : ℕ → Prop) (w : ℕ → ℕ) (charge : ℕ → ℕ → Prop) (K : ℕ)
    (controlled : ∀ n, P n → ∀ p, charge n p → (w n).factorization p ≤ K)
    (growth : ∀ B, ∃ n, P n ∧ B < w n) :
    (∀ B, ∃ n, P n ∧ ∃ p ∈ (w n).primeFactors, B < p) ∨
    ∃ T : Finset ℕ, ∃ p ∈ T, p.Prime ∧
      ∀ B, ∃ n, P n ∧ (w n).primeFactors = T ∧ B < (w n).factorization p ∧ ¬charge n p := by
  classical
  by_cases wild : ∀ B, ∃ n, P n ∧ ∃ p ∈ (w n).primeFactors, B < p
  · exact Or.inl wild
  right
  push Not at wild
  obtain ⟨R,hr⟩ := wild
  have cover (n : ℕ) (hn : P n) : (w n).primeFactors ∈ (Finset.range (R+1)).powerset := by
    apply Finset.mem_powerset.mpr
    exact fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (hr n hn p hp))
  obtain ⟨T,_,grow⟩ := cofinal_finite_color _ _ _ _ cover growth
  obtain ⟨p,hp,unbounded⟩ := growing_valuation P w T grow
  obtain ⟨s,_,hs,_⟩ := grow 0
  refine ⟨T,p,hp,Nat.prime_of_mem_primeFactors (hs.symm ▸ hp),?_⟩
  intro B
  obtain ⟨n,hn,ht,hi⟩ := unbounded (max B K)
  exact ⟨n,hn,ht,by omega,fun hc => by have := controlled n hn p hc; omega⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Arithmetic comparisons for the fixed-support compactness proof. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

theorem of_bounded_quotient {u B : ℕ} (small : ¬ B < u/64) : u ≤ 64*(B+1) := by omega

theorem first_level_high {p s : ℕ} (hi : max (2^64+1) s < p) :
    max 2100 s < 128*p := by
  have h : (2100:ℕ)<2^64+1 := by decide
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Combine separate bounds for large primes and for valuations on fixed supports. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

theorem bounded_from_cases (P : ℕ → Prop) (u : ℕ → ℕ) (charge : ℕ → ℕ → Prop)
    (K D : ℕ)
    (controlled : ∀ n, P n → ∀ p, charge n p → (u n / 64).factorization p ≤ K)
    (fixed : ∀ (T : Finset ℕ) p, p∈T → p.Prime → ∃ V : ℕ, ∀ n, P n →
      (u n / 64).primeFactors=T → ¬charge n p → (u n / 64).factorization p ≤ V)
    (large : ∃ V : ℕ, ∀ n, P n → ∀ p ∈ (u n / 64).primeFactors, D<p → p≤V) :
    ∃ A : ℕ, ∀ n, P n → u n ≤ A := by
  classical
  by_contra missing
  have growing (B : ℕ) : ∃ n, P n ∧ B < u n/64 := by
    by_contra low
    exact missing ⟨64*(B+1),fun n hn => of_bounded_quotient (fun gt => low ⟨n,hn,gt⟩)⟩
  rcases growth_alternative P (fun n => u n/64) charge K controlled growing with gap | deep
  · obtain ⟨V,bound⟩ := large
    obtain ⟨n,hn,p,hp,above⟩ := gap (max V D)
    exact above.not_ge (le_max_of_le_left (bound n hn p hp ((le_max_right V D).trans_lt above)))
  · obtain ⟨T,p,mem,prime,cofinal⟩ := deep
    obtain ⟨V,bound⟩ := fixed T p mem prime
    obtain ⟨n,hn,support,gt,safe⟩ := cofinal V
    exact gt.not_ge (bound n hn support safe)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Convert bounds on individual prime divisors and exponents into a uniform bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

/-- With both supports fixed, bound the valuation at a prime of the odd multiplier. -/
def H1 : Prop := ∀ (S T : Finset ℕ) (p : ℕ), p∈T → p.Prime → ∃ K : ℕ, ∀ n : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)) →
    let a := padicValNat 2 n
    let m := a/64
    m.primeFactors = T → ¬(p%3=2 ∧ p∣2^a+1) →
    (3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), a.factorization q ≤ S.card) → (∀ j : ℕ, p^(j+1)∣m → max 2100 (S.sup id) < 128*p^(j+1) → let C := (2^(64*p^(j+1))+1)/(2^(64*p^j)+1)
    Squarefree C ∧ (∀ t ∈ C.primeFactors, t%3=1 ∧ orderOf (2:ZMod t)=128*p^(j+1) ∧ n.factorization t=1) ∧
    2^23*1995*(2^a+1)*(∏t∈C.primeFactors,(t+1)) ∣ 2*n) → m.factorization p ≤ K

/-- With the repeated support fixed, bound the large prime divisors of the odd multiplier. -/
def H2 : Prop := ∀ S : Finset ℕ, ∃ K : ℕ, ∀ n p : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)) →
    let a := padicValNat 2 n
    let m := a/64
    p∈m.primeFactors → max (2^64+1) (S.sup id) < p →
    (3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), a.factorization q ≤ S.card) → (let C := (2^(64*p)+1)/(2^(64*1)+1)
    Squarefree C ∧ (∀ t ∈ C.primeFactors, t%3=1 ∧ orderOf (2:ZMod t)=128*p ∧ n.factorization t=1) ∧
    2^23*1995*(2^a+1)*(∏t∈C.primeFactors,(t+1)) ∣ 2*n) → p ≤ K

section

set_option maxHeartbeats 800000 in
theorem assemble (profile : ∀ (S : Finset ℕ) (n : ℕ), ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)) →
    let a := padicValNat 2 n
    let m := a/64
    (3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), a.factorization q ≤ S.card) ∧
    (∀ p : ℕ, p%3=2 ∧ p∣2^a+1 → m.factorization p ≤ S.card) ∧
    (∀ p∈m.primeFactors, max (2^64+1) (S.sup id) < p → ¬(p%3=2 ∧ p∣2^a+1)) ∧
    (∀ p∈m.primeFactors, ¬(p%3=2 ∧ p∣2^a+1) → ∀ j : ℕ, p^(j+1)∣m → max 2100 (S.sup id) < 128*p^(j+1) → let C := (2^(64*p^(j+1))+1)/(2^(64*p^j)+1)
    Squarefree C ∧ (∀ t ∈ C.primeFactors, t%3=1 ∧ orderOf (2:ZMod t)=128*p^(j+1) ∧ n.factorization t=1) ∧
    2^23*1995*(2^a+1)*(∏t∈C.primeFactors,(t+1)) ∣ 2*n)) : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro one two S
  classical
  let P := fun n : ℕ => ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128))
  let w := fun n : ℕ => padicValNat 2 n / 64
  let charge := fun n p : ℕ => p%3=2 ∧ p∣2^(padicValNat 2 n)+1
  change ∃ A : ℕ, ∀ n : ℕ, P n → padicValNat 2 n ≤ A
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6.bounded_from_cases P (padicValNat 2) charge S.card (max (2^64+1) (S.sup id))
  · intro n hn; exact (profile S n hn).2.1
  · intro T p pT prime
    obtain ⟨K,bound⟩ := one S T p pT prime
    refine ⟨K,?_⟩
    intro n hn support safe
    have hp : p∈(w n).primeFactors := support ▸ pT
    have facts := profile S n hn
    exact bound n hn support safe facts.1 (facts.2.2.2 p hp safe)
  · obtain ⟨K,bound⟩ := two S
    refine ⟨K,?_⟩
    intro n hn p hp hi
    have facts := profile S n hn
    have safe := facts.2.2.1 p hp hi
    have large2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6.first_level_high hi
    have once := facts.2.2.2 p hp safe 0 (by simpa only [Nat.zero_add, pow_one] using Nat.dvd_of_mem_primeFactors hp) (by simpa only [Nat.zero_add, pow_one] using large2)
    exact bound n p hn hp hi facts.1 (by simpa only [Nat.zero_add, pow_zero, pow_one] using once)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- A negative-residue prime in the binary component must repeat when the
simple component at 5 has already supplied the single factor 3. The
two-source product argument also appears in the accepted Fermat6New branch. -/
theorem negative_seed_mem {n a t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (big : ∀p∈S, 128≤p)
    (five : 5∣n) (aeq : a=padicValNat 2 n) (a4 : a%4=0) (apos : 0<a)
    (pt : t.Prime) (ht : 2<t) (res : t%3=2) (seed : t∣2^a+1) : t∈S := by
  have hfa : n.factorization 2 = a := by rw [Nat.factorization_def n Nat.prime_two, ←aeq]
  have h2 : 2∣n := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have m5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),five,hn.2.ne'⟩
  let f (u : ℕ) := 1+u^(n.factorization u)
  have prod : (∏ u∈n.primeFactors,f u)=2*n := prod_eq_two_mul hn
  have divsrc := dvd_prod_of_mem f m2
  rw [prod] at divsrc
  have tn : t∣n := (pt.dvd_mul.mp ((show t∣f 2 by simpa [f,hfa,Nat.add_comm] using seed).trans divsrc)).resolve_left
    (fun h => (by have := Nat.le_of_dvd (by decide : 0<2) h; omega))
  have mt := Nat.mem_primeFactors.mpr ⟨pt,tn,hn.2.ne'⟩
  have simple (p : ℕ) (pp : p.Prime) (pd : p∣n) (p2 : p≠2) (no : p∉S) : n.factorization p=1 := by
    have pos := pp.factorization_pos_of_dvd hn.2.ne' pd
    have h : ¬2≤n.factorization p := fun h => no ((support p).2 ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have sfive := simple 5 (by decide) five (by decide) (fun h => by have := big _ h; omega)
  have notFive : t≠5 := by
    rintro rfl
    obtain ⟨k,ek⟩ := Nat.dvd_of_mod_eq_zero a4
    have pow1 := (show Nat.ModEq 5 (2^4) 1 by decide).pow k
    rw [←pow_mul,←ek,one_pow] at pow1
    have h : Nat.ModEq 5 (2^a+1) 2 := pow1.add (Nat.ModEq.refl 1)
    change (2^a+1)%5=2 at h
    have := Nat.mod_eq_zero_of_dvd seed
    omega
  by_contra absent
  have st := simple t pt tn (by omega) absent
  have hpair : ({5,t}:Finset ℕ) ⊆ n.primeFactors := by
    intro p h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have ds := Finset.prod_dvd_prod_of_subset _ _ f hpair
  rw [Finset.prod_insert (by simpa using Ne.symm notFive),Finset.prod_singleton,prod] at ds
  have dt : 3∣f t := by change 3∣1+t^(n.factorization t); rw [st,pow_one]; omega
  have d5 : 3∣f 5 := by change 3∣1+5^(n.factorization 5); rw [sfive]; decide
  have sq : 3^2∣n := (show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left
    ((show 3^2∣f 5*f t by simpa [pow_two] using Nat.mul_dvd_mul d5 dt).trans ds)
  have h3 := big 3 ((support 3).2 ⟨Nat.prime_three,by decide,sq⟩)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- A new prime of ternary residue two in an odd-prime cyclotomic quotient.
The individual fresh-prime and LTE mechanism was proved by @AlfredMelson in
`fresh_prime` and `many_prime_divisors` of R1.H2.R1.H1.R1.H3.R1.H1.R2. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/-- The second-order expansion and quotient congruence follow @adammcarter’s
`odd_pow_add_one_int` and `exists_quot_mod` in the sibling reduction R1.H2.R1.H1.R1. -/
private theorem expansion (z : ℤ) (k : ℕ) :
    (z+1)^2 ∣ z^(2*k+1)+1-(2*(k:ℤ)+1)*(z+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨z^2*c+((2*(k:ℤ)+1)*(z-1)-1),?_⟩
    push_cast
    linear_combination z^2*hc

private theorem quotient_congruence {X q : ℕ} (oddq : Odd q) :
    ∃ C : ℕ, X^q+1=(X+1)*C ∧ Nat.ModEq (X+1) C q := by
  obtain ⟨k,rfl⟩ := oddq
  obtain ⟨C,hC⟩ := Odd.nat_add_dvd_pow_add_pow X 1 (n:=2*k+1) ⟨k,rfl⟩
  rw [one_pow] at hC
  refine ⟨C,hC,?_⟩
  obtain ⟨v,hv⟩ := expansion (X:ℤ) k
  have cast : (X:ℤ)^(2*k+1)+1=((X:ℤ)+1)*C := by exact_mod_cast hC
  have h : (C:ℤ)-(2*(k:ℤ)+1)=((X:ℤ)+1)*v := by
    apply mul_left_cancel₀ (show (X:ℤ)+1≠0 by positivity)
    linear_combination hv-cast
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd]
  exact ⟨-v,by push_cast; linarith⟩

/-- For an odd prime exponent, only the exponent itself can divide both the
quotient and the preceding term. -/
theorem quotient_prime_common {X q t C : ℕ} (pq : q.Prime) (oq : Odd q)
    (pt : t.Prime) (eq : X^q+1=(X+1)*C) (tc : t∣C) (tx : t∣X+1) : t=q := by
  obtain ⟨C',eq',cong⟩ := quotient_congruence (X:=X) oq
  have same : C'=C := Nat.eq_of_mul_eq_mul_left (by omega : 0<X+1) (eq'.symm.trans eq)
  subst C'
  exact (Nat.prime_dvd_prime_iff_eq pt pq).mp ((cong.dvd_iff tx).mp tc)

theorem cyclotomic_supply {X q : ℕ} (prime : q.Prime) (oddq : Odd q)
    (x3 : X%3=1) (old : q∣X+1) :
    let C := (X^q+1)/(X+1)
    X^q+1=(X+1)*C ∧ C%3=1 ∧ q∣C ∧ ¬q^2∣C ∧
      ∀ t : ℕ, t.Prime → t∣C → t∣X+1 → t=q := by
  obtain ⟨C,eq,cong⟩ := quotient_congruence (X:=X) oddq
  dsimp only
  rw [show (X^q+1)/(X+1)=C by rw [eq,Nat.mul_div_cancel_left _ (by omega)]]
  have xpos : 0<X+1 := by omega
  have cpos : 0<C := by by_contra! zero; simp [show C=0 by omega] at eq
  have xmod : Nat.ModEq 3 X 1 := x3
  have pmod : X^q%3=1 := by simpa [Nat.ModEq] using xmod.pow q
  have modEq := congrArg (·%3) eq
  rw [Nat.mul_mod] at modEq
  have xplus : (X+1)%3=2 := by omega
  rw [xplus] at modEq
  have cmod : C%3=1 := by omega
  have _ : Fact q.Prime := ⟨prime⟩
  have nd : ¬q∣X := fun d => prime.not_dvd_one ((Nat.dvd_add_iff_right d).mpr old)
  have val := padicValNat.pow_add_pow (p:=q) (x:=X) (y:=1) oddq old nd oddq
  rw [one_pow,eq,padicValNat.mul xpos.ne' cpos.ne',padicValNat.self prime.one_lt] at val
  have vc : C.factorization q=1 := by rw [Nat.factorization_def _ prime]; omega
  refine ⟨eq,cmod,(cong.dvd_iff old).mpr (dvd_refl q),?_,?_⟩
  · intro sq
    have := (prime.pow_dvd_iff_le_factorization cpos.ne').mp sq
    omega
  · intro t pt tc tx
    exact (Nat.prime_dvd_prime_iff_eq pt prime).mp ((cong.dvd_iff tx).mp tc)

theorem new_cyclotomic_prime {X q : ℕ} (prime : q.Prime) (oddq : Odd q)
    (q3 : q%3=2) (x3 : X%3=1) (old : q∣X+1) :
    ∃ t : ℕ, t.Prime ∧ 2<t ∧ t%3=2 ∧ t∣X^q+1 ∧ ¬t∣X+1 := by
  let C := (X^q+1)/(X+1)
  obtain ⟨eq,cmod,div,square,common⟩ := cyclotomic_supply prime oddq x3 old
  change X^q+1=(X+1)*C at eq
  change C%3=1 at cmod
  change q∣C at div
  change ¬q^2∣C at square
  obtain ⟨v,hv⟩ := div
  have vmod : v%3=2 := by rw [hv,Nat.mul_mod,q3] at cmod; omega
  obtain ⟨t,pt,tv,tm⟩ := R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 v vmod
  have ne : t≠q := by
    rintro rfl
    exact square (hv ▸ (by simpa [pow_two] using Nat.mul_dvd_mul_left t tv))
  have tc : t∣C := hv ▸ tv.trans (dvd_mul_left v q)
  have fresh : ¬t∣X+1 := fun d => ne (common t pt tc d)
  have num : t∣X^q+1 := eq ▸ tc.trans (dvd_mul_left C (X+1))
  have ntwo : t≠2 := by
    rintro rfl
    have dx : 2∣X := by omega
    have dp := dx.trans (dvd_pow_self X prime.ne_zero)
    omega
  exact ⟨t,pt,by have := pt.two_le; omega,tm,num,fresh⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- The two prime-factor tests determining the exact order of a new prime divisor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/-- At a new prime divisor of the next plus-factor, doubling the previous exponent
does not give one, whereas doubling the next exponent does. -/
theorem ladder_power_tests {b lo q t : ℕ} (pt : t.Prime) (ht : 2 < t)
    (next : t ∣ b^(lo*q)+1) (fresh : ¬t ∣ b^lo+1) :
    (b:ZMod t)^((lo*q)*2) = 1 ∧ (b:ZMod t)^(lo*q) ≠ 1 ∧ (b:ZMod t)^(lo*2) ≠ 1 := by
  let : Fact t.Prime := ⟨pt⟩
  let : Fact (2<t) := ⟨ht⟩
  have neg : (b:ZMod t)^(lo*q) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr next
    push_cast at h
    linear_combination h
  have notone : (b:ZMod t)^(lo*q) ≠ 1 := neg ▸ ZMod.neg_one_ne_one
  refine ⟨by rw [pow_mul,neg]; norm_num,notone,?_⟩
  intro lower
  rw [pow_mul] at lower
  rcases sq_eq_one_iff.mp lower with one | minus
  · exact notone (by rw [pow_mul,one,one_pow])
  · apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination minus

/-- For the ladder with adjacent exponents `2^u q^j` and `2^u q^(j+1)`,
absence at the earlier plus-factor gives multiplicative order exactly
`2^(u+1) q^(j+1)`. The base may be any natural number. -/
theorem ladder_order {b u j q t : ℕ} (pq : q.Prime) (pt : t.Prime) (ht : 2<t)
    (next : t ∣ b^(2^u*q^(j+1))+1) (fresh : ¬t ∣ b^(2^u*q^j)+1) :
    orderOf (b:ZMod t) = 2^(u+1)*q^(j+1) := by
  let lo := 2^u*q^j
  have adj : lo*q = 2^u*q^(j+1) := by dsimp [lo]; ring
  obtain ⟨full,not2,notq⟩ := ladder_power_tests (lo:=lo) pt ht (adj ▸ next) fresh
  have d2 : 2^(u+1)*q^(j+1) = (lo*q)*2 := by dsimp [lo]; ring
  have dq : 2^(u+1)*q^(j+1) = (lo*2)*q := by dsimp [lo]; ring
  have qpos := pq.pos
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) (d2 ▸ full)
  intro r pr dr
  rcases pr.dvd_mul.mp dr with d | d
  · have h := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)
    subst r
    simpa [d2] using not2
  · have h := (Nat.prime_dvd_prime_iff_eq pr pq).mp (pr.dvd_of_dvd_pow d)
    subst r
    simpa [dq,pq.pos] using notq

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

theorem half_order {a q : ℕ} (pq : q.Prime) (hq : 2 < q) (ea : Even a)
    (seed : q ∣ 2^a+1) :
    ∃ d m : ℕ, orderOf (2 : ZMod q) = 2*d ∧ a = d*m ∧ Odd m ∧ Even d ∧
      q ∣ 2^d+1 ∧ 2*d < q ∧ ¬q ∣ d := by
  let : Fact q.Prime := ⟨pq⟩
  let : Fact (2 < q) := ⟨hq⟩
  have neg : (2 : ZMod q)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at h
    linear_combination h
  have notone : (2 : ZMod q)^a ≠ 1 := neg ▸ ZMod.neg_one_ne_one
  let o := orderOf (2 : ZMod q)
  have no : ¬o ∣ a := fun h => notone (orderOf_dvd_iff_pow_eq_one.mp h)
  have twice : o ∣ a * 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, neg]
    norm_num
  obtain ⟨m, hm⟩ := twice
  have om : Odd m := by
    by_contra hh
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hh
    apply no
    exact ⟨j, by rw [hj, mul_add] at hm; omega⟩
  have eo : Even o := by
    by_contra hh
    have oddprod := (Nat.not_even_iff_odd.mp hh).mul om
    rw [← hm] at oddprod
    exact (Nat.not_even_iff_odd.mpr oddprod) ⟨a, by omega⟩
  obtain ⟨d, hd⟩ := eo
  have ord : o = 2*d := by omega
  have split : a = d*m := by rw [ord, mul_assoc] at hm; omega
  have ed : Even d := by
    rw [split, Nat.even_mul] at ea
    exact ea.resolve_right (Nat.not_even_iff_odd.mpr om)
  have hsq : ((2 : ZMod q)^d)^2 = 1 := by
    rw [←pow_mul, mul_comm d 2, ←ord]
    exact pow_orderOf_eq_one _
  have minus : (2 : ZMod q)^d = -1 := by
    rcases sq_eq_one_iff.mp hsq with one | minus
    · exact (notone (by rw [split,pow_mul,one,one_pow])).elim
    · exact minus
  have div : q ∣ 2^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination minus
  have nz : (2 : ZMod q) ≠ 0 := by
    change ((2:ℕ) : ZMod q) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq
  have fermat : o ∣ q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have upper := Nat.le_of_dvd (by omega : 0 < q-1) fermat
  have dp : 0 < d := by
    by_contra! hz
    have hzero : d = 0 := by omega
    rw [hzero,pow_zero] at minus
    exact ZMod.neg_one_ne_one minus.symm
  exact ⟨d,m,ord,split,om,ed,div,by omega,Nat.not_dvd_of_pos_of_lt dp (by omega)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- The new prime-power level fixes the order's valuation and its largest prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

theorem level_signature {o D q j : ℕ} (prime : q.Prime) (Dpos : 0 < D) (ltD : D < q)
    (ord : o ∣ D*q^(j+1)) (fails : ¬o ∣ D*q^j) :
    o.factorization q = j+1 ∧ q ∣ o ∧ ∀ r : ℕ, r.Prime → r ∣ o → r ≤ q := by
  have pos (k : ℕ) : D*q^k ≠ 0 := mul_ne_zero Dpos.ne' (pow_ne_zero _ prime.ne_zero)
  have onz : o ≠ 0 := fun h => pos _ (zero_dvd_iff.mp (h ▸ ord))
  have val (r k : ℕ) : (D*q^k).factorization r =
      D.factorization r + (Finsupp.single q k) r := by
    rw [Nat.factorization_mul Dpos.ne' (pow_ne_zero _ prime.ne_zero),
      Finsupp.add_apply,prime.factorization_pow]
  have Dval : D.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => ltD.not_ge (Nat.le_of_dvd Dpos d))
  have leval := (Nat.factorization_le_iff_dvd onz (pos _)).mpr ord
  have atq := leval q
  rw [val,Dval,zero_add,Finsupp.single_eq_same] at atq
  have eq : o.factorization q=j+1 := by
    by_contra h
    apply fails ((Nat.factorization_le_iff_dvd onz (pos _)).mp ?_)
    intro r
    by_cases hr : r=q
    · subst r; rw [val,Dval,zero_add,Finsupp.single_eq_same]; omega
    · have h := leval r
      simpa [val,Finsupp.single_apply,hr,Ne.symm hr] using h
  refine ⟨eq,?_,?_⟩
  · by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at eq
    omega
  · intro r pr hd
    rcases pr.dvd_mul.mp (hd.trans ord) with d | d
    · exact (Nat.le_of_dvd Dpos d).trans ltD.le
    · exact ((Nat.prime_dvd_prime_iff_eq pr prime).mp (pr.dvd_of_dvd_pow d)).le

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Multiplicative-order signatures for distinct levels arising from arbitrary
ternary primes in the same even binary seed. The single-prime LTE step is
also used by @AlfredMelson in R1.H2.R1.H1.R1.H3.R1.H1.R2. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/-- Half the multiplicative order is the primitive plus-exponent for `q`. -/
theorem general_base {a q : ℕ} (pq : q.Prime) (hq : 2<q) (ea : Even a)
    (seed : q∣2^a+1) :
    let d := orderOf (2:ZMod q)/2
    ∃ m : ℕ, orderOf (2:ZMod q)=2*d ∧ a=d*m ∧ Odd m ∧ Even d ∧ q∣2^d+1 ∧
      2*d<q ∧ ¬q∣2*d := by
  obtain ⟨d,m,ord,am,om,ed,old,small,_⟩ := half_order pq hq ea seed
  dsimp only
  rw [ord,show 2*d/2=d by omega]
  refine ⟨m,rfl,am,om,ed,old,small,?_⟩
  have dp : 0<d := by
    by_contra! no
    have dz : d=0 := by omega
    simp [dz] at old
    have := Nat.le_of_dvd (by decide : 0<2) old
    omega
  exact fun h => (not_le_of_gt small) (Nat.le_of_dvd (by omega) h)

/-- At each `q`-adic level of the exponent there is a ternary prime of the
original seed whose order records its level and has largest prime divisor `q`. -/
theorem general_level {a q : ℕ} (pq : q.Prime) (hq : 2<q) (q3 : q%3=2)
    (ea : Even a) (seed : q∣2^a+1) (j : ℕ) (hj : j<a.factorization q) :
    ∃ t : ℕ, t.Prime ∧ 2<t ∧ t%3=2 ∧ t∣2^a+1 ∧
      orderOf (2:ZMod t) ∣ orderOf (2:ZMod q)*q^(j+1) ∧
      ¬orderOf (2:ZMod t) ∣ orderOf (2:ZMod q)*q^j ∧
      (orderOf (2:ZMod t)).factorization q=j+1 ∧ q∣orderOf (2:ZMod t) ∧
      ∀ r : ℕ, r.Prime → r∣orderOf (2:ZMod t) → r≤q := by
  obtain ⟨d,m,ord,am,om,ed,old,small,nd⟩ := half_order pq hq ea seed
  have oq := pq.odd_of_ne_two (by omega)
  have an : a≠0 := by rintro rfl; simp at hj
  have dp : 0<d := by by_contra! z; exact an (by rw [am,show d=0 by omega,zero_mul])
  have divA := (pq.pow_dvd_iff_le_factorization an).mpr (Nat.succ_le_of_lt hj)
  rw [am] at divA
  have divM := ((pq.coprime_iff_not_dvd.mpr nd).pow_left (j+1)).dvd_of_dvd_mul_left divA
  obtain ⟨s,ms⟩ := divM
  have os := (Nat.odd_mul.mp (ms ▸ om)).2
  let lo := d*q^j
  let X := 2^lo
  have turn : d*q^(j+1)=lo*q := by dsimp [lo]; ring
  have xold : q∣X+1 := old.trans (by
    have lift := (oq.pow (n:=j)).nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1
    simpa [X,lo,pow_mul] using lift)
  have even_lo := ed.mul_right (q^j)
  have x3 : X%3=1 := by
    obtain ⟨v,hv⟩ := even_lo
    have lev : lo=2*v := by change d*q^j=2*v; omega
    have cyc := (show Nat.ModEq 3 (2^2) 1 by decide).pow v
    simpa [X,lev,pow_mul,Nat.ModEq] using cyc
  obtain ⟨t,pt,ht,res,tot,fresh⟩ := new_cyclotomic_prime pq oq q3 x3 xold
  have next : t∣2^(lo*q)+1 := by simpa [pow_mul,X] using tot
  have finalD : t∣2^a+1 := next.trans (by
    have ex : a=(lo*q)*s := by rw [am,ms,←turn]; ring
    have lift := os.nat_add_dvd_pow_add_pow ((2:ℕ)^(lo*q)) 1
    simpa [ex,pow_mul] using lift)
  obtain ⟨full,_,prior⟩ := ladder_power_tests (b:=2) (lo:=lo) pt ht next fresh
  have edge1 : orderOf (2:ZMod q)*q^(j+1)=(lo*q)*2 := by rw [ord,←turn]; ring
  have edge0 : orderOf (2:ZMod q)*q^j=lo*2 := by rw [ord]; dsimp [lo]; ring
  have upper : orderOf (2:ZMod t)∣orderOf (2:ZMod q)*q^(j+1) :=
    edge1 ▸ orderOf_dvd_of_pow_eq_one full
  have lower : ¬orderOf (2:ZMod t)∣orderOf (2:ZMod q)*q^j := by
    rw [edge0]
    exact fun dv => prior (orderOf_dvd_iff_pow_eq_one.mp dv)
  obtain ⟨exactV,sup,largest⟩ := level_signature pq (ord ▸ (by omega : 0<2*d))
    (ord ▸ small) upper lower
  exact ⟨t,pt,ht,res,finalD,upper,lower,exactV,sup,largest⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

theorem count_distinct_labels {S R : Finset ℕ} {a : ℕ} {Q : ℕ}
    (reserved : Q∈R) (clean : ((fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) Q).1∉S)
    (reach : ∀ q∈S, ∀ i<a.factorization q, ∃ t∈R, (fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) t=(q,i+1)) :
    1 + ∑ q∈S,a.factorization q ≤ R.card := by
  classical
  let labels := S.biUnion fun q => (range (a.factorization q)).image (fun i => (q,i+1))
  have card : labels.card = ∑ q∈S, a.factorization q := by
    unfold labels
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro q _
      rw [Finset.card_image_of_injective,Finset.card_range]
      intro i j h
      exact Nat.succ.inj (congrArg Prod.snd h)
    · intro q hq r hr neq
      refine Finset.disjoint_left.mpr ?_
      rintro _ h1 h2
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j,_,h⟩ := Finset.mem_image.mp h2
      exact neq (congrArg Prod.fst h).symm
  have avoid : (fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) Q ∉ labels := by
    intro h
    obtain ⟨q,hq,z⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp z
    exact clean ((congrArg Prod.fst e) ▸ hq)
  have incl : insert ((fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) Q) labels ⊆ R.image (fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with e|s
    · exact e ▸ Finset.mem_image_of_mem _ reserved
    · obtain ⟨q,hq,z⟩ := Finset.mem_biUnion.mp s
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp z
      obtain ⟨t,ht,eq⟩ := reach q hq i (Finset.mem_range.mp hi)
      exact Finset.mem_image.mpr ⟨t,ht,eq⟩
  have h := (Finset.card_le_card incl).trans (Finset.card_image_le (s:=R) (f:=(fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q))))
  simpa [card,Finset.card_insert_of_notMem avoid,Nat.add_comm] using h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- The Lucas certificate for 67280421310721 is due to @adammcarter in the reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1`, theorem `prime_67280421310721`.
Its modular inequality helper comes from `Erdos1052.erdos_1052.R1.H2.R1.H1.R1`. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem fixed_q_gt_two : 2 < (67280421310721 : ℕ) := by decide

theorem fixed_q_dvd : (67280421310721:ℕ) ∣ 2^64+1 := by decide

theorem fixed_q_mod_three : (67280421310721:ℕ) % 3 = 2 := by decide

theorem fixed_q_order : orderOf (2:ZMod 67280421310721) = 128 := by
  let : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  let : Fact (2 < (67280421310721:ℕ)) := ⟨fixed_q_gt_two⟩
  have minus : (2 : ZMod 67280421310721)^(2^6:ℕ) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr fixed_q_dvd
    push_cast at z
    change (2 : ZMod 67280421310721)^64 = -1
    linear_combination z
  change orderOf (2 : ZMod 67280421310721) = (2:ℕ)^(6+1)
  apply orderOf_eq_prime_pow
  · exact minus ▸ ZMod.neg_one_ne_one
  · rw [pow_succ,pow_mul,minus]
    norm_num

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Reserve the initial Fermat prime and the forced positive-residue prime
    before charging the new cyclotomic primes to a fixed repeated support. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

theorem old_factor_at_seed {a : ℕ} (ha : a%128=64) : 67280421310721 ∣ 2^a+1 := by
  have eq : a=64*(2*(a/128)+1) := by omega
  have o : Odd (2*(a/128)+1) := ⟨a/128,by omega⟩
  have lift := o.nat_add_dvd_pow_add_pow ((2:ℕ)^64) 1
  have qr : (67280421310721:ℕ) ∣ 2^64+1 := by decide
  exact qr.trans (by simpa only [one_pow,←pow_mul,←eq] using lift)

theorem positive_prime_repeated {S : Finset ℕ} {n : ℕ}
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h : 137089^2 ∣ n) :
    137089∈S :=
  (spec 137089).mpr ⟨by norm_num,by decide,h⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- A finite product with one prescribed small factor requires a second small factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

theorem thick_other {S : Finset ℕ} (card : S.card ≤ 44) (mem : 137089 ∈ S)
    (thick : (5001/5000 : ℚ) < ∏ z ∈ S, (1 + 5/(z:ℚ))) :
    ∃ y ∈ S, y ≠ 137089 ∧ y < 67280421310721 := by
  classical
  by_contra! h
  let T := S.erase 137089
  have tiny (z : ℕ) (hz : z ∈ T) : (1:ℚ) + 5/z ≤ 1+1/100000000 := by
    have low : 67280421310721 ≤ z := h z (mem_of_mem_erase hz) (ne_of_mem_erase hz)
    have big : (67280421310721 : ℚ) ≤ z := by exact_mod_cast low
    have pos : (0 : ℚ) < z := by linarith
    apply add_le_add_right
    apply (div_le_iff₀ pos).mpr
    linarith
  have rest : (∏ z ∈ T, (1 + 5/(z:ℚ))) ≤ (1 + 1/100000000 : ℚ)^44 := calc
    _ ≤ ∏ _ ∈ T,(1+1/100000000 : ℚ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) tiny
    _ = (1+1/100000000 : ℚ)^T.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card (Finset.erase_subset ..)).trans card)
  have pe := Finset.mul_prod_erase S (fun z : ℕ => (1:ℚ) + 5/z) mem
  have eq : (1 + 5/(137089:ℚ))*(∏ z ∈ T, (1 + 5/(z:ℚ))) = ∏ z ∈ S, (1 + 5/(z:ℚ)) := pe
  rw [←eq] at thick
  have up := mul_le_mul_of_nonneg_left rest (by norm_num : (0:ℚ) ≤ 1 + 5/137089)
  have cap : (1 + 5/137089 : ℚ)*(1+1/100000000)^44 ≤ 5001/5000 := by norm_num
  exact (not_lt_of_ge (up.trans cap)) thick

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Reserve the least additional member forced by thickness. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

/-- The largest prime factor of a nonzero multiplicative order is less
than the characteristic. This also covers order one by the empty supremum. -/
theorem order_label_smaller {t : ℕ} (pt : t.Prime) (ht : 2 < t) :
    ((fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) t).1 < t := by
  let : Fact t.Prime := ⟨pt⟩
  have nz : (2 : ZMod t) ≠ 0 := by
    change ((2:ℕ) : ZMod t) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) ht
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have le := Nat.le_of_dvd (by omega : 0 < t-1) dv
  change (orderOf (2:ZMod t)).primeFactors.sup id < t
  apply Nat.lt_of_le_of_lt (Finset.sup_le ?_) (show t-1<t by omega)
  intro p hp
  obtain ⟨_,pd,on⟩ := Nat.mem_primeFactors.mp hp
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero on) pd).trans le

/-- An element smaller than the initial Fermat prime reserves a third place.
Choose the least element after removing the positive-residue prime. No
label can be realized at this minimum because its source would be smaller. -/
theorem count_with_three_reserved {S R : Finset ℕ} {a Q c : ℕ}
    (sub : R ⊆ S) (qmem : Q∈R) (qorder : orderOf (2:ZMod Q)=128)
    (notTwo : 2∉R) (cmem : c∈S) (cout : c∉R)
    (early : ∃ y∈S, y≠c ∧ y<Q)
    (small : ∀ t∈R,((fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) t).1<t)
    (reach : ∀ q∈R, ∀ i<a.factorization q, ∃ t∈R, (fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) t=(q,i+1)) :
    3 + ∑ q∈R,a.factorization q ≤ S.card := by
  obtain ⟨y,ys,yc,yQ⟩ := early
  let E := S.erase c
  have ye : y∈E := Finset.mem_erase.mpr ⟨yc,ys⟩
  have ne : E.Nonempty := ⟨y,ye⟩
  let m := E.min' ne
  have me : m∈E := Finset.min'_mem _ _
  have mQ : m<Q := (Finset.min'_le _ y ye).trans_lt yQ
  have incl : R ⊆ E := fun z hz => Finset.mem_erase.mpr ⟨fun h => cout (h ▸ hz),sub hz⟩
  have qr : Q∈E.erase m := Finset.mem_erase.mpr ⟨by omega,incl qmem⟩
  have clean : ((fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) Q).1∉R := by
    change (orderOf (2:ZMod Q)).primeFactors.sup id ∉ R
    rw [qorder]
    change (2^7 : ℕ).primeFactors.sup id ∉ R
    simpa using notTwo
  have reach' (q : ℕ) (hq : q∈R) (i : ℕ) (hi : i<a.factorization q) :
      ∃ t∈E.erase m,(fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) t=(q,i+1) := by
    obtain ⟨t,ht,lab⟩ := reach q hq i hi
    have gt : q<t := lt_of_eq_of_lt (congrArg Prod.fst lab).symm (small t ht)
    have m_le : m≤q := Finset.min'_le _ q (incl hq)
    exact ⟨t,Finset.mem_erase.mpr ⟨by omega,incl ht⟩,lab⟩
  have bound := count_distinct_labels qr clean reach'
  have es := Finset.card_erase_add_one cmem
  have ms := Finset.card_erase_add_one me
  change E.card + 1 = S.card at es
  omega

theorem fixed_f6_capacity_three {S : Finset ℕ} {n a : ℕ}
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pos : 137089^2 ∣ n)
    (ha : a%128=64) (card : S.card≤44)
    (thick : (5001/5000:ℚ)<∏ z∈S,(1+5/(z:ℚ)))
    (cover : ∀ t : ℕ, t.Prime → 2<t → t%3=2 → t∣2^a+1 → t∈S)
    (reach : ∀ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), ∀ i<a.factorization q,
      ∃ t ∈ S.filter (fun t => t%3=2 ∧ t∣2^a+1), (fun (t : ℕ) => let o := orderOf (2:ZMod t); let q := o.primeFactors.sup id; (q, o.factorization q)) t=(q,i+1)) :
    3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1),a.factorization q ≤ S.card := by
  let R := S.filter (fun q => q%3=2 ∧ q∣2^a+1)
  have qdiv := old_factor_at_seed ha
  have qmem : 67280421310721 ∈ R := Finset.mem_filter.mpr
    ⟨cover _ prime_67280421310721 (by decide) (by decide) qdiv,by decide,qdiv⟩
  have notTwo : 2 ∉ R := fun h => (spec 2).mp (Finset.mem_filter.mp h).1 |>.2.1 rfl
  have cnot : 137089 ∉ R := fun h => (by decide : (137089:ℕ)%3≠2) (Finset.mem_filter.mp h).2.1
  have cmem := positive_prime_repeated spec pos
  apply count_with_three_reserved (Finset.filter_subset _ _) qmem fixed_q_order notTwo
    cmem cnot (thick_other card cmem thick) _ reach
  intro t ht
  obtain ⟨pt,t2,-⟩ := (spec t).mp (Finset.mem_filter.mp ht).1
  exact order_label_smaller pt (by have := pt.two_le; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Three spare positions in the thick repeated-support branch. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

-- The cardinality ceiling is from sepivip's merged reduction, PR 51580.
theorem support_card_le {S : Finset ℕ}
    (admissible : ∀ z ∈ S, S.card+3 ≤ z)
    (upper : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (thick : 5001/5000 < ∏ z∈S, (1+5/(z:ℚ))) : S.card ≤ 44 := by
  classical
  by_contra! high
  have big : (48:ℚ) ≤ (S.card:ℚ)+3 := by exact_mod_cast (show 48 ≤ S.card+3 by omega)
  let v := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))-1
  have base (z) (hz : z∈S) : (S.card:ℚ)+3 ≤ z := by exact_mod_cast admissible z hz
  have pos (z) (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith [base z hz]
  have eq (z) (hz : z∈S) : v z = ((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) := by
    dsimp [v]
    field_simp [(pos z hz).ne']
    ring
  have nonneg (z) (hz : z∈S) : 0 ≤ v z := by rw [eq z hz]; exact div_nonneg (by positivity) (pos z hz).le
  have each (z) (hz : z∈S) : 1+5/(z:ℚ) ≤ 1+(5/48)*v z := by
    rw [eq z hz, ← mul_div_assoc]
    apply add_le_add le_rfl
    calc
      5/(z:ℚ) ≤ 5/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) (pos z hz) (by
          have h : (0:ℚ) ≤ S.card := by positivity
          linarith only [h])
      _ ≤ 5/48*((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_right (by linarith) (pos z hz).le
  have hp := Finset.prod_le_prod (s:=S) (fun z (_ : z∈S) => (show (0:ℚ) ≤ 1+5/(z:ℚ) by positivity)) each
  have step := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.prod_one_add_mul_le S v (5/48) (by norm_num) (by norm_num) nonneg
  have heq : (∏ z∈S, (1+v z)) = ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at step
  linarith [hp.trans step]

theorem simultaneous_budget_three {n a : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (big : ∀p∈S,128≤p) (five : 5∣n) (aeq : a=padicValNat 2 n)
    (ha : a%128=64) (positive : 137089^2∣n)
    (card : S.card≤44) (thick : (5001/5000:ℚ)<∏ z∈S,(1+5/(z:ℚ))) :
    3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), a.factorization q ≤ S.card := by
  have cover (p : ℕ) := negative_seed_mem (t:=p) hn spec big five aeq (by omega) (by omega)
  apply fixed_f6_capacity_three spec positive ha card thick cover
  intro q hq i hi
  obtain ⟨qs,qres,qseed⟩ := mem_filter.mp hq
  have pq := ((spec q).mp qs).1
  have qlarge := big q qs
  obtain ⟨t,pt,gt,r,seed,_,_,val,dv,maxp⟩ := general_level pq (by omega) qres
    (by exact ⟨a/2,by omega⟩) qseed i hi
  refine ⟨t,mem_filter.mpr ⟨cover _ pt gt r seed,r,seed⟩,?_⟩
  let o := orderOf (2:ZMod t)
  have on : o≠0 := by
    intro zero
    change o.factorization q = i+1 at val
    simp [zero] at val
  have qm : q∈o.primeFactors := Nat.mem_primeFactors.mpr ⟨pq,dv,on⟩
  have eq : o.primeFactors.sup id=q := le_antisymm (Finset.sup_le fun p hp =>
    maxp p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) (Finset.le_sup (f:=id) qm)
  change (o.primeFactors.sup id, o.factorization (o.primeFactors.sup id))=(q,i+1)
  rw [eq]
  exact congrArg (Prod.mk q) val

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- The simultaneous budget bounds each charged valuation of the odd multiplier. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

theorem control_charged {n a m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (big : ∀p∈S,128≤p) (five : 5∣n) (an : a=padicValNat 2 n)
    (ha : a%128=64) (am : a=64*m)
    (budget : 3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), a.factorization q ≤ S.card) :
    (∀ p : ℕ, p%3=2 ∧ p∣2^a+1 → m.factorization p ≤ S.card) ∧
    (∀ p∈m.primeFactors, max (2^64+1) (S.sup id) < p → ¬(p%3=2 ∧ p∣2^a+1)) := by
  classical
  have apos : 0 < a := by omega
  have mpos : 0 < m := by omega
  have noTwo : ¬2 ∣ 2^a+1 := by
    have h : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    exact fun h' => (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_right h).mpr h')
  have cover (p : ℕ) (prime : p.Prime) (res : p%3=2) (seed : p∣2^a+1) : p∈S := by
    have ne : p≠2 := fun eq => noTwo (eq ▸ seed)
    have two := prime.two_le
    exact negative_seed_mem hn spec big five an (by omega) apos prime (by omega) res seed
  constructor
  · rintro p ⟨res,seed⟩
    by_cases prime : p.Prime
    · have member : p ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1) :=
        Finset.mem_filter.mpr ⟨cover p prime res seed,res,seed⟩
      have term := Finset.single_le_sum (s:=S.filter (fun q => q%3=2 ∧ q∣2^a+1))
        (f:=fun q => a.factorization q) (fun q _ => Nat.zero_le _) member
      have md : m∣a := ⟨64,by rw [am,Nat.mul_comm]⟩
      have below := (Nat.factorization_le_iff_dvd mpos.ne' apos.ne').mpr md p
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
  · rintro p hp large ⟨res,seed⟩
    have ps := cover p (Nat.prime_of_mem_primeFactors hp) res seed
    have le : p≤S.sup id := Finset.le_sup (f:=id) ps
    exact (Nat.not_le_of_gt ((le_max_right _ _).trans_lt large)) le

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- A high cyclotomic layer has simple prime factors of known order. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/-- Frobenius makes the level prime an old factor only if it divides the
initial Fermat number. -/
private theorem level_prime_not_dvd {q : ℕ} (pq : q.Prime) (old : ¬q ∣ 2^64+1) (k : ℕ) :
    ¬q ∣ 2^(64*q^k)+1 := by
  let : Fact q.Prime := ⟨pq⟩
  have frob (z : ZMod q) (j : ℕ) : z^(q^j)=z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  intro h
  apply old
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have base := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at base ⊢
  have hzero : (2:ZMod q)^64+1=0 := by simpa only [pow_mul,frob] using base
  norm_num at hzero
  exact hzero

theorem clean_layer {S : Finset ℕ} {q j m : ℕ}
    (pq : q.Prime) (oq : Odd q) (om : Odd m) (level : q^(j+1) ∣ m)
    (old : ¬q ∣ 2^64+1)
    (cover : ∀ t : ℕ, t.Prime → 2<t → t%3=2 → t ∣ 2^(64*m)+1 → t∈S)
    (squares : ∀ t : ℕ, t.Prime → 2<t → t^2 ∣ 2^(64*m)+1 → t∈S)
    (high : S.sup id < 128*q^(j+1)) :
    let C := (2^(64*q^(j+1))+1)/(2^(64*q^j)+1)
    Squarefree C ∧ C ∣ 2^(64*m)+1 ∧ ∀ t : ℕ, t.Prime → t∣C →
      orderOf (2:ZMod t)=128*q^(j+1) ∧ t%3=1 ∧ t∉S := by
  let X := 2^(64*q^j)
  let C := (X^q+1)/(X+1)
  have adj : X^q = 2^(64*q^(j+1)) := by dsimp [X]; rw [←pow_mul]; ring_nf
  change Squarefree ((2^(64*q^(j+1))+1)/(X+1)) ∧ _
  rw [←adj]
  change Squarefree C ∧ C ∣ 2^(64*m)+1 ∧ ∀ t : ℕ, t.Prime → t∣C → _
  have d : X+1 ∣ X^q+1 := by simpa using oq.nat_add_dvd_pow_add_pow X 1
  have eq : X^q+1=(X+1)*C := (Nat.mul_div_cancel' d).symm
  have leveldiv : C ∣ 2^(64*q^(j+1))+1 := adj ▸ (eq ▸ dvd_mul_left C (X+1))
  obtain ⟨b,mb⟩ := level
  have oddb := (Nat.odd_mul.mp (mb ▸ om)).2
  have seeddiv : C ∣ 2^(64*m)+1 := leveldiv.trans (by
    simpa [mb,pow_mul] using oddb.nat_add_dvd_pow_add_pow (2^(64*q^(j+1))) 1)
  have oddPr (t : ℕ) (pt : t.Prime) (tc : t ∣ C) : 2<t := by
    have mnz : m≠0 := by rintro rfl; simp at om
    have even : 2 ∣ 2^(64*m) := dvd_pow_self _ (by omega)
    have lifted := tc.trans seeddiv
    have := pt.two_le
    by_contra! low
    obtain rfl : t=2 := by omega
    omega
  have data (t : ℕ) (pt : t.Prime) (tc : t ∣ C) :
      orderOf (2:ZMod t)=128*q^(j+1) ∧ t∉S := by
    have full := tc.trans leveldiv
    have ne : t≠q := fun e => level_prime_not_dvd pq old (j+1) (e ▸ full)
    have fresh : ¬t ∣ X+1 := fun hp => ne (quotient_prime_common pq oq pt eq tc hp)
    have ord := ladder_order (b:=2) (u:=6) (j:=j) pq pt (oddPr t pt tc) full fresh
    let : Fact t.Prime := ⟨pt⟩
    have gt := oddPr t pt tc
    have nonzero : (2:ZMod t)≠0 := by
      change ((2:ℕ):ZMod t)≠0
      rw [ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) gt
    have fermat := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)
    have small := Nat.le_of_dvd (by omega : 0<t-1) fermat
    refine ⟨ord,fun hs => ?_⟩
    have h := Finset.le_sup (f:=id) hs
    change t ≤ S.sup id at h
    change orderOf (2:ZMod t)=128*q^(j+1) at ord
    omega
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro t pt twice
    have tc := (dvd_mul_right t t).trans twice
    exact (data t pt tc).2 (squares t pt (oddPr t pt tc) (by simpa [pow_two] using twice.trans seeddiv))
  · refine ⟨seeddiv,?_⟩
    intro t pt tc
    obtain ⟨ord,out⟩ := data t pt tc
    have lifted := tc.trans seeddiv
    have no2 : t%3≠2 := fun h => out (cover t pt (oddPr t pt tc) h lifted)
    have no0 : t%3≠0 := by
      intro h
      have df := (Nat.dvd_of_mod_eq_zero h).trans lifted
      have md : Nat.ModEq 3 (2^64) 1 := by decide
      have hm := md.pow m
      simp only [one_pow, ←pow_mul,Nat.ModEq] at hm
      omega
    exact ⟨ord,by omega,out⟩

/-- Under the repeated-prime support condition, each prime of the clean
layer occurs with exponent one in the original unitary perfect number. -/
theorem clean_high_level {n q j m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (big : ∀ p∈S, 128≤p) (five : 5∣n)
    (am : padicValNat 2 n=64*m) (pq : q.Prime) (oq : Odd q) (om : Odd m)
    (level : q^(j+1)∣m) (old : ¬q∣2^64+1) (high : max 2100 (S.sup id) < 128*q^(j+1)) :
    let C := (2^(64*q^(j+1))+1)/(2^(64*q^j)+1)
    Squarefree C ∧ ∀ t∈C.primeFactors, t%3=1 ∧
      orderOf (2:ZMod t)=128*q^(j+1) ∧ n.factorization t=1 := by
  let C := (2^(64*q^(j+1))+1)/(2^(64*q^j)+1)
  have pos : 0 < 64*m := Nat.mul_pos (by decide) om.pos
  have fac : n.factorization 2=64*m := (Nat.factorization_def n Nat.prime_two).trans am
  have dvd2 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (show 1 ≤ n.factorization 2 by omega)
  have component := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^(n.factorization p))
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd2,hn.2.ne'⟩)
  rw [R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn,fac,Nat.add_comm 1] at component
  have even : 2 ∣ 2^(64*m) := dvd_pow_self _ pos.ne'
  have cop : (2^(64*m)+1).Coprime 2 := Nat.coprime_two_right.mpr (by
    rw [Nat.odd_iff]; omega)
  have seedn := cop.dvd_of_dvd_mul_left component
  obtain ⟨sf,seed,clean⟩ := clean_layer pq oq om level old
    (fun t => negative_seed_mem (t:=t) hn spec big five am.symm (by omega) pos)
    (fun t pt gt h => (spec t).mpr ⟨pt,by omega,h.trans seedn⟩)
    ((le_max_right 2100 _).trans_lt high)
  refine ⟨sf,?_⟩
  intro t ht
  obtain ⟨pt,tc,_⟩ := Nat.mem_primeFactors.mp ht
  obtain ⟨ord,res,out⟩ := clean t pt tc
  have tn := tc.trans (seed.trans seedn)
  have val := pt.factorization_pos_of_dvd hn.2.ne' tn
  have two : t≠2 := by rintro rfl; omega
  have bound : ¬2 ≤ n.factorization t := fun h =>
    out ((spec t).mpr ⟨pt,two,(pt.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  exact ⟨res,ord,by omega⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Which odd primes can occur in the successors of large simple components.
The multiplicative identity is the ancestor's `prod_eq_two_mul`. The
two-component saturation at 3 also occurs in the accepted Fermat6New branch.
Here the seven fixed simple components and the binary component are retained
simultaneously in the product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

private theorem square_in_support {n p : ℕ} {S : Finset ℕ}
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pp : p.Prime) (p2 : p≠2) (sq : p^2∣2*n) : p∈S := by
  have cop := (Nat.coprime_primes pp Nat.prime_two).2 p2
  exact (spec p).2 ⟨pp,p2,(cop.pow_left 2).dvd_of_dvd_mul_left sq⟩

private theorem layer_product_dvd {n : ℕ} {T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (fixed : ∀ p∈({3,5,7,19,31,223,607}:Finset ℕ), p∣n ∧ n.factorization p=1)
    (layer : ∀ p∈T, p.Prime ∧ p∣n ∧ 2100<p ∧ n.factorization p=1) :
    (2^(padicValNat 2 n)+1)*(2^23*(3*5*7*19))*(∏t∈T,(t+1)) ∣ 2*n := by
  let F : Finset ℕ := {3,5,7,19,31,223,607}
  let f (p : ℕ) := 1+p^(n.factorization p)
  have hF : ∀p∈F, p.Prime ∧ p<2100 := by
    intro p hp
    simp [F] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have ft : Disjoint F T := Finset.disjoint_left.mpr (fun _ hp ht =>
    (not_lt_of_ge (hF _ hp).2.le) (layer _ ht).2.2.1)
  have ns : insert 2 (F∪T) ⊆ n.primeFactors := by
    intro p ph
    refine Nat.mem_primeFactors.mpr ⟨?_,?_,hn.2.ne'⟩ <;>
      obtain hp|hp := Finset.mem_insert.mp ph
    · simpa [hp] using Nat.prime_two
    · obtain h|h := Finset.mem_union.mp hp
      · exact (hF _ h).1
      · exact (layer _ h).1
    · simpa [hp] using two
    · obtain h|h := Finset.mem_union.mp hp
      · exact (fixed _ h).1
      · exact (layer _ h).2.1
  have out : 2∉F∪T := by
    intro pr
    obtain h|h := Finset.mem_union.mp pr
    · exact (by decide : 2∉F) h
    · have := (layer _ h).2.2.1; omega
  have ds := Finset.prod_dvd_prod_of_subset _ _ f ns
  have full : (∏p∈n.primeFactors,f p)=2*n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have small : (∏p∈F,f p)=2^23*(3*5*7*19) := calc
    _ = ∏p∈F,(p+1) := Finset.prod_congr rfl (fun p hp => by simp [f,(fixed p hp).2,Nat.add_comm])
    _ = _ := by decide
  have large : (∏p∈T,f p)=∏p∈T,(p+1) :=
    Finset.prod_congr rfl (fun p hp => by simp [f,(layer _ hp).2.2.2,Nat.add_comm])
  have binary : f 2=2^(padicValNat 2 n)+1 := by
    simp [f,Nat.factorization_def n Nat.prime_two,Nat.add_comm]
  rw [full,Finset.prod_insert out,Finset.prod_union ft,small,large,binary,←Nat.mul_assoc] at ds
  exact ds

/-- The fixed donors exhaust the primes 3, 5, 7 and 19. Every odd square in
the entire successor product belongs to the repeated support. Simple binary
seed primes are also unavailable anywhere in this product. -/
theorem layer_suppliers {n : ℕ} {S T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (big : ∀p∈S,128≤p)
    (fixed : ∀ p∈({3,5,7,19,31,223,607}:Finset ℕ), p∣n ∧ n.factorization p=1)
    (layer : ∀p∈T,p.Prime ∧ p∣n ∧ 2100<p ∧ p∉S) :
    let P := ∏t∈T,(t+1)
    (2^(padicValNat 2 n)+1)*(2^23*(3*5*7*19))*P ∣ 2*n ∧
    P∣2*n ∧ P.Coprime (3*5*7*19) ∧
    (∀p,p.Prime → p≠2 → p^2∣P → p∈S) ∧
    (∀t∈T,∀u∈T,t≠u → ∀p,p.Prime → p≠2 → p∣t+1 → p∣u+1 → p∈S) ∧
    (∀p,p.Prime → p≠2 → p∣2^(padicValNat 2 n)+1 → p∣P → p∈S) := by
  let P := ∏t∈T,(t+1)
  let B := 2^(padicValNat 2 n)+1
  let L := 3*5*7*19
  have simple (p : ℕ) (hp : p∈T) : n.factorization p=1 := by
    obtain ⟨pp,pn,gt,out⟩ := layer _ hp
    have pos := pp.factorization_pos_of_dvd hn.2.ne' pn
    have bound : ¬2≤n.factorization p := fun h => out ((spec p).2
      ⟨pp,by omega,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have full : B*(2^23*L)*P ∣ 2*n := layer_product_dvd hn two fixed (fun p hp =>
    ⟨(layer p hp).1,(layer p hp).2.1,(layer p hp).2.2.1,simple p hp⟩)
  have supply : P∣2*n := (dvd_mul_left P _).trans full
  have right (c : ℕ) (hd : c∣B*(2^23*L)) (hp : c∣P) : c^2∣2*n :=
    (show c^2∣B*(2^23*L)*P by simpa [pow_two] using Nat.mul_dvd_mul hd hp).trans full
  refine ⟨full,supply,?_,fun p pp p2 sq => square_in_support spec pp p2 (sq.trans supply),?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p pp hp hl
    have mem := square_in_support spec pp (by
      rintro rfl; exact (by decide : ¬2∣3*5*7*19) hl)
      (right p (hl.trans ((dvd_mul_left L _).trans (dvd_mul_left _ B))) hp)
    have lt : p<128 := by
      obtain hp|hp := pp.dvd_mul.mp hl
      · obtain hp|hp := pp.dvd_mul.mp hp
        · obtain hp|hp := pp.dvd_mul.mp hp <;> have := Nat.le_of_dvd (by decide) hp <;> omega
        · have := Nat.le_of_dvd (by decide) hp; omega
      · have := Nat.le_of_dvd (by decide) hp; omega
    exact (not_le_of_gt lt) (big _ mem)
  · intro t ht u hu ne p pp p2 dt du
    have sub : ({t,u}:Finset ℕ)⊆T := Finset.insert_subset ht (Finset.singleton_subset_iff.mpr hu)
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
    rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at both
    apply square_in_support spec pp p2
    exact (show p^2∣(t+1)*(u+1) by simpa [pow_two] using Nat.mul_dvd_mul dt du).trans
      (both.trans supply)
  · intro p pp p2 hb hp
    exact square_in_support spec pp p2 (right p (hb.trans (dvd_mul_right B _)) hp)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Small odd primes occur at most once because every repeated odd prime is at least 2100. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

variable {n : ℕ} {S : Finset ℕ}
  (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
  (size : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
  (bound : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)

include spec size bound

theorem small_no_square {p : ℕ} (pp : p.Prime) (ne : p ≠ 2) (lt : p < 2100) :
    ¬p^2 ∣ n := by
  have large := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (N := S) (fun z hz => ⟨((spec z).mp hz).1, size z hz⟩) bound
  exact fun sq => lt.not_ge (large p ((spec p).mpr ⟨pp, ne, sq⟩))

theorem small_factorization_one {p : ℕ} (pp : p.Prime) (ne : p ≠ 2) (lt : p < 2100)
    (d : p ∣ n) : n.factorization p = 1 := by
  have ns := small_no_square spec size bound pp ne lt
  have hn : n ≠ 0 := fun h => ns (h ▸ dvd_zero _)
  have low := (pp.dvd_iff_one_le_factorization hn).mp d
  have high : ¬2 ≤ n.factorization p := fun h => ns ((pp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

theorem known_donor_simple
    (div : ∀p ∈ ({3,5,7,19,31,223,607} : Finset ℕ), p ∣ n) :
    ∀p ∈ ({3,5,7,19,31,223,607} : Finset ℕ), p ∣ n ∧ n.factorization p = 1 := by
  intro p hp
  have facts : p.Prime ∧ p ≠ 2 ∧ p < 2100 := by fin_cases hp <;> norm_num
  exact ⟨div p hp, small_factorization_one spec size bound facts.1 facts.2.1 facts.2.2 (div p hp)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- A common prime of the odd binary exponent and the initial Fermat number is charged. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- The two factors in the sixth Fermat number are both prime. If a common divisor
also divides the odd multiplier, lifting the exponent makes its square divide the
binary component. The excluded square removes the smaller factor. -/
theorem exclude_old_common {n a m q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (om : Odd m) (hm : q ∣ m) (pq : q.Prime) (oq : Odd q)
    (seed : q ∣ 2^64+1) (am : a=64*m) (an : a=padicValNat 2 n)
    (no : ¬274177^2 ∣ n) (uncharged : ¬(q%3=2 ∧ q ∣ 2^a+1)) : False := by
  have fact : (2:ℕ)^64+1=274177*67280421310721 := by decide
  have parts := pq.dvd_mul.mp (fact ▸ seed)
  rcases parts with small | big
  · have eq := (Nat.prime_dvd_prime_iff_eq pq (by norm_num : Nat.Prime 274177)).mp small
    subst q
    let : Fact (Nat.Prime 274177) := ⟨pq⟩
    have hb : ¬274177 ∣ 2^64 := fun h => pq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr seed)
    have lte := padicValNat.pow_add_pow (x:=(2:ℕ)^64) (y:=1) oq seed hb om
    have lv : 1 ≤ padicValNat 274177 ((2:ℕ)^64+1) :=
      (padicValNat_dvd_iff_le (by positivity : (2:ℕ)^64+1 ≠ 0)).mp (by rw [pow_one]; exact seed)
    have lm : 1 ≤ padicValNat 274177 m :=
      (padicValNat_dvd_iff_le om.pos.ne').mp (by simpa using hm)
    rw [one_pow,←pow_mul,←am] at lte
    have sq : 274177^2 ∣ (2:ℕ)^a+1 := (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
    have pos : 0 < a := by rw [am]; exact Nat.mul_pos (by decide) om.pos
    have fac : n.factorization 2=a := (Nat.factorization_def n Nat.prime_two).trans an.symm
    have dvd2 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (show 1≤n.factorization 2 by omega)
    have component := dvd_prod_of_mem (fun p : ℕ => 1+p^(n.factorization p))
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd2,hn.2.ne'⟩)
    rw [prod_eq_two_mul hn,fac,Nat.add_comm 1] at component
    exact no ((by decide : Nat.Coprime (274177^2) 2).dvd_of_dvd_mul_left (sq.trans component))
  · have eq := (Nat.prime_dvd_prime_iff_eq pq prime_67280421310721).mp big
    subst q
    have lift := om.nat_add_dvd_pow_add_pow ((2:ℕ)^64) 1
    exact uncharged ⟨fixed_q_mod_three,seed.trans (by simpa only [one_pow,←pow_mul,←am] using lift)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- The arithmetic and successor-product bounds for every high uncharged
layer of the odd part of the binary exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

theorem high_profile {S : Finset ℕ} {n m : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈S,128≤z ∧ S.card+3≤z)
    (upper : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (five : 5∣n) (no274177 : ¬274177^2∣n)
    (donors : ∀z∈({3,5,7,19,31,223,607}:Finset ℕ),z∣n)
    (am : padicValNat 2 n=64*m) (om : Odd m) :
    ∀ p∈m.primeFactors, ¬(p%3=2 ∧ p∣2^(padicValNat 2 n)+1) →
      ∀ j : ℕ, p^(j+1)∣m → max 2100 (S.sup id) < 128*p^(j+1) →
      let C := (2^(64*p^(j+1))+1)/(2^(64*p^j)+1)
      Squarefree C ∧ (∀ t ∈ C.primeFactors,
        t%3=1 ∧ orderOf (2:ZMod t)=128*p^(j+1) ∧ n.factorization t=1) ∧
      2^23*1995*(2^(padicValNat 2 n)+1)*(∏t∈C.primeFactors,(t+1)) ∣ 2*n := by
  intro p hp uncharged j level high
  let C := (2^(64*p^(j+1))+1)/(2^(64*p^j)+1)
  have pp := Nat.prime_of_mem_primeFactors hp
  have pm := Nat.dvd_of_mem_primeFactors hp
  have op : Odd p := by
    obtain ⟨k,eq⟩ := pm
    exact (Nat.odd_mul.mp (eq ▸ om)).1
  have old : ¬p∣2^64+1 := fun h =>
    exclude_old_common hn om pm pp op h am rfl no274177 uncharged
  have big (z : ℕ) (hz : z∈S) : 128≤z := (size z hz).1
  obtain ⟨sq,info⟩ := clean_high_level hn spec big five am pp op om level old high
  change ∀ t∈C.primeFactors, t%3=1 ∧ orderOf (2:ZMod t)=128*p^(j+1) ∧ n.factorization t=1 at info
  have pos : 0<padicValNat 2 n := am ▸ Nat.mul_pos (by decide) om.pos
  have two := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by
    rw [Nat.factorization_def n Nat.prime_two]; omega)
  have layer (t : ℕ) (ht : t∈C.primeFactors) : t.Prime ∧ t∣n ∧ 2100<t ∧ t∉S := by
    obtain ⟨res,ord,once⟩ := info t ht
    have pt := Nat.prime_of_mem_primeFactors ht
    have tn := (pt.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
    have gt : 2<t := by have := pt.two_le; omega
    let : Fact t.Prime := ⟨pt⟩
    have nonzero : (2:ZMod t)≠0 := by
      change ((2:ℕ):ZMod t)≠0
      rw [ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) gt
    have fermat := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)
    have bound := Nat.le_of_dvd (by omega : 0<t-1) fermat
    rw [ord] at bound
    refine ⟨pt,tn,by omega,fun ts => ?_⟩
    have := (pt.pow_dvd_iff_le_factorization hn.2.ne').mp ((spec t).mp ts).2.2
    omega
  have fixed := known_donor_simple spec size upper donors
  have prod := (layer_suppliers hn two spec big fixed layer).1
  refine ⟨sq,info,?_⟩
  simpa only [show 3*5*7*19=1995 by decide,Nat.mul_comm (2^(padicValNat 2 n)+1) (2^23*1995)] using prod

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Recover the simultaneous bound and the full layer data from the parent hypotheses. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6
open Finset

private theorem fixed_residue_multiplier (u : ℕ) (r : u%128=64) :
    u=64*(u/64) ∧ Odd (u/64) := by
  exact ⟨by omega, u/128, by omega⟩

set_option maxHeartbeats 1000000 in
theorem physical_profile : ∀ (S : Finset ℕ) (n : ℕ), ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)) →
    let a := padicValNat 2 n
    let m := a/64
    (3 + ∑ q ∈ S.filter (fun q => q%3=2 ∧ q∣2^a+1), a.factorization q ≤ S.card) ∧
    (∀ p : ℕ, p%3=2 ∧ p∣2^a+1 → m.factorization p ≤ S.card) ∧
    (∀ p∈m.primeFactors, max (2^64+1) (S.sup id) < p → ¬(p%3=2 ∧ p∣2^a+1)) ∧
    (∀ p∈m.primeFactors, ¬(p%3=2 ∧ p∣2^a+1) → ∀ j : ℕ, p^(j+1)∣m → max 2100 (S.sup id) < 128*p^(j+1) → let C := (2^(64*p^(j+1))+1)/(2^(64*p^j)+1)
    Squarefree C ∧ (∀ t ∈ C.primeFactors, t%3=1 ∧ orderOf (2:ZMod t)=128*p^(j+1) ∧ n.factorization t=1) ∧
    2^23*1995*(2^a+1)*(∏t∈C.primeFactors,(t+1)) ∣ 2*n) := by
  rintro S n ⟨hn, _, spec, size, upper, _, three, five, seven, nineteen, _, _, _,
    thirtyOne, _, twoTwoThree, sixOhSeven, _, thick, _, ha, no274177, pos137089, _, _, _, _⟩
  let a := padicValNat 2 n
  let m := a/64
  have hr : a%128=64 := ha
  obtain ⟨am,om⟩ := fixed_residue_multiplier a hr
  have big (z : ℕ) (hz : z∈S) : 128≤z := (size z hz).1
  have card := support_card_le (fun z hz => (size z hz).2) upper thick
  have budget := simultaneous_budget_three hn spec big five rfl hr pos137089 card thick
  obtain ⟨ctrl,gap⟩ := control_charged hn spec big five rfl hr am budget
  refine ⟨budget,ctrl,gap,?_⟩
  have donors (z : ℕ) (h : z∈({3,5,7,19,31,223,607}:Finset ℕ)) : z∣n := by
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact high_profile hn spec size upper five no274177 donors am om

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

/- Apply the physical constraints to the fixed-support compactness argument. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.FixedF6

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H1 :=
  assemble physical_profile

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1
