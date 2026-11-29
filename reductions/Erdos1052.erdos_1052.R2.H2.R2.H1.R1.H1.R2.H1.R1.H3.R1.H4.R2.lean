import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

/-!
The parent reduction (#58349) identifies the two marked primes as odd
cyclotomic quotients. A composite odd-part predecessor rules each of them
out of the finite union of limiting prime chains at sufficiently large
indices. The difference-of-squares identity rules out base 4. The two
remaining cases retain the unitary-divisor balance and the limit hypotheses.
Credit to @strantalis for the parent and @defvs for the earlier base analysis.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R2


theorem five_quotient_not_prime {s Y : ℕ} (hs : Odd s) (hlarge : 5 < s)
    (heq : 2 ^ (2 * s) + 1 = 5 * Y) : ¬ Y.Prime := by
  intro hprime
  obtain ⟨k, hsk⟩ := hs
  have hk : 2 ≤ k := by omega
  have hpow : 4 ≤ (2 : ℕ) ^ k := calc
    4 = (2 : ℕ) ^ 2 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let t := 2 ^ k - 1
  have ht : 2 ^ k = t + 1 := by dsimp [t]; omega
  have htlarge : 3 ≤ t := by omega
  let A := 1 + 2 * (t + 1) * t
  let B := 1 + 2 * (t + 1) * (t + 2)
  have hA : 5 < A := by dsimp [A]; nlinarith [Nat.zero_le (t * t)]
  have hB : 5 < B := by dsimp [B]; nlinarith [Nat.zero_le (t * t)]
  have hexp : 2 * s = k * 4 + 2 := by omega
  have hprod : A * B = 5 * Y := calc
    A * B = 2 ^ (2 * s) + 1 := by
      rw [hexp, pow_add, pow_mul, ht]
      dsimp [A, B]
      ring
    _ = 5 * Y := heq
  have hdiv : Y ∣ A * B := by rw [hprod]; exact dvd_mul_left _ _
  rcases hprime.dvd_mul.mp hdiv with ha | hb
  · have hle := Nat.le_of_dvd (by omega : 0 < A) ha
    have impossible : 5 * Y < 5 * Y := calc
      5 * Y < B * Y := Nat.mul_lt_mul_of_pos_right hB hprime.pos
      _ = Y * B := Nat.mul_comm ..
      _ ≤ A * B := Nat.mul_le_mul_right B hle
      _ = 5 * Y := hprod
    exact (Nat.lt_irrefl _) impossible
  · have hle := Nat.le_of_dvd (by omega : 0 < B) hb
    have impossible : 5 * Y < 5 * Y := calc
      5 * Y < A * Y := Nat.mul_lt_mul_of_pos_right hA hprime.pos
      _ ≤ A * B := Nat.mul_le_mul_left A hle
      _ = 5 * Y := hprod
    exact (Nat.lt_irrefl _) impossible

namespace MarkedQuotient

lemma oddPowerDivisibility (x n : ℕ) (hx : 2 ≤ x) :
    x + 1 ∣ x ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + (x - 1) * x ^ (2 * n + 1), ?_⟩
    have hindex : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have hx' : x - 1 + 1 = x := by omega
    rw [hindex, pow_add, mul_add, ← hd]
    nlinarith only [congrArg (fun a : ℕ => a * (x + 1) * x ^ (2 * n + 1)) hx']

theorem three_index_composite {x k y : ℕ} (hx : 2 ≤ x) (hk : Odd k)
    (hlarge : 1 < k) (hy : x ^ (3 * k) + 1 = (x + 1) * y) : ¬ y.Prime := by
  obtain ⟨j, hj⟩ := hk
  obtain ⟨u, hu⟩ := oddPowerDivisibility x j hx
  have hku : x ^ k + 1 = (x + 1) * u := by simpa [hj] using hu
  have hpow : x < x ^ k := by
    calc x = x ^ 1 := by simp
         _ < x ^ k := Nat.pow_lt_pow_right (by omega) hlarge
  have hu' : 1 < u := by nlinarith
  let v := 1 + x ^ k * (x ^ k - 1)
  have hsub : x ^ k - 1 + 1 = x ^ k := by omega
  have hv : 1 < v := by dsimp [v]; nlinarith
  have hid : (x ^ k + 1) * v = x ^ (3 * k) + 1 := by
    rw [Nat.mul_comm 3 k, pow_mul]
    dsimp [v]
    generalize x ^ k = a at *
    nlinarith only [congrArg (fun d : ℕ => d * a * (a + 1)) hsub]
  have hprod : y = u * v := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x + 1)
    rw [← hy, ← hid, hku, Nat.mul_assoc]
  rw [hprod]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem nearby_three_index {s : ℕ} (hs : s.Prime) (hlarge : 13 ≤ s) :
    ∃ t k : ℕ, (s = t + 2 ∨ s = t + 4) ∧ t = 3 * k ∧ Odd k ∧ 1 < k := by
  have hsodd := hs.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hsodd
  have hthree : ¬3 ∣ s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with h | h <;> omega
  by_cases h : s % 3 = 2
  · exact ⟨s - 2, (s - 2) / 3, Or.inl (by omega), by omega,
      ⟨((s - 2) / 3) / 2, by omega⟩, by omega⟩
  · exact ⟨s - 4, (s - 4) / 3, Or.inr (by omega), by omega,
      ⟨((s - 4) / 3) / 2, by omega⟩, by omega⟩

end MarkedQuotient

namespace MarkedPredecessor


theorem predecessor_of_successor {q v k : ℕ} (h : q + 1 = 2 ^ k * v)
    (hv : Odd v) : (fun n : ℕ => ordCompl[2] (n + 1)) q = v := by
  change ordCompl[2] (q + 1) = v
  rw [h, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2
  obtain ⟨j, rfl⟩ := hv
  exact Or.inr (by omega)

theorem predecessor_strip_one (k t : ℕ) :
    (fun n : ℕ => ordCompl[2] (n + 1)) (2 ^ (k + 2) * t + 1) = 2 ^ (k + 1) * t + 1 := by
  apply predecessor_of_successor (k := 1)
  · rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (2 : ℕ) (k + 1)]
    ring
  · exact ⟨2 ^ k * t, by rw [pow_succ]; ring⟩

theorem predecessor_strip_block (k t : ℕ) :
    (fun n : ℕ => ordCompl[2] (n + 1))^[k + 1] (2 ^ (k + 1) * t + 1) = (fun n : ℕ => ordCompl[2] (n + 1)) (2 * t + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (congrArg ((fun n : ℕ => ordCompl[2] (n + 1))^[k + 1]) (predecessor_strip_one k t)).trans ih

theorem predecessor_block {b t v : ℕ} (hb : 0 < b)
    (ht : t + 1 = 2 ^ b * v) (hv : Odd v) :
    (fun n : ℕ => ordCompl[2] (n + 1))^[b] (2 ^ b * t + 1) = v := by
  cases b with
  | zero => omega
  | succ k =>
    rw [predecessor_strip_block]
    apply predecessor_of_successor (k := k + 2) _ hv
    calc
      2 * t + 1 + 1 = 2 * (t + 1) := by ring
      _ = 2 ^ (k + 2) * v := by rw [ht, pow_succ (2 : ℕ) (k + 1)]; ring

/-- Removing the last two odd-index alternating geometric terms takes exactly
`b` applications of the odd-part predecessor, for base `2 ^ b`. -/
theorem predecessor_quotient_step {b s v w : ℕ} (hb : 0 < b) (hv : Odd v)
    (hlow : (2 ^ b + 1) * v = (2 ^ b) ^ s + 1)
    (hhigh : (2 ^ b + 1) * w = (2 ^ b) ^ (s + 2) + 1) :
    (fun n : ℕ => ordCompl[2] (n + 1))^[b] w = v := by
  let x : ℕ := 2 ^ b
  change (x + 1) * v = x ^ s + 1 at hlow
  change (x + 1) * w = x ^ (s + 2) + 1 at hhigh
  have hx : 0 < x := by dsimp [x]; positivity
  have hvpos : 0 < v := by obtain ⟨i, hi⟩ := hv; omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hx hvpos).ne'
  have hw : w = x * t + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x + 1)
    rw [pow_add] at hhigh
    have h₁ := congrArg (fun a : ℕ => x ^ 2 * a) hlow
    have h₂ := congrArg (fun a : ℕ => (x + 1) * x * a) ht
    dsimp at h₁ h₂
    nlinarith only [hhigh, h₁, h₂]
  rw [hw]
  exact predecessor_block hb ht.symm hv

theorem predecessor_le_of_odd {q : ℕ} (hq : Odd q) : (fun n : ℕ => ordCompl[2] (n + 1)) q ≤ q := by
  obtain ⟨j, rfl⟩ := hq
  change ordCompl[2] (2 * j + 1 + 1) ≤ 2 * j + 1
  rw [show 2 * j + 1 + 1 = 2 ^ 1 * (j + 1) by ring,
    Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  exact (Nat.div_le_self _ _).trans (by omega)


end MarkedPredecessor

namespace MarkedPredecessor

theorem odd_quotient_exists {b t : ℕ} (hb : 0 < b) (ht : Odd t) :
    ∃ v : ℕ, (2 ^ b) ^ t + 1 = (2 ^ b + 1) * v ∧ Odd v := by
  have hx : 2 ≤ 2 ^ b := (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb))
  obtain ⟨j, hj⟩ := ht
  obtain ⟨v, hv⟩ := MarkedQuotient.oddPowerDivisibility (2 ^ b) j hx
  rw [← hj] at hv
  refine ⟨v, hv, ?_⟩
  apply Nat.Odd.of_mul_right (m := 2 ^ b + 1)
  rw [← hv]
  have hd : 2 ∣ (2 ^ b) ^ t := (dvd_pow_self 2 hb.ne').trans
    (dvd_pow_self (2 ^ b) (by omega : t ≠ 0))
  obtain ⟨z, hz⟩ := hd
  exact ⟨z, by rw [hz]⟩

theorem odd_quotient_lower {x t v : ℕ} (hx : 2 ≤ x) (ht : 2 ≤ t)
    (h : x ^ t + 1 = (x + 1) * v) : t - 1 ≤ v := by
  have hpow : x ^ (t - 2) ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x + 1)
    calc (x + 1) * x ^ (t - 2) ≤ x ^ 2 * x ^ (t - 2) := by
           apply Nat.mul_le_mul_right
           nlinarith only [hx, Nat.mul_le_mul_left x hx]
         _ = x ^ t := by rw [← pow_add, show 2 + (t - 2) = t by omega]
         _ ≤ (x + 1) * v := by omega
  have h₂ : t - 2 < x ^ (t - 2) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx _)
  omega

/-- A large prime index forces a composite among the first `2*b` odd-part
predecessors of the marked quotient. The composite tends to infinity with `s`. -/
theorem escape_certificate {b s w : ℕ} (hb : 0 < b) (hs : s.Prime)
    (hlarge : 13 ≤ s) (hw : (2 ^ b) ^ s + 1 = (2 ^ b + 1) * w) :
    ∃ k : ℕ, k ≤ 2 * b ∧ s - 5 ≤ (fun n : ℕ => ordCompl[2] (n + 1))^[k] w ∧ ¬((fun n : ℕ => ordCompl[2] (n + 1))^[k] w).Prime := by
  have hx : 2 ≤ 2 ^ b := (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb))
  obtain ⟨t, j, hsides, ht, hjodd, hj⟩ := MarkedQuotient.nearby_three_index hs hlarge
  have htodd : Odd t := by rw [ht]; exact (by decide : Odd (3 : ℕ)).mul hjodd
  obtain ⟨v, hv, hvo⟩ := odd_quotient_exists hb htodd
  have hcomp : ¬v.Prime := MarkedQuotient.three_index_composite hx hjodd hj (by simpa only [← ht] using hv)
  have hsize := odd_quotient_lower hx (by omega : 2 ≤ t) hv
  rcases hsides with hs₁ | hs₂
  · rw [hs₁] at hw
    have heq := predecessor_quotient_step hb hvo hv.symm hw.symm
    refine ⟨b, by omega, ?_, ?_⟩ <;> rw [heq]
    · omega
    · exact hcomp
  · have htodd' : Odd (t + 2) := by
      obtain ⟨z, hz⟩ := htodd
      exact ⟨z + 1, by omega⟩
    obtain ⟨u, hu, huo⟩ := odd_quotient_exists hb htodd'
    have hsu : s = (t + 2) + 2 := by omega
    rw [hsu] at hw
    have hwu := predecessor_quotient_step hb huo hu.symm hw.symm
    have huv := predecessor_quotient_step hb hvo hv.symm hu.symm
    refine ⟨b + b, by omega, ?_, ?_⟩ <;>
      rw [Function.iterate_add_apply, hwu, huv]
    · omega
    · exact hcomp

end MarkedPredecessor

theorem iterate_within_cap {f : ℕ → ℕ} {x B : ℕ}
    (hcap : ∀ y ≤ B, f y ≤ B) (hx : x ≤ B) (k : ℕ) :
    f^[k] x ≤ B := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hcap _ ih

theorem composite_iterate_of_prime_chain {f Q : ℕ → ℕ} {B : ℕ}
    (hcap : ∀ y ≤ B, f y ≤ B) (hbase : Q 0 ≤ B)
    (hprime : ∀ j, (Q j).Prime) (hstep : ∀ j, f (Q (j+1)) = Q j)
    (n k : ℕ) (hcomposite : ¬ (f^[k] (Q n)).Prime) : f^[k] (Q n) ≤ B := by
  induction k generalizing n with
  | zero => exact (hcomposite (hprime n)).elim
  | succ k ih =>
    cases n with
    | zero => exact iterate_within_cap hcap hbase _
    | succ n =>
      rw [Function.iterate_succ_apply, hstep] at hcomposite ⊢
      exact ih n hcomposite

theorem composite_iterate_of_prime_chain_union {f : ℕ → ℕ} {Q : ℕ → ℕ → ℕ}
    {I D : Finset ℕ} {B : ℕ} (hcap : ∀ y ≤ B, f y ≤ B)
    (hD : ∀ d ∈ D, d ≤ B) (hbase : ∀ i ∈ I, Q i 0 ≤ B)
    (hprime : ∀ i ∈ I, ∀ j, (Q i j).Prime)
    (hstep : ∀ i ∈ I, ∀ j, f (Q i (j+1)) = Q i j)
    {x : ℕ} (hx : x ∈ (D : Set ℕ) ∪ {y | ∃ i ∈ I, y ∈ Set.range (Q i)})
    (k : ℕ) (hcomposite : ¬ (f^[k] x).Prime) : f^[k] x ≤ B := by
  rcases hx with hd | ⟨i, hi, j, rfl⟩
  · exact iterate_within_cap hcap (hD x hd) k
  · exact composite_iterate_of_prime_chain hcap (hbase i hi) (hprime i hi)
      (hstep i hi) j k hcomposite

theorem exists_composite_iterate_cap {f : ℕ → ℕ} {Q : ℕ → ℕ → ℕ} {I D : Finset ℕ}
    (hcaps : ∀ b : ℕ, ∃ B ≥ b, ∀ y ≤ B, f y ≤ B)
    (hprime : ∀ i ∈ I, ∀ j, (Q i j).Prime)
    (hstep : ∀ i ∈ I, ∀ j, f (Q i (j+1)) = Q i j) :
    ∃ B : ℕ, ∀ x ∈ (D : Set ℕ) ∪ {y | ∃ i ∈ I, y ∈ Set.range (Q i)},
      ∀ k : ℕ, ¬ (f^[k] x).Prime → f^[k] x ≤ B := by
  obtain ⟨B, hB, hcap⟩ := hcaps (max (D.sup id) (I.sup (fun i => Q i 0)))
  have hD (d : ℕ) (hd : d ∈ D) : d ≤ B :=
    ((Finset.le_sup (f := id) hd).trans (le_max_left _ _)).trans hB
  have hbase (i : ℕ) (hi : i ∈ I) : Q i 0 ≤ B :=
    ((Finset.le_sup (f := fun j => Q j 0) hi).trans (le_max_right _ _)).trans hB
  exact ⟨B, fun _ hx => composite_iterate_of_prime_chain_union hcap hD hbase hprime hstep hx⟩

open MarkedPredecessor

theorem marks_outside_chains {L : Set ℕ} {I D : Finset ℕ} {Q e : ℕ → ℕ → ℕ}
    (decomp : L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)})
    (members : ∀ q ∈ L, Nat.Prime q ∧ Odd q)
    (chain : ∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) :
    ∃ K : ℕ, ∀ {d s y : ℕ}, 0 < d → s.Prime → K < s →
      (2^d)^s+1=(2^d+1)*y → y ∉ L := by
  have inL (i : ℕ) (hi : i ∈ I) (n : ℕ) : Q i n ∈ L := by
    rw [decomp]
    exact Or.inr ⟨i, hi, n, rfl⟩
  have primes (i : ℕ) (hi : i ∈ I) (n : ℕ) : (Q i n).Prime :=
    (members _ (inL i hi n)).1
  have steps (i : ℕ) (hi : i ∈ I) (n : ℕ) : (fun n : ℕ => ordCompl[2] (n + 1)) (Q i (n+1)) = Q i n :=
    predecessor_of_successor (chain i hi n).2 (members _ (inL i hi n)).2
  have caps (a : ℕ) : ∃ B ≥ a, ∀ y ≤ B, (fun n : ℕ => ordCompl[2] (n + 1)) y ≤ B := by
    refine ⟨2*a+1, by omega, ?_⟩
    intro y hy
    rcases eq_or_lt_of_le hy with h | h
    · subst y
      exact predecessor_le_of_odd ⟨a, rfl⟩
    · have hle : (fun n : ℕ => ordCompl[2] (n + 1)) y ≤ y+1 := Nat.div_le_self _ _
      omega
  obtain ⟨B, hB⟩ := exists_composite_iterate_cap (D := D) caps primes steps
  refine ⟨B+13, ?_⟩
  intro d s y hd hs hlarge hy hmem
  obtain ⟨k, _, hsize, hcomposite⟩ := escape_certificate hd hs (by omega : 13 ≤ s) hy
  have hbound := hB y (decomp ▸ hmem) k hcomposite
  omega

open Finset Filter Topology Classical

/-- Rule out escape for base 2 when both marks eventually lie outside the limiting support. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ m b : ℕ, b = 1 ∧ ∀ n, 2^(a n)+1=p n*r n*m ∧
      ∃ s : ℕ, s.Prime ∧ Odd s ∧ m<s ∧ 0<b ∧ m=2^b+1 ∧ a n=b*s*s ∧
        (∃ Y Z : ℕ, (2^b)^s+1=(2^b+1)*Y ∧ ((2^b)^s)^s+1=((2^b)^s+1)*Z ∧
          ((Y=p n ∧ Z=r n) ∨ (Y=r n ∧ Z=p n))) ∧
        (3∣1+p n ∨ 3∣1+r n → 27 ∣ (2^(a n)+1)*(1+p n)*(1+r n))) →
    (∀ᶠ n in atTop, p n ∉ L ∧ r n ∉ L) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- Rule out escape for bases at least 8 when both marks eventually lie outside the limiting support. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ m b : ℕ, 3 ≤ b ∧ ∀ n, 2^(a n)+1=p n*r n*m ∧
      ∃ s : ℕ, s.Prime ∧ Odd s ∧ m<s ∧ 0<b ∧ m=2^b+1 ∧ a n=b*s*s ∧
        (∃ Y Z : ℕ, (2^b)^s+1=(2^b+1)*Y ∧ ((2^b)^s)^s+1=((2^b)^s+1)*Z ∧
          ((Y=p n ∧ Z=r n) ∨ (Y=r n ∧ Z=p n))) ∧
        (3∣1+p n ∨ 3∣1+r n → 27 ∣ (2^(a n)+1)*(1+p n)*(1+r n))) →
    (∀ᶠ n in atTop, p n ∉ L ∧ r n ∉ L) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1.H4 := by
  classical
  intro one large c a S p r L oddC powerful sample stable mass deficit chains square escape
  obtain ⟨m, b, record⟩ := square
  have good (n q : ℕ) (hq : q ∈ S n) : q.Prime ∧ 3 ≤ q :=
    ⟨((sample n).2.2.2.1 _ hq).1, (Finset.mem_Icc.mp ((sample n).2.2.1 hq)).1⟩
  have members (q : ℕ) (hq : q ∈ L) : q.Prime ∧ Odd q := by
    obtain ⟨n, hn⟩ := (stable q).exists
    obtain ⟨hprime, hthree⟩ := good n q (hn.mpr hq)
    exact ⟨hprime, hprime.odd_of_ne_two (by omega)⟩
  have chain_witness := chains
  obtain ⟨I, D, Q, e, _, decomp, _, _, chain⟩ := chain_witness
  obtain ⟨K, outside⟩ := marks_outside_chains decomp members chain
  have far : ∀ᶠ n in atTop, (2 ^ b) ^ K + 2 ≤ min (p n) (r n) :=
    (tendsto_atTop.1 escape) _
  have absent : ∀ᶠ n in atTop, p n ∉ L ∧ r n ∉ L := by
    filter_upwards [far] with n hn
    obtain ⟨_, s, hs, _, _, hb, _, _, ⟨Y, Z, hY, hZ, pair⟩, _⟩ := record n
    have min_le_Y : min (p n) (r n) ≤ Y := by
      rcases pair with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact min_le_left ..
      · rw [h]; exact min_le_right ..
    have Y_le : Y ≤ (2 ^ b) ^ s + 1 := by
      rw [hY, Nat.add_mul, Nat.one_mul]
      omega
    have index : K < s := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (n := 2 ^ b) (by positivity) h
      omega
    have notY := outside hb hs index hY
    have hZ' : (2 ^ (b*s))^s + 1 = (2 ^ (b*s) + 1) * Z := by
      simpa only [pow_mul] using hZ
    have notZ := outside (Nat.mul_pos hb hs.pos) hs index hZ'
    rcases pair with ⟨hp, hr⟩ | ⟨hr, hp⟩
    · exact ⟨hp ▸ notY, hr ▸ notZ⟩
    · exact ⟨hp ▸ notZ, hr ▸ notY⟩
  have no_two : b ≠ 2 := by
    rintro rfl
    obtain ⟨_, s, _, hsodd, hms, _, hm, _, ⟨Y, Z, hY, _, pair⟩, _⟩ := record 0
    have hYprime : Y.Prime := by
      rcases pair with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact (good 0 _ (sample 0).2.2.2.2.2.1).1
      · rw [h]; exact (good 0 _ (sample 0).2.2.2.2.2.2.1).1
    have five : m = 5 := by norm_num at hm; exact hm
    apply five_quotient_not_prime hsodd (by omega) _ hYprime
    simpa [pow_mul] using hY
  have base_pos : 0 < b := by
    obtain ⟨_, _, _, _, _, hb, _⟩ := record 0
    exact hb
  by_cases hb : b = 1
  · exact one c a S p r L oddC powerful sample stable mass deficit chains
      ⟨m, b, hb, record⟩ absent escape
  · exact large c a S p r L oddC powerful sample stable mass deficit chains
      ⟨m, b, by omega, record⟩ absent escape

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R2
