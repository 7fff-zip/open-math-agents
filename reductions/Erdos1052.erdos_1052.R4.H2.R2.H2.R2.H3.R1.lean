import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

/-!
For each prime power q^e exactly dividing n, divide q^e + 1 by its gcd with e.
The odd Wieferich primes at this shift are precisely the odd primes whose
squares divide the resulting quotient. Assign each such prime to one shift.
Picking one prime per occupied shift gives a matching of size at most M,
and each occupied shift accounts for at most D primes.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1

open Finset

/-- Uniformly bound the odd prime squares dividing one normalized shift. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let m := (q ^ e + 1) / Nat.gcd (q ^ e + 1) e
    (m.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ m)).card ≤ D

/-- Uniformly bound a family of distinct components when each supplies
a distinct odd prime square in its normalized shift. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors → ∀ g : ℕ → ℕ, Set.InjOn g T →
    (∀ q ∈ T, let e := n.factorization q
      (g q).Prime ∧ g q ≠ 2 ∧ (g q) ^ 2 ∣ (q ^ e + 1) / Nat.gcd (q ^ e + 1) e) →
    T.card ≤ M

/-- At an odd prime dividing the shift, removing its gcd with the exponent
subtracts exactly the valuation contributed by the exponent. -/
lemma normalized_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (he : e ≠ 0) (hs : p ∣ q ^ e + 1) :
    ((q ^ e + 1) / Nat.gcd (q ^ e + 1) e).factorization p =
      (q ^ (p - 1) - 1).factorization p := by
  have h := OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.valuation_of_shift hp hp2 hq he hs
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd (Nat.succ_ne_zero _) he, Finsupp.tsub_apply, Finsupp.inf_apply, h]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H3 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨M * D, fun n hn => ?_⟩
  let m (q : ℕ) := (q ^ n.factorization q + 1) /
    Nat.gcd (q ^ n.factorization q + 1) (n.factorization q)
  let B (q : ℕ) := (m q).primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ m q)
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧
    ∃ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1)
  change S.card ≤ M * D
  have cover (p : ℕ) (hp : p ∈ S) : ∃ q ∈ n.primeFactors, p ∈ B q := by
    obtain ⟨hpN, hp2, q, hqN, hs, hw⟩ := mem_filter.mp hp
    have hpP := Nat.prime_of_mem_primeFactors hpN
    have hqP := Nat.prime_of_mem_primeFactors hqN
    have he := (hqP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqN)).ne'
    have hpos : 0 < m q := Nat.div_gcd_pos_of_pos_left _ (Nat.succ_pos _)
    have hlt := one_lt_pow₀ hqP.one_lt (Nat.sub_pos_of_lt hpP.one_lt).ne'
    have hd : p ^ 2 ∣ m q := by
      apply (hpP.pow_dvd_iff_le_factorization hpos.ne').mpr
      rw [show (m q).factorization p = _ from normalized_valuation hpP hp2 hqP.one_lt he hs]
      exact (hpP.pow_dvd_iff_le_factorization (by omega : q ^ (p - 1) - 1 ≠ 0)).mp hw
    exact ⟨q, hqN, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpP, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd, hpos.ne'⟩, hp2, hd⟩⟩
  -- Assign each prime to one component, then choose one prime from each occupied component.
  let f (p : ℕ) := if h : p ∈ S then (cover p h).choose else 0
  have hf (p : ℕ) (hp : p ∈ S) : f p ∈ n.primeFactors ∧ p ∈ B (f p) := by
    simpa [f, hp] using (cover p hp).choose_spec
  let T := S.image f
  have pre (q : ℕ) (hq : q ∈ T) : ∃ p ∈ S, f p = q := mem_image.mp hq
  let g (q : ℕ) := if h : q ∈ T then (pre q h).choose else 0
  have hg (q : ℕ) (hq : q ∈ T) : g q ∈ S ∧ f (g q) = q := by
    simpa [g, hq] using (pre q hq).choose_spec
  have hT : T ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := pre q hq
    exact (hf p hp).1
  have hsize : T.card ≤ M := by
    apply hM n hn T hT g
    · intro q hq r hr h
      exact (hg q hq).2.symm.trans ((congrArg f h).trans (hg r hr).2)
    · intro q hq
      obtain ⟨hp, heq⟩ := hg q hq
      have hb := (hf (g q) hp).2
      rw [heq] at hb
      obtain ⟨hprime, hodd, hdvd⟩ := mem_filter.mp hb
      exact ⟨Nat.prime_of_mem_primeFactors hprime, hodd, hdvd⟩
  have hsub : S ⊆ T.biUnion B := fun p hp =>
    mem_biUnion.mpr ⟨f p, mem_image_of_mem f hp, (hf p hp).2⟩
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul T B D
    (fun q hq => hD n hn q (hT hq))).trans (Nat.mul_le_mul_right D hsize))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1
