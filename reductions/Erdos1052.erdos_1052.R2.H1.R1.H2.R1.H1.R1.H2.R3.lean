import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Erdős 1052: the excess `q`-valuation is the `T`-supply (`R2.H1.R1.H2.R1.H1.R1.H2`)

The step asks, for each prime `q ≠ 2`, for a constant `E` with
`v_q(n) ≤ Σ_{r ∣ n, r ∉ T} v_q(1 + r ^ v_r(n)) + E`, where `T` is the set of simple odd primes `p`
whose odd part of `p + 1` is larger than `1` and divides the repeated odd part `c` of `n`.

The balance equation `∏_{r ∣ n} (1 + r ^ v_r(n)) = 2 n` gives `v_q(n) = Σ_{r ∣ n} v_q(1 + r ^ v_r(n))`
for odd `q`. A prime `p` of `T` is simple, so its shift is `p + 1`. Splitting the sum along `T`:

  `v_q(n) = Σ_{p ∈ T} v_q(p + 1) + Σ_{r ∣ n, r ∉ T} v_q(1 + r ^ v_r(n))`.

So the excess in the step is exactly the `T`-supply `Σ_{p ∈ T} v_q(p + 1)`.

* `H1` (proved here, `h1_holds`): this identity, for every unitary perfect `n`, every `q ≠ 2` and
  every set `T` of simple odd primes of `n`.
* `H2` (the open core): a uniform bound on the `T`-supply `Σ_{p ∈ T} v_q(p + 1)`, given the
  identity of `H1` for the step's `T`.

Example: for `n = 146361946186458562560000` (`c = 5^4`) the set `T` is `{19, 79}`, since the odd
parts of `20` and `80` are `5`. For `q = 5`, `v_5(n) = 4`: `T` supplies `5^2`, and the other two
factors of `5` come from `109 + 1` and `1 + 2^18`, outside `T`.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R3

/-- The `q`-adic balance split along a set `T` of simple odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q ≠ 2 →
    ∀ T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      n.factorization q = (∑ p ∈ T, (p + 1).factorization q) +
        ∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q

/-- The open core: a uniform bound on the `T`-supply of an odd prime `q`. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
      n.factorization q = (∑ p ∈ T, (p + 1).factorization q) +
        ∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q →
      ∑ p ∈ T, (p + 1).factorization q ≤ E

/-- Proof of `H1`: take `v_q` of the balance equation and split the sum along `T`. -/
theorem h1_holds : H1 := by
  intro n hn q hq T hT
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hsum : ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q =
      n.factorization q := by
    rw [← Nat.factorization_prod_apply (fun r _ => by positivity), hbal,
      Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add]
  have hTpf : T ⊆ n.primeFactors := hT.trans (Finset.filter_subset _ _)
  have hTsum : ∑ p ∈ T, (1 + p ^ n.factorization p).factorization q =
      ∑ p ∈ T, (p + 1).factorization q := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp (hT hp)).2.2, pow_one, Nat.add_comm]
  have hsplit := Finset.sum_sdiff hTpf (f := fun r => (1 + r ^ n.factorization r).factorization q)
  rw [hsum, hTsum] at hsplit
  omega

/-- Arithmetic glue: an identity `v = A + B` and `A ≤ E` give `v ≤ B + E`. -/
theorem le_of_split {v A B E : ℕ} (hid : v = A + B) (hA : A ≤ E) : v ≤ B + E := by
  omega

/-- The step follows from `H2`, with the identity supplied by `H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q
  obtain ⟨E, hE⟩ := h2 q
  refine ⟨E, fun n hn => ?_⟩
  intro S R c T hS4 hR h4 hqp hq2
  have hid := h1 n hn q hq2 T (Finset.filter_subset _ _)
  exact le_of_split hid (hE n hn hS4 hR h4 hqp hq2 hid)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R3
