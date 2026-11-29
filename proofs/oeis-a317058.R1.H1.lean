import OMAReductions.R_oeis_a317058_R1

/-!
# oeis-a317058.R1.H1: the non-squarefree half of the Giuga condition

Let `p` be a prime with `p ^ 2 ∣ n + 1`, say `n + 1 = p * q` with `p ∣ q`.
Work in `ZMod p`. Since `0 ^ n = 0`, the sum over `Icc 1 n` equals the sum over `range (n + 1)`.
Splitting `range (p * q)` into `q` consecutive blocks of length `p`, each block contributes the
same residue `S = ∑_{i < p} i ^ n`, so the full sum is `q * S = 0` in `ZMod p` (as `p ∣ q`).
On the other hand the congruence modulo `n + 1` descends to a congruence modulo `p`, and
`n ≡ -1 (mod p)`. Hence `0 = -1` in `ZMod p`, which is impossible.
-/

namespace OMAProof.A317058H1

open Finset

/-- Block decomposition: the sum of `i ^ e` over `range (p * q)` in `ZMod p` is `q` times the
sum over one block `range p`. -/
lemma sum_range_mul (p e : ℕ) (q : ℕ) :
    ∑ i ∈ range (p * q), ((i : ℕ) : ZMod p) ^ e
      = (q : ZMod p) * ∑ i ∈ range p, ((i : ℕ) : ZMod p) ^ e := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hblock : ∑ x ∈ range p, (((p * q + x : ℕ)) : ZMod p) ^ e
        = ∑ x ∈ range p, ((x : ℕ) : ZMod p) ^ e := by
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      simp
    rw [hblock]
    push_cast
    ring

/-- The sum over `Icc 1 n` agrees with the sum over `range (n + 1)` when `1 ≤ n`. -/
lemma sum_Icc_eq_range (p n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Icc 1 n, ((i : ℕ) : ZMod p) ^ n = ∑ i ∈ range (n + 1), ((i : ℕ) : ZMod p) ^ n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.Ico_add_one_right_eq_Icc]
  simp [zero_pow (by omega : n ≠ 0)]

end OMAProof.A317058H1

open OMAProof.A317058H1 in
theorem OMA.solution : OMA.R_oeis_a317058_R1.H1 := by
  intro n hn hsq h
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := hpp
  have hpn : p ∣ n + 1 := ⟨p * k, by rw [hk]; ring⟩
  have h' := Nat.ModEq.of_dvd hpn h
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  push_cast at hz
  rw [sum_Icc_eq_range p n (by omega), show n + 1 = p * (p * k) by rw [hk]; ring,
    sum_range_mul] at hz
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul, zero_mul] at hz
  have h1 : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpn
  push_cast at h1
  rw [← hz, zero_add] at h1
  exact one_ne_zero h1
