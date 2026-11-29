import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11
import Mathlib.NumberTheory.Bertrand

/-!
Theorem 1.1 of Quasipolynomial Bounds for Arithmetic Progressions gives the
first hypothesis by taking representatives in the interval from one to p.
For the second, consecutive signed differences of representatives are
congruent modulo p and lie strictly between minus p/2 and p/2.
The proof below chooses a prime between twice and four times the interval
length, so passing to residues costs at most a factor of four in density.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R11
open scoped Topology

/-- A cyclic density threshold. For density at least two to the minus m,
a prime modulus with logarithm polynomially large in m suffices. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ p : ℕ, p.Prime → 4 ^ (m ^ D) ≤ p → ∀ A : Finset (ZMod p),
      p ≤ 2 ^ m * A.card → ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

/-- A modular progression supported in a short interval lifts to a natural
progression in that interval, possibly after reversing its order. -/
def H2 : Prop :=
  ∀ k N p : ℕ, 4 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + i * d ∈ S.image (fun x : ℕ => (x : ZMod p))) →
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S

lemma density_parameter {D : ℕ} (hD : 0 < D) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ m : ℕ, M ≤ m ∧ m ^ D ≤ j ∧
      4 * (j : ℝ) ≤ ε * (2 : ℝ) ^ m := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt D (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 0 < ε / 8 by positivity))
  filter_upwards [eventually_ge_atTop ((max M T) ^ D)] with j hj
  have hex : ∃ n : ℕ, j < n ^ D :=
    ⟨j + 1, (Nat.lt_succ_self j).trans_le (Nat.le_self_pow hD.ne' _)⟩
  have hupper := Nat.find_spec hex
  have hlarge : max M T < Nat.find hex := by
    by_contra! hn
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hn D).trans hj)) hupper
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hlow : m ^ D ≤ j := le_of_not_gt (Nat.find_min hex (show m < Nat.find hex by omega))
  rw [hm] at hupper hlarge
  refine ⟨m, by omega, hlow, ?_⟩
  have hratio : ((m + 1 : ℕ) : ℝ) ^ D / (2 : ℝ) ^ (m + 1) < ε / 8 :=
    hT (m + 1) (by omega)
  rw [div_lt_iff₀ (by positivity), pow_succ (2 : ℝ)] at hratio
  have hjR : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast hupper.le
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11.H2 := by
  intro hcyclic hlift k hk ε hε
  obtain ⟨D, hD, hdense⟩ := hcyclic k hk
  obtain ⟨M, hM⟩ := eventually_atTop.mp hdense
  filter_upwards [density_parameter hD M hε] with j hj
  obtain ⟨m, hm, hmj, hbudget⟩ := hj
  let N : ℕ := 4 ^ j
  obtain ⟨p, hp, hshort, hpbound⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N)
    (by dsimp [N]; positivity)
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) N
  let A := S.image (fun x : ℕ => (x : ZMod p))
  have hsize : A.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    simpa only [ZMod.val_natCast_of_lt (show x < p by omega),
      ZMod.val_natCast_of_lt (show y < p by omega)] using congrArg ZMod.val hxy
  have hscale : 4 ^ (m ^ D) ≤ N := Nat.pow_le_pow_right (by decide) hmj
  have hsmall : 2 ^ m * S.card < p := by
    by_contra! h
    rw [← hsize] at h
    have hap := hM m hm p hp (by omega) A h
    exact (apFree_iff (by omega)).mp hfree (hlift k N p hk hshort S hS hap)
  have hcount : (2 : ℝ) ^ m * (S.card : ℝ) ≤ 4 * (4 : ℝ) ^ j := by
    exact_mod_cast (show 2 ^ m * S.card ≤ 4 * 4 ^ j by dsimp [N] at hpbound; omega)
  change (j : ℝ) * ((r k N : ℝ) / (4 : ℝ) ^ j) ≤ ε
  rw [hcard, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    (j : ℝ) * S.card = (4 * j * S.card) / 4 := by ring
    _ ≤ (ε * 2 ^ m * S.card) / 4 := by gcongr
    _ = ε / 4 * (2 ^ m * S.card) := by ring
    _ ≤ ε / 4 * (4 * 4 ^ j) := by gcongr
    _ = ε * 4 ^ j := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1
