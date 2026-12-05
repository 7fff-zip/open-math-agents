import OMAReductions.R_mo_437635_R1
import Mathlib

/-!
Step `H1` of `mo-437635.R1`: Thue's lemma. Let `m = ⌊√q⌋`. The `(m + 1)²` pairs `(u, v)` with
`0 ≤ u, v ≤ m` are more than the `q` residues modulo `q`, so two distinct pairs have the same
value of `u - a v` modulo `q`. Their difference `(x, y)` is not `(0, 0)`, satisfies
`|x|, |y| ≤ m`, hence `x² ≤ m² ≤ q` and `y² ≤ q`, and `q ∣ x - a y`.
-/

namespace OMA.Proof_mo_437635_R1_H1

theorem thue (q a : ℕ) (hq : 0 < q) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 ≤ q ∧ y ^ 2 ≤ q ∧ (q : ℤ) ∣ x - a * y := by
  have : NeZero q := ⟨hq.ne'⟩
  set m := Nat.sqrt q with hm
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← pow_two]
    exact Nat.lt_succ_sqrt' q
  obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : Fin (m + 1) × Fin (m + 1) =>
      ((p.1 : ℕ) : ZMod q) - (a : ZMod q) * ((p.2 : ℕ) : ZMod q))
    hcard
  have hu1 := u1.isLt
  have hu2 := u2.isLt
  have hv1 := v1.isLt
  have hv2 := v2.isLt
  have hmq : ((m : ℕ) : ℤ) ^ 2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  refine ⟨(u1 : ℤ) - u2, (v1 : ℤ) - v2, ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hne
    have h1 : (u1 : ℕ) = u2 := by omega
    have h2 : (v1 : ℕ) = v2 := by omega
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  · have h1 : ((u1 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hu1
    have h2 : ((u2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hu2
    have h3 : (0 : ℤ) ≤ (u1 : ℕ) := by positivity
    have h4 : (0 : ℤ) ≤ (u2 : ℕ) := by positivity
    nlinarith
  · have h1 : ((v1 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hv1
    have h2 : ((v2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hv2
    have h3 : (0 : ℤ) ≤ (v1 : ℕ) := by positivity
    have h4 : (0 : ℤ) ≤ (v2 : ℕ) := by positivity
    nlinarith
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only at heq
    push_cast
    linear_combination heq

end OMA.Proof_mo_437635_R1_H1

theorem OMA.solution : OMA.R_mo_437635_R1.H1 := by
  intro q a hq
  exact OMA.Proof_mo_437635_R1_H1.thue q a hq
