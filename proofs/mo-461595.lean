import OMAStatements.S_mo_461595
import Mathlib

open OMA.S_mo_461595

namespace Proof_mo_461595

theorem main : ∀ q m : ℕ, 0 < q → 0 < m → (IK q m ↔
    ∃ N : ℕ, 0 < N ∧ m ∣ N ∧ q.Coprime N ∧ Nat.ModEq N (q^N) 1) := by
  intro q m hq hm
  have ord (d e : ℕ) : orderOf (q : ZMod d) ∣ e ↔ Nat.ModEq d (q^e) 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
    simp
  constructor
  · intro h
    induction h with
    | one => exact ⟨1, by decide, dvd_refl _, by simp, Nat.modEq_one⟩
    | @step m hlt hcop _ ih =>
      obtain ⟨N, hN, hk, hqN, hpow⟩ := ih (Nat.pos_of_dvd_of_pos ((ord m m.totient).2
        (Nat.ModEq.pow_totient hcop)) (Nat.totient_pos.mpr (by omega)))
      let L := m.lcm N
      have hmL : m ∣ L := Nat.dvd_lcm_left _ _
      have hNL : N ∣ L := Nat.dvd_lcm_right _ _
      refine ⟨L, Nat.lcm_pos (by omega) hN, hmL,
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _) (hcop.mul_right hqN), ?_⟩
      exact Nat.mod_lcm ((ord m L).1 (hk.trans hNL)) ((ord N L).1 (((ord N N).2 hpow).trans hNL))
  · rintro ⟨N, hN, hmN, hcop, hpow⟩
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m = 1
      · subst m
        exact IK.one
      have hlt : 1 < m := by omega
      have hqm := Nat.Coprime.of_dvd_right hmN hcop
      have hk := (ord m m.totient).2 (Nat.ModEq.pow_totient hqm)
      have ht : 0 < m.totient := Nat.totient_pos.mpr hm
      refine IK.step hlt hqm (ih _ (lt_of_le_of_lt (Nat.le_of_dvd ht hk) (Nat.totient_lt m hlt))
        (Nat.pos_of_dvd_of_pos hk ht) ?_)
      exact (ord m N).2 (hpow.of_dvd hmN)

end Proof_mo_461595

theorem OMA.solution : type_of% @OMA.S_mo_461595.main := Proof_mo_461595.main
