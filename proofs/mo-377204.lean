import OMAStatements.S_mo_377204
import Mathlib

-- Each residue 2 i + 1 + c with 2 i + 1 + c < p is nonzero mod p, hence a unit, so Dirichlet's
-- theorem gives a prime in that class above any bound. Choosing the primes one after another,
-- each larger than the previous one, gives an increasing sequence.

namespace OMA.P377204

noncomputable def res (p c i : ℕ) : ℕ := if 2 * i + 1 + c < p then 2 * i + 1 + c else 1

theorem res_coprime {p : ℕ} (hp : p.Prime) (c i : ℕ) : (res p c i).Coprime p := by
  unfold res
  split_ifs with h
  · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (Nat.not_dvd_of_pos_of_lt (by omega) h))
  · exact Nat.coprime_one_left p

theorem step {p : ℕ} (hp : p.Prime) (c i n : ℕ) :
    ∃ r > n, r.Prime ∧ r ≡ res p c i [MOD p] :=
  Nat.forall_exists_prime_gt_and_modEq n hp.ne_zero (res_coprime hp c i)

noncomputable def seq {p : ℕ} (hp : p.Prime) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Classical.choose (step hp c (i + 1) (seq hp c i))

theorem seq_spec {p : ℕ} (hp : p.Prime) (c i : ℕ) :
    seq hp c i < seq hp c (i + 1) ∧ (seq hp c (i + 1)).Prime ∧
      seq hp c (i + 1) ≡ res p c (i + 1) [MOD p] := by
  have h := Classical.choose_spec (step hp c (i + 1) (seq hp c i))
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem seq_strictMono {p : ℕ} (hp : p.Prime) (c : ℕ) : StrictMono (seq hp c) :=
  strictMono_nat_of_lt_succ fun i => (seq_spec hp c i).1

end OMA.P377204

open OMA.P377204 in
theorem OMA.solution : type_of% @OMA.S_mo_377204.main := by
  intro p c k hp hk
  refine ⟨seq hp c, fun i j _ hij _ => seq_strictMono hp c hij, fun i hi hik => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨_, h2, h3⟩ := seq_spec hp c m
  refine ⟨h2, ?_⟩
  have hr : res p c (m + 1) = 2 * (m + 1) + 1 + c := by
    unfold res
    rw [if_pos (by omega)]
  rwa [hr] at h3
