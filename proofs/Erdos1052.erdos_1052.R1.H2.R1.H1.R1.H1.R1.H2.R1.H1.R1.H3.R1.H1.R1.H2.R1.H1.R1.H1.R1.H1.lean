import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! The combined factors 59 and 71 in the odd part of the binary exponent force
57506593, followed by 991493. The two simple sources 257 and 991493 both
supply 43. This proof works for any exponent of the sole repeated odd prime 3.

The standard unitary product identity is from the first reduction of problem
1052. The related proof OMA.Core3E764.LastCollisionCases.exclude_q61 in the
event repository uses the single residue 488 mod 976 and a collision at 11.
Here the combined-residue certificate gives a separate, smaller obstruction.
-/

open Finset

private theorem combined_residue {a : ℕ} (h59 : a%944=472) (h71 : a%1136=568) :
    a%(2*33512)=33512 := by
  have d472 : 472∣a := ⟨2*(a/944)+1,by omega⟩
  have d71 : 71∣a := ⟨16*(a/1136)+8,by omega⟩
  have dd : 33512∣a := (by decide : Nat.Coprime 472 71).mul_dvd_of_dvd_of_dvd d472 d71
  obtain ⟨k,hk⟩ := dd
  omega

private theorem seed_factor {a d p : ℕ} (res : a%(2*d)=d)
    (factor : (2:ZMod p)^d+1=0) : p∣1+2^a := by
  have hd : p∣2^d+1 := by
    rw [←ZMod.natCast_eq_zero_iff]; push_cast; exact factor
  have index : a=d*(2*(a/(2*d))+1) := by
    have := Nat.mod_add_div a (2*d); rw [res] at this; nlinarith only [this]
  have odd : Odd (2*(a/(2*d))+1) := ⟨_,rfl⟩
  have multiple := odd.nat_add_dvd_pow_add_pow (2^d) 1
  rw [index,Nat.add_comm]
  exact hd.trans (by simpa [pow_mul] using multiple)

private theorem combined_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (h16 : padicValNat 2 n%16=8) (h59 : padicValNat 2 n%944=472)
    (h71 : padicValNat 2 n%1136=568) : False := by
  classical
  let F := fun p => 1 + p^n.factorization p
  have balance : ∏ p ∈ n.primeFactors, F p = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have ht : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have two : 2∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    have dv := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 1≤n.factorization 2 by omega)
    exact ⟨Nat.prime_two,by simpa using dv,hn.2.ne'⟩
  have force {p q : ℕ} (hp : p∈n.primeFactors) (hq : q.Prime) (hne : q≠2)
      (dv : q∣F p) : q∈n.primeFactors := by
    have lhs := dv.trans (Finset.dvd_prod_of_mem F hp)
    rw [balance] at lhs
    exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp lhs).resolve_left
      (fun q2 => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2)),hn.2.ne'⟩
  have simple {p : ℕ} (hp : p∈n.primeFactors) (h2 : p≠2) (h3 : p≠3) : F p=1+p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have positive := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have e : n.factorization p=1 := by
      by_contra ne
      exact h3 ((sole p).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
    simp [F,e]
  have s257 : 257∈n.primeFactors := force two (by norm_num) (by decide)
    (by dsimp [F]; rw [ht]; exact seed_factor (d:=8) h16 (by reduce_mod_char))
  have qprime : Nat.Prime 57506593 := by norm_num
  have root : 57506593∈n.primeFactors := force two qprime (by decide)
    (by dsimp [F]; rw [ht]; exact seed_factor (combined_residue h59 h71) (by reduce_mod_char))
  have child : 991493∈n.primeFactors := force root (by norm_num) (by decide)
    (by rw [simple root (by decide) (by decide)]; decide)
  have subs : ({257,991493} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset s257 (Finset.singleton_subset_iff.mpr child)
  have pair := Finset.prod_dvd_prod_of_subset _ _ F subs
  rw [Finset.prod_pair (by decide : (257:ℕ)≠991493),simple s257 (by decide) (by decide),
    simple child (by decide) (by decide),balance] at pair
  have sq : 43^2∣2*n := (by decide : (43:ℕ)^2∣(1+257)*(1+991493)).trans pair
  have dv : 43^2∣n := (by decide : Nat.Coprime (43^2) 2).dvd_of_dvd_mul_left sq
  exact (by decide : (43:ℕ)≠3) ((sole 43).mp ⟨by norm_num,by decide,dv⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn sole _ h16 _ _ h71 _ _ h59 _ _
  exact (combined_sources hn sole h16 h59 h71).elim
