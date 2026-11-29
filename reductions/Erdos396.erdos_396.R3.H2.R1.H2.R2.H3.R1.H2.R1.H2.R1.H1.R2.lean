import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-!
Jared Whalen initiated this AI-assisted work. Codex developed the reduction and
formalized the proof. The target is @scott-cmd11's progression in PR #65851.
The small-prime estimate uses Ford and Konyagin, Proposition 1 (arXiv:1909.03903),
via @artemmaksov's formal estimates in PR #52639. The progression version is H1.
For primes p above the moving cutoff, H2 tests the digits of the cofactor.
The main proof transfers carries from a site to the progression endpoint and
subtracts the exceptional sites while retaining a positive proportion.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2
open Nat Finset
open scoped Classical

private theorem site_carry {t p : ℕ} (hp : p.Prime) (hd : p∣t.centralBinom) :
    ∃ j : ℕ, 1≤j ∧ p^j≤2*(t%p^j) := by
  have h := hp.factorization_pos_of_dvd (Nat.centralBinom_pos t).ne' hd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (t+t))), Finset.card_pos] at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨lo,hh⟩ := Finset.mem_filter.mp hj
  exact ⟨j,(Finset.mem_Ico.mp lo).1,by simpa [two_mul] using hh⟩

private theorem shift_carry {p t i j : ℕ} (hp : p.Prime) (div : p∣t)
    (hi : i<p) (hj : 1≤j) (hc : p^j≤2*(t%p^j)) : p^j≤2*((t+i)%p^j) := by
  have pb : p∣p^j := dvd_pow_self p (by omega)
  have dr : p∣t%p^j := (Nat.dvd_mod_iff pb).2 div
  obtain ⟨a,ha⟩ := dr
  obtain ⟨b,hb⟩ := pb
  have lt := Nat.mod_lt t (pow_pos hp.pos j)
  have ab : a<b := by
    by_contra! h
    have h' := Nat.mul_le_mul_left p h
    omega
  have l : t%p^j+i < p^j := by
    have cut := Nat.mul_le_mul_left p (show a+1≤b by omega)
    rw [Nat.mul_succ] at cut
    omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt (a:=i) (by
    have hp' := Nat.le_of_dvd (pow_pos hp.pos j) (dvd_pow_self p (by omega : j≠0))
    omega : i < p^j), Nat.mod_eq_of_lt l]
  omega

private theorem cofactor_carry {p n i : ℕ} (hp : p.Prime) (hi : i≤n) (hip : i<p)
    (div : p∣n-i) (j : ℕ) (high : p≤2*(((n-i)/p/p^j)%p)) :
    ∃ d : ℕ, 1≤d ∧ p^d≤2*(n%p^d) := by
  have np : n/p=(n-i)/p := by
    obtain ⟨q,hq⟩ := div
    have nq : n = i + q*p := by rw [Nat.mul_comm] at hq; omega
    rw [nq,Nat.add_mul_div_right _ _ hp.pos,Nat.div_eq_of_lt hip,zero_add,
      Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hp.pos]
  have dig : p≤2*((n/p^(j+1))%p) := by simpa [← np,Nat.div_div_eq_div_mul,pow_succ'] using high
  refine ⟨j+2,by omega,?_⟩
  rw [pow_succ p (j+1), Nat.mod_mul]
  nlinarith only [Nat.mul_le_mul_left (p^(j+1)) dig, Nat.zero_le (n%p^(j+1))]

/-- The sparse progression loses arbitrarily little density to small primes
whose central binomial coefficient misses the prime at a site. -/
def H1 : Prop :=
  ∀ k M B D : ℕ, k+1<M → 17≤B → 0<D →
  ∃ e : ℕ, 1≤e ∧ ∃ T₀ : ℕ, ∀ T≥T₀,
    D*((range T).filter (fun u => ∃ i≤k, ∃ p : ℕ, p.Prime ∧ B<p ∧ p^e≤M*T ∧
      p∣M*(u+1)-1-i ∧ ¬p∣(M*(u+1)-1-i).centralBinom)).card ≤ T

/-- Only the larger prime range is tested. A successful site has a high digit
among the first e digits of its cofactor. The exponent e can depend on the
progression, and it is fixed before the horizon T is chosen. -/
def H2 : Prop :=
  ∀ k : ℕ, 1≤k → ∃ C : ℕ, 2≤C ∧
    ∀ B₀ : ℕ, ∃ B≥max B₀ (k+1), ∀ e : ℕ, 1≤e → ∀ T₀ : ℕ, ∃ T≥T₀,
    ∃ S : Finset ℕ, S ⊆ range T ∧ T<C*S.card ∧ ∀ u∈S,
      let M := B.factorial^(k+1)
      let n := M*(u+1)-1
      ∀ p : ℕ, p.Prime → B<p → M*T<p^e → ∀ i≤k, p∣n-i →
        ∃ j<e, p≤2*(((n-i)/p/p^j)%p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro small large
  classical
  intro k hk
  obtain ⟨C,hC,hLarge⟩ := large k hk
  refine ⟨2*C,by omega,?_⟩
  intro B₀
  obtain ⟨B,hB,supply⟩ := hLarge (max B₀ (max 17 (k+2)))
  have base : k+2≤B := (le_max_right 17 (k+2)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  have b17 : 17≤B := (le_max_left 17 (k+2)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  let M := B.factorial^(k+1)
  have bM : B≤M := (Nat.self_le_factorial B).trans (Nat.le_self_pow (Nat.succ_ne_zero k) B.factorial)
  have kM : k+1<M := by omega
  obtain ⟨e,he,T₁,rare⟩ := small k M B (2*C) kM b17 (by omega)
  refine ⟨B,le_trans (max_le_max_right _ (le_max_left _ _)) hB,?_⟩
  intro T₀
  obtain ⟨T,hT,S,hS,hsize,carry⟩ := supply e he (max T₁ T₀)
  let Bad := (range T).filter (fun u => ∃ i≤k, ∃ p : ℕ, p.Prime ∧ B<p ∧ p^e≤M*T ∧
    p∣M*(u+1)-1-i ∧ ¬p∣(M*(u+1)-1-i).centralBinom)
  have negligible : (2*C)*Bad.card≤T := rare T ((le_max_left _ _).trans hT)
  have size : T < (2*C)*(S \ Bad).card := by
    have combined := Finset.card_sdiff_add_card_inter S Bad
    have interle := Finset.card_le_card (Finset.inter_subset_right (s₁:=S) (s₂:=Bad))
    have upper : S.card ≤ (S \ Bad).card + Bad.card := by omega
    have m := Nat.mul_le_mul_left (2*C) upper
    rw [Nat.mul_add] at m
    nlinarith only [negligible,hsize,m]
  refine ⟨T,(le_max_right _ _).trans hT,S \ Bad,(Finset.sdiff_subset).trans hS,size,?_⟩
  intro u hu
  obtain ⟨inS,out⟩ := Finset.mem_sdiff.mp hu
  let n := M*(u+1)-1
  change ∀ p : ℕ, p.Prime → B<p → ∀ i≤k, p∣n-i → ∃ j : ℕ, 1≤j ∧ p^j≤2*(n%p^j)
  intro p hp bp i ik div
  change p ∣ n-i at div
  change ∃ j : ℕ, 1≤j ∧ p^j≤2*(n%p^j)
  have i_n : i≤n := by
    have mn : M ≤ M*(u+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
    have bound : i+1 ≤ M*(u+1) := (show i+1 ≤ M by omega).trans mn
    exact Nat.le_sub_of_add_le bound
  by_cases low : p^e≤M*T
  · have ok : p ∣ (n-i).centralBinom := by
      by_contra no
      exact out (Finset.mem_filter.mpr ⟨hS inS,i,ik,p,hp,bp,low,div,no⟩)
    obtain ⟨j,hj,step⟩ := site_carry hp ok
    have transfer := shift_carry hp div (show i<p by omega) hj step
    rw [Nat.sub_add_cancel i_n] at transfer
    exact ⟨j,hj,transfer⟩
  · obtain ⟨j,_,high⟩ := carry u inS p hp bp (lt_of_not_ge low) i ik div
    exact cofactor_carry hp i_n (by omega) div j high

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2
