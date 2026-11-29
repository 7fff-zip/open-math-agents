import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H3_R1

/-!
A product bound for a prime-successor forest above a cutoff. The path
weight and the geometric tail are due to @adammcarter (PR #1834).
@sobrien032 (PR #56116) used the same weights with an exact balance equation.
@jakubkrcmar (PR #46273) proved donor-capacity and root-mass estimates
using the additive weights of @ubuwaits.
A divisibility condition suffices here to charge exceptional terminals to
distinct primes in a squarefree budget. @neebs12 identified the seven-prime
budget in the residual problem of PR #66269.
-/

namespace OMA.TerminalBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A prime in the exceptional budget pays for at most one terminal path.
The remaining paths end at primes whose successor is a power of two. -/
theorem forest_bound {T F : Finset ℕ} {m : ℕ} (cutoff : 4 ≤ m)
    (prime : ∀ p ∈ T, p.Prime) (floor : ∀ p ∈ T, m ≤ p)
    (closed : ∀ p ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ T ∨ r ∈ F)
    (once : ∀ r : ℕ, r.Prime → r ≠ 2 → ∀ p ∈ T, ∀ q ∈ T, r ∣ p+1 → r ∣ q+1 → p=q) :
    ∏ p ∈ T, (1+1/(p:ℚ)) ≤ (((m:ℚ)+1)/((m:ℚ)-1))^F.card * (((m:ℚ)+1)/((m:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := T.filter (fun q => g q ∉ T)
  let E := L.filter (fun q => g q ≠ 1)
  let M := L.filter (fun q => g q = 1)
  let β := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  have large {p : ℕ} (hp : p∈T) : 4 ≤ p := cutoff.trans (floor p hp)
  have lT {q : ℕ} (hq : q∈L) : q∈T := (mem_filter.mp hq).1
  have qprime (p : ℕ) (h : g p ≠ 1) := (hg p).2.2.1 h
  have inj {p q : ℕ} (hp : p∈T) (hq : q∈T) (h : g p≠1) (eq : g p=g q) : p=q :=
    once (g p) (qprime p h).1 (qprime p h).2.1 p hp q hq (hg p).1 (eq ▸ (hg q).1)
  have step {p : ℕ} (hp : p∈T) (hm : g p∈T) : 2*(g p) ≤ p+1 :=
    two_mul_le (prime _ hm) (by have := large hm; omega) (prime p hp)
      (by have := large hp; omega) (hg p).1
  have paths : ∏ p ∈ T, (1+1/(p:ℚ)) ≤ ∏q∈L, β q := by
    apply path_bound g β T.card T rfl
    · intro p hp; have := large hp; omega
    · intro p hp hm; have := step hp hm; have := large hm; omega
    · intro p hp q hq hm eq; exact inj hp hq (by have := large hm; omega) eq
    · intro p hp; exact one_add_le_B (by have := large hp; omega)
    · intro p hp hm; exact B_step (by have := large hm; omega) (step hp hm)
  have EC : E.card ≤ F.card := by
    have inject : Set.InjOn g (E : Set ℕ) := by
      intro p hp q hq eq
      exact inj (lT (mem_filter.mp hp).1) (lT (mem_filter.mp hq).1) (mem_filter.mp hp).2 eq
    have into : E.image g ⊆ F := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨hL,hg1⟩ := mem_filter.mp hp
      have pr := qprime p hg1
      exact (closed p (lT hL) (g p) pr.1 pr.2.1 (hg p).1).resolve_left (mem_filter.mp hL).2
    simpa only [card_image_of_injOn inject] using card_le_card into
  have boundE : ∏q∈E, β q ≤ (((m:ℚ)+1)/((m:ℚ)-1))^F.card := by
    apply prod_le_pow_of_card _ _ EC
    · have h : (2:ℚ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    · intro p hp
      have h := lT (mem_filter.mp hp).1
      exact ⟨B_nonneg (by have := large h; omega), B_anti (by omega) (floor p h)⟩
  have powM (p : ℕ) (h : p∈M) : ∃ k, p+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro r pr h2 hd
    exact notMem_empty _ ((hg p).2.1 (mem_filter.mp h).2 r pr h2 hd)
  have boundM : ∏q∈M, β q ≤ ((m:ℚ)+1)/((m:ℚ)-3) := by
    apply tail_bound M.card M m rfl cutoff (fun p hp => floor p (lT (mem_filter.mp hp).1))
    intro p hp q hq pq
    obtain ⟨i,hi⟩ := powM p hp
    obtain ⟨j,hj⟩ := powM q hq
    have ij : i<j := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      omega
    have sep := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
    rw [pow_succ] at sep
    omega
  have split : (∏q∈E,β q)*(∏q∈M,β q) = ∏q∈L,β q := by
    simpa [E,M] using prod_filter_mul_prod_filter_not L (fun q => g q≠1) β
  exact paths.trans (split ▸ mul_le_mul boundE boundM
    (prod_nonneg fun p hp => B_nonneg (by have := large (lT (mem_filter.mp hp).1); omega))
    (pow_nonneg (B_nonneg (by omega)) _))

/-- The odd prime factors available to all successors occur only once
in the union of the support and the auxiliary budget. -/
private theorem closure_of_dvd {T F : Finset ℕ} {b : ℕ}
    (primeT : ∀p∈T,p.Prime) (primeF : ∀p∈F,p.Prime) (dis : Disjoint F T)
    (hd : (∏p∈T,(p+1)) ∣ 2^b*(∏p∈F,p)*(∏p∈T,p)) :
    (∀p∈T, ∀r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈T ∨ r∈F) ∧
    (∀r : ℕ, r.Prime → r≠2 → ∀p∈T, ∀q∈T, r∣p+1 → r∣q+1 → p=q) := by
  let U := F ∪ T
  have primes (p : ℕ) (hp : p ∈ U) : p.Prime := by
    rcases mem_union.mp hp with h | h
    · exact primeF _ h
    · exact primeT _ h
  have prodpos : ∏ p ∈ U, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).ne_zero
  have hd' : (∏ p ∈ T, (p+1)) ∣ 2^b * (∏ p ∈ U,p) := by
    change _ ∣ 2^b * (∏ p ∈ F ∪ T,p)
    rw [Finset.prod_union dis, ← Nat.mul_assoc]
    exact hd
  have sqfree : Squarefree (∏ p ∈ U, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy hxy
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes x hx) (primes y hy)).mpr hxy)
    · exact fun p hp => (primes p hp).prime.squarefree
  constructor
  · intro p hp r hr ne div
    have big := (div.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp)).trans hd'
    have du := (hr.dvd_mul.mp big).resolve_left fun h =>
      ne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    have hm := hr.mem_primeFactors du prodpos
    rw [Nat.primeFactors_prod primes] at hm
    exact (mem_union.mp hm).symm
  · intro r hr ne p hp q hq dp dq
    by_contra neq
    have pair : (p+1)*(q+1) ∣ ∏ t ∈ T,(t+1) := by
      rw [← Finset.mul_prod_erase _ _ hp]
      exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) (mem_erase.mpr ⟨Ne.symm neq,hq⟩))
    have big := ((Nat.mul_dvd_mul dp dq).trans pair).trans hd'
    have cop : (r*r).Coprime (2^b) := by
      simpa [pow_two] using Nat.coprime_pow_primes 2 b hr Nat.prime_two ne
    exact (Nat.squarefree_iff_prime_squarefree.mp sqfree r hr) (cop.dvd_of_dvd_mul_left big)


/-- A uniform abundance bound for any disjoint squarefree budget recorded
as a finite set of primes. -/
theorem abundance_of_divisibility {T F : Finset ℕ} {b m : ℕ}
    (hm : 4 ≤ m) (primeT : ∀ p ∈ T, p.Prime) (floor : ∀ p ∈ T, m ≤ p)
    (primeF : ∀ p ∈ F, p.Prime) (dis : Disjoint F T)
    (hd : (∏ p ∈ T, (p+1)) ∣ 2^b*(∏p∈F,p)*(∏p∈T,p)) :
    ∏ p ∈ T, (1+1/(p:ℚ)) ≤ (((m:ℚ)+1)/((m:ℚ)-1))^F.card * (((m:ℚ)+1)/((m:ℚ)-3)) := by
  obtain ⟨closed,once⟩ := closure_of_dvd primeT primeF dis hd
  exact forest_bound hm primeT floor closed once

private abbrev small : Finset ℕ := {29,43,47,61,127,283,367}

private theorem prime_small (p : ℕ) (hp : p ∈ small) : p.Prime ∧ p < 4096 := by
  simp only [small,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem Cproduct : (47157455886703 : ℕ) = ∏ p ∈ small, p := by decide +kernel



/-- An ordinary support of primes at least 4096 with this seven-prime budget has
abundance strictly less than 1.005. This bound also holds without restricting
the primes modulo three. -/
theorem abundance {b : ℕ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 4096 ≤ p)
    (hd : (∏ p ∈ T, (p+1)) ∣ 2^b * 47157455886703 * (∏ p ∈ T,p)) :
    1000 * (∏ p ∈ T, (p+1)) < 1005 * (∏ p ∈ T,p) := by
  rw [Cproduct] at hd
  have dis : Disjoint small T := disjoint_left.mpr fun p hp h => ((prime_small p hp).2).not_ge (hT p h).2
  have bound := abundance_of_divisibility (by decide : 4 ≤ 4096)
    (fun p hp => (hT p hp).1) (fun p hp => (hT p hp).2) (fun p hp => (prime_small p hp).1) dis hd
  change _ ≤ (((4096:ℚ)+1)/(4096-1)) ^ small.card * (((4096:ℚ)+1)/(4096-3)) at bound
  rw [show small.card=7 by decide] at bound
  have ratio : (∏ p ∈ T,(1+1/(p:ℚ))) < 1005/1000 := bound.trans_lt (by norm_num)
  have positive : (0:ℚ) < ∏ p ∈ T,(p:ℚ) := prod_pos fun p hp => by
    exact_mod_cast (hT p hp).1.pos
  have product : (∏ p ∈ T,(1+1/(p:ℚ)))*(∏ p ∈ T,(p:ℚ)) = ∏ p ∈ T,((p:ℚ)+1) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nonzero : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
    field_simp
  have result := mul_lt_mul_of_pos_right ratio positive
  rw [product] at result
  have castBound : (1000:ℚ)*(∏p∈T,((p:ℚ)+1)) < 1005*(∏p∈T,(p:ℚ)) := by
    linarith only [result]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  exact castBound
end OMA.TerminalBudget

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H3.R1.H1
-- Credit: @proxical
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H3_R1.H1 := by
  intro b T hp hd
  exact OMA.TerminalBudget.abundance (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hd
