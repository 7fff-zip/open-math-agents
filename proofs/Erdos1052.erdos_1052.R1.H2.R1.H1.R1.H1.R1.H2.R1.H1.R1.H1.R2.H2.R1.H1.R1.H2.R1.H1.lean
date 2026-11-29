import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-! This formalizes the leaf estimate from @Katsurado’s reduction. A three-adic budget
bounds the number of non-Mersenne leaves in the prime successor graph. The Mersenne
leaves have geometrically spaced sizes. The estimate holds for every odd exponent
of at least twelve. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset

private theorem leaf_budget {p k : ℕ} {T S : Finset ℕ}
    (hodd : p % 2 = 1) (hq : ∀ q ∈ T, q.Prime ∧ 3 < q) (hST : S ⊆ T)
    (hthree : ∀ r ∈ S, 3 ∣ r+1)
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    S.card ≤ 2*k-1 := by
  have left_dvd : 3^S.card ∣ ∏ r ∈ T, (r+1) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hthree).trans
      (Finset.prod_dvd_prod_of_subset S T _ hST)
  have hd := mul_dvd_mul (three_dvd_two_pow_add_one hodd) left_dvd
  have hd' : 3^(S.card+1) ∣ 2^(p-3*k)*9^k*(∏ r ∈ T, r) := by
    rw [← E, pow_succ, Nat.mul_comm (3^S.card) 3]
    exact hd
  have hc : (3^(S.card+1)).Coprime (∏ q ∈ T, q) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    exact fun q h => (Nat.coprime_primes Nat.prime_three (hq q h).1).mpr (by have := (hq q h).2; omega)
  have c2 : (3^(S.card+1)).Coprime (2^(p-3*k)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have rd := c2.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_right hd')
  rw [show (9 : ℕ) = 3^2 by decide, ← pow_mul] at rd
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp rd
  omega

private theorem small_leaf_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hs : 3 ∣ p+1) (hlt : p < 59) : p ∈ ({5,11,17,23,29,41,47,53} : Finset ℕ) := by
  interval_cases p <;> norm_num at *

private theorem forced_small_prime (p : ℕ) (hodd : p % 2 = 1) (hsize : 12 ≤ p)
    (k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T ∨ 53 ∈ T := by
  classical
  by_contra! hn
  have primes : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q h =>
    ⟨(hT q h).1, by have := (hT q h).2.1; omega⟩
  have exc : ∀ c : ℕ, c.Prime → c ∣ 9^k → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  -- Restore the power of two in the normalized unitary-divisor balance.
  have E' : (2^p+1)*2^(3*k+1)*(∏ r ∈ T, (r+1)) = 2^(p+1)*9^k*(∏ r ∈ T, r) := by
    calc _ = 2^(3*k+1) * ((2^p+1)*(∏ r ∈ T, (r+1))) := by ring
         _ = _ := by
           rw [E, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]
           congr 3
           omega
  obtain ⟨closed, _⟩ := facts primes exc E'
  let B := fun q : ℕ => ((q : ℚ)+1) / ((q : ℚ)-1)
  have Bnonneg (q : ℕ) (hq : q ∈ T) : 0 ≤ B q := by
    have hpos : (3 : ℚ) < q := by exact_mod_cast (hT q hq).2.1
    exact div_nonneg (by positivity) (by linarith)
  obtain ⟨L, hLT, leaf, abundance⟩ := master_gen primes exc (by positivity) E' B
    (fun r hr => ⟨one_add_le_B (hT r hr).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  let M := L.filter (fun r => ¬ 3 ∣ r+1)
  let S := L.filter (fun r => 3 ∣ r+1)
  have mers (q : ℕ) (hq : q ∈ M) : ∃ j, q+1=2^j := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    have h3 := leaf q (mem_filter.mp hq).1 c hc h2 hd
    exact (mem_filter.mp hq).2 ((mem_singleton.mp h3) ▸ hd)
  have mp (q : ℕ) (hq : q ∈ M) := hT q (hLT (mem_filter.mp hq).1)
  -- The first possible Mersenne leaf is 31. Consecutive ones grow by a factor of two.
  have mprod : ∏ q ∈ M, B q ≤ 8/7 := by
    have hd := tail_bound M.card M 31 rfl (by decide) (by
      intro q h
      by_contra! hlt
      obtain ⟨j, hj⟩ := mers q h
      have hq := mp q h
      have hh := mersenne_small hq.1 hj (by omega)
      have h7 : q ≠ 7 := fun he => hq.2.2 (he ▸ (by decide : 7 ∈ ({7,17,67,83,331,661} : Finset ℕ)))
      omega) (by
      intro q h q' h' hlt
      obtain ⟨i, hi⟩ := mers q h
      obtain ⟨j, hj⟩ := mers q' h'
      have hij : i < j := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
        omega
      have step := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega)
      rw [pow_succ] at step
      omega)
    exact hd.trans (by norm_num)
  have st : S ⊆ T := (filter_subset _ _).trans hLT
  -- Every other leaf consumes a factor of three, and its prime is at least 59.
  have sprod : ∏ r ∈ S, B r ≤ (30/29)^(2*k-1) := by
    apply prod_le_pow_of_card (by norm_num) _ (leaf_budget hodd
      (fun q h => ⟨(hT q h).1, (hT q h).2.1⟩) st (fun q h => (mem_filter.mp h).2) E)
    intro q h
    have hq := hT q (st h)
    have h59 : 59 ≤ q := by
      by_contra! hlt
      have sm := small_leaf_prime _ hq.1 hq.2.1 (mem_filter.mp h).2 hlt
      simp only [mem_insert, mem_singleton] at sm
      rcases sm with h | h | h | h | h | h | h | h <;> subst q
      all_goals first
        | solve_by_elim [st, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
        | exact hq.2.2 (by decide)
        | exact hn.1 (closed 5 (by norm_num) (by decide) (by decide) 29 (st ‹_›) (by decide))
        | exact (hT 7 (closed 7 (by norm_num) (by decide) (by decide) 41 (st ‹_›) (by decide))).2.2 (by decide)
    refine ⟨?_, (B_anti (by decide : 2 ≤ 59) h59).trans (by norm_num)⟩
    dsimp [B]; have : (59 : ℚ) ≤ q := by exact_mod_cast h59
    exact div_nonneg (by positivity) (by linarith)
  have bound : ∏ r ∈ L, B r ≤ (8/7 : ℚ)*(30/29)^(2*k-1) := by
    rw [← prod_filter_mul_prod_filter_not L (fun r => 3 ∣ r+1) B, mul_comm]
    exact mul_le_mul mprod sprod (prod_nonneg (fun q h => Bnonneg q (st h))) (by norm_num)
  have den : (4096 : ℚ) ≤ 2^p := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hsize)
  have ratio : 1+1/(2:ℚ)^p ≤ 1+1/4096 := by gcongr
  push_cast at abundance
  have upper := mul_le_mul (mul_le_mul_of_nonneg_right ratio
    (by positivity : (0 : ℚ) ≤ (2:ℚ)^(3*k+1)/9^k)) bound
    (prod_nonneg (fun q h => Bnonneg q (hLT h))) (by positivity)
  have lim := abundance.trans upper
  interval_cases k <;> norm_num at lim

private theorem forced_small_prime_of_prime (p : ℕ) (hp : p.Prime) (h400 : 400 < p)
    (_ : p%3 = 2) (k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T ∨ 53 ∈ T :=
  forced_small_prime p (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) (by omega)
    k hk2 hk4 T hT E

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 :=
  forced_small_prime_of_prime
