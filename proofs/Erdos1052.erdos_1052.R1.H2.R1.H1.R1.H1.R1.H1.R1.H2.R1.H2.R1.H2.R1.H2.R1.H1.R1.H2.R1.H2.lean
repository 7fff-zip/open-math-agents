import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.

/-!
# The exponent class 332 modulo 664 has no unitary perfect number

The prime 11953 and the 44-digit prime below both divide 2^332 + 1. The
first forces 139, and both 139 and the second prime supply 5. This
contradicts the simplicity of 5 when 3 is the only repeated odd prime.

The power-sum factors are listed by FactorDB. The generic binary modular
power and Lucas certificate proof follow Carlos Baquero's #43072, itself
based on mse-4756846.R1. All factor and primality claims are checked here.
-/

namespace Supplier332

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one one_add_pow_dvd_of_odd_mul)

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

set_option maxRecDepth 8000 in
private theorem prime_11953 : Nat.Prime 11953 := by
  refine prime_from_factors 11953 5 [2, 2, 2, 2, 3, 3, 83] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 2, 3, 3, 83].all (fun x : ℕ => decide (x ∈ [2, 3, 83]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 83)

set_option maxRecDepth 8000 in
private theorem prime_10909 : Nat.Prime 10909 := by
  refine prime_from_factors 10909 2 [2, 2, 3, 3, 3, 101] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 3, 3, 3, 101].all (fun x : ℕ => decide (x ∈ [2, 3, 101]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 101)

set_option maxRecDepth 8000 in
private theorem prime_11717 : Nat.Prime 11717 := by
  refine prime_from_factors 11717 2 [2, 2, 29, 101] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 29, 101].all (fun x : ℕ => decide (x ∈ [2, 29, 101]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 29)
  · exact (by norm_num : Nat.Prime 101)

set_option maxRecDepth 8000 in
private theorem prime_490520489 : Nat.Prime 490520489 := by
  refine prime_from_factors 490520489 3 [2, 2, 2, 5233, 11717] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 5233, 11717].all (fun x : ℕ => decide (x ∈ [2, 5233, 11717]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5233)
  · exact prime_11717

set_option maxRecDepth 8000 in
private theorem prime_580837 : Nat.Prime 580837 := by
  refine prime_from_factors 580837 5 [2, 2, 3, 97, 499] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 3, 97, 499].all (fun x : ℕ => decide (x ∈ [2, 3, 97, 499]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 97)
  · exact (by norm_num : Nat.Prime 499)

set_option maxRecDepth 8000 in
private theorem prime_859638761 : Nat.Prime 859638761 := by
  refine prime_from_factors 859638761 3 [2, 2, 2, 5, 37, 580837] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 5, 37, 580837].all (fun x : ℕ => decide (x ∈ [2, 5, 37, 580837]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 37)
  · exact prime_580837

set_option maxRecDepth 8000 in
private theorem prime_6877110089 : Nat.Prime 6877110089 := by
  refine prime_from_factors 6877110089 3 [2, 2, 2, 859638761] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 859638761].all (fun x : ℕ => decide (x ∈ [2, 859638761]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact prime_859638761

set_option maxRecDepth 8000 in
private theorem prime_715219449257 : Nat.Prime 715219449257 := by
  refine prime_from_factors 715219449257 3 [2, 2, 2, 13, 6877110089] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 13, 6877110089].all (fun x : ℕ => decide (x ∈ [2, 13, 6877110089]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)
  · exact prime_6877110089

set_option maxRecDepth 8000 in
private theorem prime_226697 : Nat.Prime 226697 := by
  refine prime_from_factors 226697 3 [2, 2, 2, 43, 659] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 43, 659].all (fun x : ℕ => decide (x ∈ [2, 43, 659]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 43)
  · exact (by norm_num : Nat.Prime 659)

set_option maxRecDepth 8000 in
private theorem prime_53807065687951 : Nat.Prime 53807065687951 := by
  refine prime_from_factors 53807065687951 6 [2, 3, 5, 5, 47, 131, 257, 226697] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 3, 5, 5, 47, 131, 257, 226697].all (fun x : ℕ => decide (x ∈ [2, 3, 5, 47, 131, 257, 226697]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 131)
  · exact (by norm_num : Nat.Prime 257)
  · exact prime_226697

set_option maxRecDepth 8000 in
private theorem prime_692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  refine prime_from_factors 692709477974487648734443327 3 [2, 3, 3, 715219449257, 53807065687951] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 3, 3, 715219449257, 53807065687951].all (fun x : ℕ => decide (x ∈ [2, 3, 715219449257, 53807065687951]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact prime_715219449257
  · exact prime_53807065687951

set_option maxRecDepth 8000 in
private theorem prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  refine prime_from_factors 14767689550320172808742174828062347720350769 7 [2, 2, 2, 2, 3, 83, 10909, 490520489, 692709477974487648734443327] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro r hr
  have all : [2, 2, 2, 2, 3, 83, 10909, 490520489, 692709477974487648734443327].all (fun x : ℕ => decide (x ∈ [2, 3, 83, 10909, 490520489, 692709477974487648734443327]))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp all r hr)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 83)
  · exact prime_10909
  · exact prime_490520489
  · exact prime_692709477974487648734443327

theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (hm : padicValNat 2 n % 664=332) : False := by
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hu 3).mpr rfl).2.2
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact h₃ ((hu p).mp ⟨pp,h₂,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have core : ∀ p : ℕ, p.Prime → p ∣ 3^(n.factorization 3) → p ∈ ({3} : Finset ℕ) := by
    intro p hp hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow hd))
  obtain ⟨child,seed,unique,_⟩ := facts hP core E
  have lift := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=332) hm
  have small : 11953 ∣ 2^(padicValNat 2 n)+1 := by
    simpa only [Nat.add_comm] using (by decide +kernel : 11953 ∣ 1+2^332).trans lift
  have large : 14767689550320172808742174828062347720350769 ∣ 2^(padicValNat 2 n)+1 := by
    simpa only [Nat.add_comm] using (by decide +kernel : 14767689550320172808742174828062347720350769 ∣ 1+2^332).trans lift
  have p11953 := seed 11953 prime_11953 (by decide) (by decide) small
  have big := seed 14767689550320172808742174828062347720350769 prime_14767689550320172808742174828062347720350769 (by decide) (by decide) large
  have p139 := child 139 (by norm_num) (by decide) (by decide) 11953 p11953 (by decide)
  exact (by decide : (139:ℕ) ≠ 14767689550320172808742174828062347720350769)
    (unique 5 (by norm_num) (by decide) (by decide) 139 p139 14767689550320172808742174828062347720350769 big
      (by decide) (by decide))

end Supplier332


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hu _ _ _ _ _ _ _ hm _
  exact (Supplier332.impossible hn hu hm).elim
