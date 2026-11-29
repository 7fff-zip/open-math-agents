import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1

/-!
The odd part of n can have only one repeated prime, namely 3. A simple odd
prime p contributes 1+p to the unitary divisor sum. Each exponent class
below forces either two factors of 11 from different contributors, or a
factor of 25 from a single contributor. Every factor, prime and edge in the
chains is verified by the Lean kernel. Seed factors were located using the
Cunningham base-two factor tables.
-/
namespace FourResidues

/-- In a balanced number with 3 as its only repeated odd prime, all other
odd prime divisors contribute their successor to the product. -/
private structure Balance (n : ℕ) : Prop where
  nz : n ≠ 0
  product : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n
  repeats : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3

private theorem simple {n p : ℕ} (h : Balance n) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (hd : p ∣ n) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd h.nz hd
  have lt : ¬ 2 ≤ n.factorization p := fun ge => h3 ((h.repeats p).mp
    ⟨hp, h2, (hp.pow_dvd_iff_le_factorization h.nz).mpr ge⟩)
  omega

private theorem component {n p : ℕ} (h : Balance n) (hp : p.Prime) (hd : p ∣ n) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← h.product]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q)
    (Nat.mem_primeFactors.mpr ⟨hp, hd, h.nz⟩)

private theorem child {n p q : ℕ} (h : Balance n) (hp : p.Prime) (h2 : p ≠ 2)
    (h3 : p ≠ 3) (hd : p ∣ n) (oddq : Nat.Coprime q 2) (edge : q ∣ 1+p) : q ∣ n := by
  have factor := component h hp hd
  rw [simple h hp h2 h3 hd, pow_one] at factor
  exact oddq.dvd_of_dvd_mul_left (edge.trans factor)

private theorem collision {n p q : ℕ} (h : Balance n)
    (hp : p.Prime) (p2 : p ≠ 2) (p3 : p ≠ 3) (dp : p ∣ n)
    (hq : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3) (dq : q ∣ n)
    (ne : p ≠ q) (ep : 11 ∣ 1+p) (eq : 11 ∣ 1+q) : False := by
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp,dp,h.nz⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,dq,h.nz⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) sub
  rw [h.product] at both
  have d : (1+p)*(1+q) ∣ 2*n := by
    simpa [ne, simple h hp p2 p3 dp, simple h hq q2 q3 dq] using both
  have sq : 11^2 ∣ n := (by decide : Nat.Coprime 121 2).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul ep eq).trans d)
  exact (by decide : 11 ≠ 3) ((h.repeats 11).mp ⟨by decide, by decide, sq⟩)

private theorem seed {n k q : ℕ} (h : Balance n) (hk : 0 < k)
    (res : padicValNat 2 n % (16*k) = 8*k) (cop : Nat.Coprime q 2)
    (factor : q ∣ 2^(8*k)+1) : q ∣ n := by
  let a := n.factorization 2
  have hm : a % (2*(8*k)) = 8*k := by
    simpa [a, Nat.factorization_def _ Nat.prime_two, ← Nat.mul_assoc] using res
  have apos : 0 < a := by
    have := Nat.mod_le a (2*(8*k))
    omega
  have two : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.nz).mpr apos
  have decomp := Nat.div_add_mod a (2*(8*k))
  rw [hm] at decomp
  have ha : a = (8*k)*(2*(a / (2*(8*k)))+1) := by
    calc
      a = 2*(8*k)*(a / (2*(8*k))) + 8*k := decomp.symm
      _ = _ := by ring
  have layer : 2^(8*k)+1 ∣ 2^a+1 := by
    conv => rhs; rw [ha, pow_mul]
    simpa using (show Odd (2*(a / (2*(8*k)))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^(8*k)) 1
  have comp : 2^a + 1 ∣ 2*n := by
    simpa only [a, add_comm 1] using component h Nat.prime_two two
  exact cop.dvd_of_dvd_mul_left ((factor.trans layer).trans comp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible {n k : ℕ} (h : Balance n) (hk : k ∈ ({67,103,107,89} : Finset ℕ))
    (res : padicValNat 2 n % (16*k) = 8*k) : False := by
  have fromSeed {q : ℕ} := @seed n k q h
  have start43 (d257 : 257 ∣ n) : 43 ∣ n :=
    child h (by decide : Nat.Prime 257) (by decide) (by decide) d257 (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have d43 := start43 (fromSeed (by decide) res (by decide) (by decide))
    have d4289 : 4289 ∣ n := fromSeed (by decide) res (by decide) (by decide)
    exact collision h (by decide) (by decide) (by decide) d43 (by norm_num)
      (by decide) (by decide) d4289 (by decide) (by decide) (by decide)
  · have d43 := start43 (fromSeed (by decide) res (by decide) (by decide))
    have d19777 : 19777 ∣ n := fromSeed (by decide) res (by decide) (by decide)
    exact collision h (by decide) (by decide) (by decide) d43 (by norm_num)
      (by decide) (by decide) d19777 (by decide) (by decide) (by decide)
  · have d43 := start43 (fromSeed (by decide) res (by decide) (by decide))
    have root : 1489441 ∣ n := fromSeed (by decide) res (by decide) (by decide)
    have d744721 : 744721 ∣ n := child h (by norm_num) (by decide) (by decide) root
      (by decide) (by decide)
    exact collision h (by decide) (by decide) (by decide) d43 (by norm_num)
      (by decide) (by decide) d744721 (by decide) (by decide) (by decide)
  · have root : 59170049 ∣ n := fromSeed (by decide) res (by decide) (by decide)
    have sq : 5^2 ∣ n := child h (by norm_num) (by decide) (by decide) root
      (by decide) (by decide)
    exact (by decide : 5 ≠ 3) ((h.repeats 5).mp ⟨by decide, by decide, sq⟩)

end FourResidues

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  refine ⟨0, ?_⟩
  rintro n hn reps ⟨k, hk, res⟩
  exact (FourResidues.impossible
    ⟨hn.2.ne', OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, reps⟩ hk res).elim
