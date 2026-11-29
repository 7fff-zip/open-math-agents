import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1

/-!
When the exponent of 23 is an odd multiple of 256, the binary cyclotomic
factor 23^256 + 1 forces the simple prime 2309192848273921. Its successor
is divisible by 13 squared, which forces a second repeated odd prime.
The factor is recorded in FactorDB entry 1100000000024358574.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

set_option maxRecDepth 25000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ _ he
  exfalso
  let P : ℕ := 2309192848273921
  have primeP : P.Prime := by
    change Nat.Prime 2309192848273921
    apply prime_of_cert 2309192848273921 17
      [2,2,2,2,2,2,2,2,2,3,5,7,1297,1381,23981] (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨h23, simple⟩ := simple_of_unique_repeated hn.2.ne' hS
  have src (q d : ℕ) (hq : q ∈ n.primeFactors)
      (hd : d ∣ 1 + q ^ n.factorization q) : d ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hq)
  have hbase : P ∣ 1 + 23^256 := by dsimp [P]; decide +kernel
  have hp2n := src 23 P (Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩)
    (hbase.trans (one_add_pow_dvd_of_odd_mul he))
  have hPn : P ∣ n := (by dsimp [P]; decide : Nat.Coprime P 2).dvd_of_dvd_mul_left hp2n
  have hpf := Nat.mem_primeFactors.mpr ⟨primeP, hPn, hn.2.ne'⟩
  have hP1 := simple P hpf (by norm_num [P]) (by norm_num [P])
  have h13P : 13^2 ∣ 1 + P ^ n.factorization P := by
    rw [hP1, pow_one]
    exact ⟨13663863007538, by norm_num [P]⟩
  have hr : 13 ^ 2 ∣ n := (by decide : Nat.Coprime (13^2) 2).dvd_of_dvd_mul_left
    (src P (13^2) hpf h13P)
  exact (by decide : (13 : ℕ) ≠ 23) ((hS 13).mp ⟨by decide, by decide, hr⟩)
