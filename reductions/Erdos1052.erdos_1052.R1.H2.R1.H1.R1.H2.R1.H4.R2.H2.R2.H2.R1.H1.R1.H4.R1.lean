import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1

/-! Exclude modular branches by prime seeds and the squarefree balance. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H1.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H1.R1.H4
-- Credit: @mettavector

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  five_dvd_two_pow_add_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

private theorem next_doubling {b e : ℕ} (hd : b ∣ e) (hne : e % (2 * b) ≠ b) : 2 * b ∣ e := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨j, by rw [hj]; ring⟩
  · exfalso
    apply hne
    by_cases hb : b = 0
    · simp [hb]
    have eq : b * k = 2 * b * j + b := by rw [hj]; ring
    rw [eq, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (by omega : b < 2 * b)]

private theorem mod_pow23 (p k : ℕ) :
    23 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (23 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, ih, Function.iterate_succ_apply']

set_option maxRecDepth 65536 in
private theorem prime_for_valuation29 : Nat.Prime 3221225473 := by
  apply prime_of_cert 3221225473 5 (List.replicate 30 2 ++ [3]) (by decide +kernel)
  intro q hq
  have h : q = 2 ∨ q = 3 := by simpa using hq
  rcases h with rfl | rfl <;> norm_num

private theorem valuation29_seed : 3221225473 ∣ 1 + 23 ^ (2 ^ 29 : ℕ) := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, mod_pow23]
  decide +kernel

/-- The low surviving 2-adic valuations of the exponent of 23. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n →
    (n.factorization 23 % 4096 = 2048 ∨ n.factorization 23 % 16384 = 8192 ∨
      n.factorization 23 % 32768 = 16384) →
    13 ∣ n → 103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n) →
    (∀ d ∈ ([6, 22, 26, 34, 38, 46, 62, 74, 86, 122, 134, 146, 158, 194, 254] : List ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

/-- The high valuations, after the additional excluded residue class. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 4194304 ∣ n.factorization 23 →
    n.factorization 23 % 1073741824 ≠ 536870912 →
    13 ∣ n → 103 ∣ n → 367 ∣ n → 823 ∣ n → ¬ 127 ∣ n → ¬ 1471 ∣ n →
    (∀ p : ℕ, p.Prime → p ≤ 523 → p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ) → ¬ p ∣ n) →
    (∀ d ∈ ([6, 22, 26, 34, 38, 46, 62, 74, 86, 122, 134, 146, 158, 194, 254] : List ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hS ha4 ha20 ha28 ha64 he2048 he4096 heLift h13 h103 h367 h823 hn127 hn1471 hbar
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h23n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h23pf : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h23pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have hnz {c : ℕ} (h : c ≠ 23) : c ∉ ({23} : Finset ℕ) := by simpa using h
  obtain ⟨child, seed2, unique, lock2, _, _, seed23, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 23) (by norm_num : Nat.Prime 23)) E
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ≠ 23) (hpn : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩, hnz hp23⟩
  have dvd_n {p : ℕ} (hpP : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1)
  have seed_of_residue {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ≠ 23)
      (hpd : p ∣ 1 + 2 ^ d) (res : padicValNat 2 n % (2 * d) = d) : p ∈ P := by
    apply seed2 p hp hp2 (hnz hp23)
    have lifted := hpd.trans (one_add_pow_dvd_of_odd_mul (z := 2) res)
    simpa [add_comm] using lifted
  have barred_seed {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ≠ 23)
      (hple : p ≤ 523) (hnot : p ∉ ([2, 3, 5, 7, 13, 23, 103, 367, 823] : List ℕ))
      (hpd : p ∣ 1 + 2 ^ d) (res : padicValNat 2 n % (2 * d) = d) : False :=
    hbar p hp hple hnot (dvd_n (seed_of_residue hp hp2 hp23 hpd res))
  have h5m : 5 ∣ 2 ^ padicValNat 2 n + 1 := five_dvd_two_pow_add_one ha4
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have residue_exclusions : ∀ d ∈ ([6, 22, 26, 34, 38, 46, 62, 74, 86, 122, 134, 146, 158, 194, 254] : List ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
    intro d hd res
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply lock2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) _ 103
        (memP (by norm_num) (by norm_num) (by norm_num) h103) (by norm_num)
      have seed13 : 13 ∣ 1 + 2 ^ (6 : ℕ) := by norm_num
      have lifted := seed13.trans (one_add_pow_dvd_of_odd_mul (z := 2) res)
      simpa [add_comm] using lifted
    · exact barred_seed (p := 397) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 53) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 137) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · have h8681P : 8681 ∈ P := seed_of_residue (by norm_num) (by norm_num) (by norm_num) (by norm_num) res
      have eq := unique 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8681 h8681P 5 h5P
        (by norm_num) (by norm_num)
      exact (by decide : 8681 ≠ 5) eq
    · exact barred_seed (p := 149) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 173) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact lock2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m 1709
        (seed_of_residue (by norm_num) (by norm_num) (by norm_num) (by norm_num) res) (by norm_num)
    · exact barred_seed (p := 269) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 293) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 389) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
    · exact barred_seed (p := 509) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) res
  have hn29 : n.factorization 23 % 1073741824 ≠ 536870912 := by
    intro res
    have res' : n.factorization 23 % (2 * (2 ^ 29 : ℕ)) = 2 ^ 29 := res
    have lift29 := one_add_pow_dvd_of_odd_mul (z := 23) (e0 := (2 ^ 29 : ℕ)) res'
    have hp : 3221225473 ∈ P := seed23 _ prime_for_valuation29 (by norm_num) (hnz (by norm_num))
      (valuation29_seed.trans lift29)
    have h79 : 79 ∈ P := child 79 (by norm_num) (by norm_num) (hnz (by norm_num)) _ hp (by norm_num)
    exact hbar 79 (by norm_num) (by norm_num) (by decide) (dvd_n h79)
  by_cases e11 : n.factorization 23 % 4096 = 2048
  · exact (h1 n hn hS ha4 ha20 ha28 ha64 (Or.inl e11) h13 h103 h367 h823 hn127 hn1471 hbar
      residue_exclusions).trans (Nat.le_max_left _ _)
  have e4096 : 4096 ∣ n.factorization 23 := next_doubling he2048 e11
  have e8192 : 8192 ∣ n.factorization 23 := next_doubling e4096 he4096
  by_cases e13 : n.factorization 23 % 16384 = 8192
  · exact (h1 n hn hS ha4 ha20 ha28 ha64 (Or.inr (Or.inl e13)) h13 h103 h367 h823 hn127 hn1471 hbar
      residue_exclusions).trans (Nat.le_max_left _ _)
  have e16384 : 16384 ∣ n.factorization 23 := next_doubling e8192 e13
  by_cases e14 : n.factorization 23 % 32768 = 16384
  · exact (h1 n hn hS ha4 ha20 ha28 ha64 (Or.inr (Or.inr e14)) h13 h103 h367 h823 hn127 hn1471 hbar
      residue_exclusions).trans (Nat.le_max_left _ _)
  have e32768 : 32768 ∣ n.factorization 23 := next_doubling e16384 e14
  exact (h2 n hn hS ha4 ha20 ha28 ha64 (heLift e32768) hn29 h13 h103 h367 h823 hn127 hn1471 hbar
    residue_exclusions).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1_H4_R1
