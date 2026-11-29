import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1

private def ForbD : Finset ℕ :=
  (({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ) ∪ ({2,4,16} : Finset ℕ)) ∪
  ({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)

private def ExclP : Finset ℕ := {2,3,5,7,11,13,17,19,43,103,257,617,773,398581}

private def ExclDiv : Finset ℕ := {5,7,11,13,17,19,43,103,257,617,398581}

private def BaseCond (a : ℕ) (V : Finset ℕ) : Prop :=
  16 ≤ a ∧
  (∀ d ∈ ForbD, a % (2 * d) ≠ d) ∧
  (∀ p ∈ V, p.Prime ∧ p ∉ ExclP) ∧
  (¬ 11 ∣ 2 ^ a + 1 ∧ ¬ 43 ∣ 2 ^ a + 1) ∧
  (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ V, (p + 1)) = 2 ^ (a + 1) * (3 ^ 6 * 773) * (∏ p ∈ V, p) ∧
  (∀ p ∈ V, ∀ l ∈ ExclDiv, ¬ l ∣ p + 1) ∧
  (¬ 773 ∣ 2 ^ a + 1) ∧
  (∃ r ∈ V, 773 ∣ r + 1 ∧ 4637 ≤ r ∧ (100000 < r ∨ r ∈ ({4637,13913,27827,72661,81937} : Finset ℕ))) ∧
  ((23 ∈ V ∧ 31 ∉ V ∧ 53 ∉ V) ∨ (31 ∈ V ∧ 23 ∉ V ∧ (47 ∈ V ∨ (61 ∈ V ∧ (53 ∈ V ∨ 71 ∈ V))))) ∧
  (∑ p ∈ V, (p + 1).factorization 2 = a - 19) ∧
  (∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2 ^ a + 1 → p ∈ V)

private lemma factorization_prod_prime_eq_zero {V : Finset ℕ} (hV : ∀ p ∈ V, p.Prime)
    {l : ℕ} (hl : l.Prime) (hlV : l ∉ V) :
    (∏ p ∈ V, p).factorization l = 0 := by
  rw [Nat.factorization_prod (fun p hp => (hV p hp).ne_zero), Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hne : p ≠ l := fun h => hlV (h ▸ hp)
  rw [(hV p hp).factorization, Finsupp.single_apply, if_neg hne]

private lemma two_pow_add_one_odd {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 2 ^ a + 1 := by
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  intro h
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp h
  omega

private lemma v2_balance {a : ℕ} {V : Finset ℕ} (ha : 16 ≤ a)
    (hV : ∀ p ∈ V, p.Prime ∧ p ∉ ExclP)
    (heq : (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ V, (p + 1)) = 2 ^ (a + 1) * (3 ^ 6 * 773) * (∏ p ∈ V, p)) :
    ∑ p ∈ V, (p + 1).factorization 2 = a - 19 := by
  have hVprime : ∀ p ∈ V, p.Prime := fun p hp => (hV p hp).1
  have h2V : 2 ∉ V := fun h => (hV 2 h).2 (by decide)
  have hne1 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hne2 : 2 ^ 20 ≠ 0 := by norm_num
  have hne3 : (∏ p ∈ V, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hne4 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne5 : 3 ^ 6 * 773 ≠ 0 := by norm_num
  have hne6 : (∏ p ∈ V, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hVprime p hp).ne_zero)
  have hv := congrArg (fun n => n.factorization 2) heq
  rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2,
      Nat.factorization_mul (mul_ne_zero hne4 hne5) hne6,
      Nat.factorization_mul hne4 hne5] at hv
  simp only [Finsupp.add_apply] at hv
  have h_lhs1 : (2 ^ a + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (two_pow_add_one_odd (by omega))
  have h_lhs2 : (2 ^ 20).factorization 2 = 20 := by
    rw [Nat.prime_two.factorization_pow]; simp
  have h_lhs3 : (∏ p ∈ V, (p + 1)).factorization 2 = ∑ p ∈ V, (p + 1).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finset_sum_apply]
  have h_rhs1 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.prime_two.factorization_pow]; simp
  have h_rhs2 : (3 ^ 6 * 773).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h_rhs3 : (∏ p ∈ V, p).factorization 2 = 0 :=
    factorization_prod_prime_eq_zero hVprime Nat.prime_two h2V
  rw [h_lhs1, h_lhs2, h_lhs3, h_rhs1, h_rhs2, h_rhs3] at hv
  omega

private lemma v3_balance {a : ℕ} {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime ∧ p ∉ ExclP)
    (heq : (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ V, (p + 1)) = 2 ^ (a + 1) * (3 ^ 6 * 773) * (∏ p ∈ V, p)) :
    (2 ^ a + 1).factorization 3 + ∑ p ∈ V, (p + 1).factorization 3 = 6 := by
  have hVprime : ∀ p ∈ V, p.Prime := fun p hp => (hV p hp).1
  have h3V : 3 ∉ V := fun h => (hV 3 h).2 (by decide)
  have hne1 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hne2 : 2 ^ 20 ≠ 0 := by norm_num
  have hne3 : (∏ p ∈ V, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hne4 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne5 : 3 ^ 6 * 773 ≠ 0 := by norm_num
  have hne6 : (∏ p ∈ V, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hVprime p hp).ne_zero)
  have hv := congrArg (fun n => n.factorization 3) heq
  rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2,
      Nat.factorization_mul (mul_ne_zero hne4 hne5) hne6,
      Nat.factorization_mul hne4 hne5] at hv
  simp only [Finsupp.add_apply] at hv
  have h_lhs2 : (2 ^ 20).factorization 3 = 0 := by
    rw [Nat.prime_two.factorization_pow]; simp
  have h_lhs3 : (∏ p ∈ V, (p + 1)).factorization 3 = ∑ p ∈ V, (p + 1).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finset_sum_apply]
  have h_rhs1 : (2 ^ (a + 1)).factorization 3 = 0 := by
    rw [Nat.prime_two.factorization_pow]; simp
  have h_rhs2 : (3 ^ 6 * 773).factorization 3 = 6 := by
    rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.prime_three.factorization_pow,
        Nat.factorization_eq_zero_of_not_dvd (n := 773) (p := 3) (by norm_num)]
    simp
  have h_rhs3 : (∏ p ∈ V, p).factorization 3 = 0 :=
    factorization_prod_prime_eq_zero hVprime Nat.prime_three h3V
  rw [h_lhs2, h_lhs3, h_rhs1, h_rhs2, h_rhs3] at hv
  omega

private lemma prime_dvd_rhs_mem_V {a : ℕ} {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime ∧ p ∉ ExclP)
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3) (hl773 : l ≠ 773)
    (hdvd : l ∣ 2 ^ (a + 1) * (3 ^ 6 * 773) * (∏ p ∈ V, p)) :
    l ∈ V := by
  have hcop1 : ¬ l ∣ 2 ^ (a + 1) := by
    intro h
    have := hl.dvd_of_dvd_pow h
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp this
    exact hl2 this
  have hcop2 : ¬ l ∣ 3 ^ 6 * 773 := by
    intro h
    rcases hl.dvd_mul.mp h with h3 | h773
    · have := hl.dvd_of_dvd_pow h3
      exact hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp this)
    · have h773p : Nat.Prime 773 := by norm_num
      exact hl773 ((Nat.prime_dvd_prime_iff_eq hl h773p).mp h773)
  have hprod : l ∣ ∏ p ∈ V, p := by
    rcases hl.dvd_mul.mp hdvd with hleft | hright
    · rcases hl.dvd_mul.mp hleft with h1 | h2
      · exact absurd h1 hcop1
      · exact absurd h2 hcop2
    · exact hright
  obtain ⟨q, hqV, hlq⟩ := (hl.prime.dvd_finsetProd_iff _).mp hprod
  have hqeq : l = q := (Nat.prime_dvd_prime_iff_eq hl (hV q hqV).1).mp hlq
  exact hqeq ▸ hqV

private lemma exclDiv_not_dvd_succ {a : ℕ} {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime ∧ p ∉ ExclP)
    (heq : (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ V, (p + 1)) = 2 ^ (a + 1) * (3 ^ 6 * 773) * (∏ p ∈ V, p)) :
    ∀ p ∈ V, ∀ l ∈ ExclDiv, ¬ l ∣ p + 1 := by
  intro p hpV l hl hdvd
  have hl_props : l.Prime ∧ l ≠ 2 ∧ l ≠ 3 ∧ l ≠ 773 ∧ l ∈ ExclP := by
    dsimp [ExclDiv, ExclP] at hl ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by omega, by omega, by omega, by decide⟩
  obtain ⟨hlp, hl2, hl3, hl773, hlExcl⟩ := hl_props
  have hdvd_prod : l ∣ ∏ q ∈ V, (q + 1) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hpV)
  have hdvd_lhs : l ∣ (2 ^ a + 1) * 2 ^ 20 * (∏ q ∈ V, (q + 1)) := dvd_mul_of_dvd_right hdvd_prod _
  rw [heq] at hdvd_lhs
  have hlV : l ∈ V := prime_dvd_rhs_mem_V hV hlp hl2 hl3 hl773 hdvd_lhs
  exact (hV l hlV).2 hlExcl

private lemma two_pow_mod_27 (a : ℕ) : 2 ^ a % 27 = 2 ^ (a % 18) % 27 := by
  conv_lhs => rw [← Nat.div_add_mod a 18, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h18 : 2 ^ 18 % 27 = 1 := by norm_num
  rw [h18, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private lemma odd_v3_bounds {a : ℕ} (hodd : Odd a) (h9 : a % 18 ≠ 9) :
    ¬ 9 ∣ a ∧ 1 ≤ (2 ^ a + 1).factorization 3 ∧ (2 ^ a + 1).factorization 3 ≤ 2 := by
  have hnot9 : ¬ 9 ∣ a := by
    rintro ⟨k, rfl⟩
    rcases hodd with ⟨m, hm⟩
    omega
  have h3dvd : 3 ∣ 2 ^ a + 1 := by
    rcases hodd with ⟨k, rfl⟩
    have h4 : 2 ^ (2 * k) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod]; norm_num
    have h2k1 : 2 ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, h4]
    exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, h2k1])
  have h1le : 1 ≤ (2 ^ a + 1).factorization 3 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (Nat.succ_ne_zero _)).mp h3dvd
  have hnot27 : ¬ 27 ∣ 2 ^ a + 1 := by
    intro h27
    have hmod0 : (2 ^ a + 1) % 27 = 0 := Nat.mod_eq_zero_of_dvd h27
    rw [Nat.add_mod, two_pow_mod_27] at hmod0
    have hr_lt : a % 18 < 18 := Nat.mod_lt a (by norm_num)
    have hr_odd : a % 18 % 2 = 1 := by
      rcases hodd with ⟨m, hm⟩; omega
    set r := a % 18
    interval_cases r <;> first | (norm_num at hr_odd; done) | (norm_num at h9; done) | (norm_num at hmod0; done)
  have hle2 : (2 ^ a + 1).factorization 3 ≤ 2 := by
    by_contra hgt
    have h3le : 3 ≤ (2 ^ a + 1).factorization 3 := by omega
    have hpow : 3 ^ 3 ∣ 2 ^ a + 1 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h3le
    exact hnot27 (by simpa using hpow)
  exact ⟨hnot9, h1le, hle2⟩

private lemma even_v3_zero {a : ℕ} (heven : Even a) : (2 ^ a + 1).factorization 3 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rcases heven with ⟨k, rfl⟩
  have h2k : 2 ^ (k + k) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
  omega

/-- Odd-`a` branch with exact 2-adic/3-adic balance (`1 ≤ v₃(2^a+1) ≤ 2`, `¬ 9 ∣ a`), prime-factor inclusion, and excluded small divisors of `p + 1`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (V : Finset ℕ),
    BaseCond a V →
    Odd a →
    ¬ 9 ∣ a →
    1 ≤ (2 ^ a + 1).factorization 3 ∧ (2 ^ a + 1).factorization 3 ≤ 2 →
    (2 ^ a + 1).factorization 3 + ∑ p ∈ V, (p + 1).factorization 3 = 6 →
    a ≤ M

/-- Even-`a` (`1048576 ∣ a`) branch with `v₃(2^a+1) = 0`, `∑ v₃(p+1) = 6`, exact 2-adic balance, prime-factor inclusion, excluded small divisors, and the `q ∈ V` witness. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (V : Finset ℕ),
    BaseCond a V →
    1048576 ∣ a →
    (2 ^ a + 1).factorization 3 = 0 →
    ∑ p ∈ V, (p + 1).factorization 3 = 6 →
    (∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → r % 4194304 = 1) →
    (∃ q ∈ V, q.Prime ∧ 595591169 ≤ q ∧ q % 4194304 = 1 ∧ q % 3 = 2 ∧ q ∣ 2 ^ a + 1 ∧
      ∀ p ∈ V ∪ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ), ¬ q ∣ p + 1) →
    a ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  intro a V ha hD hpar hV h1143 heq _ h773 hr hev1 hev2 h23
  have hv2 : ∑ p ∈ V, (p + 1).factorization 2 = a - 19 := v2_balance ha hV heq
  have hv3 : (2 ^ a + 1).factorization 3 + ∑ p ∈ V, (p + 1).factorization 3 = 6 := v3_balance hV heq
  have hexcl : ∀ p ∈ V, ∀ l ∈ ExclDiv, ¬ l ∣ p + 1 := exclDiv_not_dvd_succ hV heq
  have hpf : ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2 ^ a + 1 → p ∈ V := by
    intro p hp hp3 hpdvd
    have hp2 : p ≠ 2 := fun h => two_pow_add_one_odd (by omega) (h ▸ hpdvd)
    have hp773 : p ≠ 773 := fun h => h773 (h ▸ hpdvd)
    have hlhs : p ∣ (2 ^ a + 1) * 2 ^ 20 * (∏ q ∈ V, (q + 1)) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpdvd _) _
    rw [heq] at hlhs
    exact prime_dvd_rhs_mem_V hV hp hp2 hp3 hp773 hlhs
  have hbase : BaseCond a V := ⟨ha, hD, hV, h1143, heq, hexcl, h773, hr, h23, hv2, hpf⟩
  rcases hpar with hodd | hdvd20
  · have h9 : a % 18 ≠ 9 := by
      have h9mem : (9 : ℕ) ∈ ForbD := Finset.mem_union_right _ (by simp)
      simpa using hD 9 h9mem
    obtain ⟨hnot9, hv3_1, hv3_2⟩ := odd_v3_bounds hodd h9
    exact le_trans (hM₁ a V hbase hodd hnot9 ⟨hv3_1, hv3_2⟩ hv3) (le_max_left M₁ M₂)
  · have heven : Even a := by
      rcases hdvd20 with ⟨k, rfl⟩
      exact ⟨524288 * k, by ring⟩
    have hv3_0 : (2 ^ a + 1).factorization 3 = 0 := even_v3_zero heven
    have hv3_sum : ∑ p ∈ V, (p + 1).factorization 3 = 6 := by omega
    exact le_trans (hM₂ a V hbase hdvd20 hv3_0 hv3_sum (hev1 heven) (hev2 heven)) (le_max_right M₁ M₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1
