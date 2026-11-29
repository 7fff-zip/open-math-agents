import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

-- Credit: @Oceanswave
/-! 2-adic balance, repeated-prime cap, and reciprocal-sum cap (`Erdos1052.erdos_1052.R4.H2.R3.H1`). -/

private lemma unitary_prod_eq_r4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [← OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hn0]
  have hfilt : (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdn, _⟩, hcop⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn.2
      have hdle : d ≤ n := Nat.le_of_dvd hn.2 hdn
      rcases eq_or_lt_of_le hdle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hdpos, hlt⟩, hdn, hcop⟩
    · rintro (rfl | ⟨⟨_, hlt⟩, hdn, hcop⟩)
      · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hdn, hn0⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by simp [Erdos1052.properUnitaryDivisors]
  rw [hsplit, Finset.sum_insert hn_not, hn.1]
  omega

private lemma one_add_sum_le_prod_q {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    1 + ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 + f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hsum : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have ih' := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H1 := by
  intro n hn
  dsimp only
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := unitary_prod_eq_r4 hn
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have hne1 : n ≠ 1 := by
      rintro rfl; have h0 := hn.1; simp [Erdos1052.properUnitaryDivisors] at h0
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have h2card : ∀ q ∈ n.primeFactors, 2 ∣ 1 + q ^ n.factorization q := by
      intro q hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hq2 : q ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨k, hk⟩ := (hqP.odd_of_ne_two hq2).pow (n := n.factorization q)
      omega
    have h2fac := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at h2fac
    have hcard_le : n.primeFactors.card ≤ 1 := by
      calc n.primeFactors.card = ∑ _q ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 2 :=
            Finset.sum_le_sum fun q hq =>
              (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (h2card q hq)
        _ = 1 := h2fac
    have hpf_eq : n.primeFactors = {p} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩))
        (by simpa using hcard_le)).symm
    have hnself : p ^ n.factorization p = n := by
      have : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        Nat.prod_factorization_pow_eq_self hn0
      rwa [hpf_eq, Finset.prod_singleton] at this
    rw [hpf_eq, Finset.prod_singleton, hnself] at hprod
    omega
  have ha1 : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2dvd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hval2 : n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have hfac := congrArg (fun m => m.factorization 2) hprod
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem,
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_prod (fun _ _ => by positivity),
      Finsupp.finsetSum_apply] at hfac
    have hodd2a : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hodd2a, zero_add] at hfac
    omega
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have hRsub : R ⊆ n.primeFactors.erase 2 := fun p hp => by
    obtain ⟨hpM, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpM⟩
  have hcap : R.card ≤ n.factorization 2 + 1 := by
    calc R.card ≤ (n.primeFactors.erase 2).card := Finset.card_le_card hRsub
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
          have hpOdd := hpP.odd_of_ne_two (Finset.ne_of_mem_erase hp)
          have h2p : 2 ∣ 1 + p ^ n.factorization p := by
            obtain ⟨k, hk⟩ := hpOdd.pow (n := n.factorization p); omega
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2p
      _ = n.factorization 2 + 1 := hval2.symm
  have hrec : ∑ p ∈ R, ((p : ℚ) ^ n.factorization p)⁻¹ < 1 := by
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn0
    have hrat_full : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
      have hterm : ∀ p ∈ n.primeFactors,
          ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
            (((1 + p ^ n.factorization p : ℕ) : ℚ)) / (((p ^ n.factorization p : ℕ) : ℚ)) := by
        intro p hp
        have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
        push_cast; field_simp [hp0]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
      have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = (2 * n : ℚ) := by
        exact_mod_cast hprod
      have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
        exact_mod_cast hself
      rw [hnum, hden]
      have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp [hnQ]
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem] at hrat_full
    have h2pos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
    have hprod_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors.erase 2,
        ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) :=
      Finset.prod_pos fun _ _ => by positivity
    have hprod_lt : ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 := by
      have hrat' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
          ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
        simpa only [Nat.cast_ofNat] using hrat_full
      nlinarith
    have hbern := one_add_sum_le_prod_q (n.primeFactors.erase 2)
      (fun p => ((p : ℚ) ^ n.factorization p)⁻¹) (fun _ _ => by positivity)
    have hsum_le : ∑ p ∈ R, ((p : ℚ) ^ n.factorization p)⁻¹ ≤
        ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => by positivity
    linarith
  exact ⟨ha1, hval2, hcap, hrec⟩
