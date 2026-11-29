import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

-- Credit: @Oceanswave
private lemma unitary_prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h1 : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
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
    have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    rw [hsplit, Finset.sum_insert hn_not, hn.1]
    omega
  rw [← h1]
  have hbij : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, p ^ n.factorization p := by
    have hcomm : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl fun _ _ => Nat.add_comm 1 _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hbij]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have hs' : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn0
    have hsplit : (∏ p ∈ s, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs', hself]
    have hdvd : ∏ p ∈ s, p ^ n.factorization p ∣ n := ⟨_, hsplit.symm⟩
    have hpos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs' hp)).pos _
    have hdiv : n / ∏ p ∈ s, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hsplit.symm)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpP := Nat.prime_of_mem_primeFactors (hs' hp)
    have hqP := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hpP hqP).mpr hpq).pow _ _
  · intro s1 hs1 s2 hs2 heq
    have hs1' := Finset.mem_powerset.mp hs1
    have hs2' := Finset.mem_powerset.mp hs2
    ext p
    constructor <;> intro hp
    · have hpP := Nat.prime_of_mem_primeFactors (hs1' hp)
      have hpe : 1 ≤ n.factorization p :=
        (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors (hs1' hp))
      have hpd : p ∣ ∏ q ∈ s1, q ^ n.factorization q :=
        (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp)
      rw [heq] at hpd
      obtain ⟨q, hqs2, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hpd
      have hqP := Nat.prime_of_mem_primeFactors (hs2' hqs2)
      have := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow hpq)
      rwa [this]
    · have hpP := Nat.prime_of_mem_primeFactors (hs2' hp)
      have hpe : 1 ≤ n.factorization p :=
        (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors (hs2' hp))
      have hpd : p ∣ ∏ q ∈ s2, q ^ n.factorization q :=
        (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp)
      rw [← heq] at hpd
      obtain ⟨q, hqs1, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hpd
      have hqP := Nat.prime_of_mem_primeFactors (hs1' hqs1)
      have := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow hpq)
      rwa [this]
  · intro d hd
    obtain ⟨hdv, hcop⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdv
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdn hn.2)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn0), ?_⟩
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    refine Finset.prod_congr rfl fun p hp => ?_
    congr 1
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpnd : ¬ p ∣ n / d := fun h => hpP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hnd0 : n / d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
    have hfac := congrArg (fun m => m.factorization p) hmul
    rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at hfac
    exact hfac.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H2 := by
  intro n hn h50 hge7
  have hn0 : n ≠ 0 := hn.2.ne'
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hprod := unitary_prod_eq hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn0
  have hrat : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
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
    rw [ha_eq]
    simpa only [Nat.cast_ofNat] using hrat_full
  have hge5 : 5 ≤ (n.primeFactors.erase 2).card := by
    by_contra hlt5
    have hle4 : (n.primeFactors.erase 2).card ≤ 4 := by omega
    have h2le : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) ≤ 9 / 8 := by
      have hpow : (8 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by
        have : (2 : ℕ) ^ 3 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hinv : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ (8 : ℚ)⁻¹ :=
        inv_anti₀ (by norm_num) hpow
      linarith
    have hple : ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
        (8 / 7 : ℚ) ^ (n.primeFactors.erase 2).card := by
      calc ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)
          ≤ ∏ _p ∈ n.primeFactors.erase 2, (8 / 7 : ℚ) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
            have h7 : (7 : ℚ) ≤ (p : ℚ) ^ n.factorization p := by exact_mod_cast hge7 p hp
            have hinv : ((p : ℚ) ^ n.factorization p)⁻¹ ≤ (7 : ℚ)⁻¹ :=
              inv_anti₀ (by norm_num) h7
            linarith
        _ = (8 / 7 : ℚ) ^ (n.primeFactors.erase 2).card := by rw [Finset.prod_const]
    have hpow4 : (8 / 7 : ℚ) ^ (n.primeFactors.erase 2).card ≤ (8 / 7 : ℚ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) hle4
    have hprod_pos : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2,
        ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
        (∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤
        (9 / 8 : ℚ) * (8 / 7 : ℚ) ^ 4 :=
      mul_le_mul h2le (hple.trans hpow4) hprod_pos (by norm_num)
    rw [hrat] at hmul
    norm_num at hmul
  have hle_a1 : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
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
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
          have hpOdd := hpP.odd_of_ne_two (Finset.ne_of_mem_erase hp)
          have h2p : 2 ∣ 1 + p ^ n.factorization p := by
            obtain ⟨k, hk⟩ := hpOdd.pow (n := n.factorization p); omega
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2p
      _ = padicValNat 2 n + 1 := by omega
  exact ⟨hrat, hge5, hle_a1⟩
