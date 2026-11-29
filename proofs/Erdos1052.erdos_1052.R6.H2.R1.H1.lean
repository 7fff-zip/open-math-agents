import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H1 := by
  intro n hn h3dvd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := unitary_prod_eq hn
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩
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
    have hpf_eq : n.primeFactors = {3} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h3mem) (by simpa using hcard_le)).symm
    have hnself : 3 ^ n.factorization 3 = n := by
      have : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        Nat.prod_factorization_pow_eq_self hn0
      rwa [hpf_eq, Finset.prod_singleton] at this
    rw [hpf_eq, Finset.prod_singleton, hnself] at hprod
    omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn0 h2dvd
  have hb1 : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3dvd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩⟩
  have hval3 : n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 := by
    have hfac := congrArg (fun m => m.factorization 3) hprod
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem,
      ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ h3mem,
      Nat.factorization_mul (by positivity) (mul_ne_zero (by positivity)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity)),
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply, Nat.factorization_prod (fun _ _ => by positivity),
      Finsupp.finsetSum_apply] at hfac
    have h2_3 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h3b_3 : (1 + 3 ^ n.factorization 3).factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h3p : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
      omega
    rw [h2_3, zero_add, h3b_3, zero_add, ← ha_eq] at hfac
    exact hfac.symm
  refine ⟨ha1, hb1, hval3, ?_⟩
  let S := ((n.primeFactors.erase 2).erase 3).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  calc S.card = ∑ _p ∈ S, 1 := by simp
    _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp3, heOdd⟩ := Finset.mem_filter.mp hp
        have hpow3 : p ^ n.factorization p % 3 = 2 := by
          obtain ⟨k, hk⟩ := heOdd
          rw [hk]; clear hk
          induction k with
          | zero => simpa using hp3
          | succ k ih =>
            have hstep : p ^ (2 * (k + 1) + 1) = p ^ (2 * k + 1) * (p * p) := by ring
            rw [hstep, Nat.mul_mod, ih, Nat.mul_mod p p 3, hp3]
        have h3d : 3 ∣ 1 + p ^ n.factorization p := by omega
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3d
    _ ≤ ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ n.factorization 3 := by omega
