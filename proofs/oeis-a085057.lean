import OMAStatements.S_oeis_a085057
import Mathlib

theorem OMA.prodIcc (n : ℕ) : ∏ i ∈ Finset.Icc 1 n, i = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    ring

theorem OMA.prodIoc (n : ℕ) : ∏ i ∈ Finset.Ioc 0 n, i = n.factorial := by
  have h : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [h]
  exact OMA.prodIcc n

/-- Every integer value of the quotient is at least the squarefree part of (2n)!. -/
theorem OMA.lower (n m : ℕ) (hm : OMA.S_oeis_a085057.IsValue n m) :
    OMA.S_oeis_a085057.sqfreePart (2 * n).factorial ≤ m := by
  obtain ⟨A, hA, -, hprod⟩ := hm
  have hF : (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) * ∏ i ∈ A, i = (2 * n).factorial := by
    rw [Finset.prod_sdiff hA, OMA.prodIcc]
  have hPBpos : 0 < ∏ i ∈ Finset.Icc 1 (2 * n) \ A, i := by
    apply Finset.prod_pos
    intro i hi
    exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1
  generalize (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) = PB at *
  generalize (∏ i ∈ A, i) = PA at *
  have hmF : m * PB ^ 2 = (2 * n).factorial := by
    rw [← hF, ← hprod]
    ring
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hmF
    exact (Nat.factorial_ne_zero _) hmF.symm
  have hfac : ∀ p, (2 * n).factorial.factorization p
      = m.factorization p + 2 * PB.factorization p := by
    intro p
    rw [← hmF, Nat.factorization_mul hm0 (pow_ne_zero _ (ne_of_gt hPBpos)),
      Nat.factorization_pow]
    simp
  have hdvd : OMA.S_oeis_a085057.sqfreePart (2 * n).factorial ∣ m := by
    unfold OMA.S_oeis_a085057.sqfreePart
    have h1 : ∏ p ∈ (2 * n).factorial.primeFactors,
          p ^ ((2 * n).factorial.factorization p % 2)
        = ∏ p ∈ (2 * n).factorial.primeFactors.filter
            (fun p => (2 * n).factorial.factorization p % 2 = 1), p := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      rcases Nat.mod_two_eq_zero_or_one ((2 * n).factorial.factorization p) with h | h <;>
        simp [h]
    rw [h1]
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      have h2 := (Finset.mem_filter.mp hp).2
      apply Nat.dvd_of_factorization_pos
      have := hfac p
      omega
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

/-- The prime p raised to half of its exponent in the central binomial coefficient. -/
def OMA.qq (n p : ℕ) : ℕ := p ^ (((2 * n).choose n).factorization p / 2)

/-- The element of the lower half that is moved up. -/
def OMA.yy (n p : ℕ) : ℕ := OMA.qq n p * 2 ^ Nat.log 2 (2 * n / (OMA.qq n p) ^ 2)

/-- The element of the upper half that is moved down. -/
def OMA.xx (n p : ℕ) : ℕ := OMA.qq n p * OMA.yy n p

/-- The primes whose square divides the central binomial coefficient. -/
def OMA.PP (n : ℕ) : Finset ℕ :=
  (2 * n).factorial.primeFactors.filter
    (fun p => 0 < ((2 * n).choose n).factorization p / 2)

theorem OMA.PP_prime {n p : ℕ} (hp : p ∈ OMA.PP n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem OMA.qq_bounds {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ OMA.PP n) :
    2 ≤ OMA.qq n p ∧ (OMA.qq n p) ^ 2 ≤ 2 * n ∧ p ∣ OMA.qq n p := by
  have hpp := OMA.PP_prime hp
  have hf : 0 < ((2 * n).choose n).factorization p / 2 := (Finset.mem_filter.mp hp).2
  unfold OMA.qq
  refine ⟨?_, ?_, ?_⟩
  · calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (((2 * n).choose n).factorization p / 2) := Nat.pow_le_pow_right hpp.pos hf
  · rw [← pow_mul]
    calc p ^ (((2 * n).choose n).factorization p / 2 * 2)
        ≤ p ^ (((2 * n).choose n).factorization p) :=
          Nat.pow_le_pow_right hpp.pos (Nat.div_mul_le_self _ _)
      _ ≤ 2 * n := Nat.pow_factorization_choose_le (by omega)
  · exact dvd_pow_self p (by omega)

theorem OMA.xy_bounds {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ OMA.PP n) :
    n < OMA.xx n p ∧ OMA.xx n p ≤ 2 * n ∧ 1 ≤ OMA.yy n p ∧ OMA.yy n p ≤ n := by
  obtain ⟨hq2, hqq, -⟩ := OMA.qq_bounds hn hp
  have hqpos : 0 < (OMA.qq n p) ^ 2 := by positivity
  have hne : 2 * n / (OMA.qq n p) ^ 2 ≠ 0 := by
    have : 1 ≤ 2 * n / (OMA.qq n p) ^ 2 := (Nat.le_div_iff_mul_le hqpos).mpr (by omega)
    omega
  have h1 : 2 ^ Nat.log 2 (2 * n / (OMA.qq n p) ^ 2) ≤ 2 * n / (OMA.qq n p) ^ 2 :=
    Nat.pow_log_le_self 2 hne
  have h1b : 2 ^ Nat.log 2 (2 * n / (OMA.qq n p) ^ 2) * (OMA.qq n p) ^ 2 ≤ 2 * n :=
    (Nat.le_div_iff_mul_le hqpos).mp h1
  have h2 : 2 * n / (OMA.qq n p) ^ 2 < 2 ^ (Nat.log 2 (2 * n / (OMA.qq n p) ^ 2)).succ :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2b : 2 * n < 2 ^ (Nat.log 2 (2 * n / (OMA.qq n p) ^ 2)).succ * (OMA.qq n p) ^ 2 :=
    (Nat.div_lt_iff_lt_mul hqpos).mp h2
  have hxx : OMA.xx n p = 2 ^ Nat.log 2 (2 * n / (OMA.qq n p) ^ 2) * (OMA.qq n p) ^ 2 := by
    unfold OMA.xx OMA.yy
    ring
  have hpos2 : 0 < 2 ^ Nat.log 2 (2 * n / (OMA.qq n p) ^ 2) := by positivity
  have hy1 : 1 ≤ OMA.yy n p := by
    unfold OMA.yy
    exact Nat.mul_pos (by omega) hpos2
  have hxy : OMA.xx n p = OMA.qq n p * OMA.yy n p := rfl
  have h3 : 2 ^ (Nat.log 2 (2 * n / (OMA.qq n p) ^ 2)).succ * (OMA.qq n p) ^ 2
      = 2 * OMA.xx n p := by
    rw [hxx, pow_succ]
    ring
  rw [h3] at h2b
  rw [← hxx] at h1b
  have h4 : 2 * OMA.yy n p ≤ OMA.qq n p * OMA.yy n p := Nat.mul_le_mul_right _ hq2
  rw [← hxy] at h4
  refine ⟨by omega, h1b, hy1, by omega⟩

theorem OMA.dvd_yy {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ OMA.PP n) : p ∣ OMA.yy n p :=
  Dvd.dvd.mul_right (OMA.qq_bounds hn hp).2.2 _

theorem OMA.dvd_xx {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ OMA.PP n) : p ∣ OMA.xx n p :=
  Dvd.dvd.mul_right (OMA.qq_bounds hn hp).2.2 _

theorem OMA.of_dvd_qq {n p r : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r ∣ OMA.qq n p) :
    r = p := by
  unfold OMA.qq at h
  exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)

theorem OMA.of_dvd_yy {n p r : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r ∣ OMA.yy n p) :
    r = p ∨ r = 2 := by
  unfold OMA.yy at h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact Or.inl (OMA.of_dvd_qq hr hp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))

theorem OMA.of_dvd_xx {n p r : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r ∣ OMA.xx n p) :
    r = p ∨ r = 2 := by
  unfold OMA.xx at h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact Or.inl (OMA.of_dvd_qq hr hp h)
  · exact OMA.of_dvd_yy hr hp h

theorem OMA.yy_inj {n : ℕ} (hn : 1 ≤ n) : Set.InjOn (OMA.yy n) (OMA.PP n) := by
  intro p hp0 p2 hp20 h
  have hp := Finset.mem_coe.mp hp0
  have hp2 := Finset.mem_coe.mp hp20
  have hpp := OMA.PP_prime hp
  have hpp2 := OMA.PP_prime hp2
  have d1 : p ∣ OMA.yy n p2 := by
    rw [← h]
    exact OMA.dvd_yy hn hp
  have d2 : p2 ∣ OMA.yy n p := by
    rw [h]
    exact OMA.dvd_yy hn hp2
  rcases OMA.of_dvd_yy hpp hpp2 d1 with h1 | h1
  · exact h1
  · rcases OMA.of_dvd_yy hpp2 hpp d2 with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

theorem OMA.xx_inj {n : ℕ} (hn : 1 ≤ n) : Set.InjOn (OMA.xx n) (OMA.PP n) := by
  intro p hp0 p2 hp20 h
  have hp := Finset.mem_coe.mp hp0
  have hp2 := Finset.mem_coe.mp hp20
  have hpp := OMA.PP_prime hp
  have hpp2 := OMA.PP_prime hp2
  have d1 : p ∣ OMA.xx n p2 := by
    rw [← h]
    exact OMA.dvd_xx hn hp
  have d2 : p2 ∣ OMA.xx n p := by
    rw [h]
    exact OMA.dvd_xx hn hp2
  rcases OMA.of_dvd_xx hpp hpp2 d1 with h1 | h1
  · exact h1
  · rcases OMA.of_dvd_xx hpp2 hpp d2 with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

/-- The central binomial coefficient is the squarefree part of (2n)! times a square. -/
theorem OMA.key (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a085057.sqfreePart (2 * n).factorial * (∏ p ∈ OMA.PP n, OMA.qq n p) ^ 2
      = (2 * n).choose n := by
  have hc0 : (2 * n).choose n ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
  have hF0 : (2 * n).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hn0 : n.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hcF : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at this
  have hpar : ∀ p, (2 * n).factorial.factorization p % 2
      = ((2 * n).choose n).factorization p % 2 := by
    intro p
    rw [← hcF, Nat.factorization_mul (mul_ne_zero hc0 hn0) hn0, Nat.factorization_mul hc0 hn0]
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  have hsub : ((2 * n).choose n).factorization.support ⊆ (2 * n).factorial.primeFactors := by
    rw [Nat.support_factorization]
    exact Nat.primeFactors_mono (Dvd.intro (n.factorial * n.factorial) (by rw [← hcF]; ring)) hF0
  have hcprod : (2 * n).choose n
      = ∏ p ∈ (2 * n).factorial.primeFactors, p ^ ((2 * n).choose n).factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hc0]
    exact Finsupp.prod_of_support_subset _ hsub _ (fun i _ => pow_zero i)
  have ht : ∏ p ∈ OMA.PP n, OMA.qq n p
      = ∏ p ∈ (2 * n).factorial.primeFactors, OMA.qq n p := by
    unfold OMA.PP
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs with h
    · rfl
    · unfold OMA.qq
      have h0 : ((2 * n).choose n).factorization p / 2 = 0 := by omega
      rw [h0, pow_zero]
  unfold OMA.S_oeis_a085057.sqfreePart
  rw [ht, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_rhs => rw [hcprod]
  apply Finset.prod_congr rfl
  intro p _
  unfold OMA.qq
  rw [hpar p, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- The squarefree part of (2n)! is attained. -/
theorem OMA.mem (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a085057.IsValue n (OMA.S_oeis_a085057.sqfreePart (2 * n).factorial) := by
  classical
  obtain ⟨X, hXdef⟩ : ∃ X : Finset ℕ, X = (OMA.PP n).image (OMA.xx n) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : Finset ℕ, Y = (OMA.PP n).image (OMA.yy n) := ⟨_, rfl⟩
  have hX : ∀ i ∈ X, n < i ∧ i ≤ 2 * n := by
    intro i hi
    rw [hXdef] at hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have := OMA.xy_bounds hn hp
    exact ⟨this.1, this.2.1⟩
  have hY : ∀ i ∈ Y, 1 ≤ i ∧ i ≤ n := by
    intro i hi
    rw [hYdef] at hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have := OMA.xy_bounds hn hp
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hXsub : X ⊆ Finset.Ioc n (2 * n) := fun i hi => Finset.mem_Ioc.mpr (hX i hi)
  have hYsub : Y ⊆ Finset.Icc 1 n := fun i hi => Finset.mem_Icc.mpr (hY i hi)
  have hcardX : X.card = (OMA.PP n).card := by
    rw [hXdef]
    exact Finset.card_image_of_injOn (OMA.xx_inj hn)
  have hcardY : Y.card = (OMA.PP n).card := by
    rw [hYdef]
    exact Finset.card_image_of_injOn (OMA.yy_inj hn)
  have hd2 : Disjoint (Finset.Ioc n (2 * n) \ X) Y := by
    rw [Finset.disjoint_left]
    intro i hi hiY
    have h1 := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hi).1
    have h2 := hY i hiY
    omega
  have hd1 : Disjoint (Finset.Icc 1 n \ Y) X := by
    rw [Finset.disjoint_left]
    intro i hi hiX
    have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1
    have h2 := hX i hiX
    omega
  refine ⟨(Finset.Ioc n (2 * n) \ X) ∪ Y, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · have := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp h).1
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · have := hY i h
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  · rw [Finset.card_union_of_disjoint hd2, Finset.card_sdiff_of_subset hXsub, Nat.card_Ioc,
      hcardX, hcardY]
    have : (OMA.PP n).card ≤ 2 * n - n := by
      rw [← hcardX, ← Nat.card_Ioc]
      exact Finset.card_le_card hXsub
    omega
  · have hcompl : Finset.Icc 1 (2 * n) \ ((Finset.Ioc n (2 * n) \ X) ∪ Y)
        = (Finset.Icc 1 n \ Y) ∪ X := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      have h1 := hX i
      have h2 := hY i
      constructor
      · rintro ⟨⟨hi1, hi2⟩, hnot⟩
        by_cases hiX : i ∈ X
        · exact Or.inr hiX
        · have hiY : i ∉ Y := fun h => hnot (Or.inr h)
          refine Or.inl ⟨⟨hi1, ?_⟩, hiY⟩
          by_contra hlt
          exact hnot (Or.inl ⟨⟨by omega, hi2⟩, hiX⟩)
      · rintro (⟨⟨hi1, hi2⟩, hiY⟩ | hiX)
        · refine ⟨⟨hi1, by omega⟩, ?_⟩
          rintro (⟨⟨hi3, _⟩, _⟩ | hiY2)
          · omega
          · exact hiY hiY2
        · have h3 := h1 hiX
          refine ⟨⟨by omega, h3.2⟩, ?_⟩
          rintro (⟨_, hnX⟩ | hiY2)
          · exact hnX hiX
          · have := h2 hiY2
            omega
    rw [hcompl, Finset.prod_union hd1, Finset.prod_union hd2]
    have eL : (∏ i ∈ Finset.Icc 1 n \ Y, i) * ∏ i ∈ Y, i = n.factorial := by
      rw [Finset.prod_sdiff hYsub, OMA.prodIcc]
    have eU : (∏ i ∈ Finset.Ioc n (2 * n) \ X, i) * ∏ i ∈ X, i
        = ∏ i ∈ Finset.Ioc n (2 * n), i := Finset.prod_sdiff hXsub
    have eUF : n.factorial * ∏ i ∈ Finset.Ioc n (2 * n), i = (2 * n).factorial := by
      rw [← OMA.prodIoc n, ← OMA.prodIoc (2 * n)]
      exact Finset.prod_Ioc_consecutive (fun i => i) (Nat.zero_le n) (by omega)
    have eX : ∏ i ∈ X, i = ∏ p ∈ OMA.PP n, OMA.xx n p := by
      rw [hXdef]
      exact Finset.prod_image (OMA.xx_inj hn)
    have eY : ∏ i ∈ Y, i = ∏ p ∈ OMA.PP n, OMA.yy n p := by
      rw [hYdef]
      exact Finset.prod_image (OMA.yy_inj hn)
    have eXY : ∏ i ∈ X, i = (∏ p ∈ OMA.PP n, OMA.qq n p) * ∏ i ∈ Y, i := by
      rw [eX, eY, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p _ => rfl)
    have hcF : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rwa [show 2 * n - n = n by omega] at this
    have hkey := OMA.key n hn
    have htpos : 0 < ∏ p ∈ OMA.PP n, OMA.qq n p := by
      apply Finset.prod_pos
      intro p hp
      have := (OMA.qq_bounds hn hp).1
      omega
    have hYpos : 0 < ∏ i ∈ Y, i := Finset.prod_pos (fun i hi => (hY i hi).1)
    have hfpos : 0 < n.factorial := Nat.factorial_pos n
    generalize (∏ i ∈ Finset.Icc 1 n \ Y, i) = L1 at *
    generalize (∏ i ∈ Finset.Ioc n (2 * n) \ X, i) = U1 at *
    generalize (∏ i ∈ X, i) = PX at *
    generalize (∏ i ∈ Y, i) = PY at *
    generalize (∏ p ∈ OMA.PP n, OMA.qq n p) = t at *
    generalize (∏ i ∈ Finset.Ioc n (2 * n), i) = U at *
    generalize OMA.S_oeis_a085057.sqfreePart (2 * n).factorial = s at *
    generalize (2 * n).choose n = c at *
    generalize (2 * n).factorial = F at *
    generalize n.factorial = f at *
    subst eXY
    have h1 : U1 * (t * PY * f) = s * t * L1 * (t * PY * f) := by
      calc U1 * (t * PY * f) = f * (U1 * (t * PY)) := by ring
        _ = F := by rw [eU, eUF]
        _ = c * f * f := hcF.symm
        _ = s * t ^ 2 * (L1 * PY) * f := by rw [hkey, eL]
        _ = s * t * L1 * (t * PY * f) := by ring
    have hpos : 0 < t * PY * f := Nat.mul_pos (Nat.mul_pos htpos hYpos) hfpos
    have h2 : U1 = s * t * L1 := Nat.eq_of_mul_eq_mul_right hpos h1
    rw [h2]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a085057.main := by
  intro n hn
  exact ⟨OMA.mem n hn, fun m hm => OMA.lower n m hm⟩
