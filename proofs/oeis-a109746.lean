import OMAStatements.S_oeis_a109746

namespace OMA.S_oeis_a109746

open ArithmeticFunction

lemma keyA (n : ℕ) (hn : n ≠ 0) (m : ZMod n) (k : ℕ) (hk : ∀ p, n.factorization p ≤ k) :
    m ^ (k + carmichael n) = m ^ k := by
  have : NeZero n := ⟨hn⟩
  set x : ℕ := m.val
  have hm : m = ((x : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hm, ← Int.cast_pow, ← Int.cast_pow, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub,
    show (x : ℤ) ^ (k + carmichael n) - (x : ℤ) ^ k
      = (x : ℤ) ^ k * ((x : ℤ) ^ carmichael n - 1) by ring,
    Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hpj
  have hj : j ≤ k := ((hp.pow_dvd_iff_le_factorization hn).mp hpj).trans (hk p)
  rw [← Int.natCast_dvd]
  push_cast
  by_cases hpx : p ∣ x
  · apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpx) j).trans (pow_dvd_pow _ hj)
  · apply dvd_mul_of_dvd_right
    have hcop : Nat.Coprime x (p ^ j) :=
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx)).pow_right j
    set u : (ZMod (p ^ j))ˣ := ZMod.unitOfCoprime x hcop
    have hu : u ^ carmichael n = 1 := by
      obtain ⟨c, hc⟩ := carmichael_dvd hpj
      rw [hc, pow_mul, pow_carmichael, one_pow]
    have h1 : ((x : ZMod (p ^ j))) ^ carmichael n = 1 := by
      have := congrArg Units.val hu
      rwa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at this
    have h2 : (((x : ℤ) ^ carmichael n - 1 : ℤ) : ZMod (p ^ j)) = 0 := by
      push_cast
      rw [h1, sub_self]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
    exact_mod_cast this

lemma keyB1 (n : ℕ) (j d : ℕ) (h : ∀ m : ZMod n, m ^ j = m ^ (j + d + 1)) :
    ∀ p, n.factorization p ≤ j := by
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  have hpa : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have h1 := h ((p : ℤ) : ZMod n)
  rw [← Int.cast_pow, ← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub,
    show (p : ℤ) ^ (j + d + 1) - (p : ℤ) ^ j = (p : ℤ) ^ j * ((p : ℤ) ^ (d + 1) - 1) by ring]
    at h1
  have h2 : ((p ^ n.factorization p : ℕ) : ℤ) ∣ (p : ℤ) ^ j * ((p : ℤ) ^ (d + 1) - 1) :=
    (Int.natCast_dvd_natCast.mpr hpa).trans h1
  have hcop : IsCoprime ((p : ℤ) ^ n.factorization p) ((p : ℤ) ^ (d + 1) - 1) := by
    apply IsCoprime.pow_left
    exact ⟨(p : ℤ) ^ d, -1, by ring⟩
  push_cast at h2
  have h3 := hcop.dvd_of_dvd_mul_right h2
  have h4 : p ^ n.factorization p ∣ p ^ j := by exact_mod_cast h3
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h4

lemma keyB2 (n : ℕ) (hn : n ≠ 0) (j d : ℕ) (h : ∀ m : ZMod n, m ^ j = m ^ (j + d)) :
    carmichael n ∣ d := by
  rw [carmichael_eq_exponent hn]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  have h1 : u ^ j = u ^ (j + d) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact h _
  rw [pow_add] at h1
  exact (mul_left_cancel (a := u ^ j) (h1.symm.trans (mul_one _).symm))

lemma fact_le_A051903 (n p : ℕ) : n.factorization p ≤ A051903 n := by
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.le_sup (f := n.factorization) hp
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [hp]
    exact Nat.zero_le _

lemma one_le_A051903 (n : ℕ) (hn : 2 ≤ n) : 1 ≤ A051903 n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  exact (hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)).trans_le
    (fact_le_A051903 n _)

theorem general (n : ℕ) (hn : 2 ≤ n) : a n = A002322 n + A051903 n - 1 := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  unfold A002322
  set L := carmichael n with hL
  set e := A051903 n with he
  have hfe : ∀ p, n.factorization p ≤ e := fact_le_A051903 n
  have he1 : 1 ≤ e := one_le_A051903 n hn
  have hL1 : 1 ≤ L :=
    Nat.pos_of_dvd_of_pos (carmichael_dvd_totient n) (Nat.totient_pos.mpr (by omega))
  set g : ℕ → ZMod n → ZMod n := fun k m => m ^ (k + 1) with hg
  have hA : ∀ k, e ≤ k → ∀ m : ZMod n, m ^ (k + L) = m ^ k :=
    fun k hk m => keyA n hn0 m k (fun p => (hfe p).trans hk)
  have hB : ∀ i j, i < j → g i = g j → e ≤ i + 1 ∧ L ∣ j - i := by
    intro i j hij hg'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h : ∀ m : ZMod n, m ^ (i + 1) = m ^ (i + 1 + d + 1) := by
      intro m
      have := congrFun hg' m
      simp only [g] at this
      rw [this]
      ring_nf
    refine ⟨Finset.sup_le (fun p _ => keyB1 n (i + 1) d h p), ?_⟩
    have h' : ∀ m : ZMod n, m ^ (i + 1) = m ^ (i + 1 + (d + 1)) := by
      intro m; rw [h m]; ring_nf
    have := keyB2 n hn0 (i + 1) (d + 1) h'
    rwa [show i + d + 1 - i = d + 1 by omega]
  have hrange : Set.range g = ↑((Finset.range (L + e - 1)).image g) := by
    ext f
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨k, rfl⟩
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < L + e - 1
        · exact ⟨k, hk, rfl⟩
        · obtain ⟨k', hk', hk'e⟩ := ih (k - L) (by omega)
          refine ⟨k', hk', hk'e.trans ?_⟩
          funext m
          simp only [g]
          rw [show k + 1 = k - L + 1 + L by omega, hA (k - L + 1) (by omega) m]
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
  unfold a
  change (Set.range g).ncard = _
  rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2⟩ := hB i j h hij
    have := Nat.le_of_dvd (by omega) h2
    omega
  · obtain ⟨h1, h2⟩ := hB j i h hij.symm
    have := Nat.le_of_dvd (by omega) h2
    omega

lemma A051903_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : A051903 (p ^ k) = k := by
  unfold A051903
  rw [Nat.primeFactors_prime_pow hk hp, Finset.sup_singleton, Nat.factorization_pow,
    Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]

lemma A051903_squarefree (n : ℕ) (hn : 2 ≤ n) (hsq : Squarefree n) : A051903 n = 1 :=
  le_antisymm (Finset.sup_le fun p _ => hsq.natFactorization_le_one p) (one_le_A051903 n hn)

lemma carmichael_prime (p : ℕ) (hp : p.Prime) : carmichael p = p - 1 := by
  by_cases h2 : p = 2
  · subst h2
    have := carmichael_two_pow_of_le_two (n := 1) (by norm_num)
    simpa using this
  · have := carmichael_pow_of_prime_ne_two 1 hp h2
    rw [pow_one, Nat.totient_prime hp] at this
    exact this

theorem solution_main :
    (∀ p : ℕ, p.Prime → a p = p - 1) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → a (2 * p) = p - 1) ∧
    (∀ n : ℕ, 2 ≤ n → Squarefree n → a n = n.primeFactors.lcm (fun p => p - 1)) ∧
    (∀ p : ℕ, p.Prime → a (p ^ 2) = p ^ 2 - p + 1) ∧
    (∀ k : ℕ, 2 < k → a (2 ^ k) = 2 ^ (k - 2) + k - 1) ∧
    (∀ n : ℕ, 2 ≤ n → a n = A002322 n + A051903 n - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, general⟩
  · intro p hp
    have h := general p hp.two_le
    have he : A051903 p = 1 := by simpa using A051903_prime_pow p 1 hp one_ne_zero
    rw [h, he, A002322, carmichael_prime p hp]
    omega
  · intro p hp hp2
    have h2p : 2 ≤ 2 * p := by have := hp.two_le; omega
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have hsq : Squarefree (2 * p) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hp.squarefree⟩
    rw [general _ h2p, A051903_squarefree _ h2p hsq, A002322, carmichael_mul hcop,
      carmichael_prime 2 Nat.prime_two, carmichael_prime p hp]
    simp
  · intro n hn hsq
    have hn0 : n ≠ 0 := by omega
    have : NeZero n := ⟨hn0⟩
    rw [general n hn, A051903_squarefree n hn hsq, A002322, carmichael_factorization n,
      Nat.add_sub_cancel]
    apply Finset.lcm_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 : n.factorization p = 1 :=
      le_antisymm (hsq.natFactorization_le_one p)
        (hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp))
    rw [h1, pow_one, carmichael_prime p hp']
  · intro p hp
    have h2 : 2 ≤ p ^ 2 := by
      have := hp.two_le
      nlinarith
    rw [general _ h2, A051903_prime_pow p 2 hp two_ne_zero, A002322]
    by_cases hp2 : p = 2
    · subst hp2
      rw [carmichael_two_pow_of_le_two le_rfl]; norm_num
    · rw [carmichael_pow_of_prime_ne_two 2 hp hp2, Nat.totient_prime_pow hp two_pos]
      have := hp.two_le
      have h3 : p ^ (2 - 1) * (p - 1) = p ^ 2 - p := by
        rw [Nat.mul_sub_one, pow_one, sq]
      rw [h3]
      have : p ≤ p ^ 2 := by nlinarith
      omega
  · intro k hk
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [general _ h2, A051903_prime_pow 2 k Nat.prime_two (by omega), A002322,
      carmichael_two_pow_of_ne_two (by omega)]

end OMA.S_oeis_a109746

theorem OMA.solution : type_of% @OMA.S_oeis_a109746.main := OMA.S_oeis_a109746.solution_main
