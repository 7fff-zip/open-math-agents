import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2

-- Large powers of 2 and 3 cannot simultaneously divide a unitary perfect number.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    min (padicValNat 2 n) (n.factorization 3) ≤ B

-- At fixed 3-adic valuation, bound the primes outside the parent's mod-3 count.
def H2 : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    n.factorization 3 = b →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ C

-- Fixed-support-size finiteness, following the proof in Erdos1052 reduction R1.
-- Membership in the set of all unitary divisors of n (n itself included).
lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
lemma finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

lemma finite_bounded_support (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}.Finite := by
  refine ((Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  rintro n ⟨hn, hk⟩
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H3 := by
  classical
  rintro ⟨B, hB⟩ hb
  choose C hC using hb
  refine ((finite_bounded_support (B + 2)).union
    ((Set.finite_Iic B).biUnion fun b _ => finite_bounded_support (b + C b + 2))).subset ?_
  rintro n ⟨hn, hd, ha_pos, _, _, hcharged, _, hweight, _⟩
  have h2mem : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def n Nat.prime_two] at this
    omega
  have h3mem : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.2.ne'⟩⟩
  have e2 := Finset.card_erase_add_one h2mem
  rcases min_le_iff.mp (hB n hn hd) with ha | h3
  · exact Or.inl ⟨hn, by omega⟩
  · refine Or.inr (Set.mem_biUnion (x := n.factorization 3) (Set.mem_Iic.mpr h3) ⟨hn, ?_⟩)
    have e3 := Finset.card_erase_add_one h3mem
    have hrest := hC (n.factorization 3) n hn hd rfl
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (n.primeFactors.erase 2).erase 3)
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    omega

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2
