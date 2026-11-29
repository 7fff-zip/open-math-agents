import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1

/-!
# Pure and mixed successors of the distinguished prime

An exponent-one supplier can have successor equal to the distinguished
prime times a power of two, or have an additional odd cofactor. These
families have different constraints under the unitary divisor identity. Below
the cutoff 5252 times the distinguished prime, a mixed supplier must consume
one of three exponent-one core primes. Each such prime can be consumed once.
-/



namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierCofactor

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The contributions from any chosen suppliers must fit simultaneously in the odd budget. -/
theorem cofactor_product_dvd {n r : ℕ} {P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hP : P ⊆ n.primeFactors)
    (hr : Odd r) (m : ℕ → ℕ) (hm : ∀ p ∈ P, Odd (m p))
    (hterm : ∀ p ∈ P, r * m p ∣ p ^ n.factorization p + 1) :
    r ^ P.card * (∏ p ∈ P, m p) ∣ n := by
  have hdiv : (∏ p ∈ P, r * m p) ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      by simpa only [add_comm] using hterm p hp).trans
      (Finset.prod_dvd_prod_of_subset P n.primeFactors _ hP)
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hdiv
  have ho : Odd (r ^ P.card * (∏ p ∈ P, m p)) := (hr.pow).mul
    (Finset.prod_induction m Odd (fun _ _ ha hb => ha.mul hb) odd_one hm)
  exact (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hdiv

/-- An exponent-one prime can occur in the cofactor of at most one chosen supplier. -/
theorem simple_cofactor_unique {n r q p p' : ℕ} {P : Finset ℕ} {m : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hP : P ⊆ n.primeFactors)
    (hr : Odd r) (hm : ∀ u ∈ P, Odd (m u))
    (hterm : ∀ u ∈ P, r * m u ∣ u ^ n.factorization u + 1)
    (hq : q.Prime) (he : n.factorization q = 1)
    (hp : p ∈ P) (hp' : p' ∈ P) (hqp : q ∣ m p) (hqp' : q ∣ m p') :
    p = p' := by
  by_contra hne
  have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hp
    · exact hp'
  have hpair : q ^ 2 ∣ (∏ u ∈ ({p, p'} : Finset ℕ), m u) := by
    rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton, pow_two]
    exact Nat.mul_dvd_mul hqp hqp'
  have hqn := hpair.trans ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
    ((dvd_mul_left _ _).trans (cofactor_product_dvd hn hP hr m hm hterm)))
  have hle := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp hqn
  omega


theorem one_simple_supplier {n q p c : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq2 : q ≠ 2)
    (he : n.factorization q = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hep : n.factorization p = 1) (hqp : q ∣ p + 1)
    (hc : c.Prime) (hcn : c ∣ n) (hec : n.factorization c = 1) (hqc : q ∣ c + 1) :
    p = c := by
  let P : Finset ℕ := {p, c}
  have hP : P ⊆ n.primeFactors := by
    intro u hu
    rcases (show u = p ∨ u = c by simpa [P] using hu) with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hc, hcn, hn.2.ne'⟩
  have hterm : ∀ u ∈ P, 1 * q ∣ u ^ n.factorization u + 1 := by
    intro u hu
    rcases (show u = p ∨ u = c by simpa [P] using hu) with rfl | rfl
    · simpa only [hep, pow_one, one_mul] using hqp
    · simpa only [hec, pow_one, one_mul] using hqc
  exact simple_cofactor_unique (r := 1) (m := fun _ => q)
    hn hP odd_one (fun _ _ => hq.odd_of_ne_two hq2) hterm hq he
    (by simp [P]) (by simp [P]) (dvd_refl _) (dvd_refl _)

theorem core_suppliers_spent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hbelow : ∀ q, q.Prime → q ≠ 2 → q ∣ n → q < 2626 → n.factorization q = 1)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hlo : 1899 ≤ p) (he : n.factorization p = 1) :
    ∀ q ∈ ([3, 5, 7, 31, 223] : List ℕ), ¬ q ∣ p + 1 := by
  have exclude {q c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hql : q < 2626)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcn : c ∣ n) (hcl : c < 1899) (hit : q ∣ c + 1) :
      ¬ q ∣ p + 1 := by
    intro hs
    have eq := one_simple_supplier hn hq hq2 (hbelow q hq hq2 hqn hql) hp hpn he hs
      hc hcn (hbelow c hc hc2 hcn (Nat.lt_trans hcl (by decide : 1899 < 2626))) hit
    exact (Nat.not_lt_of_ge hlo) (eq.symm ▸ hcl)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact exclude (c := 5) (by norm_num) (by decide) h3 (by decide)
      (by norm_num) (by decide) h5 (by decide) (by decide)
  · exact exclude (c := 19) (by norm_num) (by decide) h5 (by decide)
      (by norm_num) (by decide) h19 (by decide) (by decide)
  · exact exclude (c := 223) (by norm_num) (by decide) h7 (by decide)
      (by norm_num) (by decide) h223 (by decide) (by decide)
  · exact exclude (c := 991) (by norm_num) (by decide) h31 (by decide)
      (by norm_num) (by decide) h991 (by decide) (by decide)
  · exact exclude (c := 1783) (by norm_num) (by decide) h223 (by decide)
      (by norm_num) (by decide) h1783 (by decide) (by decide)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierCofactor

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierGap

theorem small_residual {m : ℕ} (h : m ∣ 19 * 991 * 1783) (hle : m < 2626) :
    m = 1 ∨ m = 19 ∨ m = 991 ∨ m = 1783 := by
  obtain ⟨ab, c, hab, hc, rfl⟩ := dvd_mul.mp h
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hab
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 991)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1783)).mp hc with rfl | rfl <;>
    norm_num at *

set_option maxHeartbeats 1000000 in
theorem no_smooth_successor {p k m : ℕ} (hp : Nat.Prime p) (hlo : 1899 ≤ p) (hhi : p < 5252)
    (hk : 0 < k) (he : p + 1 = 2 ^ k * m) (hm : m ∣ 19 * 991 * 1783) : False := by
  have hle : m < 2626 := by
    have hpow : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
    have hlow := Nat.mul_le_mul_right m hpow
    have hodd : ¬ 2 ∣ m := fun h => by
      have := h.trans hm
      norm_num at this
    omega
  have hkbound : k ≤ 12 := by
    by_contra! h
    have hpow : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < m := by
      by_contra! hh
      have : m = 0 := by omega
      simp [this] at he
    have := Nat.le_mul_of_pos_right (2 ^ k) hpos
    norm_num at hpow
    omega
  have hc : p = 2047 ∨ p = 4095 ∨ p = 2431 ∨ p = 4863 ∨ p = 1981 ∨ p = 3963 ∨ p = 3565 := by
    rcases small_residual hm hle with rfl | rfl | rfl | rfl <;>
      interval_cases k <;> norm_num at he <;> omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

theorem repeated_floor {S : Finset ℕ}
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z) (hcard : 2 ≤ S.card)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {p : ℕ} (hp : p ∈ S) : 2626 ≤ p := by
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hpos z (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hz' : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hmin z hz
    linarith
  have hunit z (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (hpos z hz)).2
    have hnonneg : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hsingle : f p ≤ ∏ z ∈ S, f z := by
    have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hp
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun z hz => le_trans (by norm_num) (hunit z (hsub hz))) (fun z hz _ => hunit z hz)
  have hratio := (div_le_iff₀ (hpos p hp)).mp (hsingle.trans hcap)
  have hcard' : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hp' : (10501 : ℚ) ≤ 4 * p := by linarith
  have hp'' : 10501 ≤ 4 * p := by exact_mod_cast hp'
  omega

theorem odd_part_dvd_of_small_support {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hdvd : m ∣ n)
    (hsupp : ∀ q, q.Prime → q ∣ m → q = 19 ∨ q = 991 ∨ q = 1783)
    (he19 : n.factorization 19 = 1) (he991 : n.factorization 991 = 1)
    (he1783 : n.factorization 1783 = 1) : m ∣ 19 * 991 * 1783 := by
  have hle := (Nat.factorization_le_iff_dvd hm hn).mpr hdvd
  apply (Nat.factorization_le_iff_dvd hm (by decide : 19 * 991 * 1783 ≠ 0)).mp
  have hproduct : (19 * 991 * 1783 : ℕ).factorization =
      Finsupp.single 19 1 + Finsupp.single 991 1 + Finsupp.single 1783 1 := by
    rw [Nat.factorization_mul (by decide : 19 * 991 ≠ 0) (by decide : 1783 ≠ 0),
      Nat.factorization_mul (by decide : 19 ≠ 0) (by decide : 991 ≠ 0),
      (show Nat.Prime 19 by norm_num).factorization,
      (show Nat.Prime 991 by norm_num).factorization,
      (show Nat.Prime 1783 by norm_num).factorization]
  intro q
  by_cases hp : q.Prime
  · by_cases hq : q ∣ m
    · have hbound := hle q
      rcases hsupp q hp hq with rfl | rfl | rfl
      · have hvalue : (19 * 991 * 1783 : ℕ).factorization 19 = 1 := by rw [hproduct]; simp
        simpa only [he19, hvalue] using hbound
      · have hvalue : (19 * 991 * 1783 : ℕ).factorization 991 = 1 := by rw [hproduct]; simp
        simpa only [he991, hvalue] using hbound
      · have hvalue : (19 * 991 * 1783 : ℕ).factorization 1783 = 1 := by rw [hproduct]; simp
        simpa only [he1783, hvalue] using hbound
    · simp [Nat.factorization_eq_zero_of_not_dvd hq]
  · simp [Nat.factorization_eq_zero_of_not_prime m hp]

theorem simple_supplier_gap {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hbelow : ∀ q, q.Prime → q ≠ 2 → q ∣ n → q < 2626 → n.factorization q = 1)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hspent : ∀ p, p.Prime → p ∣ n → 1899 ≤ p → n.factorization p = 1 →
      ∀ q ∈ ([3, 5, 7, 31, 223] : List ℕ), ¬ q ∣ p + 1)
    (h19 : 19 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ p, p.Prime → p ∣ n → 1899 ≤ p → n.factorization p = 1 → p < 5252 → False := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlo he hhi
    obtain ⟨k, m, hom, hpm⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
    have hk : 0 < k := by
      by_contra! hk
      have h0 : k = 0 := by omega
      have hop := hp.odd_of_ne_two (by omega)
      simp only [h0, pow_zero, one_mul] at hpm
      rw [← hpm] at hom
      have hop' : p % 2 = 1 := Nat.odd_iff.mp hop
      have hom' : (p + 1) % 2 = 1 := Nat.odd_iff.mp hom
      omega
    have h2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
    have hmle := Nat.mul_le_mul_right m h2
    have hodd : m % 2 = 1 := Nat.odd_iff.mp hom
    have hmlo : m < 2626 := by omega
    have hmdvd : m ∣ p + 1 := by rw [hpm]; exact dvd_mul_left _ _
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    have hmdvdn : m ∣ n := by
      have ht := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at ht
      exact (Nat.coprime_two_right.mpr hom).dvd_of_dvd_mul_left
        ((show m ∣ 1 + p by simpa only [add_comm] using hmdvd).trans ht)
    have hsup q (hq : q.Prime) (hqm : q ∣ m) : q = 19 ∨ q = 991 ∨ q = 1783 := by
      have hqn := hqm.trans hmdvdn
      have hqle := Nat.le_of_dvd (by omega : 0 < m) hqm
      have hqp := hqm.trans hmdvd
      have hq2 : q ≠ 2 := by
        intro eq
        subst q
        exact (Nat.not_even_iff_odd.mpr hom) (even_iff_two_dvd.mpr hqm)
      by_cases hqlo : q < 1899
      · rcases hsmall q hq hqn hqlo with eq | eq | eq | eq | eq | eq | eq | eq | eq
        · exact (hq2 eq).elim
        · exact (hspent p hp hpn hlo he 3 (by decide) (eq ▸ hqp)).elim
        · exact (hspent p hp hpn hlo he 5 (by decide) (eq ▸ hqp)).elim
        · exact (hspent p hp hpn hlo he 7 (by decide) (eq ▸ hqp)).elim
        · exact Or.inl eq
        · exact (hspent p hp hpn hlo he 31 (by decide) (eq ▸ hqp)).elim
        · exact (hspent p hp hpn hlo he 223 (by decide) (eq ▸ hqp)).elim
        · exact Or.inr (Or.inl eq)
        · exact Or.inr (Or.inr eq)
      · have hq1 := hbelow q hq hq2 hqn (by omega)
        have hlt : q < p := by omega
        exact (ih q hlt hq hqn (by omega) hq1 (by omega)).elim
    have hmprod := odd_part_dvd_of_small_support (by omega : m ≠ 0) hn.2.ne' hmdvdn hsup
      (hbelow 19 (by norm_num) (by decide) h19 (by decide))
      (hbelow 991 (by norm_num) (by decide) h991 (by decide))
      (hbelow 1783 (by norm_num) (by decide) h1783 (by decide))
    exact no_smooth_successor hp hlo hhi hk hpm hmprod



theorem low_mixed_charge {n r p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hrlo : 2626 ≤ r)
    (hp : p.Prime) (hpn : p ∣ n) (he : n.factorization p = 1) (hrp : r ∣ p + 1)
    (hmix : p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r) (hlo : p + 1 < 5252 * r)
    (hbelow : ∀ q, q.Prime → q ≠ 2 → q ∣ n → q < 2626 → n.factorization q = 1)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hspent : ∀ p, p.Prime → p ∣ n → 1899 ≤ p → n.factorization p = 1 →
      ∀ q ∈ ([3, 5, 7, 31, 223] : List ℕ), ¬ q ∣ p + 1)
    (hgap : ∀ p, p.Prime → p ∣ n → 1899 ≤ p → n.factorization p = 1 → p < 5252 → False) :
    ∃ q ∈ ({19, 991, 1783} : Finset ℕ), q ∣ p + 1 := by
  have hlarge : 1899 ≤ p := by
    have := Nat.le_of_dvd (by omega : 0 < p + 1) hrp
    omega
  obtain ⟨k, t, hot, ht⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  have hk : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    have hop := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    simp only [h0, pow_zero, one_mul] at ht
    rw [← ht] at hot
    have hot' := Nat.odd_iff.mp hot
    omega
  have hrt : r ∣ t := by
    rw [ht] at hrp
    rcases hr.dvd_mul.mp hrp with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      omega
    · exact h
  obtain ⟨m, hm⟩ := hrt
  have hfactor : (p + 1).factorization 2 = k := by
    have ht0 : t ≠ 0 := by
      have := Nat.odd_iff.mp hot
      omega
    rw [ht, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd
        (fun h => (Nat.not_even_iff_odd.mpr hot) (even_iff_two_dvd.mpr h)), add_zero]
  have hm1 : m ≠ 1 := by
    intro h
    exact hmix (by simpa [hfactor, hm, h] using ht)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
  have hmlo : m < 2626 := by
    have h2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
    by_contra! hg
    have hml := Nat.mul_le_mul_left r hg
    have hpl := Nat.mul_le_mul h2 hml
    rw [← hm, ← ht] at hpl
    have : 2 * (r * 2626) = 5252 * r := by omega
    omega
  have hmt : m ∣ t := by rw [hm]; exact dvd_mul_left _ _
  have hqt := hqm.trans hmt
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    exact (Nat.not_even_iff_odd.mpr hot) (even_iff_two_dvd.mpr hqt)
  have hqp : q ∣ p + 1 := by rw [ht]; exact hqt.trans (dvd_mul_left _ _)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hqn : q ∣ n := by
    have hterm := Finset.dvd_prod_of_mem (fun u => 1 + u ^ n.factorization u) hmem
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at hterm
    exact (Nat.coprime_two_right.mpr (hq.odd_of_ne_two hq2)).dvd_of_dvd_mul_left
      ((show q ∣ 1 + p by simpa only [add_comm] using hqp).trans hterm)
  have hqhi : q < 2626 := by
    have hmpos : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      rw [hm, mul_zero] at ht
      omega
    have := Nat.le_of_dvd hmpos hqm
    omega
  have hqlo : q < 1899 := by
    by_contra! h
    exact hgap q hq hqn h (hbelow q hq hq2 hqn hqhi) (by omega)
  refine ⟨q, ?_, hqp⟩
  rcases hsmall q hq hqn hqlo with eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst q
  · exact (hq2 rfl).elim
  · exact (hspent p hp hpn hlarge he 3 (by decide) hqp).elim
  · exact (hspent p hp hpn hlarge he 5 (by decide) hqp).elim
  · exact (hspent p hp hpn hlarge he 7 (by decide) hqp).elim
  · decide
  · exact (hspent p hp hpn hlarge he 31 (by decide) hqp).elim
  · exact (hspent p hp hpn hlarge he 223 (by decide) hqp).elim
  · decide
  · decide


theorem low_mixed_bound {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hr : r ∈ S) (hind : ¬ r ∣ 2 ^ padicValNat 2 n + 1) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
      p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r ∧ p + 1 < 5252 * r)).card ≤ 3 := by
  obtain ⟨z, hz, hzd, _⟩ := (hN S (Finset.Subset.refl S)
    (fun x hx => ⟨((hS x).1 hx).1, hmin x hx⟩) hcap).1
  have hrz : r ≠ z := fun h => hind (h.symm ▸ hzd)
  have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨r, hr, z, hz, hrz⟩
  have hfloor {p : ℕ} (hp : p ∈ S) : 2626 ≤ p :=
    repeated_floor (fun x hx => (hmin x hx).2) hcard hcap hp
  have hbelow q (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hql : q < 2626) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
    by_contra hne
    have hle : 1 ≤ n.factorization q := hpos
    have htwo := Nat.succ_le_of_lt (lt_of_le_of_ne hle (fun h => hne h.symm))
    have hd := (hq.pow_dvd_iff_le_factorization hn.2.ne').2 htwo
    exact (Nat.not_lt_of_ge (hfloor ((hS q).2 ⟨hq, hq2, hd⟩))) hql
  have hspent := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierCofactor.core_suppliers_spent hn hbelow h3 h5 h7 h19 h31 h223 h991 h1783
  have hgap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierGap.simple_supplier_gap hn hbelow hsmall hspent h19 h991 h1783
  let L := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
    p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r ∧ p + 1 < 5252 * r)
  let F : Finset ℕ := {19, 991, 1783}
  have witness (p : L) : ∃ q ∈ F, q ∣ p.val + 1 := by
    obtain ⟨hmem, _, he, hd, hmix, hlo⟩ := Finset.mem_filter.mp p.property
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hmem
    exact low_mixed_charge hn ((hS r).1 hr).1 (hfloor hr) hp hpn he hd hmix hlo hbelow hsmall hspent hgap
  let charge (p : L) : F := ⟨(witness p).choose, (witness p).choose_spec.1⟩
  have hinj : Function.Injective charge := by
    intro p c hpc
    have heq : (charge c).val = (charge p).val := congrArg Subtype.val hpc.symm
    have hqp : (charge p).val ∣ p.val + 1 := (witness p).choose_spec.2
    have hqc : (charge p).val ∣ c.val + 1 := heq ▸ (witness c).choose_spec.2
    obtain ⟨hpm, _, hep, _, _, _⟩ := Finset.mem_filter.mp p.property
    obtain ⟨hcm, _, hec, _, _, _⟩ := Finset.mem_filter.mp c.property
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
    obtain ⟨hc, hcn, _⟩ := Nat.mem_primeFactors.mp hcm
    have hq := (charge p).property
    have hqcases : (charge p).val = 19 ∨ (charge p).val = 991 ∨ (charge p).val = 1783 := by
      change (charge p).val ∈ ({19, 991, 1783} : Finset ℕ) at hq
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hq
    have huse {q : ℕ} (eq : (charge p).val = q) (hqprime : q.Prime) (hq2 : q ≠ 2)
        (hqn : q ∣ n) (hql : q < 2626) : p = c := by
      apply Subtype.ext
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierCofactor.one_simple_supplier hn hqprime hq2 (hbelow q hqprime hq2 hqn hql)
        hp hpn hep (eq ▸ hqp) hc hcn hec (eq ▸ hqc)
    rcases hqcases with h | h | h
    · exact huse h (by norm_num) (by decide) h19 (by decide)
    · exact huse h (by norm_num) (by decide) h991 (by decide)
    · exact huse h (by norm_num) (by decide) h1783 (by decide)
  have h := Finset.card_le_card_of_injective hinj
  have hF : F.card = 3 := by decide
  exact h.trans_eq hF


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierGap


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1


def H1 : Prop := ∀ r : Fin 280000, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∀ p ∈ n.primeFactors, ¬r.val^2 ∣ p^(n.factorization p)+1) →
    n.factorization r.val =
      (((n.primeFactors.erase 2).erase r.val).filter (fun p => r.val ∣ p^(n.factorization p)+1)).card →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧
      p + 1 = 2 ^ ((p + 1).factorization 2) * r.val)).card ≤ E

def H2 : Prop := ∀ r : Fin 280000, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∀ p ∈ n.primeFactors, ¬r.val^2 ∣ p^(n.factorization p)+1) →
    n.factorization r.val =
      (((n.primeFactors.erase 2).erase r.val).filter (fun p => r.val ∣ p^(n.factorization p)+1)).card →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r.val ∣ p + 1 ∧
      p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r.val ∧ 5252 * r.val ≤ p + 1)).card ≤ E

theorem supplier_count_le {n r : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hL : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
      p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r ∧ p + 1 < 5252 * r)).card ≤ 3)
    (hcount : n.factorization r =
      (((n.primeFactors.erase 2).erase r).filter (fun p => r ∣ p ^ n.factorization p + 1)).card) :
    n.factorization r ≤ S.card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
      p + 1 = 2 ^ ((p + 1).factorization 2) * r)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
      p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r ∧ 5252 * r ≤ p + 1)).card + 3 := by
  classical
  let T := ((n.primeFactors.erase 2).erase r).filter (fun p => r ∣ p ^ n.factorization p + 1)
  let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
    p + 1 = 2 ^ ((p + 1).factorization 2) * r)
  let B := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
    p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r ∧ 5252 * r ≤ p + 1)
  let L := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ r ∣ p + 1 ∧
    p + 1 ≠ 2 ^ ((p + 1).factorization 2) * r ∧ p + 1 < 5252 * r)
  let U := (S ∪ A) ∪ B
  have hcover : T ⊆ U ∪ L := by
    intro p ht
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, hp⟩ := Finset.mem_erase.mp hmem
    obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
    by_cases hs : p ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
    obtain ⟨hprime, hpn, hn⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hprime.factorization_pos_of_dvd hn hpn
    have hpow : ¬ p ^ 2 ∣ n := fun h => hs ((hS p).2 ⟨hprime, hp2, h⟩)
    have hnot := mt (hprime.pow_dvd_iff_le_factorization hn).2 hpow
    have he : n.factorization p = 1 := by omega
    have hsup : r ∣ p + 1 := by simpa only [he, pow_one] using hd
    by_cases hpure : p + 1 = 2 ^ ((p + 1).factorization 2) * r
    · have hmem : p ∈ A := Finset.mem_filter.mpr ⟨hp, hp2, he, hsup, hpure⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
    by_cases hlarge : 5252 * r ≤ p + 1
    · have hmem : p ∈ B := Finset.mem_filter.mpr ⟨hp, hp2, he, hsup, hpure, hlarge⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · have hmem : p ∈ L := Finset.mem_filter.mpr ⟨hp, hp2, he, hsup, hpure, by omega⟩
      exact Finset.mem_union_right _ hmem
  calc
    n.factorization r = T.card := hcount
    _ ≤ (U ∪ L).card := Finset.card_le_card hcover
    _ ≤ U.card + L.card := Finset.card_union_le _ _
    _ ≤ S.card + A.card + B.card + 3 := by
      change L.card ≤ 3 at hL
      have hfirst := Finset.card_union_le S A
      have hsecond := Finset.card_union_le (S ∪ A) B
      dsimp only [U]
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1.H1 := by
  intro h1 h2 r
  obtain ⟨C, hC⟩ := h1 r
  obtain ⟨D, hD⟩ := h2 r
  refine ⟨20 + C + D + 3, ?_⟩
  intro n hn hns S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h991 h1783
    h48 hthick hcard hr hind hsq hcount
  have hC' := hC n hn hns S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h991 h1783
    h48 hthick hcard hr hind hsq hcount
  have hD' := hD n hn hns S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h991 h1783
    h48 hthick hcard hr hind hsq hcount
  have hL := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1.SupplierGap.low_mixed_bound hn hS hmin hcap hN hsmall
    h3 h5 h7 h19 h31 h223 h991 h1783 hr hind
  exact (supplier_count_le hS hL hcount).trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hcard hC') hD') 3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1

