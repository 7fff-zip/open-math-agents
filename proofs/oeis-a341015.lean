import OMAStatements.S_oeis_a341015

namespace Proof_S_oeis_a341015

open Finset OMA.S_oeis_a341015

private def avoid (s : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun k => ∀ p ∈ s, ¬ p ∣ k)

private def avoidSum (s : Finset ℕ) (N : ℕ) : ℤ :=
  ∑ k ∈ avoid s N, (k : ℤ)

private def primeProd (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p

private def predProd (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, (p - 1)

private def signedProd (s : Finset ℕ) : ℤ :=
  ∏ p ∈ s, (1 - (p : ℤ))

private def emptyProd (s : Finset ℕ) : ℤ :=
  ∏ _p ∈ s, (0 : ℤ)

private theorem mem_avoid {s : Finset ℕ} {N k : ℕ} :
    k ∈ avoid s N ↔ (1 ≤ k ∧ k ≤ N) ∧ ∀ p ∈ s, ¬ p ∣ k := by
  simp [avoid]

private theorem avoidSum_insert {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, Nat.Prime q) (hps : p ∉ s) (N : ℕ) :
    avoidSum (insert p s) N = avoidSum s N - (p : ℤ) * avoidSum s (N / p) := by
  have stay : avoid (insert p s) N = (avoid s N).filter (fun k => ¬ p ∣ k) := by
    ext k
    simp only [mem_avoid, mem_filter, forall_mem_insert]
    tauto
  have translate (j : ℕ) : j ∈ avoid s (N / p) ↔ p * j ∈ avoid s N := by
    simp only [mem_avoid]
    refine and_congr ?_ ?_
    · rw [Nat.le_div_iff_mul_le hp.pos, Nat.mul_comm j p]
      simp [Nat.succ_le_iff, Nat.pos_iff_ne_zero, hp.ne_zero]
    · constructor
      · intro h q hq hmul
        rcases (hs q hq).dvd_mul.mp hmul with hd | hd
        · have e : p = q := (hp.dvd_iff_eq (hs q hq).ne_one).mp hd
          exact hps (e ▸ hq)
        · exact h q hq hd
      · intro h q hq hd
        exact h q hq ((hs q hq).dvd_mul.mpr (Or.inr hd))
  have multiples :
      (∑ k ∈ (avoid s N).filter (fun k => p ∣ k), (k : ℤ)) =
        ∑ j ∈ avoid s (N / p), (p : ℤ) * (j : ℤ) := by
    symm
    refine Finset.sum_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨(translate j).mp hj, ⟨j, rfl⟩⟩
    · intro j₁ _ j₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro k hk
      obtain ⟨h, j, rfl⟩ := mem_filter.mp hk
      exact ⟨j, (translate j).mpr h, rfl⟩
    · intro j _
      exact (Nat.cast_mul p j).symm
  have split := Finset.sum_filter_add_sum_filter_not (avoid s N)
    (fun k => p ∣ k) (fun k => (k : ℤ))
  rw [multiples, ← Finset.mul_sum, ← stay] at split
  change (p : ℤ) * avoidSum s (N / p) + avoidSum (insert p s) N = avoidSum s N at split
  linarith

private theorem avoidSum_empty (N : ℕ) :
    2 * avoidSum ∅ N = (N : ℤ) * ((N : ℤ) + 1) := by
  have heq : avoid ∅ N = Icc 1 N := by simp [avoid]
  have hsum : (∑ k ∈ Icc 1 N, (k : ℤ)) = ∑ k ∈ range (N + 1), (k : ℤ) := by
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_Icc] at hk
      exact mem_range.mpr (by omega)
    · intro k hk hnot
      simp only [mem_range] at hk
      simp only [mem_Icc, not_and] at hnot
      have : k = 0 := by omega
      simp [this]
  unfold avoidSum
  rw [heq, hsum]
  have h := Finset.sum_range_id_mul_two (N + 1)
  rw [Nat.add_sub_cancel] at h
  have hz := congrArg (fun a : ℕ => (a : ℤ)) h
  push_cast at hz
  linarith

/-- Inclusion-exclusion for a half interval whose endpoint is a multiple of the primes. -/
private theorem half_sum (s : Finset ℕ) (m : ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hpar : m % 2 = 0 ∨ ∀ p ∈ s, p % 2 = 1) :
    8 * avoidSum s (m * primeProd s / 2) =
      (m : ℤ)^2 * (primeProd s : ℤ) * (predProd s : ℤ) +
      (2 - 2 * ((m % 2 : ℕ) : ℤ)) * (m : ℤ) * (primeProd s : ℤ) * emptyProd s -
      ((m % 2 : ℕ) : ℤ) * signedProd s := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [primeProd, predProd, signedProd, emptyProd, Finset.prod_empty,
      mul_one, Nat.cast_one]
    have h := avoidSum_empty (m / 2)
    have hm := Nat.mod_add_div m 2
    have hz := congrArg (fun a : ℕ => (a : ℤ)) hm
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hz
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with he | he
    · rw [he] at hz ⊢
      norm_num only [Nat.cast_zero, Nat.cast_one] at hz ⊢
      linear_combination 4 * h + ((m : ℤ) + 2 * ((m / 2 : ℕ) : ℤ) + 2) * hz
    · rw [he] at hz ⊢
      norm_num only [Nat.cast_zero, Nat.cast_one] at hz ⊢
      linear_combination 4 * h + ((m : ℤ) + 2 * ((m / 2 : ℕ) : ℤ) + 1) * hz
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpar' : m % 2 = 0 ∨ ∀ q ∈ s, q % 2 = 1 :=
      hpar.imp_right fun h q hq => h q (mem_insert_of_mem hq)
    have hmp : (p * m) % 2 = m % 2 := by
      rcases hpar with hm | hall
      · rw [Nat.mul_mod, hm, mul_zero, Nat.zero_mod]
      · rw [Nat.mul_mod, hall p (mem_insert_self p s), one_mul, Nat.mod_mod]
    have hunscaled := ih m hs' hpar'
    have hscaled := ih (p * m) hs' (by simpa only [hmp] using hpar')
    have hprod : primeProd (insert p s) = p * primeProd s := by
      simp [primeProd, Finset.prod_insert, hps]
    have hbound : m * primeProd (insert p s) = p * (m * primeProd s) := by
      rw [hprod]
      ac_rfl
    have hdiv : p * (m * primeProd s) / 2 / p = m * primeProd s / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 p, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel_left _ hp.pos]
    have hpred : (predProd (insert p s) : ℤ) = ((p : ℤ) - 1) * (predProd s : ℤ) := by
      unfold predProd
      rw [Finset.prod_insert hps, Nat.cast_mul, Nat.cast_sub hp.one_le]
      simp
    have hsigned : signedProd (insert p s) = (1 - (p : ℤ)) * signedProd s := by
      simp [signedProd, Finset.prod_insert, hps]
    have hempty : emptyProd (insert p s) = 0 := by
      simp [emptyProd, hps]
    rw [hpred, hsigned, hempty, hbound, avoidSum_insert hp hs' hps, hdiv, hprod]
    rw [mul_assoc p m, hmp] at hscaled
    simp only [Nat.cast_mul] at hscaled ⊢
    linear_combination hscaled - (p : ℤ) * hunscaled

private theorem emptyProd_eq_zero {s : Finset ℕ} (hne : s.Nonempty) : emptyProd s = 0 := by
  obtain ⟨p, hp⟩ := hne
  exact Finset.prod_eq_zero hp rfl

private theorem full_sum (s : Finset ℕ) (m : ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hne : s.Nonempty) :
    2 * avoidSum s (m * primeProd s) =
      (m : ℤ)^2 * (primeProd s : ℤ) * (predProd s : ℤ) := by
  have he : (2 * m) % 2 = 0 := by omega
  have h := half_sum s (2 * m) hs (Or.inl he)
  have hdiv : 2 * m * primeProd s / 2 = m * primeProd s := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [he, hdiv, emptyProd_eq_zero hne] at h
  push_cast at h
  have hfour : 4 * (2 * avoidSum s (m * primeProd s)) =
      4 * ((m : ℤ)^2 * (primeProd s : ℤ) * (predProd s : ℤ)) := by
    linear_combination h
  omega

private theorem prime_avoid_iff {n k : ℕ} (hn : n ≠ 0) :
    Nat.Coprime k n ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ k := by
  constructor
  · intro hc p hp hd
    obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hg := Nat.dvd_gcd hd hpn
    rw [hc.gcd_eq_one] at hg
    exact hp'.not_dvd_one hg
  · intro h
    apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra hne
    obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd hne
    exact h p (hp.mem_primeFactors (hg.trans (Nat.gcd_dvd_right k n)) hn)
      (hg.trans (Nat.gcd_dvd_left k n))

private theorem lower_as_avoid {n : ℕ} (hn : n ≠ 0) :
    (lowerSum n : ℤ) = avoidSum n.primeFactors (n / 2) := by
  unfold lowerSum avoidSum avoid
  rw [Nat.cast_sum]
  simp_rw [prime_avoid_iff hn]

private theorem sum_parts {n : ℕ} (hn : 2 < n) :
    avoidSum n.primeFactors n = (lowerSum n : ℤ) + (upperSum n : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  let low := (Icc 1 (n / 2)).filter (fun k => Nat.Coprime k n)
  let high := (Icc ((n + 1) / 2) n).filter (fun k => Nat.Coprime k n)
  have hdis : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro k hl hh
    rcases mem_filter.mp hl with ⟨hl, hc⟩
    have hlo := (mem_Icc.mp hl).2
    have hhi := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hkn : n = k * 2 := by omega
    have hd : k ∣ n := ⟨2, hkn⟩
    have hg := Nat.dvd_gcd (dvd_refl k) hd
    rw [hc.gcd_eq_one] at hg
    have hk := Nat.dvd_one.mp hg
    omega
  have hunion : avoid n.primeFactors n = low ∪ high := by
    ext k
    simp only [mem_avoid, ← prime_avoid_iff hn0, mem_union, low, high, mem_filter,
      mem_Icc]
    constructor
    · rintro ⟨⟨hk, hkn⟩, hc⟩
      by_cases h : k ≤ n / 2
      · exact Or.inl ⟨⟨hk, h⟩, hc⟩
      · exact Or.inr ⟨⟨by omega, hkn⟩, hc⟩
    · rintro (⟨⟨hk, hkn⟩, hc⟩ | ⟨⟨hk, hkn⟩, hc⟩)
      · exact ⟨⟨hk, by omega⟩, hc⟩
      · exact ⟨⟨by omega, hkn⟩, hc⟩
  unfold avoidSum lowerSum upperSum
  rw [hunion, Finset.sum_union hdis, Nat.cast_sum, Nat.cast_sum]

private theorem prime_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) : p.Prime :=
  (Nat.mem_primeFactors.mp hp).1

private theorem factors_nonempty {n : ℕ} (hn : 1 < n) : n.primeFactors.Nonempty := by
  simp only [Finset.nonempty_iff_ne_empty, ne_eq, Nat.primeFactors_eq_empty]
  omega

private theorem exists_scale (n : ℕ) : ∃ m : ℕ, n = m * primeProd n.primeFactors := by
  obtain ⟨m, hm⟩ := Nat.prod_primeFactors_dvd n
  exact ⟨m, hm.trans (Nat.mul_comm _ _)⟩

private theorem odd_product_factors {a b : ℕ} (h : (a * b) % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have ha : a % 2 ≠ 0 := by
    intro he
    rw [Nat.mul_mod, he, zero_mul, Nat.zero_mod] at h
    contradiction
  have hb : b % 2 ≠ 0 := by
    intro he
    rw [Nat.mul_mod, he, mul_zero, Nat.zero_mod] at h
    contradiction
  omega

private theorem odd_primes {n : ℕ} (ho : n % 2 = 1) :
    ∀ p ∈ n.primeFactors, p % 2 = 1 := by
  intro p hp
  obtain ⟨q, hq⟩ := (Nat.mem_primeFactors.mp hp).2.1
  rw [hq] at ho
  exact (odd_product_factors ho).1

private theorem odd_half_sum {n m : ℕ} (ho : n % 2 = 1)
    (hm : n = m * primeProd n.primeFactors) :
    8 * avoidSum n.primeFactors (n / 2) =
      (m : ℤ)^2 * (primeProd n.primeFactors : ℤ) * (predProd n.primeFactors : ℤ) -
      signedProd n.primeFactors := by
  have hmo := (odd_product_factors (hm ▸ ho)).1
  have h := half_sum n.primeFactors m (fun _ => prime_of_mem) (Or.inr (odd_primes ho))
  rw [hmo, ← hm] at h
  simpa using h

private theorem signedProd_eq {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    signedProd s = (-1 : ℤ)^s.card * (predProd s : ℤ) := by
  unfold signedProd predProd
  rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).one_le, Nat.cast_one]
  ring

private theorem scale_value_odd {n m : ℕ} (ho : n % 2 = 1)
    (hm : n = m * primeProd n.primeFactors) :
    Odd ((m : ℤ)^2 * (primeProd n.primeFactors : ℤ)) := by
  obtain ⟨hm', hq⟩ := odd_product_factors (hm ▸ ho)
  exact ((Int.odd_coe_nat m).mpr (Nat.odd_iff.mpr hm')).pow.mul
    ((Int.odd_coe_nat _).mpr (Nat.odd_iff.mpr hq))

private theorem signed_unit_odd (s : Finset ℕ) : Odd ((-1 : ℤ)^s.card) :=
  (by decide : Odd (-1 : ℤ)).pow

private theorem dvd_scale_of_gcd_one {n d a : ℕ} (hn : 2 < n)
    (hg : (lowerSum n).gcd (upperSum n) = 1)
    (hl : (d : ℤ) ∣ (a : ℤ) * (lowerSum n : ℤ))
    (ht : (d : ℤ) ∣ (a : ℤ) * avoidSum n.primeFactors n) :
    d ∣ a := by
  rw [sum_parts hn, mul_add] at ht
  have hu := dvd_sub ht hl
  rw [add_sub_cancel_left] at hu
  have hl' : d ∣ a * lowerSum n := by exact_mod_cast hl
  have hu' : d ∣ a * upperSum n := by exact_mod_cast hu
  simpa only [Nat.gcd_mul_left, hg, mul_one] using Nat.dvd_gcd hl' hu'

private theorem odd_pred_prod_dvd_four {n : ℕ} (hn : 2 < n) (ho : n % 2 = 1)
    (hg : (lowerSum n).gcd (upperSum n) = 1) :
    predProd n.primeFactors ∣ 4 := by
  obtain ⟨m, hm⟩ := exists_scale n
  let s := n.primeFactors
  let P := predProd s
  let A : ℤ := (m : ℤ)^2 * (primeProd s : ℤ)
  let e : ℤ := (-1)^s.card
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ => prime_of_mem
  have hhalf := odd_half_sum ho hm
  rw [← lower_as_avoid (by omega), signedProd_eq hs] at hhalf
  have hl : 8 * (lowerSum n : ℤ) = (A - e) * (P : ℤ) := by
    change 8 * (lowerSum n : ℤ) = _ at hhalf
    linear_combination hhalf
  have hfull := full_sum s m hs (factors_nonempty (by omega : 1 < n))
  change 2 * avoidSum s (m * primeProd n.primeFactors) = A * (P : ℤ) at hfull
  rw [← hm] at hfull
  have hdiff : Even (A - e) := (scale_value_odd ho hm).sub_odd (signed_unit_odd s)
  obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hdiff
  have hdl : ((2 * P : ℕ) : ℤ) ∣ (8 : ℤ) * (lowerSum n : ℤ) := by
    refine ⟨b, ?_⟩
    push_cast
    linear_combination hl + (P : ℤ) * hb
  have hdt : ((2 * P : ℕ) : ℤ) ∣ (8 : ℤ) * avoidSum n.primeFactors n := by
    refine ⟨2 * A, ?_⟩
    push_cast
    linear_combination 4 * hfull
  have hd : 2 * P ∣ 2 * 4 := dvd_scale_of_gcd_one (a := 8) hn hg hdl hdt
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd

private theorem mixed_pred_prod_dvd_two {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1)
    (hg : (lowerSum (2 * n)).gcd (upperSum (2 * n)) = 1) :
    predProd n.primeFactors ∣ 2 := by
  obtain ⟨m, hm⟩ := exists_scale n
  let s := n.primeFactors
  let P := predProd s
  let A : ℤ := (m : ℤ)^2 * (primeProd s : ℤ)
  let e : ℤ := (-1)^s.card
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ => prime_of_mem
  have hne : s.Nonempty := factors_nonempty hn
  have h2not : 2 ∉ s := by
    intro h
    have hmod := odd_primes ho 2 h
    norm_num at hmod
  have hf : (2 * n).primeFactors = insert 2 s := by
    rw [Nat.primeFactors_mul (by decide) (by omega), Nat.prime_two.primeFactors]
    ext p
    simp [s]
  have hhalf := odd_half_sum ho hm
  rw [signedProd_eq hs] at hhalf
  change 8 * avoidSum s (n / 2) = A * (P : ℤ) - e * (P : ℤ) at hhalf
  have hfull : 2 * avoidSum s n = A * (P : ℤ) := by
    have h := full_sum s m hs hne
    change 2 * avoidSum s (m * primeProd n.primeFactors) = _ at h
    rw [← hm] at h
    exact h
  have hfull₂ : 2 * avoidSum s (2 * n) = 4 * A * (P : ℤ) := by
    have h := full_sum s (2 * m) hs hne
    rw [mul_assoc 2 m] at h
    change 2 * avoidSum s (2 * (m * primeProd n.primeFactors)) = _ at h
    rw [← hm] at h
    push_cast at h
    linear_combination h
  have hdiv : 2 * n / 2 = n := by omega
  have hL := lower_as_avoid (n := 2 * n) (by omega)
  rw [hf, hdiv, avoidSum_insert Nat.prime_two hs h2not] at hL
  have hT := avoidSum_insert Nat.prime_two hs h2not (2 * n)
  rw [← hf, hdiv] at hT
  have hl : 4 * (lowerSum (2 * n) : ℤ) = (A + e) * (P : ℤ) := by
    linear_combination 4 * hL + 2 * hfull - hhalf
  have ht : 4 * avoidSum (2 * n).primeFactors (2 * n) = 4 * A * (P : ℤ) := by
    linear_combination 4 * hT + 2 * hfull₂ - 4 * hfull
  obtain ⟨b, hb⟩ := even_iff_two_dvd.mp ((scale_value_odd ho hm).add_odd (signed_unit_odd s))
  change A + e = 2 * b at hb
  have hdl : ((2 * P : ℕ) : ℤ) ∣ (4 : ℤ) * (lowerSum (2 * n) : ℤ) := by
    refine ⟨b, ?_⟩
    push_cast
    linear_combination hl + (P : ℤ) * hb
  have hdt : ((2 * P : ℕ) : ℤ) ∣ (4 : ℤ) * avoidSum (2 * n).primeFactors (2 * n) := by
    refine ⟨2 * A, ?_⟩
    push_cast
    linear_combination ht
  have hd : 2 * P ∣ 2 * 2 :=
    dvd_scale_of_gcd_one (a := 4) (n := 2 * n) (by omega) hg hdl hdt
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd

private theorem power_of_support {n p : ℕ} (hn : n ≠ 0)
    (h : ∀ q ∈ n.primeFactors, q = p) : ∃ j : ℕ, n = p ^ j :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun hp hd => h _ (hp.mem_primeFactors hd hn)⟩

private theorem odd_special {n : ℕ} (hn : 2 < n) (ho : n % 2 = 1)
    (hg : (lowerSum n).gcd (upperSum n) = 1) : SpecialForm n := by
  have hd := odd_pred_prod_dvd_four hn ho hg
  have hp_cases : ∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 := by
    intro p hp
    have hdiv : p - 1 ∣ predProd n.primeFactors := Finset.dvd_prod_of_mem (fun q => q - 1) hp
    have hle := Nat.le_of_dvd (by decide : 0 < 4) (hdiv.trans hd)
    have hp2 := (prime_of_mem hp).two_le
    have hpo := odd_primes ho p hp
    omega
  by_cases h5 : 5 ∈ n.primeFactors
  · have h3 : 3 ∉ n.primeFactors := by
      intro h
      have hsub : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have h8 : 8 ∣ predProd n.primeFactors := by
        have hpd : predProd ({3, 5} : Finset ℕ) ∣ predProd n.primeFactors :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        simpa only [show predProd ({3, 5} : Finset ℕ) = 8 by decide] using hpd
      exact (by decide : ¬ 8 ∣ 4) (h8.trans hd)
    obtain ⟨j, hj⟩ := power_of_support (by omega : n ≠ 0) (p := 5) (by
      intro p hp
      exact (hp_cases p hp).resolve_left (fun he => h3 (he ▸ hp)))
    exact ⟨j, Or.inr (Or.inr hj)⟩
  · obtain ⟨j, hj⟩ := power_of_support (by omega : n ≠ 0) (p := 3) (by
      intro p hp
      exact (hp_cases p hp).resolve_right (fun he => h5 (he ▸ hp)))
    exact ⟨j, Or.inl hj⟩

private theorem mixed_special {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1)
    (hg : (lowerSum (2 * n)).gcd (upperSum (2 * n)) = 1) : SpecialForm (2 * n) := by
  have hd := mixed_pred_prod_dvd_two hn ho hg
  obtain ⟨j, hj⟩ := power_of_support (by omega : n ≠ 0) (p := 3) (by
    intro p hp
    have hdiv : p - 1 ∣ predProd n.primeFactors := Finset.dvd_prod_of_mem (fun q => q - 1) hp
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (hdiv.trans hd)
    have hp2 := (prime_of_mem hp).two_le
    have hpo := odd_primes ho p hp
    omega)
  exact ⟨j, Or.inr (Or.inl (congrArg (2 * ·) hj))⟩

private theorem primeProd_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (primeProd s) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    apply Nat.coprime_iff_isRelPrime.mp
    apply (hs p hp).coprime_iff_not_dvd.mpr
    exact fun hd => hne (((hs q hq).dvd_iff_eq (hs p hp).ne_one).mp hd).symm
  · exact fun p hp => (hs p hp).squarefree

private theorem four_dvd_term {n : ℕ} (hn : 2 < n) (h4 : 4 ∣ n)
    (hg : (lowerSum n).gcd (upperSum n) = 1) : n = 4 := by
  obtain ⟨m, hm⟩ := exists_scale n
  let s := n.primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ => prime_of_mem
  have he : m % 2 = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    by_contra hodd
    have hc : Nat.Coprime 4 m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 2
    have hq : 4 ∣ primeProd s := hc.dvd_of_dvd_mul_left (hm ▸ h4)
    exact Nat.squarefree_iff_prime_squarefree.mp (primeProd_squarefree hs) 2 Nat.prime_two hq
  have hl := half_sum s m hs (Or.inl he)
  have hne_s : s.Nonempty := factors_nonempty (by omega : 1 < n)
  have ht := full_sum s m hs hne_s
  have hlt : 8 * (lowerSum n : ℤ) = 2 * ((lowerSum n : ℤ) + (upperSum n : ℤ)) := by
    change 8 * avoidSum s (m * primeProd n.primeFactors / 2) = _ at hl
    change 2 * avoidSum n.primeFactors (m * primeProd n.primeFactors) = _ at ht
    rw [← hm, he, emptyProd_eq_zero hne_s, ← lower_as_avoid (by omega)] at hl
    rw [← hm, sum_parts hn] at ht
    push_cast at hl
    linear_combination hl - ht
  have hdiv : lowerSum n ∣ upperSum n := ⟨3, by omega⟩
  have hd := Nat.dvd_gcd (dvd_refl (lowerSum n)) hdiv
  rw [hg, Nat.dvd_one] at hd
  obtain ⟨r, hr⟩ := h4
  by_contra hne
  let k := n / 2 - 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hn' : n = 2 * (k + 1) := by dsimp [k]; omega
  have hodd : ¬ 2 ∣ k := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [k]
    omega
  have hcs : Nat.Coprime k (k + 1) := by
    rw [Nat.add_comm k 1, Nat.coprime_add_self_right]
    simp
  have hc : Nat.Coprime k n := by
    rw [hn']
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.mul_right hcs
  have hmem : k ∈ (Icc 1 (n / 2)).filter (fun j => Nat.Coprime j n) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, by dsimp [k]; omega⟩, hc⟩
  have hle : k ≤ lowerSum n := Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hmem
  dsimp [k] at hle
  omega

private theorem term_eq_four_or_special {n : ℕ} (hn : IsTerm n) :
    n = 4 ∨ SpecialForm n := by
  obtain ⟨hpos, hg⟩ := hn
  by_cases hsmall : n ≤ 2
  · interval_cases n
    · exact Or.inr ⟨0, Or.inl rfl⟩
    · exact Or.inr ⟨0, Or.inr (Or.inl rfl)⟩
  · by_cases ho : n % 2 = 1
    · exact Or.inr (odd_special (by omega) ho hg)
    · by_cases h4 : 4 ∣ n
      · exact Or.inl (four_dvd_term (by omega) h4 hg)
      · have heq : n = 2 * (n / 2) := by omega
        have hquot : 1 < n / 2 := by omega
        have hqo : (n / 2) % 2 = 1 := by
          rw [Nat.dvd_iff_mod_eq_zero] at h4
          omega
        have hg' : (lowerSum (2 * (n / 2))).gcd (upperSum (2 * (n / 2))) = 1 := by
          simpa only [← heq] using hg
        exact Or.inr (heq.symm ▸ mixed_special hquot hqo hg')

private theorem four_not_special : ¬ SpecialForm 4 := by
  rintro ⟨j, hj⟩
  cases j with
  | zero => norm_num at hj
  | succ j =>
    simp only [pow_succ] at hj
    omega

private theorem solution_set : {k : ℕ | IsTerm k ∧ ¬ SpecialForm k} = {4} := by
  ext n
  constructor
  · intro hn
    change IsTerm n ∧ ¬ SpecialForm n at hn
    exact Set.mem_singleton_iff.mpr ((term_eq_four_or_special hn.1).resolve_right hn.2)
  · intro hn
    obtain rfl := Set.mem_singleton_iff.mp hn
    exact ⟨by unfold IsTerm; decide, four_not_special⟩

end Proof_S_oeis_a341015

theorem OMA.solution : type_of% @OMA.S_oeis_a341015.main := by
  exact Proof_S_oeis_a341015.solution_set
