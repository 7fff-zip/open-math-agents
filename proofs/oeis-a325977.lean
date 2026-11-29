import OMAStatements.S_oeis_a325977

-- Credit: @Jakeybakeypants

namespace OEISA325977Proof

open OMA.S_oeis_a325977
open scoped BigOperators

/-! ### Part 0: Generic `Finset` product helpers -/

private lemma finset_one_le_prod_rat {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℚ}
    (hf : ∀ x ∈ s, 1 ≤ f x) : (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma finset_prod_le_of_subset_one_le_rat {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x :=
    finset_one_le_prod_rat fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  have h2 : (0 : ℚ) ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  nlinarith

private lemma finset_prod_le_of_subset_one_le_nat {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℕ} (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 0 < ∏ x ∈ t \ s, f x :=
    Finset.prod_pos fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  exact Nat.le_mul_of_pos_left _ h1

private lemma prod_eq_prod_orderEmb {M : Type*} [CommMonoid M] (S : Finset ℕ) (f : ℕ → M) :
    ∏ p ∈ S, f p = ∏ i : Fin S.card, f (S.orderEmbOfFin rfl i) := by
  symm
  refine Finset.prod_bij (fun i _ => S.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_
  · intro i _; exact S.orderEmbOfFin_mem rfl i
  · intro i _ j _ h; exact (S.orderEmbOfFin rfl).injective h
  · intro p hp
    have hmem : p ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hp
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _; rfl

private lemma prod_fin_eq_prod_range {M : Type*} [CommMonoid M] {r : ℕ} (g : Fin r → M) :
    ∏ i : Fin r, g i = ∏ i ∈ Finset.range r, if h : i < r then g ⟨i, h⟩ else 1 := by
  refine Finset.prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.isLt
  · intro i _ j _ h; exact Fin.ext h
  · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rw [dif_pos i.isLt]

/-! ### Part 1: Multiplicative formulas for `usigma`, `ssigma`, and `rad` -/

private lemma eq_gcd_mul_gcd {a b d : ℕ} (hcop : Nat.Coprime a b) (hdvd : d ∣ a * b) :
    d = d.gcd a * d.gcd b := by
  by_cases hd0 : d = 0
  · subst hd0
    have hab : a * b = 0 := zero_dvd_iff.mp hdvd
    rcases mul_eq_zero.mp hab with rfl | rfl <;> simp
  · refine Nat.dvd_antisymm ?_ ?_
    · have hgd_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
      have hcop_div : Nat.Coprime (d / d.gcd a) (a / d.gcd a) :=
        Nat.coprime_div_gcd_div_gcd hgd_pos
      have hdvd_ab : d / d.gcd a ∣ (a / d.gcd a) * b := by
        have h1 : d.gcd a * (d / d.gcd a) ∣ d.gcd a * ((a / d.gcd a) * b) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a), ← mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hgd_pos).mp h1
      have hdvd_b : d / d.gcd a ∣ b := hcop_div.dvd_of_dvd_mul_left hdvd_ab
      have hdvd_d : d / d.gcd a ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)
      have hdvd_gb : d / d.gcd a ∣ d.gcd b := Nat.dvd_gcd hdvd_d hdvd_b
      have hmul := Nat.mul_dvd_mul_left (d.gcd a) hdvd_gb
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)] at hmul
    · have hcop_g : Nat.Coprime (d.gcd a) (d.gcd b) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)

private lemma usigma_mul_of_coprime {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hcop : Nat.Coprime a b) : usigma (a * b) = usigma a * usigma b := by
  unfold usigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun d _ => (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcopd⟩ := hd
    have hd1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    have hd2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
    have hdecomp : d = d.gcd a * d.gcd b := eq_gcd_mul_gcd hcop hdvd
    have hq : (a * b) / d = (a / d.gcd a) * (b / d.gcd b) := by
      have hd_pos : 0 < d :=
        Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0))
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [Nat.mul_div_cancel' hdvd]
      symm
      calc d * ((a / d.gcd a) * (b / d.gcd b))
          = (d.gcd a * d.gcd b) * ((a / d.gcd a) * (b / d.gcd b)) := by nth_rw 1 [hdecomp]
        _ = (d.gcd a * (a / d.gcd a)) * (d.gcd b * (b / d.gcd b)) := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    rw [hq] at hcopd
    have hc1 : Nat.Coprime (d.gcd a) (a / d.gcd a) :=
      (hcopd.coprime_dvd_left (Nat.gcd_dvd_left d a)).coprime_dvd_right (dvd_mul_right _ _)
    have hc2 : Nat.Coprime (d.gcd b) (b / d.gcd b) :=
      (hcopd.coprime_dvd_left (Nat.gcd_dvd_left d b)).coprime_dvd_right (dvd_mul_left _ _)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd1, ha0⟩, hc1⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2, hb0⟩, hc2⟩⟩
  · intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 : d1 = d1.gcd a * d1.gcd b := eq_gcd_mul_gcd hcop hd1.1.1
    have h2 : d2 = d2.gcd a * d2.gcd b := eq_gcd_mul_gcd hcop hd2.1.1
    rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
    rw [h1, h2, heq1, heq2]
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy
    obtain ⟨⟨⟨hx, _⟩, hcx⟩, ⟨⟨hy, _⟩, hcy⟩⟩ := hxy
    refine ⟨x * y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      have hdvd : x * y ∣ a * b := mul_dvd_mul hx hy
      have hq : a * b / (x * y) = (a / x) * (b / y) := by
        have hxy_pos : 0 < x * y := Nat.mul_pos
          (Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero ha0))
          (Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hb0))
        apply Nat.eq_of_mul_eq_mul_left hxy_pos
        rw [Nat.mul_div_cancel' hdvd]
        symm
        calc x * y * (a / x * (b / y))
            = (x * (a / x)) * (y * (b / y)) := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' hx, Nat.mul_div_cancel' hy]
      refine ⟨⟨hdvd, mul_ne_zero ha0 hb0⟩, ?_⟩
      rw [hq]
      have hcx_b : Nat.Coprime x (b / y) :=
        (hcop.coprime_dvd_left hx).coprime_dvd_right (Nat.div_dvd_of_dvd hy)
      have hcy_a : Nat.Coprime y (a / x) :=
        (hcop.symm.coprime_dvd_left hy).coprime_dvd_right (Nat.div_dvd_of_dvd hx)
      exact (hcx.mul_right hcx_b).mul_left (hcy_a.mul_right hcy)
    · ext
      · have h1 : Nat.Coprime y a := hcop.symm.coprime_dvd_left hy
        rw [Nat.Coprime.gcd_mul_right_cancel x h1, Nat.gcd_eq_left hx]
      · have h2 : Nat.Coprime x b := hcop.coprime_dvd_left hx
        rw [Nat.Coprime.gcd_mul_left_cancel y h2, Nat.gcd_eq_left hy]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact eq_gcd_mul_gcd hcop hd.1.1

private lemma usigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    usigma (p ^ e) = p ^ e + 1 := by
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  unfold usigma
  have hfilt : (p ^ e).divisors.filter (fun d => Nat.Coprime d (p ^ e / d)) = {1, p ^ e} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hcd⟩
      rw [Nat.dvd_prime_pow hp] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      by_cases hi0 : i = 0
      · left; simp [hi0]
      · by_cases hie : i = e
        · right; simp [hie]
        · exfalso
          have hdiv_eq : p ^ e / p ^ i = p ^ (e - i) := Nat.pow_div hi hp.pos
          rw [hdiv_eq] at hcd
          have hp1 : p ∣ p ^ i := dvd_pow_self p hi0
          have hp2 : p ∣ p ^ (e - i) := dvd_pow_self p (by omega)
          have hpg : p ∣ Nat.gcd (p ^ i) (p ^ (e - i)) := Nat.dvd_gcd hp1 hp2
          rw [hcd] at hpg
          exact hp.not_dvd_one hpg
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, hpe0⟩, Nat.coprime_one_left _⟩
      · exact ⟨⟨dvd_rfl, hpe0⟩, by
          rw [Nat.div_self (Nat.pos_of_ne_zero hpe0)]; exact Nat.coprime_one_right _⟩
  rw [hfilt, Finset.sum_pair]
  · ring
  · have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega

private lemma usigma_eq_prod_primeFactors : ∀ n : ℕ, n ≠ 0 →
    usigma n = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [usigma]; decide
    · have hn2 : 2 ≤ n := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      have he : 0 < e := hp.factorization_pos_of_dvd hn hpdvd
      have hpedvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set u := n / p ^ e
      have hmul : p ^ e * u = n := Nat.mul_div_cancel' hpedvd
      have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm
      have hnd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
      have hcop : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
      have hu_lt : u < n := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc u = 1 * u := (one_mul u).symm
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right hpe_gt1 (Nat.pos_of_ne_zero hu0)
          _ = n := hmul
      rw [← hmul, usigma_mul_of_coprime hpe0 hu0 hcop, usigma_prime_pow hp he, ih u hu_lt hu0]
      have hpf : (p ^ e * u).primeFactors = insert p u.primeFactors := by
        rw [Nat.primeFactors_mul hpe0 hu0, Nat.primeFactors_pow p (by omega),
          Nat.Prime.primeFactors hp]
        ext x; simp
      have hp_not_mem : p ∉ u.primeFactors := by
        simp [Nat.mem_primeFactors, hnd]
      rw [hpf, Finset.prod_insert hp_not_mem]
      have hfac_p : (p ^ e * u).factorization p = e := by
        rw [Nat.factorization_mul hpe0 hu0, Finsupp.add_apply, hp.factorization_pow,
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      rw [hfac_p]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrne : r ≠ p := by rintro rfl; exact hp_not_mem hr
      have hfac_r : (p ^ e * u).factorization r = u.factorization r := by
        rw [Nat.factorization_mul hpe0 hu0, Finsupp.add_apply, hp.factorization_pow,
          Finsupp.single_eq_of_ne hrne, zero_add]
      rw [hfac_r]

private lemma squarefree_prod_primes {s : Finset ℕ} (hpr : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hmem : p ∈ s := by
    have hd1 : p ∣ ∏ q ∈ s, q := dvd_trans (dvd_mul_left p p) hdiv
    obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun x => x)).mp hd1
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hpr q hqs)).mp hpq]
  rw [← Finset.mul_prod_erase s (fun q => q) hmem] at hdiv
  have hdiv' : p ∣ ∏ q ∈ s.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using hdiv)
  obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun x => x)).mp hdiv'
  have hqe := (Nat.prime_dvd_prime_iff_eq hp (hpr q (Finset.mem_of_mem_erase hqs))).mp hpq
  exact (Finset.mem_erase.mp hqs).1 hqe.symm

private lemma ssigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ssigma n = ∏ p ∈ n.primeFactors, (p + 1) := by
  unfold ssigma
  have hbij : n.divisors.filter Squarefree =
      n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      refine ⟨d.primeFactors, Nat.primeFactors_mono hdvd hn,
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · rintro ⟨s, hs, rfl⟩
      have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have hsq : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hpr
      have hdvd : ∏ p ∈ s, p ∣ n := by
        have h1 : ∏ p ∈ s, p ∣ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset s n.primeFactors (fun x => x) hs
        exact dvd_trans h1 (Nat.prod_primeFactors_dvd n)
      exact ⟨⟨hdvd, hn⟩, hsq⟩
  rw [hbij, Finset.sum_image]
  · rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  · intro s1 hs1 s2 hs2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hs1 hs2
    have hpr1 : ∀ p ∈ s1, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs1 hp)
    have hpr2 : ∀ p ∈ s2, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs2 hp)
    ext p
    constructor
    · intro hp1
      have hdvd : p ∣ ∏ q ∈ s2, q := by
        rw [← heq]; exact Finset.dvd_prod_of_mem (fun x => x) hp1
      obtain ⟨q, hq2, hpq⟩ := ((hpr1 p hp1).prime.dvd_finsetProd_iff (fun x => x)).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq (hpr1 p hp1) (hpr2 q hq2)).mp hpq]
    · intro hp2
      have hdvd : p ∣ ∏ q ∈ s1, q := by
        rw [heq]; exact Finset.dvd_prod_of_mem (fun x => x) hp2
      obtain ⟨q, hq1, hpq⟩ := ((hpr2 p hp2).prime.dvd_finsetProd_iff (fun x => x)).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq (hpr2 p hp2) (hpr1 q hq1)).mp hpq]

/-! ### Part 2: Elementary harmonic and prime-product bounds in `ℚ` -/

private lemma sum_inv_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ b ∈ Finset.Icc (1 : ℕ) N, ((b : ℚ) ^ 2)⁻¹ ≤ 7 / 4 - (N : ℚ)⁻¹ := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hN with h2 | hgt
    · have : N = 1 := by omega
      subst this
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      norm_num
    · have hN2 : 2 ≤ N := by omega
      have hsplit : Finset.Icc (1 : ℕ) (N + 1) = insert (N + 1) (Finset.Icc (1 : ℕ) N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hN2
      have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
      have hstep : (((N + 1 : ℕ) : ℚ) ^ 2)⁻¹ ≤ (N : ℚ)⁻¹ - ((N + 1 : ℕ) : ℚ)⁻¹ := by
        push_cast
        have h1 : (0 : ℚ) < (N : ℚ) + 1 := by linarith
        rw [inv_sub_inv hNpos.ne' h1.ne']
        have hnum : (N : ℚ) + 1 - (N : ℚ) = 1 := by ring
        rw [hnum, one_div, inv_le_inv₀ (pow_pos h1 2) (mul_pos hNpos h1)]
        nlinarith
      linarith

private lemma sum_inv_sq_le_seven_fourths (N : ℕ) :
    ∑ b ∈ Finset.Icc (1 : ℕ) N, ((b : ℚ) ^ 2)⁻¹ ≤ 7 / 4 := by
  rcases le_or_gt 2 N with h2 | hlt
  · have h := sum_inv_sq_le N h2
    have hpos : (0 : ℚ) ≤ (N : ℚ)⁻¹ := by positivity
    linarith
  · interval_cases N
    · norm_num
    · norm_num

private lemma harmonic_two_pow_ge (t : ℕ) :
    (1 : ℚ) + (t : ℚ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ t), (n : ℚ)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ t))
        (Finset.Icc (2 ^ t + 1) (2 ^ (t + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (t + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ t) ∪ Finset.Icc (2 ^ t + 1) (2 ^ (t + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hblock : (1 / 2 : ℚ) ≤
        ∑ n ∈ Finset.Icc (2 ^ t + 1 : ℕ) (2 ^ (t + 1)), (n : ℚ)⁻¹ := by
      have hterm : ∀ n ∈ Finset.Icc (2 ^ t + 1 : ℕ) (2 ^ (t + 1)),
          ((2 ^ (t + 1) : ℕ) : ℚ)⁻¹ ≤ (n : ℚ)⁻¹ := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        exact inv_anti₀ (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn.2)
      have hle := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
      have hcard : 2 ^ (t + 1) + 1 - (2 ^ t + 1) = 2 ^ t := by
        have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        omega
      rw [hcard] at hle
      have hval : ((2 ^ t : ℕ) : ℚ) * ((2 ^ (t + 1) : ℕ) : ℚ)⁻¹ = 1 / 2 := by
        have hne : ((2 ^ t : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show (2 ^ (t + 1) : ℕ) = 2 * 2 ^ t by ring]
        push_cast
        field_simp
      linarith
    push_cast
    linarith

private lemma prod_one_add_inv_ge_harmonic {q t : ℕ} (hq : 2 ^ t < q) :
    (4 / 7 : ℚ) * (1 + (t : ℚ) / 2) ≤
      ∏ p ∈ (Finset.range q).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ) := by
  let P := (Finset.range q).filter Nat.Prime
  have hprod_eq : ∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ) =
      ∑ s ∈ P.powerset, (∏ p ∈ s, (p : ℚ))⁻¹ := by
    have hrew : ∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ) = ∏ p ∈ P, (1 + (p : ℚ)⁻¹) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
      field_simp
    rw [hrew, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_inv_distrib]
  rw [hprod_eq]
  have hharm : ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ t), (n : ℚ)⁻¹ ≤
      (∑ s ∈ P.powerset, (∏ p ∈ s, (p : ℚ))⁻¹) *
        (∑ b ∈ Finset.Icc (1 : ℕ) (2 ^ t), ((b : ℚ) ^ 2)⁻¹) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let f : ℕ → Finset ℕ × ℕ := fun n =>
      (n.primeFactors.filter (fun p => n.factorization p % 2 = 1),
       ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2))
    have hfactor : ∀ n : ℕ, n ≠ 0 →
        (∏ p ∈ (f n).1, p) * (f n).2 ^ 2 = n := by
      intro n hn
      dsimp only [f]
      rw [← Finset.prod_pow]
      have h1 : ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p % 2 = 1), p =
          ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
        rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
          (fun p => n.factorization p % 2 = 1)]
        have hA : ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p % 2 = 1),
            p ^ (n.factorization p % 2) =
            ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p % 2 = 1), p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2, pow_one]
        have hB : ∏ p ∈ n.primeFactors.filter (fun p => ¬ n.factorization p % 2 = 1),
            p ^ (n.factorization p % 2) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          have hm : n.factorization p % 2 = 0 := by
            have := (Finset.mem_filter.mp hp).2; omega
          rw [hm, pow_zero]
        rw [hA, hB, mul_one]
      rw [h1, ← Finset.prod_mul_distrib]
      have h2 : ∏ p ∈ n.primeFactors,
          p ^ (n.factorization p % 2) * (p ^ (n.factorization p / 2)) ^ 2 =
          ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [h2]
      exact Nat.prod_factorization_pow_eq_self hn
    have hmaps : ∀ n ∈ Finset.Icc (1 : ℕ) (2 ^ t),
        f n ∈ P.powerset ×ˢ Finset.Icc (1 : ℕ) (2 ^ t) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hfac := hfactor n hn0
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · intro p hp
        have hpf := (Finset.mem_filter.mp hp).1
        have hpr := Nat.prime_of_mem_primeFactors hpf
        have hdvd := Nat.dvd_of_mem_primeFactors hpf
        have hple : p ≤ n := Nat.le_of_dvd (by omega) hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
      · exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      · have ha_pos : 0 < ∏ p ∈ (f n).1, p :=
          Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
        have hb_le : (f n).2 ≤ n := by
          calc (f n).2 ≤ (f n).2 ^ 2 := Nat.le_self_pow (by decide) _
            _ = 1 * (f n).2 ^ 2 := (one_mul _).symm
            _ ≤ (∏ p ∈ (f n).1, p) * (f n).2 ^ 2 := Nat.mul_le_mul_right _ ha_pos
            _ = n := hfac
        omega
    have hinj : Set.InjOn f (Finset.Icc (1 : ℕ) (2 ^ t) : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn1 hn2
      have h1 := hfactor n1 (by omega)
      have h2 := hfactor n2 (by omega)
      rw [← h1, ← h2, heq]
    have himg : ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ t), (n : ℚ)⁻¹ =
        ∑ ab ∈ (Finset.Icc (1 : ℕ) (2 ^ t)).image f,
          (∏ p ∈ ab.1, (p : ℚ))⁻¹ * ((ab.2 : ℚ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hfac := hfactor n (by omega)
      have hfacQ : (n : ℚ) = (∏ p ∈ (f n).1, (p : ℚ)) * ((f n).2 : ℚ) ^ 2 := by
        conv_lhs => rw [← hfac]
        push_cast
        rfl
      rw [hfacQ, mul_inv]
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ _ => by positivity)
  have hsq : ∑ b ∈ Finset.Icc (1 : ℕ) (2 ^ t), ((b : ℚ) ^ 2)⁻¹ ≤ 7 / 4 :=
    sum_inv_sq_le_seven_fourths (2 ^ t)
  have h1 := harmonic_two_pow_ge t
  have hsum_nn : 0 ≤ ∑ s ∈ P.powerset, (∏ p ∈ s, (p : ℚ))⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h2 : (∑ s ∈ P.powerset, (∏ p ∈ s, (p : ℚ))⁻¹) *
      (∑ b ∈ Finset.Icc (1 : ℕ) (2 ^ t), ((b : ℚ) ^ 2)⁻¹) ≤
      (∑ s ∈ P.powerset, (∏ p ∈ s, (p : ℚ))⁻¹) * (7 / 4) :=
    mul_le_mul_of_nonneg_left hsq hsum_nn
  linarith

/-! ### Part 3: Ordering prime factors of `m` and bounds for large `r` -/

private lemma prime_orderEmb_ge_odd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∀ i : Fin S.card, 2 ≤ S.orderEmbOfFin rfl i) ∧
    (∀ i : Fin S.card, 1 ≤ i.val → 2 * i.val + 1 ≤ S.orderEmbOfFin rfl i) := by
  have he_prime : ∀ i : Fin S.card, (S.orderEmbOfFin rfl i).Prime :=
    fun i => hS _ (S.orderEmbOfFin_mem rfl i)
  refine ⟨fun i => (he_prime i).two_le, ?_⟩
  have haux : ∀ k (hk : k < S.card), 1 ≤ k → 2 * k + 1 ≤ S.orderEmbOfFin rfl ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hk hk1
      by_cases hk0 : k = 0
      · subst hk0
        have hlt : S.orderEmbOfFin rfl ⟨0, by omega⟩ < S.orderEmbOfFin rfl ⟨0 + 1, hk⟩ :=
          (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
        have hge2 : 2 ≤ S.orderEmbOfFin rfl ⟨0, by omega⟩ := (he_prime ⟨0, by omega⟩).two_le
        omega
      · have hih := ih (by omega) (by omega)
        have hlt : S.orderEmbOfFin rfl ⟨k, by omega⟩ < S.orderEmbOfFin rfl ⟨k + 1, hk⟩ :=
          (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
        have hodd : S.orderEmbOfFin rfl ⟨k + 1, hk⟩ % 2 = 1 := by
          rcases (he_prime ⟨k + 1, hk⟩).eq_two_or_odd with h2 | ho
          · omega
          · exact ho
        omega
  intro ⟨k, hk⟩ hk1
  exact haux k hk hk1

private lemma prod_one_add_inv_sq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hne : 1 ≤ S.card) :
    (∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ)) ^ 2 ≤ (9 / 4 : ℚ) * (S.card : ℚ) := by
  rw [prod_eq_prod_orderEmb S (fun p => ((p : ℚ) + 1) / (p : ℚ)), ← Finset.prod_pow]
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (((b : ℚ) + 1) / (b : ℚ)) ^ 2 ≤ (((a : ℚ) + 1) / (a : ℚ)) ^ 2 := by
    intro a b ha hab
    have haQ : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    have hbQ : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
    have h1 : ((b : ℚ) + 1) / (b : ℚ) ≤ ((a : ℚ) + 1) / (a : ℚ) := by
      rw [div_le_div_iff₀ hbQ haQ]; nlinarith
    have hnn : 0 ≤ ((b : ℚ) + 1) / (b : ℚ) := by positivity
    nlinarith
  obtain ⟨hge2, hgeOdd⟩ := prime_orderEmb_ge_odd S hS
  have hle_fin : ∏ i : Fin S.card, (((S.orderEmbOfFin rfl i : ℚ) + 1) /
        (S.orderEmbOfFin rfl i : ℚ)) ^ 2 ≤
      ∏ i ∈ Finset.range S.card,
        (if i = 0 then (9 / 4 : ℚ)
         else (((2 * i + 1 : ℕ) : ℚ) + 1) ^ 2 / ((2 * i + 1 : ℕ) : ℚ) ^ 2) := by
    rw [prod_fin_eq_prod_range]
    refine Finset.prod_le_prod (fun i _ => by split_ifs <;> positivity) fun i hi => ?_
    have hir : i < S.card := Finset.mem_range.mp hi
    rw [dif_pos hir]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos rfl]
      have h := hmono 2 (S.orderEmbOfFin rfl ⟨0, hir⟩) (by decide) (hge2 ⟨0, hir⟩)
      norm_num at h
      exact h
    · rw [if_neg hi0]
      have h := hmono (2 * i + 1) (S.orderEmbOfFin rfl ⟨i, hir⟩) (by omega)
        (hgeOdd ⟨i, hir⟩ (show 1 ≤ i by omega))
      simpa [div_pow] using h
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∏ i ∈ Finset.range n,
        (if i = 0 then (9 / 4 : ℚ)
         else (((2 * i + 1 : ℕ) : ℚ) + 1) ^ 2 / ((2 * i + 1 : ℕ) : ℚ) ^ 2)
        ≤ (9 / 4 : ℚ) * (n : ℚ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h1 | hgt
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
      · rw [Finset.prod_range_succ, if_neg (by omega : n ≠ 0)]
        have hih := ih (by omega)
        have hstep : (((2 * n + 1 : ℕ) : ℚ) + 1) ^ 2 / ((2 * n + 1 : ℕ) : ℚ) ^ 2 ≤
            ((n + 1 : ℕ) : ℚ) / (n : ℚ) := by
          have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
          have hden : (0 : ℚ) < ((2 * n + 1 : ℕ) : ℚ) ^ 2 := by positivity
          rw [div_le_div_iff₀ hden hnQ]
          push_cast
          nlinarith
        have hnn : 0 ≤ ∏ i ∈ Finset.range n,
            (if i = 0 then (9 / 4 : ℚ)
             else (((2 * i + 1 : ℕ) : ℚ) + 1) ^ 2 / ((2 * i + 1 : ℕ) : ℚ) ^ 2) := by
          refine Finset.prod_nonneg fun i _ => ?_
          split_ifs <;> positivity
        have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        calc (∏ i ∈ Finset.range n, _) * _
            ≤ ((9 / 4 : ℚ) * (n : ℚ)) * (((n + 1 : ℕ) : ℚ) / (n : ℚ)) :=
              mul_le_mul hih hstep (by positivity) (by positivity)
          _ = (9 / 4 : ℚ) * ((n + 1 : ℕ) : ℚ) := by field_simp
  exact hle_fin.trans (htele S.card hne)

private lemma prod_primes_ge_two_pow_large (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hr : 12 ≤ S.card) :
    2 ^ (4 * S.card - 11) ≤ ∏ p ∈ S, p := by
  rw [prod_eq_prod_orderEmb S (fun p => p), prod_fin_eq_prod_range]
  obtain ⟨hge2, hgeOdd⟩ := prime_orderEmb_ge_odd S hS
  have hsplit : Finset.range S.card = Finset.range 8 ∪ Finset.Ico 8 S.card := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 8) (Finset.Ico 8 S.card) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hhead : 2 ^ 21 ≤
      ∏ i ∈ Finset.range 8, (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) := by
    have h8 : ∏ i ∈ Finset.range 8, (if i = 0 then 2 else 2 * i + 1) ≤
        ∏ i ∈ Finset.range 8, (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      have hi8 : i < 8 := Finset.mem_range.mp hi
      rw [dif_pos (by omega : i < S.card)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_pos rfl]
        exact hge2 ⟨0, by omega⟩
      · rw [if_neg hi0]
        exact hgeOdd ⟨i, by omega⟩ (show 1 ≤ i by omega)
    have hval : 2 ^ 21 ≤ ∏ i ∈ Finset.range 8, (if i = 0 then 2 else 2 * i + 1) := by decide
    exact hval.trans h8
  have htail : 2 ^ (4 * (S.card - 8)) ≤
      ∏ i ∈ Finset.Ico 8 S.card, (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) := by
    have hle : ∏ _i ∈ Finset.Ico 8 S.card, 16 ≤
        ∏ i ∈ Finset.Ico 8 S.card, (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [dif_pos hi.2]
      have hodd := hgeOdd ⟨i, hi.2⟩ (show 1 ≤ i by omega)
      dsimp only at hodd
      omega
    rw [Finset.prod_const, Nat.card_Ico] at hle
    have h16 : (16 : ℕ) ^ (S.card - 8) = 2 ^ (4 * (S.card - 8)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    rwa [h16] at hle
  have hm := Nat.mul_le_mul hhead htail
  rw [← pow_add] at hm
  have hexp : 21 + 4 * (S.card - 8) = 4 * S.card - 11 := by omega
  rwa [hexp] at hm

/-! ### Part 4: Fast computable primality (`n < 841`) and finite tier bounds -/

private def smallTrialDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallTrialDivs.all (fun d => decide (n = d) || decide (n % d ≠ 0))

private lemma isPrimeFast_iff {n : ℕ} (hn : n < 841) :
    isPrimeFast n = true ↔ n.Prime := by
  have hall_pr : ∀ d ∈ smallTrialDivs, d.Prime := by decide
  have hsmall_pr : ∀ p : Fin 29, p.val.Prime → p.val ∈ smallTrialDivs := by decide
  constructor
  · intro h
    simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨h2, hdiv⟩ := h
    by_contra hnp
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hp29 : p < 29 := by nlinarith
    have hpmem : p ∈ smallTrialDivs := hsmall_pr ⟨p, hp29⟩ hp
    rcases hdiv p hpmem with hnp_eq | hmod
    · exact hnp (hnp_eq ▸ hp)
    · exact hmod (Nat.mod_eq_zero_of_dvd hpdvd)
  · intro hp
    simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hnd : n = d
    · exact Or.inl hnd
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      exact hnd ((Nat.prime_dvd_prime_iff_eq (hall_pr d hd) hp).mp hdvd).symm

private def first11Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma prime_orderEmb_ge_first11 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ (k : ℕ) (hk : k < S.card) (hk11 : k < first11Primes.length),
      first11Primes[k] ≤ S.orderEmbOfFin rfl ⟨k, hk⟩ := by
  have he_prime : ∀ j : Fin S.card, (S.orderEmbOfFin rfl j).Prime :=
    fun j => hS _ (S.orderEmbOfFin_mem rfl j)
  have hgap : ∀ j : Fin 10, ∀ x : Fin 32,
      first11Primes[j.val]'(by simp [first11Primes]; omega) < x.val →
      x.val < first11Primes[j.val + 1]'(by simp [first11Primes]; omega) →
      ¬ isPrimeFast x.val = true := by
    decide +kernel
  intro k
  induction k with
  | zero =>
    intro hk _
    exact (he_prime ⟨0, hk⟩).two_le
  | succ k ih =>
    intro hk hk11
    have hih := ih (by omega) (by omega)
    have hlt : S.orderEmbOfFin rfl ⟨k, by omega⟩ < S.orderEmbOfFin rfl ⟨k + 1, hk⟩ :=
      (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
    have hk10 : k < 10 := by simp [first11Primes] at hk11; omega
    by_contra hlt2
    push Not at hlt2
    have hle31 : first11Primes[k + 1] ≤ 31 := by
      have hmem : first11Primes[k + 1] ∈ first11Primes := List.getElem_mem _
      have hall : ∀ p ∈ first11Primes, p ≤ 31 := by decide
      exact hall _ hmem
    have hlt32 : S.orderEmbOfFin rfl ⟨k + 1, hk⟩ < 32 := by omega
    have hfast : isPrimeFast (S.orderEmbOfFin rfl ⟨k + 1, hk⟩) = true :=
      (isPrimeFast_iff (by omega)).mpr (he_prime ⟨k + 1, hk⟩)
    exact hgap ⟨k, hk10⟩ ⟨S.orderEmbOfFin rfl ⟨k + 1, hk⟩, hlt32⟩
      (lt_of_le_of_lt hih hlt) hlt2 hfast

private lemma prod_primes_ge_first11_take {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {t : ℕ} (ht : t ≤ S.card) (ht11 : t ≤ first11Primes.length) :
    (first11Primes.take t).prod ≤ ∏ p ∈ S, p := by
  rw [prod_eq_prod_orderEmb S (fun p => p), prod_fin_eq_prod_range]
  have hsub : Finset.range t ⊆ Finset.range S.card := Finset.range_mono ht
  have hpos : ∀ i ∈ Finset.range S.card,
      1 ≤ (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) := by
    intro i hi
    have hir : i < S.card := Finset.mem_range.mp hi
    rw [dif_pos hir]
    exact (hS _ (S.orderEmbOfFin_mem rfl ⟨i, hir⟩)).one_le
  have hge_take : ∏ i ∈ Finset.range t, (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) ≤
      ∏ i ∈ Finset.range S.card, (if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 1) :=
    finset_prod_le_of_subset_one_le_nat hsub hpos
  have hlist : (first11Primes.take t).prod =
      ∏ i ∈ Finset.range t, (if h : i < first11Primes.length then first11Primes[i] else 1) := by
    clear hsub hpos hge_take hS ht S
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, dif_pos (by omega : t < first11Primes.length),
        ← ih (by omega), List.take_succ_eq_append_getElem (by omega), List.prod_append,
        List.prod_singleton]
  rw [hlist]
  refine le_trans ?_ hge_take
  refine Finset.prod_le_prod' fun i hi => ?_
  have hit : i < t := Finset.mem_range.mp hi
  rw [dif_pos (by omega : i < first11Primes.length), dif_pos (by omega : i < S.card)]
  exact prime_orderEmb_ge_first11 S hS i (by omega) (by omega)

private lemma prod_one_add_inv_le_first11_take {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {t : ℕ} (ht : S.card ≤ t) (ht11 : t ≤ first11Primes.length) :
    ∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ) ≤
      ((first11Primes.take t).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod := by
  rw [prod_eq_prod_orderEmb S (fun p => ((p : ℚ) + 1) / (p : ℚ)), prod_fin_eq_prod_range]
  have hlist : ((first11Primes.take t).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod =
      ∏ i ∈ Finset.range t,
        (if h : i < first11Primes.length then
          ((first11Primes[i] : ℚ) + 1) / (first11Primes[i] : ℚ) else 1) := by
    clear hS ht S
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, dif_pos (by omega : t < first11Primes.length),
        ← ih (by omega), List.take_succ_eq_append_getElem (by omega), List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
  rw [hlist]
  have hle1 : ∏ i ∈ Finset.range S.card,
      (if h : i < S.card then
        ((S.orderEmbOfFin rfl ⟨i, h⟩ : ℚ) + 1) / (S.orderEmbOfFin rfl ⟨i, h⟩ : ℚ) else 1) ≤
      ∏ i ∈ Finset.range S.card,
        (if h : i < first11Primes.length then
          ((first11Primes[i] : ℚ) + 1) / (first11Primes[i] : ℚ) else 1) := by
    refine Finset.prod_le_prod (fun i _ => by split_ifs <;> positivity) fun i hi => ?_
    have hir : i < S.card := Finset.mem_range.mp hi
    rw [dif_pos hir, dif_pos (by omega : i < first11Primes.length)]
    have hge := prime_orderEmb_ge_first11 S hS i hir (by omega)
    have hpos_f : (0 : ℚ) < first11Primes[i] := by
      have hmem : first11Primes[i] ∈ first11Primes := List.getElem_mem _
      have hall : ∀ p ∈ first11Primes, 2 ≤ p := by decide
      have := hall _ hmem
      exact_mod_cast (show 0 < first11Primes[i] by omega)
    have hpos_e : (0 : ℚ) < S.orderEmbOfFin rfl ⟨i, hir⟩ := by
      exact_mod_cast (hS _ (S.orderEmbOfFin_mem rfl ⟨i, hir⟩)).pos
    rw [div_le_div_iff₀ hpos_e hpos_f]
    have hgeQ : (first11Primes[i] : ℚ) ≤ S.orderEmbOfFin rfl ⟨i, hir⟩ := by exact_mod_cast hge
    linarith
  have hle2 : ∏ i ∈ Finset.range S.card,
      (if h : i < first11Primes.length then
        ((first11Primes[i] : ℚ) + 1) / (first11Primes[i] : ℚ) else 1) ≤
      ∏ i ∈ Finset.range t,
        (if h : i < first11Primes.length then
          ((first11Primes[i] : ℚ) + 1) / (first11Primes[i] : ℚ) else 1) := by
    refine finset_prod_le_of_subset_one_le_rat (Finset.range_mono ht) fun i hi => ?_
    have hit : i < t := Finset.mem_range.mp hi
    rw [dif_pos (by omega : i < first11Primes.length)]
    have hpos_f : (0 : ℚ) < first11Primes[i] := by
      have hmem : first11Primes[i] ∈ first11Primes := List.getElem_mem _
      have hall : ∀ p ∈ first11Primes, 2 ≤ p := by decide
      have := hall _ hmem
      exact_mod_cast (show 0 < first11Primes[i] by omega)
    rw [one_le_div hpos_f]
    linarith
  exact hle1.trans hle2

private def scaledLB : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc => scaledLB ps (acc * (p + 1) / p)

private lemma scaledLB_le_prod (L : List ℕ) (acc : ℕ) (hpos : ∀ p ∈ L, 0 < p) :
    (scaledLB L acc : ℚ) ≤
      (acc : ℚ) * (L.map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod := by
  induction L generalizing acc with
  | nil => simp [scaledLB]
  | cons p ps ih =>
    simp only [scaledLB, List.map_cons, List.prod_cons]
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    have hih := ih (acc * (p + 1) / p) hps
    have hdiv : ((acc * (p + 1) / p : ℕ) : ℚ) ≤ (acc : ℚ) * (((p : ℚ) + 1) / (p : ℚ)) := by
      have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
      rw [← mul_div_assoc, le_div_iff₀ hpQ]
      have := Nat.div_mul_le_self (acc * (p + 1)) p
      exact_mod_cast this
    have hprod_nn : 0 ≤ (ps.map (fun (q : ℕ) => ((q : ℚ) + 1) / (q : ℚ))).prod :=
      List.prod_nonneg (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨q, _, rfl⟩ := hx
        exact div_nonneg (by positivity) (by positivity))
    calc (scaledLB ps (acc * (p + 1) / p) : ℚ)
        ≤ ((acc * (p + 1) / p : ℕ) : ℚ) *
            (ps.map (fun (q : ℕ) => ((q : ℚ) + 1) / (q : ℚ))).prod := hih
      _ ≤ ((acc : ℚ) * (((p : ℚ) + 1) / (p : ℚ))) *
            (ps.map (fun (q : ℕ) => ((q : ℚ) + 1) / (q : ℚ))).prod :=
          mul_le_mul_of_nonneg_right hdiv hprod_nn
      _ = (acc : ℚ) * ((((p : ℚ) + 1) / (p : ℚ)) *
            (ps.map (fun (q : ℕ) => ((q : ℚ) + 1) / (q : ℚ))).prod) := by ring

private def primesListFast (N : ℕ) : List ℕ := (List.range N).filter isPrimeFast

private lemma primesListFast_toFinset {N : ℕ} (hN : N ≤ 841) :
    (primesListFast N).toFinset = (Finset.range N).filter Nat.Prime := by
  ext p
  simp only [primesListFast, List.mem_toFinset, List.mem_filter, List.mem_range,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hf⟩
    exact ⟨hlt, (isPrimeFast_iff (by omega)).mp hf⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨hlt, (isPrimeFast_iff (by omega)).mpr hp⟩

private lemma prod_primes_ge_of_scaledLB {q N num den : ℕ} (hNq : N ≤ q) (hN841 : N ≤ 841)
    (hden : 0 < den)
    (hcheck : 1000000 * num ≤ scaledLB (primesListFast N) 1000000 * den) :
    (num : ℚ) / (den : ℚ) ≤
      ∏ p ∈ (Finset.range q).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ) := by
  have hpos : ∀ p ∈ primesListFast N, 0 < p := by
    intro p hp
    simp only [primesListFast, List.mem_filter, List.mem_range] at hp
    exact ((isPrimeFast_iff (by omega)).mp hp.2).pos
  have hlb := scaledLB_le_prod (primesListFast N) 1000000 hpos
  have hnodup : (primesListFast N).Nodup := List.Nodup.filter _ List.nodup_range
  have hprod_eq : ((primesListFast N).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod =
      ∏ p ∈ (Finset.range N).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ) := by
    rw [← primesListFast_toFinset hN841, List.prod_toFinset _ hnodup]
  rw [hprod_eq] at hlb
  have hmono : ∏ p ∈ (Finset.range N).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ) ≤
      ∏ p ∈ (Finset.range q).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ) := by
    refine finset_prod_le_of_subset_one_le_rat
      (Finset.filter_subset_filter _ (Finset.range_mono hNq)) fun p hp => ?_
    have hpQ : (0 : ℚ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    rw [one_le_div hpQ]; linarith
  have hchkQ : (1000000 : ℚ) * num ≤ (scaledLB (primesListFast N) 1000000 : ℚ) * den := by
    exact_mod_cast hcheck
  have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
  rw [div_le_iff₀ hdenQ]
  nlinarith

private lemma tier3_check :
    1000000 * 7184 ≤ scaledLB (primesListFast 734) 1000000 * 1000 := by
  decide +kernel

private lemma tier4_check :
    1000000 * 192 ≤ scaledLB (primesListFast 150) 1000000 * 35 := by
  decide +kernel

private lemma tier5_check :
    1000000 * 24 ≤ scaledLB (primesListFast 79) 1000000 * 5 := by
  decide +kernel

private lemma first11_bound :
    2 * ((first11Primes.take 11).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod ≤ 58 / 7 := by
  norm_num [first11Primes]

private lemma first8_bound :
    2 * ((first11Primes.take 8).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod ≤ 7184 / 1000 := by
  norm_num [first11Primes]

private lemma first4_bound :
    2 * ((first11Primes.take 4).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod ≤ 192 / 35 := by
  norm_num [first11Primes]

private lemma first3_bound :
    2 * ((first11Primes.take 3).map (fun (p : ℕ) => ((p : ℚ) + 1) / (p : ℚ))).prod ≤ 24 / 5 := by
  norm_num [first11Primes]

/-! ### Part 5: Fast finite verification for `q < 79`, `2 ≤ m < q` -/

private def padicValFast (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m % p = 0 then 1 + padicValFast p fuel (m / p) else 0

private lemma padicValFast_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ fuel m : ℕ, 0 < m → m < 2 ^ fuel → padicValFast p fuel m = m.factorization p := by
  intro fuel
  induction fuel with
  | zero => intro m hm hlt; omega
  | succ fuel ih =>
    intro m hm hlt
    unfold padicValFast
    by_cases hmod : m % p = 0
    · rw [if_pos hmod]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hm_div_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hm_div_lt : m / p < 2 ^ fuel := by
        have hp2 : 2 ≤ p := hp.two_le
        have h1 : m / p ≤ m / 2 := Nat.div_le_div_left hp2 (by decide)
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (m / p) hm_div_pos hm_div_lt]
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      conv_rhs => rw [← hmul]
      rw [Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply, hp.factorization_self]
    · rw [if_neg hmod]
      have hnd : ¬ p ∣ m := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hnd).symm

private def primesLt79 : List ℕ := primesListFast 79

private def smallQMCheckFast (q m : ℕ) : Bool :=
  let mpf := primesLt79.filter (fun p => decide (m % p = 0))
  let radm := mpf.prod
  let k2 := m * radm
  let us2 := (mpf.map (fun p => p ^ (padicValFast p 7 m + 1) + 1)).prod
  let ss2 := (mpf.map (fun p => p + 1)).prod
  let c1 := primesLt79.filter (fun p => decide (p < q) && decide (m % p ≠ 0))
  let c1Num := (c1.map (fun p => p + 1)).prod
  let c1Den := c1.prod
  decide (2 * k2 * c1Den ≤ (us2 + ss2) * c1Num)

private lemma smallQM_all_ok_fast :
    primesLt79.all (fun q =>
      (List.range q).all (fun m =>
        decide (m < 2) || smallQMCheckFast q m)) = true := by
  decide +kernel

/-! ### Part 6: Main theorem -/

private lemma q_spec {k : ℕ} (hk : 1 ≤ k) :
    (q k).Prime ∧ ¬ q k ∣ k ∧ ∀ p : ℕ, p.Prime → p < q k → p ∣ k := by
  have hne : {p : ℕ | p.Prime ∧ ¬ p ∣ k}.Nonempty := by
    obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
    exact ⟨p, hp, fun hdiv => by have := Nat.le_of_dvd (by omega) hdiv; omega⟩
  have hmem : (q k).Prime ∧ ¬ q k ∣ k := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, fun p hp hlt => ?_⟩
  by_contra hnd
  have hle : q k ≤ p := Nat.sInf_le ⟨hp, hnd⟩
  omega

private lemma two_mul_le_usigma_add_ssigma {k : ℕ} (hk : InA363082 k) :
    2 * k ≤ usigma k + ssigma k := by
  obtain ⟨hk1, hnsq, _, hklt⟩ := hk
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hq_prime, hq_ndvd, hlt_dvd⟩ := q_spec hk1
  have hrad_dvd : rad k ∣ k := Nat.prod_primeFactors_dvd k
  have hrad_pos : 0 < rad k := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  set m := k / rad k
  have hm_mul : m * rad k = k := Nat.div_mul_cancel hrad_dvd
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by rw [hm0, zero_mul] at hm_mul; exact hk0 hm_mul.symm
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hm_eq1 : m = 1 := by omega
    rw [hm_eq1, one_mul] at hm_mul
    apply hnsq
    rw [← hm_mul]
    exact squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  have hm_lt_q : m < q k := by
    have : m * rad k < q k * rad k := by rwa [hm_mul]
    exact (Nat.mul_lt_mul_right hrad_pos).mp this
  have hsub_q : (Finset.range (q k)).filter Nat.Prime ⊆ k.primeFactors := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.2, hlt_dvd p hp.2 hp.1, hk0⟩
  have hsub_m : m.primeFactors ⊆ k.primeFactors :=
    Nat.primeFactors_mono (⟨rad k, hm_mul.symm⟩ : m ∣ k) hk0
  have hfac_rel : ∀ p ∈ k.primeFactors,
      k.factorization p = m.factorization p + 1 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hrad_fac : (rad k).factorization p = 1 := by
      unfold rad
      rw [Nat.factorization_prod (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero),
        Finset.sum_apply']
      rw [Finset.sum_eq_single p]
      · exact hpr.factorization_self
      · intro r hr hrne
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm]
      · intro hnot; exact absurd hp hnot
    rw [← hm_mul, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hrad_fac]
  have hk_prod : (k : ℚ) = ∏ p ∈ k.primeFactors, ((p : ℚ) ^ (k.factorization p)) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hk0).symm
  have hus_ratio : (usigma k : ℚ) / (k : ℚ) =
      ∏ p ∈ k.primeFactors,
        ((p : ℚ) ^ (k.factorization p) + 1) / ((p : ℚ) ^ (k.factorization p)) := by
    rw [usigma_eq_prod_primeFactors k hk0, hk_prod]
    push_cast
    rw [Finset.prod_div_distrib]
  have hss_ratio : (ssigma k : ℚ) / (k : ℚ) =
      ∏ p ∈ k.primeFactors, ((p : ℚ) + 1) / ((p : ℚ) ^ (k.factorization p)) := by
    rw [ssigma_eq_prod_primeFactors hk0, hk_prod]
    push_cast
    rw [Finset.prod_div_distrib]
  have hus_lb : (∏ p ∈ (Finset.range (q k)).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ)) /
      (∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) ≤ (usigma k : ℚ) / (k : ℚ) := by
    have hden_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        positivity
    rw [div_le_iff₀ hden_pos, hus_ratio]
    have hsplit_k : ∏ p ∈ k.primeFactors,
        ((p : ℚ) ^ (k.factorization p) + 1) / ((p : ℚ) ^ (k.factorization p)) =
        (∏ p ∈ m.primeFactors,
          ((p : ℚ) ^ (k.factorization p) + 1) / ((p : ℚ) ^ (k.factorization p))) *
        (∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hsub_m, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpk := (Finset.mem_sdiff.mp hp).1
      have hpm := (Finset.mem_sdiff.mp hp).2
      have hmf0 : m.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hpm
        by_cases hdvd : p ∣ m
        · exact absurd ⟨Nat.prime_of_mem_primeFactors hpk, hdvd, by omega⟩ hpm
        · exact Nat.factorization_eq_zero_of_not_dvd hdvd
      rw [hfac_rel p hpk, hmf0, zero_add, pow_one]
    rw [hsplit_k]
    have hm_ge1 : (1 : ℚ) ≤ ∏ p ∈ m.primeFactors,
        ((p : ℚ) ^ (k.factorization p) + 1) / ((p : ℚ) ^ (k.factorization p)) := by
      refine finset_one_le_prod_rat fun p hp => ?_
      have hpos : (0 : ℚ) < (p : ℚ) ^ (k.factorization p) :=
        pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub_m hp)).pos) _
      rw [one_le_div hpos]; linarith
    have hq_le_k : ∏ p ∈ (Finset.range (q k)).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ) ≤
        ∏ p ∈ k.primeFactors, ((p : ℚ) + 1) / (p : ℚ) := by
      refine finset_prod_le_of_subset_one_le_rat hsub_q fun p hp => ?_
      have hpQ : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      rw [one_le_div hpQ]; linarith
    have hprod_k_split : ∏ p ∈ k.primeFactors, ((p : ℚ) + 1) / (p : ℚ) =
        (∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) *
        (∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) := by
      rw [Finset.prod_sdiff hsub_m]
    rw [hprod_k_split] at hq_le_k
    have hnonneg : 0 ≤ (∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) *
        (∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) := by
      refine mul_nonneg ?_ hden_pos.le
      exact Finset.prod_nonneg fun p _ => div_nonneg (by positivity) (by positivity)
    calc ∏ p ∈ (Finset.range (q k)).filter Nat.Prime, ((p : ℚ) + 1) / (p : ℚ)
        ≤ 1 * ((∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) *
            (∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ))) := by linarith
      _ ≤ (∏ p ∈ m.primeFactors,
            ((p : ℚ) ^ (k.factorization p) + 1) / ((p : ℚ) ^ (k.factorization p))) *
          ((∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) *
            (∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ))) :=
          mul_le_mul_of_nonneg_right hm_ge1 hnonneg
      _ = _ := by ring
  have finish_of_us : (2 : ℚ) ≤ (usigma k : ℚ) / (k : ℚ) → 2 * k ≤ usigma k + ssigma k := by
    intro h2
    have hkQ : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [le_div_iff₀ hkQ] at h2
    have hnat : 2 * k ≤ usigma k := by exact_mod_cast h2
    omega
  set r := m.primeFactors.card
  have hm_pr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hm_prod_le : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
  -- Tier 1: r ≥ 12
  by_cases hr12 : 12 ≤ r
  · apply finish_of_us
    apply le_trans _ hus_lb
    have hden_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (hm_pr p hp).pos
        positivity
    rw [le_div_iff₀ hden_pos]
    have h2pow : 2 ^ (4 * r - 11) < q k :=
      lt_of_le_of_lt ((prod_primes_ge_two_pow_large m.primeFactors hm_pr hr12).trans hm_prod_le)
        hm_lt_q
    have hharm := prod_one_add_inv_ge_harmonic h2pow
    have hsq := prod_one_add_inv_sq_le m.primeFactors hm_pr (by omega)
    have hsub : ((4 * r - 11 : ℕ) : ℚ) = 4 * (r : ℚ) - 11 := by
      rw [Nat.cast_sub (by omega : 11 ≤ 4 * r)]; push_cast; rfl
    rw [hsub] at hharm
    have hlin : (2 * ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) ^ 2 ≤
        ((4 / 7 : ℚ) * (1 + (4 * (r : ℚ) - 11) / 2)) ^ 2 := by
      have hrQ : (12 : ℚ) ≤ r := by exact_mod_cast hr12
      have h1 : (2 * ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) ^ 2 ≤ 9 * (r : ℚ) := by
        calc (2 * ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) ^ 2
            = 4 * (∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) ^ 2 := by ring
          _ ≤ 4 * ((9 / 4 : ℚ) * (r : ℚ)) := by linarith
          _ = 9 * (r : ℚ) := by ring
      have h2 : 9 * (r : ℚ) ≤ ((4 / 7 : ℚ) * (1 + (4 * (r : ℚ) - 11) / 2)) ^ 2 := by
        nlinarith
      linarith
    have hnn_rhs : 0 ≤ (4 / 7 : ℚ) * (1 + (4 * (r : ℚ) - 11) / 2) := by
      have hrQ : (12 : ℚ) ≤ r := by exact_mod_cast hr12
      linarith
    have hle : 2 * ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) ≤
        (4 / 7 : ℚ) * (1 + (4 * (r : ℚ) - 11) / 2) := by
      nlinarith [sq_nonneg ((4 / 7 : ℚ) * (1 + (4 * (r : ℚ) - 11) / 2) -
        2 * ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ))]
    exact hle.trans hharm
  -- Now r ≤ 11
  have hr11 : r ≤ 11 := by omega
  -- Tier 2: q k > 2^27
  by_cases hq27 : 2 ^ 27 < q k
  · apply finish_of_us
    apply le_trans _ hus_lb
    have hden_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (hm_pr p hp).pos
        positivity
    rw [le_div_iff₀ hden_pos]
    have hharm := prod_one_add_inv_ge_harmonic hq27
    have h11 := prod_one_add_inv_le_first11_take hm_pr hr11 (by decide)
    have h58 : (58 / 7 : ℚ) = (4 / 7 : ℚ) * (1 + ((27 : ℕ) : ℚ) / 2) := by norm_num
    linarith [first11_bound]
  -- Tier 3: 734 ≤ q k ≤ 2^27
  by_cases hq734 : 734 ≤ q k
  · apply finish_of_us
    apply le_trans _ hus_lb
    have hden_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (hm_pr p hp).pos
        positivity
    rw [le_div_iff₀ hden_pos]
    have hr8 : r ≤ 8 := by
      by_contra h9
      have hge := prod_primes_ge_first11_take hm_pr (by omega : 9 ≤ r) (by decide)
      have hval : (first11Primes.take 9).prod = 223092870 := by decide
      omega
    have h8 := prod_one_add_inv_le_first11_take hm_pr hr8 (by decide)
    have hlb := prod_primes_ge_of_scaledLB hq734 (by decide) (by decide : 0 < 1000) tier3_check
    have hf8 := first8_bound
    linarith
  -- Tier 4: 150 ≤ q k ≤ 733
  by_cases hq150 : 150 ≤ q k
  · apply finish_of_us
    apply le_trans _ hus_lb
    have hden_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (hm_pr p hp).pos
        positivity
    rw [le_div_iff₀ hden_pos]
    have hr4 : r ≤ 4 := by
      by_contra h5
      have hge := prod_primes_ge_first11_take hm_pr (by omega : 5 ≤ r) (by decide)
      have hval : (first11Primes.take 5).prod = 2310 := by decide
      omega
    have h4 := prod_one_add_inv_le_first11_take hm_pr hr4 (by decide)
    have hlb := prod_primes_ge_of_scaledLB hq150 (by decide) (by decide : 0 < 35) tier4_check
    have hf4 := first4_bound
    linarith
  -- Tier 5: 79 ≤ q k ≤ 149
  by_cases hq79 : 79 ≤ q k
  · apply finish_of_us
    apply le_trans _ hus_lb
    have hden_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (hm_pr p hp).pos
        positivity
    rw [le_div_iff₀ hden_pos]
    have hr3 : r ≤ 3 := by
      by_contra h4
      have hge := prod_primes_ge_first11_take hm_pr (by omega : 4 ≤ r) (by decide)
      have hval : (first11Primes.take 4).prod = 210 := by decide
      omega
    have h3 := prod_one_add_inv_le_first11_take hm_pr hr3 (by decide)
    have hlb := prod_primes_ge_of_scaledLB hq79 (by decide) (by decide : 0 < 5) tier5_check
    have hf3 := first3_bound
    linarith
  -- Tier 6: q k < 79 (exact finite check!)
  have hq_lt79 : q k < 79 := by omega
  have hq_mem : q k ∈ primesLt79 := by
    simp only [primesLt79, primesListFast, List.mem_filter, List.mem_range]
    exact ⟨hq_lt79, (isPrimeFast_iff (by omega)).mpr hq_prime⟩
  have hchk_bool : smallQMCheckFast (q k) m = true := by
    have hall := List.all_eq_true.mp smallQM_all_ok_fast (q k) hq_mem
    have hm_ok := List.all_eq_true.mp hall m (List.mem_range.mpr hm_lt_q)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with hlt2 | hok
    · omega
    · exact hok
  simp only [smallQMCheckFast, decide_eq_true_eq] at hchk_bool
  -- Bridge the fast computable lists to Finsets
  set mpf := primesLt79.filter (fun p => decide (m % p = 0))
  have hmpf_nodup : mpf.Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  have hmpf_fin : mpf.toFinset = m.primeFactors := by
    ext p
    simp only [mpf, primesLt79, primesListFast, List.mem_toFinset, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp79, hpf⟩, hmod⟩
      exact ⟨(isPrimeFast_iff (by omega)).mp hpf, Nat.dvd_of_mod_eq_zero hmod, by omega⟩
    · rintro ⟨hp, hdvd, _⟩
      have hple : p ≤ m := Nat.le_of_dvd hm_pos hdvd
      exact ⟨⟨by omega, (isPrimeFast_iff (by omega)).mpr hp⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
  set c1 := primesLt79.filter (fun p => decide (p < q k) && decide (m % p ≠ 0))
  have hc1_nodup : c1.Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  set A := (Finset.range (q k)).filter (fun p => p.Prime ∧ ¬ p ∣ m)
  have hc1_fin : c1.toFinset = A := by
    ext p
    simp only [c1, A, primesLt79, primesListFast, List.mem_toFinset, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hp79, hpf⟩, hltq, hmod⟩
      exact ⟨hltq, (isPrimeFast_iff (by omega)).mp hpf, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩
    · rintro ⟨hltq, hp, hnd⟩
      exact ⟨⟨by omega, (isPrimeFast_iff (by omega)).mpr hp⟩, hltq,
        fun hmod => hnd (Nat.dvd_of_mod_eq_zero hmod)⟩
  have hradm_eq : mpf.prod = rad m := by
    unfold rad
    rw [← hmpf_fin]
    simpa using (List.prod_toFinset (fun p => p) hmpf_nodup).symm
  have hus2_eq : (mpf.map (fun p => p ^ (padicValFast p 7 m + 1) + 1)).prod =
      ∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) := by
    rw [← List.prod_toFinset (fun p => p ^ (padicValFast p 7 m + 1) + 1) hmpf_nodup, hmpf_fin]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [padicValFast_eq_factorization (hm_pr p hp) 7 m hm_pos (by omega), hfac_rel p (hsub_m hp)]
  have hss2_eq : (mpf.map (fun p => p + 1)).prod = ∏ p ∈ m.primeFactors, (p + 1) := by
    rw [← hmpf_fin, List.prod_toFinset _ hmpf_nodup]
  have hc1Num_eq : (c1.map (fun p => p + 1)).prod = ∏ p ∈ A, (p + 1) := by
    rw [← hc1_fin, List.prod_toFinset _ hc1_nodup]
  have hc1Den_eq : c1.prod = ∏ p ∈ A, p := by
    rw [← hc1_fin]
    simpa using (List.prod_toFinset (fun p => p) hc1_nodup).symm
  have hchk : 2 * (m * rad m) * (∏ p ∈ A, p) ≤
      (∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) + ∏ p ∈ m.primeFactors, (p + 1)) *
        (∏ p ∈ A, (p + 1)) := by
    simpa only [← hradm_eq, ← hus2_eq, ← hss2_eq, ← hc1Num_eq, ← hc1Den_eq] using hchk_bool
  set k2 := m * rad m
  have hk2_eq : k2 = ∏ p ∈ m.primeFactors, p ^ (k.factorization p) := by
    have hm_self : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
      (Nat.prod_factorization_pow_eq_self (by omega)).symm
    have hrad_m : rad m = ∏ p ∈ m.primeFactors, p := rfl
    calc k2 = (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) * (∏ p ∈ m.primeFactors, p) := by
            dsimp only [k2]; rw [← hm_self, hrad_m]
      _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p) * p) := by rw [← Finset.prod_mul_distrib]
      _ = ∏ p ∈ m.primeFactors, p ^ (k.factorization p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hfac_rel p (hsub_m hp), pow_succ]
  have hA_sub : A ⊆ k.primeFactors \ m.primeFactors := by
    intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_range] at hp
    refine Finset.mem_sdiff.mpr
      ⟨hsub_q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, hp.2.1⟩), ?_⟩
    simp [Nat.mem_primeFactors, hp.2.2]
  have hratio_ge : (((∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) +
        ∏ p ∈ m.primeFactors, (p + 1)) : ℕ) : ℚ) / (k2 : ℚ) *
      ∏ p ∈ A, ((p : ℚ) + 1) / (p : ℚ) ≤ ((usigma k + ssigma k : ℕ) : ℚ) / (k : ℚ) := by
    have hsplit_us : (usigma k : ℚ) / (k : ℚ) =
        ((∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) : ℕ) : ℚ) / (k2 : ℚ) *
        ∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) := by
      rw [hus_ratio, ← Finset.prod_sdiff hsub_m, mul_comm, hk2_eq]
      push_cast
      rw [Finset.prod_div_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpk := (Finset.mem_sdiff.mp hp).1
      have hpm := (Finset.mem_sdiff.mp hp).2
      have hmf0 : m.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hpm
        by_cases hdvd : p ∣ m
        · exact absurd ⟨Nat.prime_of_mem_primeFactors hpk, hdvd, by omega⟩ hpm
        · exact Nat.factorization_eq_zero_of_not_dvd hdvd
      rw [hfac_rel p hpk, hmf0, zero_add, pow_one]
    have hsplit_ss : (ssigma k : ℚ) / (k : ℚ) =
        ((∏ p ∈ m.primeFactors, (p + 1) : ℕ) : ℚ) / (k2 : ℚ) *
        ∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) := by
      rw [hss_ratio, ← Finset.prod_sdiff hsub_m, mul_comm, hk2_eq]
      push_cast
      rw [Finset.prod_div_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpk := (Finset.mem_sdiff.mp hp).1
      have hpm := (Finset.mem_sdiff.mp hp).2
      have hmf0 : m.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hpm
        by_cases hdvd : p ∣ m
        · exact absurd ⟨Nat.prime_of_mem_primeFactors hpk, hdvd, by omega⟩ hpm
        · exact Nat.factorization_eq_zero_of_not_dvd hdvd
      rw [hfac_rel p hpk, hmf0, zero_add, pow_one]
    have hsum : ((usigma k + ssigma k : ℕ) : ℚ) / (k : ℚ) =
        (((∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) +
          ∏ p ∈ m.primeFactors, (p + 1)) : ℕ) : ℚ) / (k2 : ℚ) *
        ∏ p ∈ k.primeFactors \ m.primeFactors, ((p : ℚ) + 1) / (p : ℚ) := by
      rw [Nat.cast_add, add_div, hsplit_us, hsplit_ss]
      push_cast
      ring
    rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine finset_prod_le_of_subset_one_le_rat hA_sub fun p hp => ?_
    have hpQ : (0 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
    rw [one_le_div hpQ]; linarith
  have hA_den_pos : (0 : ℚ) < ∏ p ∈ A, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
  have hk2_pos : (0 : ℚ) < k2 := by
    have : 0 < rad m := Finset.prod_pos fun p hp => (hm_pr p hp).pos
    exact_mod_cast Nat.mul_pos hm_pos this
  have hchkQ : (2 : ℚ) * k2 * (∏ p ∈ A, (p : ℚ)) ≤
      (((∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) +
        ∏ p ∈ m.primeFactors, (p + 1)) : ℕ) : ℚ) * (∏ p ∈ A, ((p : ℚ) + 1)) := by
    have h0 : ((2 * k2 * ∏ p ∈ A, p : ℕ) : ℚ) ≤
        (((∏ p ∈ m.primeFactors, (p ^ (k.factorization p) + 1) +
          ∏ p ∈ m.primeFactors, (p + 1)) * ∏ p ∈ A, (p + 1) : ℕ) : ℚ) := by
      exact_mod_cast hchk
    push_cast at h0 ⊢
    exact h0
  have h2le : (2 : ℚ) ≤ ((usigma k + ssigma k : ℕ) : ℚ) / (k : ℚ) := by
    refine le_trans ?_ hratio_ge
    rw [Finset.prod_div_distrib, div_mul_div_comm, le_div_iff₀ (mul_pos hk2_pos hA_den_pos)]
    linarith
  have hkQ : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [le_div_iff₀ hkQ] at h2le
  exact_mod_cast h2le

private theorem main_proof : ∀ k : ℕ, InA363082 k → 0 ≤ a k := by
  intro k hk
  have h := two_mul_le_usigma_add_ssigma hk
  unfold a
  omega

end OEISA325977Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a325977.main :=
  OEISA325977Proof.main_proof
