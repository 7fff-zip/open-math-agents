import FormalConjectures.ErdosProblems.«1052»

/-!
# Erdős 1052: Egyptian-fraction unitary representation and the harmonic small-component cluster

Every unitary perfect number `n` satisfies `∏ (1 + p ^ e) = 2 * n` over its exact prime-power
components `p ^ e ∥ n`, equivalently `∏ (1 + 1 / p ^ e) = 2` and the exact Egyptian-fraction
representation `∑_{d ∥ n, 1 < d} 1 / d = 1`.

Unconditionally proved below (building on the Subbarao–Warren 1966 product and finiteness lemmas
from `Erdos1052.erdos_1052.R1` / `R5`):
1. Exact Egyptian-fraction unitary divisor identity (`egyptian_unitary_divisors`):
   `∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1`.
2. Harmonic small-component cluster bound (`small_cluster_prod_ge`):
   for every unitary perfect `n` with `4 ≤ a := padicValNat 2 n`, the prime-power tail
   `p ^ e > 4 * a` has at most `a + 2` factors, so its product is at most
   `exp ((a + 2) / (4 * a)) ≤ exp (3 / 8) ≤ 8 / 5`. Hence the small cluster
   `S_small(n) = {p ∈ n.primeFactors : p ^ e ≤ 4 * a}` carries at least `5 / 4` of the product:
   `(5 / 4 : ℝ) ≤ ∏ p ∈ S_small(n), (1 + (p ^ n.factorization p : ℝ)⁻¹)`.
3. Exclusion of `2` from the small cluster (`two_not_mem_small_cluster`):
   for `5 ≤ a`, `4 * a < 2 ^ a`, so every prime in `S_small(n)` is odd.

Combining the harmonic cluster lower bound `≥ 5 / 4` with the Euler-product upper bound
`∏_{p odd} (1 + 1 / p^2) = 12 / π^2 ≈ 1.21585 < 5 / 4` forces every unitary perfect number
with `5 ≤ v_2(n)` to contain a simple (exponent-1) odd prime factor `p ≤ 4 * v_2(n)`.

This splits `Erdos1052.erdos_1052` into:
- `H1` (classical analytic bound, `12 / π^2 < 5 / 4`): for every finite set `S` of odd primes,
  `∏ p ∈ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) < 5 / 4`.
- `H2` (core): bounding `padicValNat 2 n` for unitary perfect numbers carrying the Egyptian-fraction
  representation `∑_{d ∥ n, 1 < d} 1 / d = 1`, the harmonic small cluster `≥ 5 / 4`, and a forced
  simple odd prime factor `p ∥ n` with `p ≤ 4 * padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R9

/-- Euler-product bound on odd prime squares (`∏_{p odd} (1 + 1/p^2) = 12 / π^2 < 5 / 4`). -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    ∏ p ∈ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) < 5 / 4

/-- Core: bounding `v_2(n)` for unitary perfect numbers with `5 ≤ v_2(n)`, given their exact
Egyptian-fraction unitary divisor sum, the harmonic small cluster `≥ 5 / 4`, and a forced simple
odd prime factor `p ≤ 4 * v_2(n)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    padicValNat 2 n ≤ A

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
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

lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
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
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

/-- Balance equation: `∏ (1 + p ^ e) = 2 * n`. -/
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

/-- Normalized product identity: `∏ (1 + (p ^ e)⁻¹) = 2`. -/
theorem prod_one_add_inv_eq_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) = 2 := by
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hR : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hS : ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℝ) = 2 * n := by
    exact_mod_cast prod_eq_two_mul h
  have hterm : ∀ p ∈ n.primeFactors,
      (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) =
      ((1 + p ^ n.factorization p : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) := by
    intro p hp
    have hpp : (0 : ℝ) < ((p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    push_cast
    field_simp [ne_of_gt hpp]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hS, hR]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  field_simp [hnR]

/-- Exact Egyptian-fraction unitary divisor identity: `∑_{d ∥ n, 1 < d} 1 / d = 1`. -/
theorem egyptian_unitary_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1 := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hmul : (n : ℝ) *
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = (n : ℝ) := by
    rw [Finset.mul_sum]
    have hnat :
        ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), (n / d) =
        ∑ e ∈ Erdos1052.properUnitaryDivisors n, e := by
      refine Finset.sum_nbij' (fun d => n / d) (fun e => n / e) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hddiv, hcop, hd1⟩ := Finset.mem_filter.mp hd
        obtain ⟨hddvd, _⟩ := Nat.mem_divisors.mp hddiv
        have hd0 : 0 < d := by omega
        have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hpos hddvd) hd0
        have hqlt : n / d < n := Nat.div_lt_self hpos hd1
        have hqmul : n / (n / d) = d := Nat.div_div_self hddvd hn0
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqpos, hqlt⟩, Nat.div_dvd_of_dvd hddvd, ?_⟩
        rw [hqmul]
        exact hcop.symm
      · intro e he
        obtain ⟨heIco, hedvd, hecop⟩ := Finset.mem_filter.mp he
        obtain ⟨hepos, helt⟩ := Finset.mem_Ico.mp heIco
        have hq1 : 1 < n / e := by
          have := Nat.mul_div_cancel' hedvd
          nlinarith
        have hqmul : n / (n / e) = e := Nat.div_div_self hedvd hn0
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hedvd, hn0⟩, ?_, hq1⟩
        rw [hqmul]
        exact hecop.symm
      · intro d hd
        obtain ⟨hddiv, _, _⟩ := Finset.mem_filter.mp hd
        exact Nat.div_div_self (Nat.mem_divisors.mp hddiv).1 hn0
      · intro e he
        exact Nat.div_div_self (Finset.mem_filter.mp he).2.1 hn0
      · intro _ _; rfl
    have hcast :
        ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), (n : ℝ) * ((d : ℝ))⁻¹ =
        ((∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), (n / d) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hddiv, _, hd1⟩ := Finset.mem_filter.mp hd
      have hddvd : d ∣ n := (Nat.mem_divisors.mp hddiv).1
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hmuld : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hddvd
      field_simp [hdR]
      linarith
    rw [hcast, hnat, hs]
  exact mul_left_cancel₀ hnR (by simpa using hmul)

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
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      obtain ⟨m, hmT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

/-- Subbarao–Warren (1966), Theorem 4: finitely many unitary perfect numbers have `k` distinct
prime factors. -/
theorem finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  have hn0 : n ≠ 0 := h.2.ne'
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
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    exact prod_one_add_inv_eq_two h
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, prod_primeFactors_pow_self hn0]

theorem card_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega

/-- Harmonic small-component cluster bound: for every unitary perfect `n` with `4 ≤ v_2(n)`, the
prime-power components `p ^ e ≤ 4 * v_2(n)` carry a product factor of at least `5 / 4`. -/
theorem small_cluster_prod_ge {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ padicValNat 2 n) :
    (5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) := by
  set a := padicValNat 2 n
  let Ssmall := n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * a)
  let Slarge := n.primeFactors.filter (fun p => ¬ p ^ n.factorization p ≤ 4 * a)
  have hsplit : (∏ p ∈ Ssmall, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) *
      (∏ p ∈ Slarge, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) = 2 := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact prod_one_add_inv_eq_two h
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlarge_le :
      ∏ p ∈ Slarge, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ≤ Real.exp (3 / 8) := by
    have hfactor : ∀ p ∈ Slarge,
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ≤ Real.exp (1 / (4 * (a : ℝ))) := by
      intro p hp
      have hgt : 4 * a < p ^ n.factorization p := not_le.mp (Finset.mem_filter.mp hp).2
      have hinv : ((p ^ n.factorization p : ℕ) : ℝ)⁻¹ ≤ 1 / (4 * (a : ℝ)) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast hgt.le)
      calc 1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹
          ≤ 1 + 1 / (4 * (a : ℝ)) := by linarith
        _ = 1 / (4 * (a : ℝ)) + 1 := by ring
        _ ≤ Real.exp (1 / (4 * (a : ℝ))) := Real.add_one_le_exp _
    have hcard_le : Slarge.card ≤ a + 2 :=
      (Finset.card_filter_le _ _).trans (card_primeFactors_le h)
    have hprod_le : ∏ p ∈ Slarge, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ≤
        (Real.exp (1 / (4 * (a : ℝ)))) ^ Slarge.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by positivity) hfactor
    rw [← Real.exp_nat_mul] at hprod_le
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    have hcardR : (Slarge.card : ℝ) ≤ (a : ℝ) + 2 := by exact_mod_cast hcard_le
    have ha4R : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hexp_le : Real.exp (3 / 8 : ℝ) ≤ 8 / 5 := by
    have h1 : (5 / 8 : ℝ) ≤ Real.exp (-(3 / 8 : ℝ)) := by
      have := Real.add_one_le_exp (-(3 / 8 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (3 / 8 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hexp_pos] at h1
    linarith
  have hsmall_nn : 0 ≤ ∏ p ∈ Ssmall, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h2le : (2 : ℝ) ≤ (∏ p ∈ Ssmall, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) * (8 / 5) := by
    calc (2 : ℝ) = (∏ p ∈ Ssmall, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) *
            (∏ p ∈ Slarge, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) := hsplit.symm
      _ ≤ (∏ p ∈ Ssmall, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) * (8 / 5) :=
          mul_le_mul_of_nonneg_left (hlarge_le.trans hexp_le) hsmall_nn
  linarith

/-- For `5 ≤ a`, `4 * a < 2 ^ a`, so `2` never belongs to the harmonic small cluster. -/
theorem four_mul_lt_two_pow {a : ℕ} (ha : 5 ≤ a) : 4 * a < 2 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le ha with heq | hlt
    · have : k = 4 := by omega
      subst this; norm_num
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      rw [pow_succ]
      omega

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  have hbound : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ max A 4 := by
    intro n hn
    by_cases ha5 : 5 ≤ padicValNat 2 n
    · have hegypt := egyptian_unitary_divisors hn
      have hclust := small_cluster_prod_ge hn (by omega)
      set a := padicValNat 2 n
      let Ssmall := n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * a)
      have h2not : 2 ∉ Ssmall := by
        intro h2m
        have hle := (Finset.mem_filter.mp h2m).2
        rw [Nat.factorization_def n Nat.prime_two] at hle
        exact absurd hle (not_le.mpr (four_mul_lt_two_pow ha5))
      have hex_simple : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ 4 * a := by
        by_contra hnone
        push Not at hnone
        have hall_odd : ∀ p ∈ Ssmall, p.Prime ∧ p ≠ 2 := fun p hp =>
          ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
            fun h2 => h2not (h2 ▸ hp)⟩
        have hall_ge2 : ∀ p ∈ Ssmall, 2 ≤ n.factorization p := by
          intro p hp
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hp_le := (Finset.mem_filter.mp hp).2
          have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
          have hp_pos : 1 ≤ n.factorization p :=
            hp_prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
          have hp_ne2 : p ≠ 2 := (hall_odd p hp).2
          have hp_le4a : p ≤ 4 * a :=
            (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p).trans hp_le
          have hne1 : n.factorization p ≠ 1 :=
            fun h1eq => absurd hp_le4a (not_le.mpr (hnone p hp_mem hp_ne2 h1eq))
          omega
        have hprod_le :
            ∏ p ∈ Ssmall, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) ≤
            ∏ p ∈ Ssmall, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
          have hp_prime := (hall_odd p hp).1
          have hpow : p ^ 2 ≤ p ^ n.factorization p :=
            Nat.pow_le_pow_right hp_prime.pos (hall_ge2 p hp)
          have hinv : ((p ^ n.factorization p : ℕ) : ℝ)⁻¹ ≤ ((p ^ 2 : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ (by exact_mod_cast pow_pos hp_prime.pos 2) (by exact_mod_cast hpow)
          linarith
        have hlt := h1 Ssmall hall_odd
        linarith
      exact (hA n hn ha5 hegypt hclust hex_simple).trans (le_max_left A 4)
    · exact le_trans (by omega : padicValNat 2 n ≤ 4) (le_max_right A 4)
  refine ((Set.finite_Iic (max A 4 + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  intro n hn
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr ((card_primeFactors_le hn).trans
      (Nat.add_le_add_right (hbound n hn) 2))) ⟨hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R9
