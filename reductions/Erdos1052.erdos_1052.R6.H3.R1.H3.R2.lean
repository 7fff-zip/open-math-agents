import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1
import Mathlib

/-! A prime-count reduction for unitary perfect numbers in Frei's family. -/
namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2

/-- Bound the number of odd primes occurring to the first power in a balanced profile.
These bases are all congruent to one modulo six, and their reciprocal contributions
have only first-power decay. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    (s.filter fun p => e p = 1).card ≤ B

/-- With the first-power count bounded, bound the number of repeated odd primes.
A repeated component contributes at most the reciprocal of the square of its base
to the abundancy increment, and its successor can supply odd prime factors to
other components in the integer balance. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    (s.filter fun p => e p = 1).card ≤ B →
    (s.filter fun p => 2 ≤ e p).card ≤ C

-- The fixed-cardinality argument is adapted from the R1 reduction by adammcarter.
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

private lemma clear_abundancy {a : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hp : ∀ p ∈ s, p.Prime)
    (h : ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
      (∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹)) = 2) :
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) =
      2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) := by
  have hfactor (x : ℚ) (hx : x ≠ 0) : 1 + x⁻¹ = (1 + x) / x := by
    field_simp
    ring
  have h2 : (2 : ℚ) ^ a ≠ 0 := by positivity
  rw [hfactor _ h2, Finset.prod_congr rfl (fun p hp' =>
    hfactor _ (pow_ne_zero _ (by exact_mod_cast (hp p hp').ne_zero))),
    Finset.prod_div_distrib, div_mul_div_comm, div_eq_iff] at h
  · rw [pow_succ]
    exact_mod_cast (show ((1 : ℚ) + 2 ^ a) * (∏ p ∈ s, (1 + (p : ℚ) ^ e p)) =
      (2 ^ a * 2) * (∏ p ∈ s, (p : ℚ) ^ e p) by
        rw [h]
        ring)
  · exact mul_ne_zero h2 (Finset.prod_ne_zero_iff.mpr fun p hp' =>
      pow_ne_zero _ (by exact_mod_cast (hp p hp').ne_zero))

private lemma even_card_of_balance {a : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (ha : Even a) (hmod : ∀ p ∈ s, p ^ e p % 6 = 1)
    (h : (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) =
      2 ^ (a + 1) * (∏ p ∈ s, p ^ e p)) : Even s.card := by
  have hres : ∀ p ∈ s, (p : ZMod 3) ^ e p = 1 := by
    intro p hp
    have hm : p ^ e p % 3 = 1 := by have := hmod p hp; omega
    have he : p ^ e p ≡ 1 [MOD 3] := hm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have h2 : (2 : ZMod 3) ^ a = 1 := by
    obtain ⟨j, rfl⟩ := ha
    rw [← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) h
  push_cast at hcast
  rw [Finset.prod_congr rfl hres, Finset.prod_const_one,
    Finset.prod_congr rfl (fun p hp => congrArg (fun x : ZMod 3 => 1 + x) (hres p hp)),
    Finset.prod_const, pow_succ, h2] at hcast
  have hk : (2 : ZMod 3) ^ s.card = 1 := by
    change (1 + 1 : ZMod 3) * (1 + 1) ^ s.card = 1 * 2 * 1 at hcast
    have hneq : (2 : ZMod 3) ≠ 0 := by decide
    rw [show (1 + 1 : ZMod 3) = 2 by decide, one_mul, mul_one] at hcast
    exact mul_left_cancel₀ hneq (hcast.trans (mul_one _).symm)
  rcases Nat.even_or_odd s.card with he | ⟨j, hj⟩
  · exact he
  · exfalso
    rw [hj, pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul] at hk
    exact (by decide : (2 : ZMod 3) ≠ 1) hk

private lemma valuation_balance {a : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (ha : 0 < a) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (h : (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) =
      2 ^ (a + 1) * (∏ p ∈ s, p ^ e p)) :
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 := by
  have hprod₁ : (∏ p ∈ s, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hprod₂ : (∏ p ∈ s, p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs p hp).1.ne_zero
  have hseed : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    omega
  have hzero : ∀ p ∈ s, (p ^ e p).factorization 2 = 0 := by
    intro p hp
    rw [(hs p hp).1.factorization_pow, Finsupp.single_apply]
    simp [(hs p hp).2]
  have hv := congrArg (fun m : ℕ => m.factorization 2) h
  simp only [Nat.factorization_mul (by positivity : 1 + 2 ^ a ≠ 0) hprod₁,
    Nat.factorization_mul (by positivity : (2 : ℕ) ^ (a + 1) ≠ 0) hprod₂,
    Finsupp.add_apply, Nat.factorization_prod_apply (fun p _ => by positivity :
      ∀ p ∈ s, 1 + p ^ e p ≠ 0),
    Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hs p hp).1.ne_zero),
    hseed, Nat.prime_two.factorization_pow, Finsupp.single_eq_same, zero_add] at hv
  rwa [Finset.sum_eq_zero hzero, add_zero] at hv

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H3 := by
  rintro ⟨B, hB⟩ hrep
  obtain ⟨C, hC⟩ := hrep B
  have hfinite := Set.Finite.biUnion (Set.finite_le_nat (B + C + 1)) fun k _ =>
    (finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)
  refine hfinite.subset ?_
  rintro n ⟨hn, ha, ha50, hstruct, hrat, hmin, _⟩
  let s := n.primeFactors.erase 2
  let e := n.factorization
  let a := padicValNat 2 n
  have hn0 := hn.2.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < e p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1) := by
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2, hexp p hpn, hstruct p hp⟩
  have hbal := clear_abundancy (fun p hp => (hs p hp).1) hrat
  have heven := even_card_of_balance ha (fun p hp => (hs p hp).2.2.2.2.1) hbal
  have hmin6 : 6 ≤ s.card := by
    obtain ⟨j, hj⟩ := heven
    change 5 ≤ s.card at hmin
    omega
  have hval := valuation_balance (show 0 < a from lt_of_lt_of_le (by decide) ha50)
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩) hbal
  have hb := hB a s e ha ha50 hmin6 heven hs hbal hval
  have hc := hC a s e ha ha50 hmin6 heven hs hbal hval hb
  have hpartition :
      s.filter (fun p => ¬ e p = 1) = s.filter (fun p => 2 ≤ e p) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun hp => by have := (hs p hp).2.2.1; omega
  have hpart := Finset.card_filter_add_card_filter_not (s := s) (fun p => e p = 1)
  rw [hpartition] at hpart
  have hoddCard : s.card ≤ B + C := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat
      (show 1 ≤ a from le_trans (by decide) ha50), hn0⟩
  have h2exp : e 2 = a := Nat.factorization_def n Nat.prime_two
  have hcard : n.primeFactors.card ≤ B + C + 1 := by
    have hc' := Finset.card_erase_of_mem h2mem
    change s.card = n.primeFactors.card - 1 at hc'
    omega
  have hinj : Set.InjOn (fun p => p ^ e p) n.primeFactors := by
    intro p hp q hq heq
    have hp' := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have hq' := Nat.primeFactors_prime_pow (hexp q hq).ne' (Nat.prime_of_mem_primeFactors hq)
    rw [show p ^ e p = q ^ e q from heq, hq'] at hp'
    exact (Finset.singleton_inj.mp hp').symm
  have hreal : (∏ p ∈ s, (1 + ((p : ℝ) ^ e p)⁻¹)) *
      (1 + ((2 : ℝ) ^ a)⁻¹) = 2 := by
    rw [mul_comm]
    have hcast := congrArg (fun r : ℚ => (r : ℝ)) hrat
    push_cast at hcast
    exact hcast
  refine Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hcard, ?_⟩
  refine ⟨n.primeFactors.image (fun p => p ^ e p), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Finset.card_image_of_injOn hinj
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    push_cast
    rw [← Finset.prod_erase_mul _ _ h2mem, h2exp]
    exact hreal
  · change ∏ q ∈ n.primeFactors.image (fun p => p ^ e p), q = n
    rw [Finset.prod_image hinj]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2
