import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-! For a fixed odd core, bound the simple primes supplied by the unitary divisor
sum and by successors of other simple primes. A valuation at three controls
the remaining primes. Packing the resulting bounded number of factors also
bounds the binary component. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ (2^a + 1) * U)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ 3 ∣ p+1 ∧ ∃ q ∈ S, p ∣ q+1)).card ≤ K

-- The packing and support lemmas below are due to @MacChan1203 in
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R2.
-- A product estimate for positive integer denominators.
lemma packing_prod_bound (T : Finset ℕ) (m : ℕ)
    (hpos : ∀ x ∈ T, 0 < x) (hm : ∀ x ∈ T, m ≤ x) :
    (∏ x ∈ T, (x+1)) ≤ 2 ^ T.card * (∏ x ∈ T, x) ∧
    m * (∏ x ∈ T, (x+1)) ≤ (m + 2 ^ T.card) * (∏ x ∈ T, x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hposT : ∀ y ∈ T, 0 < y := fun y hy => hpos y (Finset.mem_insert_of_mem hy)
    have hmT : ∀ y ∈ T, m ≤ y := fun y hy => hm y (Finset.mem_insert_of_mem hy)
    have hxpos := hpos x (Finset.mem_insert_self x T)
    have hmx := hm x (Finset.mem_insert_self x T)
    obtain ⟨h₁, h₂⟩ := ih hposT hmT
    simp only [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ]
    constructor
    · calc
        _ ≤ (2*x) * (2 ^ T.card * (∏ y ∈ T, y)) :=
          Nat.mul_le_mul (by omega) h₁
        _ = _ := by ring
    · calc
        m * ((x + 1) * (∏ y ∈ T, (y+1))) =
            x * (m * (∏ y ∈ T, (y+1))) + m * (∏ y ∈ T, (y+1)) := by ring
        _ ≤ x * ((m + 2 ^ T.card) * (∏ y ∈ T, y)) +
            x * (2 ^ T.card * (∏ y ∈ T, y)) :=
          Nat.add_le_add (Nat.mul_le_mul_left x h₂) (Nat.mul_le_mul hmx h₁)
        _ = _ := by ring

lemma packing_min (T : Finset ℕ) (n d c : ℕ) (hcard : T.card ≤ n)
    (hd : 0 < d) (hpos : ∀ x ∈ T, 0 < x) (hne : T.Nonempty)
    (hbal : d * (∏ x ∈ T, (x+1)) = c * (∏ x ∈ T, x)) :
    ∃ m ∈ T, m ≤ d * 2^n := by
  let m := T.min' hne
  refine ⟨m, T.min'_mem hne, ?_⟩
  have hprod : 0 < ∏ x ∈ T, x := Finset.prod_pos hpos
  have hlt : (∏ x ∈ T, x) < (∏ x ∈ T, (x+1)) :=
    Finset.prod_lt_prod_of_nonempty hpos (fun x _ => Nat.lt_succ_self x) hne
  have hdc : d < c := by
    by_contra! h
    have hbad := Nat.mul_le_mul_right (∏ x ∈ T, x) h
    have hbad' : d * (∏ x ∈ T, (x+1)) ≤ d * (∏ x ∈ T, x) := by rw [hbal]; exact hbad
    exact (not_lt_of_ge hbad') (Nat.mul_lt_mul_of_pos_left hlt hd)
  have hpacking := (packing_prod_bound T m hpos (fun x hx => T.min'_le x hx)).2
  have hh : (m*c) * (∏ x ∈ T, x) ≤ (d * (m + 2 ^ T.card)) * (∏ x ∈ T, x) := by
    calc
      (m*c) * (∏ x ∈ T, x) = m * (c * (∏ x ∈ T, x)) := by ring
      _ = m * (d * (∏ x ∈ T, (x+1))) := by rw [hbal]
      _ = d * (m * (∏ x ∈ T, (x+1))) := by ring
      _ ≤ d * ((m + 2 ^ T.card) * (∏ x ∈ T, x)) := Nat.mul_le_mul_left d hpacking
      _ = _ := by ring
  have hc : m*c ≤ d * (m + 2 ^ T.card) := Nat.le_of_mul_le_mul_right hh hprod
  have hm : m ≤ d * 2 ^ T.card := by
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hdc)
    nlinarith only [h,hc]
  exact hm.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hcard))

-- Remove a small denominator and induct on the remaining number of factors.
lemma packing_bound (n D : ℕ) :
    ∃ B : ℕ, ∀ (T : Finset ℕ) (d c : ℕ), T.card ≤ n → 0 < d → d ≤ D →
      (∀ x ∈ T, 0 < x) →
      d * (∏ x ∈ T, (x+1)) = c * (∏ x ∈ T, x) → ∀ x ∈ T, x ≤ B := by
  induction n generalizing D with
  | zero =>
    refine ⟨0, ?_⟩
    intro T d c hn _ _ _ _ x hx
    have hemp : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hemp] at hx
  | succ n ih =>
    let M := D * 2^(n+1)
    obtain ⟨B, hB⟩ := ih (D * (M+1))
    refine ⟨max M B, ?_⟩
    intro T d c hn hd hD hpos hbal x hx
    obtain ⟨m, hm, hsmall⟩ := packing_min T (n+1) d c hn hd hpos ⟨x,hx⟩ hbal
    have hmM : m ≤ M := hsmall.trans (Nat.mul_le_mul_right _ hD)
    by_cases heq : x = m
    · exact heq ▸ hmM.trans (le_max_left _ _)
    · have hcard : (T.erase m).card ≤ n := by
        rw [Finset.card_erase_of_mem hm]
        omega
      have hprod1 := Finset.mul_prod_erase T (fun z : ℕ => z+1) hm
      have hprod2 := Finset.mul_prod_erase T (fun z : ℕ => z) hm
      have hred : (d*(m+1)) * (∏ z ∈ T.erase m, (z+1)) =
          (c*m) * (∏ z ∈ T.erase m, z) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, hprod1, hprod2]
        exact hbal
      exact (hB (T.erase m) (d*(m+1)) (c*m) hcard (by positivity)
        (Nat.mul_le_mul hD (Nat.add_le_add_right hmM 1))
        (fun z hz => hpos z (Finset.mem_of_mem_erase hz)) hred x
        (Finset.mem_erase.mpr ⟨heq,hx⟩)).trans (le_max_right _ _)

-- The primes outside the two counted classes each use at least one factor of three.
lemma support_count (T : Finset ℕ) (seed : ℕ)
    (hprime : ∀ q ∈ T, Nat.Prime q)
    (hsource : ∀ q ∈ T, q ∣ seed * (∏ y ∈ T, (y + 1))) :
    T.card ≤ (T.filter (fun q => ¬ 3 ∣ q + 1 ∧ q ∣ seed)).card +
      (T.filter (fun q => ¬ 3 ∣ q + 1 ∧ ∃ y ∈ T, q ∣ y + 1)).card +
      ∑ x ∈ T, (x + 1).factorization 3 := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  by_cases hthree : 3 ∣ q + 1
  · have hone : 1 ≤ (q + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp (by simpa using hthree)
    omega
  · rcases (hprime q hq).dvd_mul.mp (hsource q hq) with hseed | hprod
    · simp [hthree, hseed]
      omega
    · obtain ⟨y, hy, hqy⟩ := (Prime.dvd_finsetProd_iff (hprime q hq).prime (fun y => y + 1)).mp hprod
      have hex : ∃ y ∈ T, q ∣ y + 1 := ⟨y, hy, hqy⟩
      simp [hthree, hex]
      omega

-- Each successor divisible by three uses part of the fixed core valuation.
-- The squarefree product on the right can supply at most one additional three.
private lemma three_budget {a c u : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (E : u * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p)) :
    ∑ p ∈ S, (p+1).factorization 3 ≤ c.factorization 3 + 1 := by
  have hprod : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have hsucc : (∏ p ∈ S, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.succ_ne_zero
  have hS : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
    calc
      _ = ∑ p ∈ S, (if p = 3 then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p h
        simp [(hp p h).factorization, Finsupp.single_apply]
      _ ≤ 1 := by by_cases h : 3 ∈ S <;> simp [h]
  have v := congrArg (fun n : ℕ => n.factorization 3) E
  simp only [Nat.factorization_mul hu hsucc, Nat.factorization_mul (by positivity : 2*(2^a*c) ≠ 0) hprod,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : 2^a*c ≠ 0),
    Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) hc, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p (_ : p ∈ S) => p.succ_ne_zero),
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization, Finsupp.single_apply] at v
  norm_num at v
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H1 := by
  intro hseed hshift c odd powerful outside
  obtain ⟨K, seed⟩ := hseed c odd powerful outside
  obtain ⟨L, shift⟩ := hshift c odd powerful outside
  let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hU : 0 < U := Finset.prod_pos fun q _ => by positivity
  have hc : c ≠ 0 := by obtain ⟨k, hk⟩ := odd; omega
  obtain ⟨B, bound⟩ := packing_bound (K + L + (c.factorization 3 + 1) + 1) U
  apply (Set.finite_Iic B).subset
  rintro a ⟨ha, S, hcard, hrange, hp, E⟩
  have hsplit := Core19181.sigma_power_two_times (show 0 < a by omega) odd hc
  rw [hsplit] at hrange E
  rw [show (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) from
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)] at E
  change ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) at E
  have primes (p : ℕ) (h : p ∈ S) := (hp p h).1
  have h₁ := seed a S ha hcard hrange hp E
  have h₂ := shift a S ha hcard hrange hp E
  have h₃ := three_budget hc (Nat.mul_ne_zero (Nat.succ_ne_zero _) hU.ne') primes E
  have count := support_count S ((2^a+1)*U) primes (by
    intro p h
    rw [E]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun z : ℕ => z) h) _)
  have hs : S.card ≤ K + L + (c.factorization 3 + 1) :=
    count.trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
  have hnot : 2^a ∉ S := fun h => (hp _ h).2 (dvd_mul_right _ _)
  have size : (insert (2^a) S).card ≤ K + L + (c.factorization 3 + 1) + 1 := by
    simpa only [Finset.card_insert_of_notMem hnot, Nat.add_le_add_iff_right] using hs
  have pos (x : ℕ) (hx : x ∈ insert (2^a) S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · positivity
    · exact (primes x h).pos
  have packed : U * (∏ x ∈ insert (2^a) S, (x+1)) = (2*c) * (∏ x ∈ insert (2^a) S, x) := by
    simp only [Finset.prod_insert hnot]
    linear_combination E
  exact a.lt_two_pow_self.le.trans
    (bound _ U (2*c) size hU le_rfl pos packed _ (Finset.mem_insert_self _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1
