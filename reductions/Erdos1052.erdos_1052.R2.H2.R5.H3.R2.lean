import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-! For the largest prime q of the seed, (q+1)/2 is odd. Its part outside
the fixed core is a product of distinct simple primes. A bound for the
smaller member of every pair leaves at most one large factor r. After
removing r the remaining cofactor d ranges over a fixed finite set. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2

/-- Bound the smaller of two simple prime divisors of the half-shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      (∀ t ∈ (2 ^ a + 1).primeFactors, t ≤ q) →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ (q + 1) / 2 → r ∣ (q + 1) / 2 →
        min p r ≤ B

/-- For each fixed odd cofactor, bound the simple prime in the linear relation. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ d : ℕ, Odd d → ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      (∀ t ∈ (2 ^ a + 1).primeFactors, t ≤ q) →
      ∀ r ∈ S, ¬ r ∣ 2 ^ a + 1 → q + 1 = 2 * d * r → r ≤ N

lemma split_divisor {c x : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p) (hx : x ∣ c * ∏ p ∈ S, p) :
    ∃ d, d ∣ c ∧ ∃ T ⊆ S, x = d * ∏ p ∈ T, p := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simpa using hx, ∅, by simp, by simp⟩
  | @insert p S hnot ih =>
    have hprime := hp p (Finset.mem_insert_self ..)
    have hps (t) (ht : t ∈ S) := hp t (Finset.mem_insert_of_mem ht)
    rw [Finset.prod_insert hnot, ← Nat.mul_left_comm] at hx
    by_cases hd : p ∣ x
    · obtain ⟨y, rfl⟩ := hd
      obtain ⟨d, hdc, T, hT, hy⟩ := ih hps (Nat.dvd_of_mul_dvd_mul_left hprime.pos hx)
      refine ⟨d, hdc, insert p T, Finset.insert_subset_insert _ hT, ?_⟩
      rw [Finset.prod_insert (fun h => hnot (hT h)), hy]
      ac_rfl
    · obtain ⟨d, hdc, T, hT, he⟩ := ih hps
        ((hprime.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left hx)
      exact ⟨d, hdc, T, hT.trans (Finset.subset_insert ..), he⟩

private lemma small_product {T : Finset ℕ} {B : ℕ}
    (h : ∀ p ∈ T, 0 < p ∧ p ≤ B) : (∏ p ∈ T, p) ≤ B.factorial := by
  have sub : T ⊆ Finset.Ico 1 (B+1) := fun p hp =>
    Finset.mem_Ico.mpr ⟨(h p hp).1, Nat.lt_succ_of_le (h p hp).2⟩
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  rw [← Finset.prod_Ico_id_eq_factorial]
  exact Finset.prod_dvd_prod_of_subset _ _ _ sub

private lemma half_shift_odd {a q : ℕ} (ha : 4 ∣ a) (hp : q.Prime)
    (ho : Odd q) (hd : q ∣ 2 ^ a + 1) : Odd ((q+1)/2) := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hz
  have hs : ((2 : ZMod q) ^ (2*k)) ^ 2 = -1 := by
    rw [← pow_mul, show 2*k*2 = 4*k by omega]
    exact eq_neg_of_add_eq_zero_left hz
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  rw [Nat.odd_iff] at ho ⊢
  omega

private lemma cancel_twos {a c x : ℕ} {S : Finset ℕ} (ho : Odd x)
    (hd : x ∣ (2 * (2^a*c)) * ∏ p ∈ S, p) : x ∣ c * ∏ p ∈ S, p := by
  have hcop := ho.coprime_two_right.pow_right (a+1)
  apply hcop.dvd_of_dvd_mul_left
  convert hd using 1
  rw [pow_succ]
  ac_rfl

/-- The square exclusion follows the cancellation argument of
R2.H2.R1.H3.R2, specialized to a prime already known to lie in S. -/
private lemma simple_factor_not_repeated {p a c : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpc : ¬ p ∣ 2^a*c) (hp2 : p ≠ 2)
    (hs : ∀ t ∈ S, Nat.Prime t) (hm : p ∈ S) :
    ¬ p*p ∣ (2*(2^a*c)) * ∏ t ∈ S, t := by
  intro h
  have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right
    (hp.coprime_iff_not_dvd.mpr hpc)
  have hsquare := (cop.mul_left cop).dvd_of_dvd_mul_left h
  rw [← Finset.mul_prod_erase S (fun t => t) hm] at hsquare
  have hrest := Nat.dvd_of_mul_dvd_mul_left hp.pos hsquare
  obtain ⟨t, ht, hpt⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hrest
  exact (Finset.ne_of_mem_erase ht)
    ((Nat.prime_dvd_prime_iff_eq hp (hs t (Finset.mem_of_mem_erase ht))).mp hpt).symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H3 := by
  classical
  intro pairs linear c hc powerful
  obtain ⟨B, hB⟩ := pairs c hc powerful
  let N (d : ℕ) := if hd : Odd d then (linear c hc powerful d hd).choose else 0
  have hN (d : ℕ) (hd : Odd d) := (linear c hc powerful d hd).choose_spec
  let D := c * B.factorial
  let L := (Finset.range (D+1)).sup N
  let Q := max c (2*D*(L+1))
  refine ⟨c * Q.factorial, ?_⟩
  intro a S b u ha hcard hsub hpr E hfour hnon _
  let seed := 2^a+1
  have hs : ∀ p ∈ S, Nat.Prime p := fun p hp => (hpr p hp).1
  have hpos : 0 < a := by omega
  have seed_u : seed ∣ u := FixedCoreBudget.seed_dvd_u hpos hc
  have seed_odd : Odd seed := (even_two.pow_of_ne_zero hpos.ne').add_one
  have seed_budget := cancel_twos seed_odd (E ▸ seed_u.mul_right (∏ p ∈ S, (1+p)))
  have non : seed.primeFactors.Nonempty := by
    obtain ⟨p, hp⟩ := hnon
    exact ⟨p, (Finset.mem_filter.mp hp).1⟩
  let q := seed.primeFactors.max' non
  have hqm : q ∈ seed.primeFactors := Finset.max'_mem _ _
  have hmax : ∀ t ∈ seed.primeFactors, t ≤ q := fun t ht => Finset.le_max' _ t ht
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
  have bound : q ≤ Q := by
    rcases FixedCoreBudget.seed_prime_cases hpos hs seed_u E hqp hqd with hqc | hqS
    · exact (Nat.le_of_dvd hc.pos hqc).trans (le_max_left ..)
    have hqo := hqp.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hqS)).1; omega)
    let x := (q+1)/2
    have hxodd : Odd x := half_shift_odd hfour hqp hqo hqd
    have hx : q+1 = 2*x := by
      dsimp [x]
      rw [Nat.odd_iff] at hqo
      omega
    have shift : q+1 ∣ ∏ p ∈ S, (1+p) := by
      simpa only [Nat.add_comm q 1] using Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hqS
    have xshift : x ∣ q+1 := ⟨2, by rw [hx, mul_comm]⟩
    have xb := cancel_twos hxodd (E ▸ (xshift.trans shift).mul_left u)
    obtain ⟨e, he, T, hTS, hT⟩ := split_divisor hs xb
    have hec := Nat.le_of_dvd hc.pos he
    have divides (p) (hp : p ∈ T) : p ∣ x := by
      rw [hT]
      exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp).mul_left e
    apply le_trans _ (le_max_right c _)
    by_cases large : ∃ r ∈ T, B < r
    · obtain ⟨r, hr, hBr⟩ := large
      let d := e * ∏ p ∈ T.erase r, p
      have hxr : x = d*r := by
        rw [hT, ← Finset.mul_prod_erase T (fun p => p) hr]
        dsimp [d]
        ac_rfl
      have dbound : d ≤ D := by
        apply Nat.mul_le_mul hec (small_product ?_)
        intro p hp
        obtain ⟨hne, hpm⟩ := Finset.mem_erase.mp hp
        have hb := hB a S ha hcard hsub hpr E hfour q hqS hqd hmax
          p (hTS hpm) r (hTS hr) hne (divides p hpm) (divides r hr)
        exact ⟨(hs p (hTS hpm)).pos, by omega⟩
      have hdodd := hxodd.of_dvd_nat (show d ∣ x from ⟨r, hxr⟩)
      have hnot : ¬r ∣ seed := by
        intro h
        apply simple_factor_not_repeated (hs r (hTS hr)) (hpr r (hTS hr)).2
          (by have := (Finset.mem_Icc.mp (hsub (hTS hr))).1; omega) hs (hTS hr)
        rw [← E]
        exact mul_dvd_mul (h.trans seed_u) (((divides r hr).trans xshift).trans shift)
      have eqn : q+1 = 2*d*r := by rw [hx, hxr, ← Nat.mul_assoc]
      have hrN := hN d hdodd a S ha hcard hsub hpr E hfour q hqS hqd hmax r (hTS hr) hnot eqn
      have hrN' : r ≤ N d := by simpa [N, hdodd] using hrN
      have hrL : r ≤ L := hrN'.trans (Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega)))
      calc
        q ≤ q + 1 := Nat.le_succ q
        _ = 2 * d * r := eqn
        _ ≤ 2 * D * (L + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 dbound) (Nat.le_succ_of_le hrL)
    · have small : x ≤ D := by
        rw [hT]
        exact Nat.mul_le_mul hec (small_product (fun p hp =>
          ⟨(hs p (hTS hp)).pos, le_of_not_gt (fun h => large ⟨p, hp, h⟩)⟩))
      have h2 := Nat.mul_le_mul_left 2 small
      have hle : 2*D ≤ 2*D*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  obtain ⟨e, he, T, hTS, hT⟩ := split_divisor hs seed_budget
  have hprod : (∏ p ∈ T, p) ≤ Q.factorial := by
    apply small_product
    intro p hp
    have hprime := hs p (hTS hp)
    have hd : p ∣ seed := hT ▸ (Finset.dvd_prod_of_mem (fun t : ℕ => t) hp).mul_left e
    exact ⟨hprime.pos, (hmax p (Nat.mem_primeFactors.mpr ⟨hprime, hd, by dsimp [seed]; positivity⟩)).trans bound⟩
  have hseed : seed ≤ c * Q.factorial := hT ▸ Nat.mul_le_mul (Nat.le_of_dvd hc.pos he) hprod
  have := Nat.lt_two_pow_self (n := a)
  dsimp [seed] at hseed
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2
