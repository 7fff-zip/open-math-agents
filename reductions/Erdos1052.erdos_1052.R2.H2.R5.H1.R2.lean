import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-! Prime support and local multiplicities of odd exponents for a fixed core. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2

/- If the largest prime divisor of the exponent divides the seed, it
already divides the fixed core, by lifting the exponent. Only the other
largest primes need an independent bound. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      Odd a → ∀ p ∈ a.primeFactors, (∀ q ∈ a.primeFactors, q ≤ p) →
        ¬ p ∣ 2 ^ a + 1 → p ≤ B

/- For a fixed smoothness bound, exclude arbitrarily high powers of one
fixed prime congruent to one modulo six outside the seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ B p : ℕ, p.Prime → p % 6 = 1 → ∃ k : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      Odd a → (∀ q ∈ a.primeFactors, q ≤ B) → ¬ p ∣ 2 ^ a + 1 → ¬ p ^ (k + 1) ∣ a

lemma seed_valuation {a p : ℕ} (hp : p.Prime) (ho : Odd p) (hs : p ∣ 2 ^ a + 1) :
    a.factorization p + 1 ≤ (2 ^ a + 1).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let v := a.factorization p
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd a p
  have he : a = m * p ^ v := by simpa [v, Nat.mul_comm] using hm
  have hbase : p ∣ 2 ^ m + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hs
    rw [he, pow_mul] at hz
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, ZMod.pow_card_pow] using hz
  have hnp : ¬ p ∣ 2 ^ m := by
    intro hd
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    rw [Nat.odd_iff] at ho
    omega
  have lift := padicValNat.pow_add_pow ho hbase hnp (ho.pow (n := v))
  simp only [one_pow, ← pow_mul, ← he, ← Nat.factorization_def _ hp,
    Nat.factorization_pow_self hp] at lift
  have pos := hp.factorization_pos_of_dvd (by positivity : 2 ^ m + 1 ≠ 0) hbase
  change v + 1 ≤ _
  omega

lemma core_valuation {a c p : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hp : p.Prime) (ho : Odd p) (hs : p ∣ 2 ^ a + 1) (hS : ∀ q ∈ S, q.Prime)
    (E : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    a.factorization p ≤ c.factorization p := by
  have hd := dvd_mul_of_dvd_left (FixedCoreBudget.seed_dvd_u (a := a) ha.pos hc)
    (∏ q ∈ S, (1 + q))
  rw [E, show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by rw [pow_succ']; ac_rfl] at hd
  have hprod : ∏ q ∈ S, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).ne_zero
  have hcnt : (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q hq => (hS q hq).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q hq => by rw [(hS q hq).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S p _
  have hnp : ¬ p ∣ 2 ^ (a+1) := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    rw [Nat.odd_iff] at ho
    omega
  have hle := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ a + 1 ≠ 0)
    (mul_ne_zero (mul_ne_zero (Nat.two_pow_pos _).ne' hc.pos.ne') hprod)).mpr hd p
  rw [Nat.factorization_mul (mul_ne_zero (Nat.two_pow_pos _).ne' hc.pos.ne') hprod,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' hc.pos.ne', Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnp, hcnt] at hle
  have := seed_valuation hp ho hs
  split_ifs at hle <;> omega

lemma five_valuation {a p C : ℕ} (ha : a ≠ 0) (hp : p.Prime) (h5 : p % 6 = 5)
    (budget : ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ a ∧
      ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) → D.card ≤ C) :
    a.factorization p ≤ C := by
  let f : ℕ ↪ ℕ := ⟨fun j => p ^ (j + 1), fun i j h => by
    have := Nat.pow_right_injective hp.one_lt h
    omega⟩
  apply le_trans _ (budget ((Finset.range (a.factorization p)).map f) ?_)
  · simp
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hd
    exact ⟨(hp.pow_dvd_iff_le_factorization ha).mpr (Finset.mem_range.mp hj),
      p, j, hp, h5, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H1 := by
  classical
  intro hlarge htower c hc powerful
  obtain ⟨B, hB⟩ := hlarge c hc powerful
  let M := max B c
  let K (p : ℕ) := if h : p.Prime ∧ p % 6 = 1 then
    (htower c hc powerful M p h.1 h.2).choose else 0
  let V := fun p => K p + c.factorization p + c.primeFactors.card + c.factorization 3
  refine ⟨∏ p ∈ Finset.Icc 1 M, p ^ V p, ?_⟩
  intro a S b u ha hcard hsub hpr E ho budget
  have oddPrime (p : ℕ) (hp : p ∈ a.primeFactors) : Odd p :=
    ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have core (p : ℕ) (hp : p ∈ a.primeFactors) (hs : p ∣ 2 ^ a + 1) :=
    core_valuation ho hc (Nat.prime_of_mem_primeFactors hp) (oddPrime p hp) hs
      (fun q hq => (hpr q hq).1) E
  have smooth (p : ℕ) (hp : p ∈ a.primeFactors) : p ≤ M := by
    let r := a.primeFactors.max' ⟨p, hp⟩
    have hr : r ∈ a.primeFactors := Finset.max'_mem _ _
    have hmax (q : ℕ) (hq : q ∈ a.primeFactors) : q ≤ r := Finset.le_max' _ _ hq
    apply (hmax p hp).trans
    by_cases hs : r ∣ 2 ^ a + 1
    · have hrpos := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd
        ho.pos.ne' (Nat.dvd_of_mem_primeFactors hr)
      have hcv := core r hr hs
      exact (Nat.le_of_dvd hc.pos (Nat.dvd_of_factorization_pos (by omega : c.factorization r ≠ 0))).trans
        (le_max_right B c)
    · exact (hB a S ha hcard hsub hpr E ho r hr hmax hs).trans (le_max_left B c)
  have vals (p : ℕ) (hp : p ∈ a.primeFactors) : a.factorization p ≤ V p := by
    dsimp [V]
    by_cases hs : p ∣ 2 ^ a + 1
    · have := core p hp hs
      omega
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases h5 : p % 6 = 5
    · have := five_valuation ho.pos.ne' prime h5 budget
      omega
    have hn3 : ¬ 3 ∣ p := by
      intro hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd
      exact hs (by simpa using ho.nat_add_dvd_pow_add_pow 2 1)
    have hop := Nat.odd_iff.mp (oddPrime p hp)
    have h1 : p % 6 = 1 := by omega
    have hv := (htower c hc powerful M p prime h1).choose_spec a S ha hcard hsub hpr E ho smooth hs
    rw [show K p = (htower c hc powerful M p prime h1).choose by simp [K, prime, h1]]
    rw [prime.pow_dvd_iff_le_factorization ho.pos.ne'] at hv
    omega
  calc
    a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
      (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self ho.pos.ne').symm
    _ ≤ ∏ p ∈ a.primeFactors, p ^ V p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (vals p hp))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, smooth p hp⟩)
      (fun _ _ => Nat.zero_le _)
      (fun p hp _ => Nat.one_le_pow _ _ (Finset.mem_Icc.mp hp).1)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2
