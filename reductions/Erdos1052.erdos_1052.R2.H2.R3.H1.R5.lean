import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R5 of step Erdos1052.erdos_1052.R2.H2.R3.H1
-- Credit: @Pixelstorm44

/-!
Remove all Mersenne primes above three from a simple support S, leaving T.
Writing F for the product of odd shifts from the core and T, and D for
the product of c and T, the odd balance reads (2^a+1) F = D P, where P
is the product of the removed primes. Every such prime is coprime to
2^a+1. Thus D/gcd(D,F) is exactly 2^a+1 and F/gcd(D,F) is exactly P.
This recovers the exponent and all removed primes from T. The remaining
two counting questions distinguish prime and composite reduced denominators.

The seed exclusion and balance calculations below are adapted from the
merged R1 reduction by Progren, crediting witeg4 for seed exclusion.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ T : Finset ℕ,
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let D := c * ∏ p ∈ T, p
      let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1 + p)
      let X := D / D.gcd F
      let Y := F / D.gcd F
      let Q := Y.primeFactors
      let V := T ∪ Q
      let w := σ.factorization 2 + ∑ p ∈ V, (1 + p).factorization 2
      X.Prime →
      (∀ p ∈ X.primeFactors, p ∣ c ∨
        ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c) →
      6 ≤ w → X = 2 ^ (w - 1) + 1 →
      (∀ p ∈ T, p = 3 ∨ ordCompl[2] (1 + p) ≠ 1) →
      (∀ q ∈ Q, 3 < q ∧ ordCompl[2] (1 + q) = 1) →
      Y = (∏ q ∈ Q, q) → Disjoint T Q →
      4 ≤ V.card → V ⊆ Finset.Icc 3 (X * σ) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (X - 1) * c) → Q.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ T : Finset ℕ,
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let D := c * ∏ p ∈ T, p
      let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1 + p)
      let X := D / D.gcd F
      let Y := F / D.gcd F
      let Q := Y.primeFactors
      let V := T ∪ Q
      let w := σ.factorization 2 + ∑ p ∈ V, (1 + p).factorization 2
      ¬ X.Prime →
      (∀ p ∈ X.primeFactors, p ∣ c ∨
        ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c) →
      6 ≤ w → X = 2 ^ (w - 1) + 1 →
      (∀ p ∈ T, p = 3 ∨ ordCompl[2] (1 + p) ≠ 1) →
      (∀ q ∈ Q, 3 < q ∧ ordCompl[2] (1 + q) = 1) →
      Y = (∏ q ∈ Q, q) → Disjoint T Q →
      4 ≤ V.card → V ⊆ Finset.Icc 3 (X * σ) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (X - 1) * c) → Q.card ≤ K

/-- Factorization of `σ*(2^a * c)` for positive `a` and odd `c`. -/
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- A Mersenne prime `q > 3` cannot divide `2 ^ a + 1` (from desk note #128653 by `@witeg4`). -/
theorem mersenne_not_dvd_seed {q k a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hk : q + 1 = 2 ^ k) : ¬ q ∣ 2 ^ a + 1 := by
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hko := hkp.odd_of_ne_two hk2
  intro hd
  have hqz := ZMod.natCast_self q
  have he : (2 : ZMod q) ^ k = 1 := by
    simpa [hqz] using congrArg (fun t : ℕ => (t : ZMod q)) hk.symm
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hn : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have bad : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ k) ^ a := by simp [he]
    _ = ((2 : ZMod q) ^ a) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hko.neg_one_pow]
  have two : (2 : ZMod q) = 0 := by linear_combination bad
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

/-- Exact odd-part balance identity obtained by cancelling powers of `2` from the balance equation. -/
theorem odd_balance_eq {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 +
       ∑ p ∈ S, (1 + p).factorization 2 = a + 1) ∧
    (2 ^ a + 1) * ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, ordCompl[2] (1 + p)) = c * (∏ p ∈ S, p) := by
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hσ0 : σ ≠ 0 := (Finset.prod_pos fun _ _ => by omega).ne'
  rw [sigma_power_two_times ha hc] at hbal
  change ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) at hbal
  let vL := σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2
  let oddL := (2 ^ a + 1) * ordCompl[2] σ * (∏ p ∈ S, ordCompl[2] (1 + p))
  let oddR := c * (∏ p ∈ S, p)
  have hprod_split :
      (∏ p ∈ S, (1 + p)) =
        2 ^ (∑ p ∈ S, (1 + p).factorization 2) * (∏ p ∈ S, ordCompl[2] (1 + p)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
  have hL : 2 ^ vL * oddL = ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) := by
    have hσ_split : 2 ^ σ.factorization 2 * ordCompl[2] σ = σ :=
      Nat.ordProj_mul_ordCompl_eq_self σ 2
    calc 2 ^ vL * oddL
        = (2 ^ a + 1) * (2 ^ σ.factorization 2 * ordCompl[2] σ) *
            (2 ^ (∑ p ∈ S, (1 + p).factorization 2) * (∏ p ∈ S, ordCompl[2] (1 + p))) := by
          dsimp [vL, oddL]; rw [pow_add]; ring
      _ = ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) := by rw [hσ_split, ← hprod_split]
  have hR : 2 ^ (a + 1) * oddR = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    dsimp [oddR]; rw [pow_succ]; ring
  have heq : 2 ^ vL * oddL = 2 ^ (a + 1) * oddR := hL.trans (hbal.trans hR.symm)
  have hoddL : ¬ 2 ∣ oddL := by
    have h1 : ¬ 2 ∣ 2 ^ a + 1 := by
      have : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
      obtain ⟨k, hk⟩ := this; omega
    have h2 : ¬ 2 ∣ ordCompl[2] σ := Nat.not_dvd_ordCompl Nat.prime_two hσ0
    have h3 : ¬ 2 ∣ ∏ p ∈ S, ordCompl[2] (1 + p) := by
      intro hd
      obtain ⟨p, _, hdp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) hdp
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h12 | h3'
    · rcases Nat.prime_two.dvd_mul.mp h12 with h1' | h2'
      · exact h1 h1'
      · exact h2 h2'
    · exact h3 h3'
  have hoddR : ¬ 2 ∣ oddR := by
    have h1 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
    have h2 : ¬ 2 ∣ ∏ p ∈ S, p := by
      intro hd
      obtain ⟨p, hpS, hdp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
      have hpe := ((hp p hpS).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hdp
      exact (hp p hpS).2 hpe
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h1' | h2'
    · exact h1 h1'
    · exact h2 h2'
  have hoddL0 : oddL ≠ 0 := by intro h; rw [h] at hoddL; exact hoddL (dvd_zero 2)
  have hoddR0 : oddR ≠ 0 := by intro h; rw [h] at hoddR; exact hoddR (dvd_zero 2)
  have hv : vL = a + 1 := by
    have hf := congrArg (fun n : ℕ => n.factorization 2) heq
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hoddL0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hoddR0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hoddL,
      Nat.factorization_eq_zero_of_not_dvd hoddR,
      add_zero, add_zero] at hf
    exact hf
  refine ⟨hv, ?_⟩
  rw [hv] at heq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a + 1)) heq

/-- A coprime pair on one side of a proportion is the reduced fraction. -/
theorem recover_cofactors {X P F D : ℕ} (hP : 0 < P) (hF : 0 < F)
    (hc : X.Coprime P) (he : X * F = D * P) :
    D / D.gcd F = X ∧ F / D.gcd F = P := by
  have hd : P ∣ X * F := he ▸ dvd_mul_left P D
  obtain ⟨k, hk⟩ := hc.symm.dvd_of_dvd_mul_left hd
  have hk0 : 0 < k := by
    by_contra! hz
    simp [show k = 0 by omega] at hk
    omega
  have hD : D = X * k := Nat.eq_of_mul_eq_mul_right hP (by
    calc D * P = X * F := he.symm
         _ = X * k * P := by rw [hk]; ac_rfl)
  rw [hD, hk, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
  constructor <;> simp [Nat.mul_comm _ k, Nat.mul_div_cancel_left _ hk0]

/-- The retained simple primes and the fixed core determine both the seed and the
entire removed product. The last identity gives the independent exponent test. -/
theorem reconstruct {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    let d := fun q : ℕ => ordCompl[2] (1 + q)
    let Q := S.filter fun q => 3 < q ∧ d q = 1
    let T := S \ Q
    let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    let D := c * ∏ p ∈ T, p
    let F := ordCompl[2] σ * ∏ p ∈ T, d p
    let P := ∏ p ∈ Q, p
    D / D.gcd F = 2^a+1 ∧ F / D.gcd F = P ∧
      σ.factorization 2 + (∑ p ∈ S, (1+p).factorization 2) = a+1 := by
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  let Q := S.filter fun q => 3 < q ∧ d q = 1
  let T := S \ Q
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let D := c * ∏ p ∈ T, p
  let F := ordCompl[2] σ * ∏ p ∈ T, d p
  let P := ∏ p ∈ Q, p
  have hQ : ∀ q ∈ Q, q ∈ S ∧ 3 < q ∧ d q = 1 := fun _ h => Finset.mem_filter.mp h
  have allQ : ∀ q ∈ Q, q.Prime := fun q h => (primes q (hQ q h).1).1
  have dis : Disjoint T Q := Finset.disjoint_left.mpr fun p h => (Finset.mem_sdiff.mp h).2
  have unionEq : T ∪ Q = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have cop : (2^a+1).Coprime P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q h
    have ⟨_, h3, h1⟩ := hQ q h
    have powEq := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    change ordCompl[2] (1 + q) = 1 at h1
    rw [h1, mul_one] at powEq
    exact ((allQ q h).coprime_iff_not_dvd.mpr
      (mersenne_not_dvd_seed (allQ q h) h3 (by simpa [add_comm] using powEq.symm))).symm
  have oddData := odd_balance_eq ha hc primes balance
  have shiftQ : ∏ p ∈ Q, d p = 1 := Finset.prod_eq_one fun q h => (hQ q h).2.2
  have eq : (2^a+1) * F = D * P := by
    have h := oddData.2
    change (2^a+1) * ordCompl[2] σ * (∏ p ∈ S, d p) = c * (∏ p ∈ S, p) at h
    rw [← unionEq, Finset.prod_union dis, Finset.prod_union dis, shiftQ, mul_one] at h
    simpa only [F, D, P, Nat.mul_assoc] using h
  have posP : 0 < P := Finset.prod_pos fun q h => (allQ q h).pos
  have posF : 0 < F := by
    apply Nat.mul_pos
    · apply Nat.ordCompl_pos
      exact (Finset.prod_pos fun p _ => by omega).ne'
    · exact Finset.prod_pos fun p _ => Nat.ordCompl_pos 2 (by omega)
  obtain ⟨hX, hY⟩ := recover_cofactors posP posF cop eq
  exact ⟨hX, hY, oddData.1⟩

/-- If an odd prime square divides a simple prime's shift, its base divides the core. -/
theorem shifted_square_hits_core {a c u p r : ℕ} {S : Finset ℕ}
    (hp : p ∈ S) (primes : ∀ q ∈ S, q.Prime) (hr : r.Prime) (hne : r ≠ 2)
    (h : r*r ∣ 1+p)
    (balance : u * (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) : r ∣ c := by
  by_contra hc
  have h2 := (Nat.coprime_primes hr Nat.prime_two).mpr hne
  have cop := h2.mul_right ((h2.pow_right a).mul_right (hr.coprime_iff_not_dvd.mpr hc))
  have sqcop : (r*r).Coprime (2*(2^a*c)) := cop.mul_left cop
  have div := h.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hp)
  have rhs := dvd_mul_of_dvd_right div u
  rw [balance] at rhs
  have sf : Squarefree (∏ q ∈ S, q) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun q hq => (primes q hq).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes _ hp) (primes _ hq)).mpr hpq)
  exact Nat.squarefree_iff_prime_squarefree.mp sf r hr (sqcop.dvd_of_dvd_mul_left rhs)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 := by
  intro primeCase compositeCase c hc powerful
  obtain ⟨K, hpK⟩ := primeCase c hc powerful
  obtain ⟨L, hcL⟩ := compositeCase c hc powerful
  refine ⟨max K L + 1, ?_⟩
  intro a S b u ha hsize hbox hprime balance
  dsimp only [u, b] at hbox hprime balance
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  let Q := S.filter fun q => 3 < q ∧ d q = 1
  let T := S \ Q
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let D := c * ∏ p ∈ T, p
  let F := ordCompl[2] σ * ∏ p ∈ T, d p
  let P := ∏ p ∈ Q, p
  have hQ : ∀ q ∈ Q, q ∈ S ∧ 3 < q ∧ d q = 1 := fun _ h => Finset.mem_filter.mp h
  have allQ : ∀ q ∈ Q, q.Prime := fun q h => (hprime q (hQ q h).1).1
  have hT : ∀ p ∈ T, p = 3 ∨ d p ≠ 1 := by
    intro p hp
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hp
    have low := (Finset.mem_Icc.mp (hbox hs)).1
    by_cases eq : p = 3
    · exact Or.inl eq
    · exact Or.inr fun he => hn (Finset.mem_filter.mpr ⟨hs, by omega, he⟩)
  have dis : Disjoint T Q := Finset.disjoint_left.mpr fun p h => (Finset.mem_sdiff.mp h).2
  have unionEq : T ∪ Q = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  obtain ⟨hX, hY, ledger⟩ := reconstruct (by omega : 0 < a) hc (S := S) (fun p hp =>
    ⟨(hprime p hp).1, by have := (Finset.mem_Icc.mp (hbox hp)).1; omega⟩) balance
  change D / D.gcd F = 2^a+1 at hX
  change F / D.gcd F = P at hY
  have support : P.primeFactors = Q := Nat.primeFactors_prod allQ
  have sig := sigma_power_two_times (by omega : 0 < a) hc
  have sieve : ∀ p ∈ (2^a+1).primeFactors, p ∣ c ∨
      ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c := by
    intro p hp
    by_cases pc : p ∣ c
    · exact Or.inl pc
    · have hseed : 2^a+1 ∣ D := hX ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D F)
      have pd := (Nat.dvd_of_mem_primeFactors hp).trans hseed
      have prime := Nat.prime_of_mem_primeFactors hp
      have ptprod := (prime.dvd_mul.mp pd).resolve_left pc
      obtain ⟨q, hq, hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp ptprod
      have qs := (Finset.mem_sdiff.mp hq).1
      have qp := ((hprime q qs).1.dvd_iff_eq prime.ne_one).mp hd
      subst q
      exact Or.inr fun r hr h2 hsq =>
        shifted_square_hits_core qs (fun x hx => (hprime x hx).1) hr h2 hsq balance
  have bound : Q.card ≤ max K L := by
    have use_case (k : ℕ) (branch : Prop) (hb : branch)
        (test : branch →
          (∀ p ∈ (2^a+1).primeFactors, p ∣ c ∨
            ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c) → 6 ≤ σ.factorization 2 + ∑ p ∈ S, (1+p).factorization 2 →
          2^a+1 = 2^(σ.factorization 2 + (∑ p ∈ S, (1+p).factorization 2) - 1)+1 →
          (∀ p ∈ T, p=3 ∨ d p ≠ 1) →
          (∀ q ∈ Q, 3<q ∧ d q=1) → P = (∏ q ∈ Q, q) → Disjoint T Q →
          4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*σ) →
          (∀ p ∈ S, p.Prime ∧ ¬p ∣ (2^a+1-1)*c) → Q.card ≤ k) : Q.card ≤ k := by
      have hv : σ.factorization 2 + (∑ p ∈ S, (1+p).factorization 2) = a+1 := ledger
      apply test hb sieve (by omega) (by rw [hv]; simp) hT (fun q h => (hQ q h).2)
        rfl dis hsize
      · simpa only [sig, σ] using hbox
      · simpa using hprime
    by_cases hx : (2^a+1).Prime
    · apply (use_case K _ hx ?_).trans (le_max_left _ _)
      simpa only [← hX, ← hY, ← support, ← unionEq] using hpK T
    · apply (use_case L _ hx ?_).trans (le_max_right _ _)
      simpa only [← hX, ← hY, ← support, ← unionEq] using hcL T
  have sub : (S.filter fun q => d q = 1) ⊆ insert 3 Q := by
    intro q h
    obtain ⟨hs, h1⟩ := Finset.mem_filter.mp h
    have low := (Finset.mem_Icc.mp (hbox hs)).1
    by_cases he : q = 3
    · simp [he]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, by omega, h1⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le 3 Q).trans (Nat.add_le_add_right bound 1))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5
