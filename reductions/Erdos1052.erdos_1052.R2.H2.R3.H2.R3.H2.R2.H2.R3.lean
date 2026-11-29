import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R2.H2.R3 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R2.H2
-- Credit: @jannces
-- Payment forest: every prime of S larger than c+1 descends from the seed 2^a+1 along
-- a path p_0 | 2^a+1, p_(j+1) | 1+p_j of S-primes. Main proves this, so long chains
-- whose top is paid via the core seeds 1+q^e are excluded. H1: the chain top divides
-- 2^a+1 directly. H2: the chain top is paid by a larger S-prime r which itself descends
-- from 2^a+1.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3

def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) →
      f 0 ∣ 2 ^ a + 1 → False

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) →
      ∀ r ∈ S, f 0 < r → f 0 ∣ 1 + r →
      (∃ m : ℕ, ∃ g : ℕ → ℕ, g 0 ∣ 2 ^ a + 1 ∧ (∀ j ≤ m, g j ∈ S) ∧
        (∀ j < m, g (j + 1) ∣ 1 + g j ∧ g (j + 1) < g j) ∧ g m = r) → False

lemma noSmall (t r : ℕ) (hpr : t ∣ 1 + r) (hpodd : Odd t) (hrodd : Odd r) (hr2 : 2 ≤ r)
    (hlt : ¬ t < r) : False := by
  have h4 := Nat.le_of_dvd (by omega : 0 < 1 + r) hpr
  have hne : t ≠ r := by
    intro h; rw [h] at hpr
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp (by rwa [add_comm] at hpr)
    have := Nat.le_of_dvd one_pos this
    omega
  have : t = 1 + r := by omega
  rcases hpodd with ⟨x, hx⟩
  rcases hrodd with ⟨y, hy⟩
  omega

lemma stepA (a c : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) * (∏ x ∈ S, (1 + x))
       = (2 * (2^a*c)) * (∏ x ∈ S, x))
    (t : ℕ) (ht : t ∈ S) (hbig : c + 1 < t) :
    t ∣ 2^a + 1 ∨ ∃ r ∈ S, t < r ∧ t ∣ 1 + r := by
  have hpp := (hS t ht).1
  have h2b : 2 ∣ 2^a*c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hp2 : t ≠ 2 := by intro h; rw [h] at ht; exact (hS 2 ht).2 h2b
  have hpodd : Odd t := hpp.odd_of_ne_two hp2
  have hdvd : t ∣ (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) *
      (∏ x ∈ S, (1 + x)) := by
    rw [hbal]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ht) _
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    by_cases hq2 : q = 2
    · subst hq2
      left
      have hc2 : ¬ 2 ∣ c := by
        intro h; exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
      have : (2^a*c).factorization 2 = a := by
        rw [Nat.factorization_mul (by positivity) (by intro h; rw [h] at hc; simp at hc)]
        simp [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hc2]
      rw [this] at hpq; rwa [add_comm] at hpq
    · exfalso
      have h1 : q ^ (2^a*c).factorization q ∣ 2^a*c := Nat.ordProj_dvd _ _
      have hcop : Nat.Coprime (q ^ (2^a*c).factorization q) (2^a) := by
        apply Nat.Coprime.pow
        exact (Nat.coprime_primes hqp Nat.prime_two).mpr hq2
      have h2 := hcop.dvd_of_dvd_mul_left h1
      have hc0 : 0 < c := hc.pos
      have h3 := Nat.le_of_dvd hc0 h2
      have h4 := Nat.le_of_dvd (by positivity) hpq
      omega
  · obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    right
    refine ⟨r, hr, ?_, hpr⟩
    have hr2 : r ≠ 2 := by intro h; rw [h] at hr; exact (hS 2 hr).2 h2b
    have hrodd : Odd r := (hS r hr).1.odd_of_ne_two hr2
    by_contra hlt
    exact noSmall t r hpr hpodd hrodd (hS r hr).1.two_le hlt

lemma extendPath (a : ℕ) (S : Finset ℕ) (t r : ℕ) (ht : t ∈ S) (hlt : t < r) (hdv : t ∣ 1 + r)
    (h : ∃ m : ℕ, ∃ g : ℕ → ℕ, g 0 ∣ 2^a+1 ∧ (∀ j ≤ m, g j ∈ S) ∧
        (∀ j < m, g (j+1) ∣ 1 + g j ∧ g (j+1) < g j) ∧ g m = r) :
    ∃ m : ℕ, ∃ g : ℕ → ℕ, g 0 ∣ 2^a+1 ∧ (∀ j ≤ m, g j ∈ S) ∧
        (∀ j < m, g (j+1) ∣ 1 + g j ∧ g (j+1) < g j) ∧ g m = t := by
  obtain ⟨m, g, h0, hS, hstep, hm⟩ := h
  refine ⟨m+1, fun j => if j ≤ m then g j else t, ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · intro j hj
    by_cases hjm : j ≤ m
    · simp [hjm, hS j hjm]
    · simp [hjm, ht]
  · intro j hj
    by_cases hjm : j + 1 ≤ m
    · simp only [hjm, if_true, show j ≤ m by omega]
      exact hstep j (by omega)
    · have : j = m := by omega
      subst this
      simp [hm, hdv, hlt]
  · simp

lemma pathAll (a c : ℕ) (S : Finset ℕ)
    (hA : ∀ t ∈ S, c + 1 < t → t ∣ 2^a + 1 ∨ ∃ r ∈ S, t < r ∧ t ∣ 1 + r) :
    ∀ t ∈ S, c + 1 < t → ∃ m : ℕ, ∃ g : ℕ → ℕ, g 0 ∣ 2^a+1 ∧ (∀ j ≤ m, g j ∈ S) ∧
        (∀ j < m, g (j+1) ∣ 1 + g j ∧ g (j+1) < g j) ∧ g m = t := by
  have key : ∀ k, ∀ t ∈ S, S.sup id + 1 - t = k → c + 1 < t → ∃ m : ℕ, ∃ g : ℕ → ℕ,
      g 0 ∣ 2^a+1 ∧ (∀ j ≤ m, g j ∈ S) ∧
        (∀ j < m, g (j+1) ∣ 1 + g j ∧ g (j+1) < g j) ∧ g m = t := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hk hbig
      rcases hA t ht hbig with h | ⟨r, hr, hlt, hdv⟩
      · exact ⟨0, fun _ => t, by simpa using h, by simp [ht], by simp, rfl⟩
      · have hrle : r ≤ S.sup id := Finset.le_sup (f := id) hr
        exact extendPath a S t r ht hlt hdv
          (ih (S.sup id + 1 - r) (by omega) r hr rfl (by omega))
  intro t ht hbig
  exact key _ t ht rfl hbig

lemma ordCompl_le (n : ℕ) (hn : 32 ∣ n) (hn0 : n ≠ 0) : 32 * ordCompl[2] n ≤ n := by
  have hv : 5 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp (by simpa using hn)
  have h1 : 2 ^ 5 ∣ 2 ^ n.factorization 2 := pow_dvd_pow 2 hv
  have h2 := Nat.le_of_dvd (by positivity) h1
  have h3 : 2 ^ n.factorization 2 * ordCompl[2] n = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  calc 32 * ordCompl[2] n ≤ 2 ^ n.factorization 2 * ordCompl[2] n :=
        Nat.mul_le_mul_right _ (by simpa using h2)
    _ = n := h3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H2 := by
  intro hH1 hH2 c hc hpow
  obtain ⟨L1, h1⟩ := hH1 c hc hpow
  obtain ⟨L2, h2⟩ := hH2 c hc hpow
  refine ⟨L1 + L2 + c + 1, ?_⟩
  intro a S b u ha hcard hsub hS hbal f hf hlink h31 hdec
  have hS3 : ∀ x ∈ S, 3 ≤ x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
  -- each link shrinks by a factor of at least 31
  have hstep : ∀ i < L1 + L2 + c + 1, 31 * f (i + 1) ≤ f i := by
    intro i hi
    obtain ⟨hd, he⟩ := hlink i hi
    have := ordCompl_le (1 + f i) hd (by omega)
    rw [he] at this
    have := hS3 _ (hf (i + 1) (by omega))
    omega
  have hpre : ∀ k ≤ L1 + L2 + c + 1, 31 ^ k * f k ≤ f 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc 31 ^ (k + 1) * f (k + 1) = 31 ^ k * (31 * f (k + 1)) := by ring
        _ ≤ 31 ^ k * f k := Nat.mul_le_mul_left _ (hstep k (by omega))
        _ ≤ f 0 := ih (by omega)
  have hbig : c + 1 < f 0 := by
    have hlt : L1 + L2 + c + 1 < 31 ^ (L1 + L2 + c + 1) := Nat.lt_pow_self (by norm_num)
    have := hS3 _ (hf (L1 + L2 + c + 1) le_rfl)
    have : 31 ^ (L1 + L2 + c + 1) ≤ 31 ^ (L1 + L2 + c + 1) * f (L1 + L2 + c + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hA := stepA a c S hc (by omega) hS hbal
  rcases hA (f 0) (hf 0 (by omega)) hbig with hd | ⟨r, hr, hlt, hdv⟩
  · exact h1 a S ha hcard hsub hS hbal f (fun i hi => hf i (by omega))
      (fun i hi => hlink i (by omega)) (hpre L1 (by omega))
      (fun i hi => hdec i (by omega)) hd
  · have hrbig : c + 1 < r := by omega
    exact h2 a S ha hcard hsub hS hbal f (fun i hi => hf i (by omega))
      (fun i hi => hlink i (by omega)) (hpre L2 (by omega))
      (fun i hi => hdec i (by omega)) r hr hlt hdv
      (pathAll a c S hA r hr hrbig)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3
