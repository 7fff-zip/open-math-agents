import OMAStatements.S_oeis_a308605

namespace OMA.Aux308605

open Finset OMA.S_oeis_a308605

def sig (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

def Practical (m : ℕ) : Prop := ∀ k, k ≤ sig m → k ∈ subsetSums m

theorem mem_ss {m k : ℕ} : k ∈ subsetSums m ↔ ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k := by
  unfold subsetSums
  simp [Finset.mem_image, Finset.mem_powerset]

theorem le_sig {m k : ℕ} (h : k ∈ subsetSums m) : k ≤ sig m := by
  obtain ⟨s, hs, rfl⟩ := mem_ss.mp h
  exact Finset.sum_le_sum_of_subset hs

theorem card_of_practical {m : ℕ} (h : Practical m) : A308605 m = sig m + 1 := by
  unfold A308605
  have : subsetSums m = range (sig m + 1) := by
    ext k; rw [mem_range]
    exact ⟨fun hk => Nat.lt_succ_of_le (le_sig hk), fun hk => h k (Nat.le_of_lt_succ hk)⟩
  rw [this, card_range]

theorem sig_eq (m : ℕ) : sig m = ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]; rfl

theorem sig_mul_pow {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (a : ℕ) :
    sig (m * p ^ (a + 1)) = sig m + p * sig (m * p ^ a) := by
  have hc : ∀ k, Nat.Coprime m (p ^ k) := fun k =>
    (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm).pow_right k
  simp only [sig_eq]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc _),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc _),
    ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ']
  simp only [pow_succ, pow_zero, Finset.mul_sum]
  have : ∀ i ∈ range (a + 1), p ^ i * p = p * p ^ i := fun i _ => mul_comm _ _
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  ring_nf
  rw [Finset.mul_sum]

theorem step {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬ p ∣ m) (hpl : p ≤ sig m + 1)
    (h1 : Practical m) (a : ℕ) (h2 : Practical (m * p ^ a)) : Practical (m * p ^ (a + 1)) := by
  intro N hN
  rw [sig_mul_pow hp hpm a] at hN
  have hp0 : 0 < p := hp.pos
  obtain ⟨c, N', hc, hN', hcN⟩ : ∃ c N', c ≤ sig m ∧ N' ≤ sig (m * p ^ a) ∧ N = c + p * N' := by
    by_cases hq : N / p ≤ sig (m * p ^ a)
    · refine ⟨N % p, N / p, ?_, hq, ?_⟩
      · have := Nat.mod_lt N hp0; omega
      · rw [Nat.mod_add_div]
    · refine ⟨N - p * sig (m * p ^ a), sig (m * p ^ a), ?_, le_rfl, ?_⟩
      · omega
      · have : p * sig (m * p ^ a) ≤ N := by
          have h3 : sig (m * p ^ a) < N / p := lt_of_not_ge hq
          have h4 := (Nat.le_div_iff_mul_le hp0).mp h3
          nlinarith
        omega
  obtain ⟨s1, hs1, hs1s⟩ := mem_ss.mp (h1 c hc)
  obtain ⟨s2, hs2, hs2s⟩ := mem_ss.mp (h2 N' hN')
  have hpne : p ≠ 0 := hp.ne_zero
  let f : ℕ ↪ ℕ := ⟨fun x => x * p, mul_left_injective₀ hpne⟩
  have hdisj : Disjoint s1 (s2.map f) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_map] at hx2
    obtain ⟨y, _, rfl⟩ := hx2
    have hxm : y * p ∣ m := Nat.dvd_of_mem_divisors (hs1 hx)
    exact hpm (dvd_trans (dvd_mul_left p y) hxm)
  have hm0 : m * p ^ (a + 1) ≠ 0 := by positivity
  rw [mem_ss]
  refine ⟨s1 ∪ s2.map f, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := Nat.dvd_of_mem_divisors (hs1 hx)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left this _, hm0⟩
    · rw [Finset.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := Nat.dvd_of_mem_divisors (hs2 hy)
      refine Nat.mem_divisors.mpr ⟨?_, hm0⟩
      show y * p ∣ m * p ^ (a + 1)
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_dvd_mul_right this p
  · rw [Finset.sum_union hdisj, Finset.sum_map, hs1s, hcN]
    show c + ∑ x ∈ s2, x * p = c + p * N'
    rw [← Finset.sum_mul, hs2s, mul_comm]

theorem practical_one : Practical 1 := by
  intro k hk
  have : sig 1 = 1 := by simp [sig]
  rw [this] at hk
  rw [mem_ss]
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

theorem step_pow {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬ p ∣ m) (hpl : p ≤ sig m + 1)
    (h1 : Practical m) (a : ℕ) : Practical (m * p ^ a) := by
  induction a with
  | zero => simpa using h1
  | succ a ih => exact step hm hp hpm hpl h1 a ih

/-- The part of `n` made of the primes below `B`. -/
def mB (n B : ℕ) : ℕ := (n.factorization.filter (· < B)).prod (fun p k => p ^ k)

theorem mB_fact (n B : ℕ) : (mB n B).factorization = n.factorization.filter (· < B) := by
  unfold mB
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem mB_pos (n B : ℕ) : 0 < mB n B := by
  unfold mB
  rw [Finsupp.prod]
  apply Finset.prod_pos
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp.1).pos _

theorem mB_dvd {n : ℕ} (hn : n ≠ 0) (B : ℕ) : mB n B ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (mB_pos n B).ne' hn, mB_fact]
  intro p
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

theorem mB_zero (n : ℕ) : mB n 0 = 1 := by
  apply Nat.eq_of_factorization_eq (mB_pos n 0).ne' one_ne_zero
  intro p
  rw [mB_fact, Finsupp.filter_apply]
  simp

theorem mB_succ {n : ℕ} (B : ℕ) : mB n (B + 1) = mB n B * B ^ (n.factorization B) := by
  by_cases hB : B.Prime
  · have h0 : mB n B * B ^ (n.factorization B) ≠ 0 :=
      mul_ne_zero (mB_pos n B).ne' (pow_ne_zero _ hB.ne_zero)
    apply Nat.eq_of_factorization_eq (mB_pos n (B + 1)).ne' h0
    intro p
    rw [Nat.factorization_mul (mB_pos n B).ne' (pow_ne_zero _ hB.ne_zero), Finsupp.add_apply,
      Nat.factorization_pow, mB_fact, mB_fact, Finsupp.filter_apply, Finsupp.filter_apply,
      hB.factorization]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hpB : p = B
    · subst hpB; simp
    · have : B ≠ p := fun h => hpB h.symm
      simp only [this, if_false, mul_zero, add_zero]
      by_cases h1 : p < B
      · simp [h1, show p < B + 1 by omega]
      · simp [h1, show ¬ p < B + 1 by omega]
  · rw [Nat.factorization_eq_zero_of_not_prime n hB, pow_zero, mul_one]
    apply Nat.eq_of_factorization_eq (mB_pos n (B + 1)).ne' (mB_pos n B).ne'
    intro p
    rw [mB_fact, mB_fact, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hpB : p = B
    · subst hpB; simp [Nat.factorization_eq_zero_of_not_prime n hB]
    · by_cases h1 : p < B
      · simp [h1, show p < B + 1 by omega]
      · simp [h1, show ¬ p < B + 1 by omega]

def Good (n B : ℕ) : Prop := ∀ p ∈ n.primeFactors, p < B → p ≤ sig (mB n p) + 1

theorem practical_mB (n : ℕ) : ∀ B, Good n B → Practical (mB n B) := by
  intro B
  induction B with
  | zero => intro _; rw [mB_zero]; exact practical_one
  | succ B ih =>
    intro hG
    have hG' : Good n B := fun p hp hpB => hG p hp (by omega)
    have hP := ih hG'
    rw [mB_succ]
    by_cases hB : B ∈ n.primeFactors
    · have hBp : B.Prime := Nat.prime_of_mem_primeFactors hB
      have hnd : ¬ B ∣ mB n B := by
        intro hd
        have h1 : 1 ≤ (mB n B).factorization B :=
          (hBp.dvd_iff_one_le_factorization (mB_pos n B).ne').mp hd
        rw [mB_fact, Finsupp.filter_apply] at h1
        simp at h1
      exact step_pow (mB_pos n B) hBp hnd (hG B hB (by omega)) hP _
    · have : n.factorization B = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hB
      rw [this, pow_zero, mul_one]; exact hP

theorem dvd_mB {n e T : ℕ} (hn : n ≠ 0) (he : e ∣ n) (heT : e < T) : e ∣ mB n T := by
  have he0 : e ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp he)
  rw [← Nat.factorization_le_iff_dvd he0 (mB_pos n T).ne', mB_fact]
  intro p
  rw [Finsupp.filter_apply]
  have hle := (Nat.factorization_le_iff_dvd he0 hn).mpr he p
  split_ifs with h
  · exact hle
  · by_cases hp : p ∈ e.primeFactors
    · exact absurd (lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) heT) h
    · have : e.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
      rw [this]

end OMA.Aux308605

open OMA.S_oeis_a308605 OMA.Aux308605 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308605.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  classical
  obtain ⟨T, hG, hK⟩ : ∃ T, Good n T ∧
      ∀ e ∈ n.divisors, ¬ e ∣ mB n T → sig (mB n T) + 1 < e := by
    by_cases h : ∃ p, p ∈ n.primeFactors ∧ sig (mB n p) + 1 < p
    · refine ⟨Nat.find h, ?_, ?_⟩
      · intro p hp hpT
        by_contra hc
        exact Nat.find_min h hpT ⟨hp, by omega⟩
      · intro e he hnd
        have hT := (Nat.find_spec h).2
        by_contra hc
        exact hnd (dvd_mB hn0 (Nat.dvd_of_mem_divisors he) (by omega))
    · refine ⟨n + 1, ?_, ?_⟩
      · intro p hp _
        by_contra hc
        exact h ⟨p, hp, by omega⟩
      · intro e he hnd
        exfalso
        exact hnd (dvd_mB hn0 (Nat.dvd_of_mem_divisors he)
          (Nat.lt_succ_of_le (Nat.divisor_le he)))
  have hPm := practical_mB n T hG
  have hpos := mB_pos n T
  refine ⟨mB n T, hpos, ?_⟩
  rw [card_of_practical hPm]
  have hmn : mB n T ∣ n := mB_dvd hn0 T
  have hsub : (mB n T).divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn0 hmn
  have hnot : sig (mB n T) + 1 ∉ subsetSums n := by
    intro h
    obtain ⟨s, hs, hsum⟩ := mem_ss.mp h
    by_cases hall : ∀ e ∈ s, e ∣ mB n T
    · have hs' : s ⊆ (mB n T).divisors := fun e he =>
        Nat.mem_divisors.mpr ⟨hall e he, hpos.ne'⟩
      have h1 : ∑ d ∈ s, d ≤ sig (mB n T) := Finset.sum_le_sum_of_subset hs'
      omega
    · push Not at hall
      obtain ⟨e, he, hnd⟩ := hall
      have h1 := hK e (hs he) hnd
      have h2 : e ≤ ∑ d ∈ s, d := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) he
      omega
  have hin : ∀ k, k ≤ sig (mB n T) → k ∈ subsetSums n := by
    intro k hk
    obtain ⟨s, hs, hsum⟩ := mem_ss.mp (hPm k hk)
    exact mem_ss.mpr ⟨s, hs.trans hsub, hsum⟩
  unfold A030057
  apply le_antisymm
  · apply le_csInf ⟨_, hnot⟩
    intro k hk
    by_contra hc
    exact hk (hin k (by omega))
  · exact Nat.sInf_le hnot
