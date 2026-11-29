import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5
import Mathlib.NumberTheory.Multiplicity

/-! The exact valuation at 5 separates the simple prime from a prime power in the core. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1

/-- When 5 is a simple prime, remove it from the support and cancel
the factor 5 in the seed against it. Its contribution 6 cancels the
2 on the right and leaves the factor 3 on the left. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 5 ∣ c →
    let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ M : ℕ, ∀ m : ℕ, ¬ 5 ∣ V → Odd m → 3 ≤ m → ¬ 5 ∣ m → ∀ T : Finset ℕ,
      3 ≤ T.card → T ⊆ Finset.Icc 3 ((4 ^ m + 1) * V) →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ c ∧ p ≠ 5 ∧ p % 5 ≠ 4) →
      3 * ((4 ^ m + 1) / 5) * V * (∏ p ∈ T, (1 + p)) =
        4 ^ m * c * ∏ p ∈ T, p → m ≤ M

/-- For a core containing 5, fix the valuation t of the half-exponent.
After cancelling the entire 5-part of the seed, bound only the
coprime multiplier n. The sum counts the remaining copies of 5. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 5 ∣ c →
    ∀ t < c.factorization 5, ∃ N : ℕ, ∀ n : ℕ, Odd n → ¬ 5 ∣ n →
      let x := 4 ^ (5 ^ t * n)
      let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      3 ≤ 5 ^ t * n → ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 ((x + 1) * V) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      t + 1 + V.factorization 5 + (∑ p ∈ S, (1 + p).factorization 5) = c.factorization 5 →
      ((x + 1) / 5 ^ (t + 1)) * V * (∏ p ∈ S, (1 + p)) =
        2 * x * (c / 5 ^ (t + 1)) * ∏ p ∈ S, p → n ≤ N

section

private theorem seed_fives {m : ℕ} (hm : Odd m) :
    (4 ^ m + 1).factorization 5 = 1 + m.factorization 5 := by
  have h5 : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨h5⟩
  have h := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) hm
  simpa only [one_pow, ← Nat.factorization_def _ h5, Nat.reduceAdd,
    h5.factorization_self] using h

-- The core product identity follows @ubuwaits's fixed-core reduction R2.H2.R3.
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private theorem five_balance {c V m : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hm : Odd m) (hp : ∀ p ∈ S, p.Prime)
    (E : (4 ^ m + 1) * V * (∏ p ∈ S, (1 + p)) =
      2 * 4 ^ m * c * ∏ p ∈ S, p) :
    1 + m.factorization 5 + V.factorization 5 + (∑ p ∈ S, (1 + p).factorization 5) =
      c.factorization 5 + (if 5 ∈ S then 1 else 0) := by
  have hP := Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hprod : (∏ p ∈ S, p).factorization 5 = if 5 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p h => (hp p h).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p h => by rw [(hp p h).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S 5 _
  have hunit : ¬ 5 ∣ 2 * 4 ^ m := by
    intro hd
    have h5 : Nat.Prime 5 := by decide
    rcases h5.dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 5 ∣ 2) h
    · exact (by decide : ¬ 5 ∣ 4) (h5.dvd_of_dvd_pow h)
  have h := congrArg (fun z : ℕ => z.factorization 5) E
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hV) (Finset.prod_ne_zero_iff.mpr hQ),
    Nat.factorization_mul (by positivity) hV, Nat.factorization_prod hQ,
    Nat.factorization_mul (mul_ne_zero (by positivity) hc) hP,
    Nat.factorization_mul (by positivity) hc] at h
  simpa only [Finsupp.add_apply, Finsupp.finsetSum_apply, seed_fives hm, hprod,
    Nat.factorization_eq_zero_of_not_dvd hunit, zero_add] using h

private theorem bound_half (simple : H1) (core : H2) {c : ℕ} (hc : Odd c)
    (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ M : ℕ, ∀ m : ℕ, Odd m → 3 ≤ m → ∀ S : Finset ℕ, 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((4 ^ m + 1) * V) → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      (4 ^ m + 1) * V * (∏ p ∈ S, (1 + p)) = 2 * 4 ^ m * c * (∏ p ∈ S, p) → m ≤ M := by
  classical
  intro V
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have five : Nat.Prime 5 := by decide
  by_cases h5c : 5 ∣ c
  · let B (t : ℕ) := if h : t < c.factorization 5 then (core c hc powerful h5c t h).choose else 0
    refine ⟨(Finset.range (c.factorization 5)).sup (fun t => 5 ^ t * B t), ?_⟩
    intro m hm hm3 S hcard hsub hp E
    have hnot : 5 ∉ S := fun h => (hp 5 h).2 h5c
    have val := five_balance hc.pos.ne' hV hm (fun p h => (hp p h).1) E
    rw [if_neg hnot, Nat.add_zero] at val
    let t := m.factorization 5
    let n := ordCompl[5] m
    have hmn : 5 ^ t * n = m := Nat.ordProj_mul_ordCompl_eq_self m 5
    have ht : t < c.factorization 5 := by dsimp [t]; omega
    have hnoc : ¬ 5 ∣ n := Nat.not_dvd_ordCompl five hm.pos.ne'
    have hodd : Odd n := (Nat.odd_mul.mp (hmn.symm ▸ hm)).2
    have hxc : 5 ^ (t + 1) ∣ c := (five.pow_dvd_iff_le_factorization hc.pos.ne').mpr ht
    have hxs : 5 ^ (t + 1) ∣ 4 ^ m + 1 :=
      (five.pow_dvd_iff_le_factorization (by positivity)).mpr (by rw [seed_fives hm]; dsimp [t]; omega)
    have hn : n ≤ B t := by
      dsimp only [B]
      rw [dif_pos ht]
      refine (core c hc powerful h5c t ht).choose_spec n hodd hnoc ?_ S hcard ?_ hp ?_ ?_
      · simpa only [hmn] using hm3
      · simpa only [hmn] using hsub
      · simpa only [t, V, Nat.add_comm 1] using val
      · rw [hmn]
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ (t + 1))
        calc
          _ = (5 ^ (t + 1) * ((4 ^ m + 1) / 5 ^ (t + 1))) * V * ∏ p ∈ S, (1 + p) := by ring
          _ = 2 * 4 ^ m * c * ∏ p ∈ S, p := by rw [Nat.mul_div_cancel' hxs, E]
          _ = 2 * 4 ^ m * (5 ^ (t + 1) * (c / 5 ^ (t + 1))) * ∏ p ∈ S, p := by rw [Nat.mul_div_cancel' hxc]
          _ = _ := by ring
    exact hmn ▸ (Nat.mul_le_mul_left (5 ^ t) hn).trans
      (Finset.le_sup (f := fun j => 5 ^ j * B j) (Finset.mem_range.mpr ht))
  · obtain ⟨M, hM⟩ := simple c hc powerful h5c
    refine ⟨M, ?_⟩
    intro m hm hm3 S hcard hsub hp E
    have val := five_balance hc.pos.ne' hV hm (fun p h => (hp p h).1) E
    rw [Nat.factorization_eq_zero_of_not_dvd h5c, zero_add] at val
    have h5S : 5 ∈ S := by
      by_contra h
      rw [if_neg h] at val
      omega
    rw [if_pos h5S] at val
    have nd (z : ℕ) (hz : z ≠ 0) (hv : z.factorization 5 = 0) : ¬ 5 ∣ z := by
      simpa [Nat.factorization_eq_zero_iff, five, hz] using hv
    let T := S.erase 5
    have hT (p : ℕ) (h : p ∈ T) : p ∈ S := Finset.mem_of_mem_erase h
    apply hM m (nd V hV (by omega)) hm hm3 (nd m hm.pos.ne' (by omega)) T
    · dsimp only [T]; rw [Finset.card_erase_of_mem h5S]; omega
    · exact fun _ h => hsub (hT _ h)
    · intro p h
      have hle := Finset.single_le_sum (f := fun p : ℕ => (1 + p).factorization 5)
        (fun _ _ => Nat.zero_le _) (hT p h)
      have hnd := nd (1 + p) (by omega) (by omega)
      exact ⟨(hp p (hT p h)).1, (hp p (hT p h)).2, Finset.ne_of_mem_erase h, by omega⟩
    · have hd : 5 ∣ 4 ^ m + 1 := by
        simpa using hm.nat_add_dvd_pow_add_pow 4 1
      rw [← Finset.mul_prod_erase S (fun p => 1 + p) h5S,
        ← Finset.mul_prod_erase S (fun p => p) h5S] at E
      change (4 ^ m + 1) * V * (6 * ∏ p ∈ T, (1 + p)) = 2 * 4 ^ m * c * (5 * ∏ p ∈ T, p) at E
      have hs := Nat.mul_div_cancel' hd
      change 3 * ((4 ^ m + 1) / 5) * V * (∏ p ∈ T, (1 + p)) = 4 ^ m * c * ∏ p ∈ T, p
      nlinarith only [E, congrArg (fun z => z * V * (∏ p ∈ T, (1 + p))) hs]

end

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H2 := by
  intro simple core c hc powerful
  obtain ⟨M, hM⟩ := bound_half simple core hc powerful
  refine ⟨2 * M, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hsub hp E m hm ham _
  have hu := sigma_power_two_times (a := a) (by omega) hc hc.pos.ne'
  have hpow : 2 ^ a = 4 ^ m := by rw [ham, pow_mul]; norm_num
  rw [hu, hpow] at E hsub
  have h := hM m hm (by omega) S hcard hsub
    (fun p h => ⟨(hp p h).1, fun hd => (hp p h).2 (dvd_mul_of_dvd_right hd _)⟩)
    (by simpa only [Nat.mul_assoc] using E)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1
