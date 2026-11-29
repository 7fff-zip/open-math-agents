import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4

/-! A prime-power sieve for carry failures on arithmetic progressions. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3

open Finset
open scoped Classical

/-- Count the endpoints with a bottom digit at most `k` and no carry in
the next `d` digits. The progression is invertible modulo the full period. -/
def H1 : Prop :=
  ∀ k M T p d : ℕ, 0 < M → p.Prime → 2 * k + 2 < p → p.Coprime M →
    p ^ (d + 1) ≤ T →
    let F := (range T).filter fun t =>
      let n := M * (t + 1) - 1
      n % p ≤ k ∧ ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (n % p ^ j) < p ^ j
    (F.card : ℚ) ≤ 2 * (k + 1) * T * (2 / 3 : ℚ) ^ d / p

/-- Find many endpoints with carries for the primes whose first `r + 1`
digits have a period longer than the search interval. The geometric margin
pays for removing failures at all shorter periods. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ r T : ℕ, 1 ≤ r ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
      (((k + 1) * (T / B + Nat.sqrt (M * T) + 1) : ℕ) : ℚ) +
        12 * (k + 1) * T * (2 / 3 : ℚ) ^ r < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → T < p ^ (r + 1) →
        let n := M * (t + 1) - 1
        n % p ≤ k → ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

lemma primeBand_reciprocal (P : Finset ℕ) (T d : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2)) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ 2 := by
  by_cases hne : P.Nonempty
  · let z := P.max' hne
    have hz : z ∈ P := P.max'_mem hne
    have hzpos : 0 < z := (hP z hz).1.pos
    have hpz (p : ℕ) (hp : p ∈ P) : p ≤ z := P.le_max' p hp
    have hsquare (p : ℕ) (hp : p ∈ P) : z < p * p := by
      by_contra! hle
      have hpow := Nat.pow_le_pow_left hle (d + 1)
      rw [← pow_two, ← pow_mul] at hpow
      have hupper : p ^ (d + 2) ≤ p ^ (2 * (d + 1)) :=
        pow_le_pow_right' (hP p hp).1.one_lt.le (by omega)
      exact (hP p hp).2.2.not_ge (hupper.trans (hpow.trans (hP z hz).2.1))
    let multiples (p : ℕ) := (Icc 1 (z / p)).image (fun u => p * u)
    have hcard (p : ℕ) (hp : p ∈ P) : (multiples p).card = z / p := by
      dsimp only [multiples]
      rw [card_image_of_injective _ (fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left (hP p hp).1.pos h)]
      simp
    have hdisj : (P : Set ℕ).PairwiseDisjoint multiples := by
      intro p hp q hq hpq
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, heq⟩ := mem_image.mp hy
      have hxpos : 0 < p * u := Nat.mul_pos (hP p hp).1.pos (mem_Icc.mp hu).1
      have hxz : p * u ≤ z :=
        (Nat.mul_le_mul_left p (mem_Icc.mp hu).2).trans (Nat.mul_div_le z p)
      have hdvd : p * q ∣ p * u :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
          (dvd_mul_right p u) (heq ▸ dvd_mul_right q v)
      have hle := (Nat.le_of_dvd hxpos hdvd).trans hxz
      rcases le_total p q with h | h
      · exact (hsquare p hp).not_ge ((Nat.mul_le_mul_left p h).trans hle)
      · exact (hsquare q hq).not_ge ((Nat.mul_le_mul_right q h).trans hle)
    have hsubset : P.biUnion multiples ⊆ Icc 1 z := by
      intro x hx
      obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨Nat.mul_pos (hP p hp).1.pos (mem_Icc.mp hu).1,
        (Nat.mul_le_mul_left p (mem_Icc.mp hu).2).trans (Nat.mul_div_le z p)⟩
    have hcounts : (∑ p ∈ P, z / p) ≤ z := by
      calc
        _ = ∑ p ∈ P, (multiples p).card := sum_congr rfl fun p hp => (hcard p hp).symm
        _ = (P.biUnion multiples).card := (card_biUnion hdisj).symm
        _ ≤ z := by simpa using card_le_card hsubset
    have hfloor (p : ℕ) (hp : p ∈ P) : (1 : ℚ) / p ≤ 2 * (z / p : ℕ) / z := by
      have hppos : 0 < p := (hP p hp).1.pos
      have hq : 1 ≤ z / p := (Nat.le_div_iff_mul_le hppos).2 (by simpa using hpz p hp)
      have hrem := Nat.mod_lt z hppos
      have hsplit := Nat.div_add_mod z p
      have hmul := Nat.mul_le_mul_left p hq
      have hn : z ≤ 2 * (z / p) * p := by
        rw [mul_assoc, mul_comm (z / p)]
        omega
      have hpQ : (0 : ℚ) < p := by exact_mod_cast hppos
      have hzQ : (0 : ℚ) < z := by exact_mod_cast hzpos
      apply (div_le_div_iff₀ hpQ hzQ).2
      simpa using (show (z : ℚ) ≤ 2 * (z / p : ℕ) * p by exact_mod_cast hn)
    calc
      _ ≤ ∑ p ∈ P, (2 * (z / p : ℕ) / z : ℚ) := sum_le_sum hfloor
      _ = 2 * (↑(∑ p ∈ P, z / p) : ℚ) / z := by
        rw [Nat.cast_sum, mul_sum, sum_div]
      _ ≤ 2 := by
        have hzQ : (0 : ℚ) < z := by exact_mod_cast hzpos
        apply (div_le_iff₀ hzQ).2
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcounts) (by norm_num)
  · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma remainder_to_window {p n j : ℕ} (hp : p.Prime) (hj : 2 ≤ j)
    (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ^ 2 ≤ 2 * n ∧
      ∃ a m : ℕ, 2 ≤ a ∧ (2 * m + 1) * p ^ a ≤ 2 * n ∧ 2 * n < (2 * m + 2) * p ^ a := by
  have hmod := Nat.mod_lt n (pow_pos hp.pos j)
  have hsplit := Nat.div_add_mod n (p ^ j)
  have hbase : p ^ 2 ≤ p ^ j := pow_le_pow_right' hp.one_lt.le hj
  refine ⟨hbase.trans (h.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))),
    j, n / p ^ j, hj, ?_, ?_⟩
  · rw [add_mul, one_mul, mul_assoc, mul_comm (n / p ^ j)]
    omega
  · rw [add_mul, mul_assoc, mul_comm (n / p ^ j)]
    omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4.H2 := by
  intro hLocal hLong k
  obtain ⟨B, hB, hLong⟩ := hLong k
  refine ⟨B, hB, ?_⟩
  intro M hM hSmooth
  obtain ⟨r, T, hr, G, hG, hmargin, hGood⟩ := hLong M hM hSmooth
  let P (d : ℕ) := (range (T + 1)).filter fun p =>
    p.Prime ∧ B < p ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2)
  let F (d p : ℕ) := (range T).filter fun t =>
    let n := M * (t + 1) - 1
    n % p ≤ k ∧ ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (n % p ^ j) < p ^ j
  let bad := (Ico r T).biUnion fun d => (P d).biUnion (F d)
  let C : ℚ := 2 * (k + 1) * T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hband (d : ℕ) : (((P d).biUnion (F d)).card : ℚ) ≤
      2 * (C * (2 / 3 : ℚ) ^ d) := by
    have hpdata (p : ℕ) (hp : p ∈ P d) :
        p.Prime ∧ B < p ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2) :=
      (mem_filter.mp hp).2
    have hrec := primeBand_reciprocal (P d) T d fun p hp =>
      ⟨(hpdata p hp).1, (hpdata p hp).2.2⟩
    calc
      _ ≤ ↑(∑ p ∈ P d, (F d p).card) := by exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ P d, ((F d p).card : ℚ) := by norm_cast
      _ ≤ ∑ p ∈ P d, (C * (2 / 3 : ℚ) ^ d * (1 / p)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpPrime, hpB, hpT, _⟩ := hpdata p hp
        have hcop := hpPrime.coprime_iff_not_dvd.mpr fun hd =>
          hpB.not_ge (hSmooth p hpPrime hd)
        simpa [C, F, div_eq_mul_inv] using hLocal k M T p d (by omega)
          hpPrime (by omega) hcop hpT
      _ = C * (2 / 3 : ℚ) ^ d * ∑ p ∈ P d, (1 / (p : ℚ)) := by rw [mul_sum]
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hrec (mul_nonneg hC (by positivity))
  have hbad : (bad.card : ℚ) ≤ 12 * (k + 1) * T * (2 / 3 : ℚ) ^ r := by
    have hgeo := geom_sum_Ico_le_of_lt_one (m := r) (n := T)
      (by norm_num : (0 : ℚ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℚ) < 1)
    calc
      _ ≤ ↑(∑ d ∈ Ico r T, ((P d).biUnion (F d)).card) := by
        exact_mod_cast (card_biUnion_le (s := Ico r T) (t := fun d => (P d).biUnion (F d)))
      _ = ∑ d ∈ Ico r T, (((P d).biUnion (F d)).card : ℚ) := by norm_cast
      _ ≤ ∑ d ∈ Ico r T, (2 * (C * (2 / 3 : ℚ) ^ d)) := sum_le_sum fun d _ => hband d
      _ = 2 * C * ∑ d ∈ Ico r T, (2 / 3 : ℚ) ^ d := by simp only [mul_sum, mul_assoc]
      _ ≤ 2 * C * ((2 / 3 : ℚ) ^ r / (1 - 2 / 3)) :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by dsimp [C]; ring
  refine ⟨T, G \ bad, sdiff_subset.trans hG, ?_, ?_⟩
  · have hdelete : G.card ≤ (G \ bad).card + bad.card := by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have hdeleteQ : (G.card : ℚ) ≤ ((G \ bad).card : ℚ) + bad.card := by exact_mod_cast hdelete
    exact_mod_cast (show (((k + 1) * (T / B + Nat.sqrt (M * T) + 1) : ℕ) : ℚ) <
      ((G \ bad).card : ℚ) by linarith)
  · intro t ht p hp hpB n hn
    obtain ⟨htG, htBad⟩ := mem_sdiff.mp ht
    suffices ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) by
      obtain ⟨j, hj, hjump⟩ := this
      exact remainder_to_window hp hj hjump
    by_cases hlong : T < p ^ (r + 1)
    · exact hGood t htG p hp hpB hlong hn
    · have hperiod : p ^ (r + 1) ≤ T := le_of_not_gt hlong
      have hT : T ≠ 0 := (Nat.zero_lt_of_lt (mem_range.mp (hG htG))).ne'
      have hlog := Nat.pow_log_le_self p hT
      have hlogNext := Nat.lt_pow_succ_log_self hp.one_lt T
      have hrlog : r + 1 ≤ Nat.log p T := by
        by_contra! hlt
        exact hlogNext.not_ge
          ((pow_le_pow_right' hp.one_lt.le (by omega : (Nat.log p T).succ ≤ r + 1)).trans hperiod)
      let d := Nat.log p T - 1
      have hdlog : d + 1 = Nat.log p T := by dsimp [d]; omega
      have hdlogNext : d + 2 = (Nat.log p T).succ := by omega
      have hdT : d < T := by
        have := (Nat.lt_pow_self (n := Nat.log p T) hp.one_lt).trans_le hlog
        omega
      have hpT : p ≤ T :=
        (show p ≤ p ^ (r + 1) by simpa using
          (pow_le_pow_right' hp.one_lt.le (by omega : 1 ≤ r + 1))).trans hperiod
      have hpP : p ∈ P d := mem_filter.mpr
        ⟨mem_range.mpr (by omega), hp, hpB, hdlog ▸ hlog, hdlogNext ▸ hlogNext⟩
      by_contra hno
      apply htBad
      refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨by omega, hdT⟩, ?_⟩
      refine mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr ⟨hG htG, hn, ?_⟩⟩
      intro j hj _
      exact lt_of_not_ge fun hc => hno ⟨j, hj, hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3
