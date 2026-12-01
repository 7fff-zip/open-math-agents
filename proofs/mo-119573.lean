import OMAStatements.S_mo_119573
import Mathlib

-- Disproof of MO 119573 (Erdos-Pomerance question), following the construction in
-- I. Z. Ruzsa, Few multiples of many primes, Studia Sci. Math. Hungar. 30 (1995), 123-125,
-- in the explicit base-B form given in a desk note on this problem (2026-11-30).
open Nat Finset

namespace Ruzsa

/-- The primes in `(n, 2n]`. -/
def bigPrimes (n : ℕ) : Finset ℕ := (Finset.Ioc n (2 * n)).filter Nat.Prime

/-- Small prime part of the central binomial coefficient, as in Mathlib's Bertrand proof. -/
lemma small_part (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p ≤
      (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  change ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- Large prime part: only the primes in `(n, 2n]` contribute, each at most `2n`. -/
lemma large_part (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ n.centralBinom.factorization p ≤
      (2 * n) ^ (bigPrimes n).card := by
  classical
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  calc ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ n.centralBinom.factorization p
      ≤ ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), (if p ∈ bigPrimes n then 2 * n else 1) := by
        apply Finset.prod_le_prod' fun p hp => ?_
        rw [Finset.mem_Ico] at hp
        split_ifs with h
        · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
        · simp only [bigPrimes, Finset.mem_filter, Finset.mem_Ioc, not_and] at h
          by_cases hpr : p.Prime
          · have hle : p ≤ n := by
              by_contra hc
              exact h ⟨by omega, by omega⟩ hpr
            rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hle (by omega)]
            simp
          · rw [factorization_eq_zero_of_not_prime _ hpr]; simp
    _ = ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1) ∩ bigPrimes n, 2 * n := Finset.prod_ite_mem _ _ _
    _ = (2 * n) ^ (Finset.Ico (2 * n / 3 + 1) (2 * n + 1) ∩ bigPrimes n).card := Finset.prod_const _
    _ ≤ (2 * n) ^ (bigPrimes n).card := by
        apply Nat.pow_le_pow_right (by omega)
        exact Finset.card_le_card Finset.inter_subset_right

lemma centralBinom_le (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (bigPrimes n).card := by
  rw [← Nat.prod_pow_factorization_centralBinom n,
    ← Finset.prod_range_mul_prod_Ico _ (show 2 * n / 3 + 1 ≤ 2 * n + 1 by omega)]
  exact mul_le_mul' (small_part n n_large) (large_part n n_large)

theorem four_pow_lt (n : ℕ) (hn : 4 ≤ n) :
    4 ^ n < n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (bigPrimes n).card) :=
  (four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul_left _ (centralBinom_le n (by omega)))


lemma key_ineq (a Q L : ℕ) (hQ : sqrt (2 * 2 ^ a) ≤ Q)
    (h : 3 * a + 3 * ((a + 1) * Q) + 3 * ((a + 1) * L) ≤ 2 ^ (a + 1)) :
    2 ^ a * ((2 * 2 ^ a) ^ sqrt (2 * 2 ^ a) * 4 ^ (2 * 2 ^ a / 3) * (2 * 2 ^ a) ^ L) ≤
      4 ^ (2 ^ a) := by
  have e2 : 2 * 2 ^ a = 2 ^ (a + 1) := by ring
  have e4 : ∀ k : ℕ, (4 : ℕ) ^ k = 2 ^ (2 * k) := fun k => by rw [pow_mul]; norm_num
  rw [e2, e4, e4]
  have h1 : (2 ^ (a + 1)) ^ sqrt (2 ^ (a + 1)) ≤ (2 ^ (a + 1)) ^ Q :=
    Nat.pow_le_pow_right (by positivity) (by rw [← e2]; exact hQ)
  calc 2 ^ a * ((2 ^ (a + 1)) ^ sqrt (2 ^ (a + 1)) * 2 ^ (2 * (2 ^ (a + 1) / 3)) *
        (2 ^ (a + 1)) ^ L)
      ≤ 2 ^ a * ((2 ^ (a + 1)) ^ Q * 2 ^ (2 * (2 ^ (a + 1) / 3)) * (2 ^ (a + 1)) ^ L) := by
        gcongr
    _ = 2 ^ (a + (a + 1) * Q + 2 * (2 ^ (a + 1) / 3) + (a + 1) * L) := by
        rw [← pow_mul, ← pow_mul]; rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (2 * 2 ^ a) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h3 : 3 * (2 ^ (a + 1) / 3) ≤ 2 ^ (a + 1) := Nat.mul_div_le _ _
        have h4 : 2 * 2 ^ a = 2 ^ (a + 1) := e2
        omega

/-- If `n = 2^a ≥ 4` and the parameters satisfy `key_ineq`, then `(n, 2n]` has more than `L`
primes. -/
lemma card_gt (a Q L : ℕ) (ha : 2 ≤ a) (hQ : sqrt (2 * 2 ^ a) ≤ Q)
    (h : 3 * a + 3 * ((a + 1) * Q) + 3 * ((a + 1) * L) ≤ 2 ^ (a + 1)) :
    L < (bigPrimes (2 ^ a)).card := by
  by_contra hc
  rw [not_lt] at hc
  have h4 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hlt := four_pow_lt (2 ^ a) h4
  have hle : 2 ^ a * ((2 * 2 ^ a) ^ sqrt (2 * 2 ^ a) * 4 ^ (2 * 2 ^ a / 3) *
      (2 * 2 ^ a) ^ (bigPrimes (2 ^ a)).card) ≤
      2 ^ a * ((2 * 2 ^ a) ^ sqrt (2 * 2 ^ a) * 4 ^ (2 * 2 ^ a / 3) * (2 * 2 ^ a) ^ L) := by
    gcongr
    · omega
  have := key_ineq a Q L hQ h
  omega

/-- Parameter choice: for `K ≥ 1` and `s ≥ 2` with `12 s (K+1)^2 ≤ 2^s`, the interval
`(2^a, 2^(a+1)]`, `a = sK + s - 2`, has more than `K * 2^(sK)` primes. -/
lemma card_gt_param (K s : ℕ) (hK : 1 ≤ K) (hs : 2 ≤ s) (hgrow : 12 * s * (K + 1) ^ 2 ≤ 2 ^ s) :
    K * 2 ^ (s * K) < (bigPrimes (2 ^ (s * K + s - 2))).card := by
  set a := s * K + s - 2 with ha_def
  set P := 2 ^ (s * K) with hP
  have hsK : s ≤ s * K := Nat.le_mul_of_pos_right s hK
  have ha2 : 2 ≤ a := by omega
  have ha1 : a + 1 = s * K + (s - 1) := by omega
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hpow : 2 ^ (a + 1) = P * 2 ^ (s - 1) := by rw [ha1, pow_add]
  have hs2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  apply card_gt a P (K * P) ha2
  · -- sqrt bound
    have : 2 * 2 ^ a ≤ P ^ 2 := by
      rw [hP, ← pow_mul, show 2 * 2 ^ a = 2 ^ (a + 1) by ring]
      apply Nat.pow_le_pow_right (by norm_num)
      have : s - 1 ≤ s * K := by omega
      omega
    calc sqrt (2 * 2 ^ a) ≤ sqrt (P ^ 2) := Nat.sqrt_le_sqrt this
      _ = P := Nat.sqrt_eq' P
  · rw [hpow]
    have hA : a ≤ s * (K + 1) := by rw [ha_def]; ring_nf; omega
    have hA1 : a + 1 ≤ s * (K + 1) := by rw [ha_def]; ring_nf; omega
    have hg : 6 * (s * (K + 1) ^ 2) ≤ 2 ^ (s - 1) := by
      have : 12 * s * (K + 1) ^ 2 = 2 * (6 * (s * (K + 1) ^ 2)) := by ring
      omega
    calc 3 * a + 3 * ((a + 1) * P) + 3 * ((a + 1) * (K * P))
        ≤ 3 * (s * (K + 1) * P) + 3 * (s * (K + 1) * P) + 3 * (s * (K + 1) * (K * P)) := by
          gcongr
          · calc a = a * 1 := (mul_one a).symm
              _ ≤ s * (K + 1) * P := Nat.mul_le_mul hA hP1
      _ ≤ 6 * (s * (K + 1) ^ 2) * P := by
          have : 3 * (s * (K + 1) * P) + 3 * (s * (K + 1) * P) + 3 * (s * (K + 1) * (K * P))
              = 3 * s * (K + 1) * P * (K + 2) := by ring
          rw [this]
          have : 6 * (s * (K + 1) ^ 2) * P = 3 * s * (K + 1) * P * (2 * K + 2) := by ring
          rw [this]
          apply Nat.mul_le_mul_left; omega
      _ ≤ 2 ^ (s - 1) * P := Nat.mul_le_mul_right _ hg
      _ = P * 2 ^ (s - 1) := by ring

/-- A suitable `s` exists for every `K`. -/
lemma exists_s (K : ℕ) : ∃ s, 2 ≤ s ∧ 12 * s * (K + 1) ^ 2 ≤ 2 ^ s := by
  set C := 12 * (K + 1) ^ 2
  refine ⟨2 * (2 * C + 1), by omega, ?_⟩
  set t := 2 * C + 1
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  have : 12 * (2 * t) * (K + 1) ^ 2 = 2 * C * t := by simp only [C]; ring
  rw [this, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  calc 2 * C * t ≤ t * t := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul ht.le ht.le
    _ = 4 ^ t := by rw [← mul_pow]; norm_num


/-- Base-`B` digit expansion of `p mod B^n`. -/
lemma mod_pow_eq_sum (B n p : ℕ) :
    p % B ^ n = ∑ j ∈ Finset.range n, (p / B ^ j % B) * B ^ j := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ, mul_comm (B ^ n)]

/-- Weights: `j + 1` on the lower `K` digits, `0` on the top digit. -/
def wt (K j : ℕ) : ℕ := if j < K then j + 1 else 0

/-- The residue `s_p` of Ruzsa's construction. -/
def sres (B K p : ℕ) : ℕ := ∑ j ∈ Finset.range (K + 1), wt K j * (p / B ^ j % B) * B ^ j

lemma sres_lt (B K p : ℕ) (hB : 0 < B) : sres B K p < K * B ^ K + 1 := by
  unfold sres
  rw [Finset.sum_range_succ]
  have htop : wt K K = 0 := by simp [wt]
  rw [htop, zero_mul, zero_mul, add_zero]
  have h1 : ∑ j ∈ Finset.range K, wt K j * (p / B ^ j % B) * B ^ j ≤
      ∑ j ∈ Finset.range K, K * ((p / B ^ j % B) * B ^ j) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    have : wt K j ≤ K := by simp only [wt, if_pos hj]; omega
    rw [mul_assoc]; exact Nat.mul_le_mul_right _ this
  rw [← Finset.mul_sum, ← mod_pow_eq_sum] at h1
  have h2 : p % B ^ K < B ^ K := Nat.mod_lt _ (by positivity)
  have h3 : K * (p % B ^ K) ≤ K * B ^ K := Nat.mul_le_mul_left _ h2.le
  omega

/-- The value `ℓ p - s_p` as a function of `ℓ` and the digit vector. -/
def V (B K ℓ : ℕ) (δ : Fin (K + 1) → ℕ) : ℤ :=
  ∑ j : Fin (K + 1), ((ℓ : ℤ) - (wt K j : ℤ)) * (δ j : ℤ) * (B : ℤ) ^ (j : ℕ)

def digitsVec (B K p : ℕ) : Fin (K + 1) → ℕ := fun j => p / B ^ (j : ℕ) % B

lemma V_digits (B K ℓ p : ℕ) (hp : p < B ^ (K + 1)) :
    V B K ℓ (digitsVec B K p) = (ℓ : ℤ) * p - sres B K p := by
  have hpe : (p : ℤ) = ∑ j ∈ Finset.range (K + 1), ((p / B ^ j % B : ℕ) : ℤ) * (B : ℤ) ^ j := by
    have h := mod_pow_eq_sum B (K + 1) p
    rw [Nat.mod_eq_of_lt hp] at h
    conv_lhs => rw [h]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hs : (sres B K p : ℤ) = ∑ j ∈ Finset.range (K + 1),
      (wt K j : ℤ) * ((p / B ^ j % B : ℕ) : ℤ) * (B : ℤ) ^ j := by
    unfold sres
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  unfold V digitsVec
  rw [Fin.sum_univ_eq_sum_range (fun j => ((ℓ : ℤ) - (wt K j : ℤ)) * ((p / B ^ j % B : ℕ) : ℤ) *
    (B : ℤ) ^ j) (K + 1)]
  rw [hpe, hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The index of the digit killed by multiplier `ℓ`. -/
def kill (K ℓ : ℕ) : Fin (K + 1) := ⟨(ℓ - 1) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩

lemma V_update (B K ℓ : ℕ) (h1 : 1 ≤ ℓ) (hK : ℓ ≤ K) (δ : Fin (K + 1) → ℕ) :
    V B K ℓ δ = V B K ℓ (Function.update δ (kill K ℓ) 0) := by
  unfold V
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = kill K ℓ
  · subst hj
    have hk : ((kill K ℓ : Fin (K + 1)) : ℕ) = ℓ - 1 := by
      simp only [kill]; exact Nat.mod_eq_of_lt (by omega)
    have hw : wt K (kill K ℓ) = ℓ := by
      simp only [wt, hk]; rw [if_pos (by omega)]; omega
    rw [hw]; simp
  · rw [Function.update_of_ne hj]

/-- The digit vectors with the killed digit equal to zero. -/
def slots (B K ℓ : ℕ) : Finset (Fin (K + 1) → ℕ) :=
  Fintype.piFinset fun j => if j = kill K ℓ then ({0} : Finset ℕ) else Finset.range B

lemma card_slots (B K ℓ : ℕ) : (slots B K ℓ).card = B ^ K := by
  classical
  unfold slots
  rw [Fintype.card_piFinset]
  have : ∀ j : Fin (K + 1), (if j = kill K ℓ then ({0} : Finset ℕ) else Finset.range B).card =
      if j = kill K ℓ then 1 else B := by
    intro j; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

end Ruzsa

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119573.main) := by
  intro hmain
  obtain ⟨c, hc⟩ := hmain
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * c + 2 := ⟨_, rfl⟩
  obtain ⟨s, hs2, hgrow⟩ := Ruzsa.exists_s K
  have hcard := Ruzsa.card_gt_param K s (by omega) hs2 hgrow
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ s := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (s * K + s - 2) := ⟨_, rfl⟩
  rw [← hm] at hcard
  have hBpos : 0 < B := by rw [hB]; positivity
  have hBK : B ^ K = 2 ^ (s * K) := by rw [hB, ← pow_mul]
  have hsK : s ≤ s * K := Nat.le_mul_of_pos_right s (by omega)
  -- `K B^K ≤ m`
  have h4K : 4 * K ≤ 2 ^ s := le_trans (by nlinarith) hgrow
  have hs22 : 2 ^ s = 2 ^ (s - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hm' : m = 2 ^ (s * K) * 2 ^ (s - 2) := by rw [hm, ← pow_add]; congr 1; omega
  have hKBm : K * B ^ K ≤ m := by
    rw [hBK, hm', mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  -- `2m < B^(K+1)`
  have h2m : 2 * m < B ^ (K + 1) := by
    have e1 : 2 * m = 2 ^ (s * K + s - 2 + 1) := by rw [hm, pow_succ]; ring
    have e2 : B ^ (K + 1) = 2 ^ (s * K + s) := by rw [hB, ← pow_mul]; ring_nf
    rw [e1, e2]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmpos : 0 < m := by rw [hm]; positivity
  -- the primes
  have hmemPr : ∀ p, p ∈ Ruzsa.bigPrimes m ↔ p ∈ OMA.S_mo_119573.Pr (2 * m) := by
    intro p
    simp only [Ruzsa.bigPrimes, Finset.mem_filter, Finset.mem_Ioc, OMA.S_mo_119573.Pr,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by omega, h2⟩
    · rintro ⟨h3, h1, h2⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  have hpPF : ∀ p ∈ Ruzsa.bigPrimes m, p.Prime ∧ m < p ∧ p ≤ 2 * m := by
    intro p hp
    simp only [Ruzsa.bigPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  have hsp : ∀ p ∈ Ruzsa.bigPrimes m, Ruzsa.sres B K p < p := by
    intro p hp
    have := Ruzsa.sres_lt B K p hBpos
    have := (hpPF p hp).2.1
    omega
  -- Chinese remainder theorem
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun p => Ruzsa.sres B K p) id
    (Ruzsa.bigPrimes m) (fun p hp => (hpPF p hp).1.ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hpPF p hp).1 (hpPF q hq).1).2 hne)
  obtain ⟨f, hinj, hf⟩ := hc (2 * m) (by omega) x
  -- the small target set
  let T : Finset ℤ := (Finset.Icc 1 K).biUnion
    (fun ℓ => (Ruzsa.slots B K ℓ).image (fun δ => (x : ℤ) + Ruzsa.V B K ℓ δ))
  have hTcard : T.card ≤ K * B ^ K := by
    calc T.card ≤ ∑ ℓ ∈ Finset.Icc 1 K,
          ((Ruzsa.slots B K ℓ).image (fun δ => (x : ℤ) + Ruzsa.V B K ℓ δ)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 K, B ^ K := by
          apply Finset.sum_le_sum
          intro ℓ _
          exact (Finset.card_image_le).trans (Ruzsa.card_slots B K ℓ).le
      _ = K * B ^ K := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have hmaps : ∀ p ∈ Ruzsa.bigPrimes m, (f p : ℤ) ∈ T := by
    intro p hp
    obtain ⟨hpr, hmp, hp2m⟩ := hpPF p hp
    obtain ⟨hdiv, hxlt, hfle⟩ := hf p ((hmemPr p).1 hp)
    obtain ⟨t, hft⟩ : ∃ t, f p = x + t := ⟨f p - x, by omega⟩
    have hmodx : x ≡ Ruzsa.sres B K p [MOD p] := hx p hp
    have hdvd : p ∣ Ruzsa.sres B K p + t := by
      have h1 : x + t ≡ Ruzsa.sres B K p + t [MOD p] := Nat.ModEq.add_right t hmodx
      have h2 : x + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (hft ▸ hdiv)
      exact Nat.modEq_zero_iff_dvd.1 (h1.symm.trans h2)
    obtain ⟨ℓ, hℓ⟩ := hdvd
    have ht1 : 1 ≤ t := by omega
    have htK : t ≤ K * m := by
      have : c * (2 * m) ≤ K * m := by rw [hK]; nlinarith
      omega
    have hspp := hsp p hp
    have hℓ1 : 1 ≤ ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · rw [h, mul_zero] at hℓ; omega
      · exact h
    have hℓK : ℓ ≤ K := by
      by_contra hcon
      have h1 : p * (K + 1) ≤ p * ℓ := Nat.mul_le_mul_left _ (by omega)
      have h2 : m * K < p * K := Nat.mul_lt_mul_of_pos_right hmp (by omega)
      have h3 : p * (K + 1) = p * K + p := by ring
      have h4 : K * m = m * K := by ring
      omega
    have hV : (f p : ℤ) = x + Ruzsa.V B K ℓ (Ruzsa.digitsVec B K p) := by
      rw [Ruzsa.V_digits B K ℓ p (lt_of_le_of_lt hp2m h2m), hft]
      have : ((Ruzsa.sres B K p : ℕ) : ℤ) + t = p * ℓ := by exact_mod_cast hℓ
      push_cast
      linarith
    rw [Ruzsa.V_update B K ℓ hℓ1 hℓK] at hV
    refine Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_Icc.2 ⟨hℓ1, hℓK⟩, Finset.mem_image.2 ⟨_, ?_, hV.symm⟩⟩
    rw [Ruzsa.slots, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = Ruzsa.kill K ℓ
    · subst hj; simp
    · rw [if_neg hj, Function.update_of_ne hj, Finset.mem_range]
      exact Nat.mod_lt _ hBpos
  have hle : (Ruzsa.bigPrimes m).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => (f p : ℤ))
    · intro p hp; exact hmaps p hp
    · intro p hp q hq hpq
      have : f p = f q := by simpa using hpq
      exact hinj ((hmemPr p).1 hp) ((hmemPr q).1 hq) this
  rw [hBK] at hTcard
  omega

