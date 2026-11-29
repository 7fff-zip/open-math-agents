import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1

/-!
Eliminate the central binomial coefficient and Kummer carry condition completely from
`Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R1.H2.R1.H2` (higher prime powers `e ≥ 3`):

1. Swap the LHS sum over `n ∈ T` and `p ∈ P3 n` to primes
   `p ∈ B := (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun p => p.Prime ∧ L < p)` and exponents
   `e ∈ Icc 3 (J + 1)`, dropping `+ (if p ≤ 2 * i then 1 else 0)`.
2. For each `p ∈ B` and `e ≥ 3` with `p ^ (d * e) < 2 ^ (J + 1)`, write `q = (n - i) / p ^ e`.
   By Kummer's theorem (`Nat.factorization_choose'`), each base-`p` digit `r < R_e` of `q` with
   `p ≤ 2 * ((q / p ^ r) % p)` forces a carry at `p ^ (r + e + 1)` in `(n - i).centralBinom`.
3. By an exponential-tilting identity in base `p` (`∑ q, 3 ^ (R - c(q)) = M * (p + 2 * ((p + 1) / 2)) ^ R`),
   for `p ≥ 4` and `e ≤ R` we obtain `4 ^ R * #{q | c(q) < e} ≤ M * 3 ^ e * 3 ^ R * p ^ R`.
   Since `d ≥ 11` gives `R_e ≥ 10 * e` and `R₀ := (J + 1) / (2 * (b + 1)) ≤ R_e - 4 * e`,
   and `3 ^ 5 ≤ 4 ^ 4`, summing the geometric series in `e ≥ 3` yields the unconditional bound
     `4 ^ R₀ * |T_bad(p)| ≤ 8 * 3 ^ R₀ * 2 ^ (J - 3 * b)`.
4. For `d` sufficiently large, the exponential decay `(3 / 4) ^ R₀` beats `64 * L * C * R₀ * (R₀ + 1)`,
   reducing `H2` to two decoupled lower bounds: prime density in `Bg := B.filter (fun p => p ^ (3 * d) ≤ 3 * 2 ^ (J - 1))`
   and a per-prime sieve lower bound on `T.filter (fun n => (n - i).factorization p = 3)`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma sum_three_pow_small_digits {p : ℕ} (hp : 2 ≤ p) (R M : ℕ) :
    ∑ q ∈ range (M * p ^ R),
      3 ^ (R - ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card) =
    M * (p + 2 * ((p + 1) / 2)) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hp_pos : 0 < p := by omega
    have hshift : ∀ q : ℕ,
        ((range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)).card +
          (if p ≤ 2 * (q % p) then 1 else 0) =
        ((range (R + 1)).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card := by
      intro q
      let F := (range (R + 1)).filter fun r => p ≤ 2 * ((q / p ^ r) % p)
      let G := (range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)
      have hG : G.image (· + 1) = F.erase 0 := by
        ext x
        simp only [G, F, mem_image, mem_filter, mem_range, mem_erase]
        constructor
        · rintro ⟨r, ⟨hr, hdig⟩, rfl⟩
          refine ⟨by omega, by omega, ?_⟩
          rwa [pow_succ', ← Nat.div_div_eq_div_mul]
        · rintro ⟨hx0, hxlt, hdig⟩
          refine ⟨x - 1, ⟨by omega, ?_⟩, by omega⟩
          have hx : x = (x - 1) + 1 := by omega
          rw [hx, pow_succ', ← Nat.div_div_eq_div_mul] at hdig
          exact hdig
      have hcard_img : (G.image (· + 1)).card = G.card :=
        card_image_of_injective G (fun _ _ h => by omega)
      by_cases h0 : p ≤ 2 * (q % p)
      · have hmem0 : 0 ∈ F := by
          simp only [F, mem_filter, mem_range, pow_zero, Nat.div_one]
          exact ⟨by omega, h0⟩
        have hce := card_erase_add_one hmem0
        rw [← hG, hcard_img] at hce
        simp only [h0, ↓reduceIte]
        exact hce
      · have hnot0 : 0 ∉ F := by
          simp only [F, mem_filter, mem_range, pow_zero, Nat.div_one]
          intro h; exact h0 h.2
        have her : F.erase 0 = F := erase_eq_of_notMem hnot0
        rw [her] at hG
        simp only [h0, ↓reduceIte, add_zero]
        exact hcard_img.symm.trans (congrArg card hG)
    have hbij :
        ∑ q ∈ range (M * p ^ (R + 1)),
          3 ^ (R + 1 - ((range (R + 1)).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card) =
        ∑ x ∈ range (M * p ^ R) ×ˢ range p,
          3 ^ (R - ((range R).filter fun r => p ≤ 2 * ((x.1 / p ^ r) % p)).card) *
            (if p ≤ 2 * x.2 then 1 else 3) := by
      refine sum_nbij (fun q => (q / p, q % p)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [mem_coe, mem_range] at hq
        simp only [mem_coe, mem_product, mem_range]
        refine ⟨?_, Nat.mod_lt q hp_pos⟩
        rw [Nat.div_lt_iff_lt_mul hp_pos]
        simpa [pow_succ, Nat.mul_assoc] using hq
      · intro a _ b _ h
        have h1 : a / p = b / p := congrArg Prod.fst h
        have h2 : a % p = b % p := congrArg Prod.snd h
        rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
      · intro x hx
        simp only [mem_coe, mem_product, mem_range] at hx
        refine ⟨p * x.1 + x.2, ?_, ?_⟩
        · simp only [mem_coe, mem_range]
          have h1 : p * x.1 + x.2 < p * (x.1 + 1) := by rw [Nat.mul_add, mul_one]; omega
          have h2 : p * (x.1 + 1) ≤ p * (M * p ^ R) := Nat.mul_le_mul_left p hx.1
          have h3 : p * (M * p ^ R) = M * p ^ (R + 1) := by rw [pow_succ]; ring
          omega
        · ext
          · simp [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hx.2]
          · simp [Nat.mul_add_mod, Nat.mod_eq_of_lt hx.2]
      · intro q _
        dsimp only
        have hc_le : ((range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)).card ≤ R := by
          simpa [card_range] using (card_filter_le (range R) _)
        have hs := hshift q
        by_cases h0 : p ≤ 2 * (q % p)
        · simp only [h0, ↓reduceIte, mul_one] at hs ⊢
          congr 1; omega
        · simp only [h0, ↓reduceIte, add_zero] at hs ⊢
          rw [← pow_succ]
          congr 1; omega
    have hdigit_sum : ∑ d ∈ range p, (if p ≤ 2 * d then 1 else 3) = p + 2 * ((p + 1) / 2) := by
      have hsplit : ∑ d ∈ range p, (if p ≤ 2 * d then 1 else 3) =
          ∑ d ∈ (range p).filter (fun d => p ≤ 2 * d), 1 +
          ∑ d ∈ (range p).filter (fun d => ¬ p ≤ 2 * d), 3 := by
        rw [← sum_filter_add_sum_filter_not (range p) (fun d => p ≤ 2 * d)]
        congr 1
        · apply sum_congr rfl; intro d hd; simp [(mem_filter.mp hd).2]
        · apply sum_congr rfl; intro d hd; simp [(mem_filter.mp hd).2]
      have hlo : (range p).filter (fun d => ¬ p ≤ 2 * d) = range ((p + 1) / 2) := by
        ext d; simp only [mem_filter, mem_range]; omega
      have hhi : (range p).filter (fun d => p ≤ 2 * d) = Ico ((p + 1) / 2) p := by
        ext d; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [hsplit, hlo, hhi, sum_const, sum_const, card_range, Nat.card_Ico, smul_eq_mul,
        smul_eq_mul, mul_one]
      omega
    rw [hbij, sum_product]
    dsimp only
    have hfac :
        (∑ x ∈ range (M * p ^ R), ∑ y ∈ range p,
          3 ^ (R - ((range R).filter fun r => p ≤ 2 * (x / p ^ r % p)).card) *
            (if p ≤ 2 * y then 1 else 3)) =
        (∑ x ∈ range (M * p ^ R),
          3 ^ (R - ((range R).filter fun r => p ≤ 2 * (x / p ^ r % p)).card)) *
        (∑ y ∈ range p, if p ≤ 2 * y then 1 else 3) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
    rw [hfac, ih, hdigit_sum, pow_succ, Nat.mul_assoc]

private lemma card_digits_lt_e_large {p : ℕ} (hp : 4 ≤ p) (R M e : ℕ) (he : e ≤ R) :
    4 ^ R * ((range (M * p ^ R)).filter fun q =>
      ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card < e).card ≤
    M * 3 ^ e * 3 ^ R * p ^ R := by
  let S := (range (M * p ^ R)).filter fun q =>
    ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card < e
  have hsum_le : S.card * 3 ^ (R - e) ≤ M * (p + 2 * ((p + 1) / 2)) ^ R := by
    calc S.card * 3 ^ (R - e)
        = ∑ _q ∈ S, 3 ^ (R - e) := by simp
      _ ≤ ∑ q ∈ S, 3 ^ (R - ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card) := by
          apply sum_le_sum
          intro q hq
          have hlt := (mem_filter.mp hq).2
          exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ ∑ q ∈ range (M * p ^ R),
            3 ^ (R - ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = M * (p + 2 * ((p + 1) / 2)) ^ R := sum_three_pow_small_digits (by omega) R M
  have h4step : 4 * (p + 2 * ((p + 1) / 2)) ≤ 9 * p := by omega
  have h4pow : 4 ^ R * (p + 2 * ((p + 1) / 2)) ^ R ≤ 3 ^ R * (3 * p) ^ R := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) R
  have h3_pos : 0 < 3 ^ R := by positivity
  apply Nat.le_of_mul_le_mul_right _ h3_pos
  have h3split : 3 ^ (R - e) * 3 ^ e = 3 ^ R := by
    rw [← pow_add]; congr 1; omega
  calc (4 ^ R * S.card) * 3 ^ R
      = 4 ^ R * (S.card * 3 ^ (R - e)) * 3 ^ e := by rw [← h3split]; ring
    _ ≤ 4 ^ R * (M * (p + 2 * ((p + 1) / 2)) ^ R) * 3 ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_le)
    _ = M * 3 ^ e * (4 ^ R * (p + 2 * ((p + 1) / 2)) ^ R) := by ring
    _ ≤ M * 3 ^ e * (3 ^ R * (3 * p) ^ R) := Nat.mul_le_mul_left _ h4pow
    _ = (M * 3 ^ e * 3 ^ R * p ^ R) * 3 ^ R := by rw [Nat.mul_pow]; ring

private lemma large_digits_le_centralBinom_fac_pow {p m e R : ℕ} (hp : p.Prime)
    (hdvd : p ^ e ∣ m) :
    ((range R).filter fun r => p ≤ 2 * (((m / p ^ e) / p ^ r) % p)).card ≤
      m.centralBinom.factorization p := by
  let B := Nat.log p (m + m) + R + e + 2
  rw [Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (m + m) < B by dsimp [B]; omega)]
  apply card_le_card_of_injOn (fun r => r + e + 1)
  · intro r hr
    simp only [mem_coe, mem_filter, mem_range] at hr
    simp only [mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by dsimp [B]; omega⟩, ?_⟩
    set q := m / p ^ e
    have hm : m = p ^ e * q := (Nat.mul_div_cancel' hdvd).symm
    have hmod1 : m % p ^ (r + e + 1) = p ^ e * (q % p ^ (r + 1)) := by
      rw [hm, show r + e + 1 = e + (r + 1) by omega, pow_add, Nat.mul_mod_mul_left]
    have hmod2 : p ^ r * ((q / p ^ r) % p) ≤ q % p ^ (r + 1) := by
      have h := Nat.mod_mul_right_div_self q (p ^ r) p
      rw [← pow_succ] at h
      rw [← h]
      exact Nat.mul_div_le _ _
    have hmul : p ^ (r + e) * ((q / p ^ r) % p) ≤ m % p ^ (r + e + 1) := by
      rw [hmod1, show r + e = e + r by omega, pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (p ^ e) hmod2
    calc p ^ (r + e + 1)
        = p ^ (r + e) * p := by rw [pow_succ]
      _ ≤ p ^ (r + e) * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hr.2
      _ = p ^ (r + e) * ((q / p ^ r) % p) + p ^ (r + e) * ((q / p ^ r) % p) := by ring
      _ ≤ m % p ^ (r + e + 1) + m % p ^ (r + e + 1) := Nat.add_le_add hmul hmul
  · intro a _ b _ h
    dsimp only at h
    omega

private lemma per_prime_exp_bad_bound {L J i b p d e : ℕ}
    (hp : p.Prime) (hLp : L < p) (hL : 19 ≤ L) (hb : 4 ≤ b) (hlog : Nat.log 2 p = b)
    (hd : 11 ≤ d) (hJ : 3 * d * b ≤ J) (hi : i < L) (he : 3 ≤ e) :
    let R₀ := (J + 1) / (2 * (b + 1))
    4 ^ R₀ * ((Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
      L ≤ n ∧ (n - i).factorization p = e ∧ p ^ (d * e) ≤ n - i ∧
      (n - i).centralBinom.factorization p < e).card ≤
    2 * 3 ^ R₀ * ((2 * 2 ^ (J - 3 * b)) / 2 ^ (e - 3)) := by
  intro R₀
  let BadN := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
    L ≤ n ∧ (n - i).factorization p = e ∧ p ^ (d * e) ≤ n - i ∧
    (n - i).centralBinom.factorization p < e
  by_cases hne : BadN.Nonempty
  · obtain ⟨n0, hn0⟩ := hne
    simp only [BadN, mem_filter, mem_Ico] at hn0
    have hpde_lt : p ^ (d * e) < 2 ^ (J + 1) := by omega
    have hp_pos : 0 < p := hp.pos
    have hpe_pos : 0 < p ^ e := pow_pos hp_pos e
    have h2b_le_p : 2 ^ b ≤ p := by
      rw [← hlog]; exact Nat.pow_log_le_self 2 hp_pos.ne'
    have hp_lt_2b1 : p < 2 ^ (b + 1) := by
      rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    set Q := 2 ^ (J + 1) / p ^ e
    have hQ_pos : 0 < Q := by
      have h1 : p ^ e ≤ p ^ (d * e) := Nat.pow_le_pow_right hp_pos (by nlinarith)
      exact Nat.div_pos (le_trans h1 hpde_lt.le) hpe_pos
    set R := Nat.log p Q
    have hQ_lt : Q < p ^ (R + 1) := Nat.lt_pow_succ_log_self hp.one_lt Q
    have h2J_lt_p : 2 ^ (J + 1) < p ^ (R + e + 1) := by
      have h1 : 2 ^ (J + 1) < p ^ e * (Q + 1) := Nat.lt_mul_div_succ (2 ^ (J + 1)) hpe_pos
      have h2 : p ^ e * (Q + 1) ≤ p ^ e * p ^ (R + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hQ_lt)
      have h3 : p ^ e * p ^ (R + 1) = p ^ (R + e + 1) := by rw [← pow_add]; congr 1; omega
      omega
    have h10e_le_R : 10 * e ≤ R := by
      have hlt : p ^ (d * e) < p ^ (R + e + 1) := lt_trans hpde_lt h2J_lt_p
      have hexp : d * e < R + e + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      nlinarith
    have hR₀_le : R₀ + 4 * e ≤ R := by
      have h1 : p ^ (R + e + 1) < (2 ^ (b + 1)) ^ (R + e + 1) :=
        Nat.pow_lt_pow_left hp_lt_2b1 (by omega)
      rw [← pow_mul] at h1
      have h2 : 2 ^ (J + 1) < 2 ^ ((b + 1) * (R + e + 1)) := lt_trans h2J_lt_p h1
      have h3 : J + 1 < (b + 1) * (R + e + 1) :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
      have h4 : (J + 1) / (b + 1) ≤ R + e := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b + 1)).mpr (by rw [Nat.mul_comm]; exact h3)
        omega
      have h5 : R₀ = ((J + 1) / (b + 1)) / 2 := by
        dsimp [R₀]; rw [Nat.mul_comm 2 (b + 1), ← Nat.div_div_eq_div_mul]
      omega
    have hpR_le_Q : p ^ R ≤ Q := Nat.pow_log_le_self p hQ_pos.ne'
    have hQdiv_pos : 1 ≤ Q / p ^ R := Nat.div_pos hpR_le_Q (pow_pos hp_pos R)
    set M := Q / p ^ R + 1
    have hM_le : M ≤ 2 * (Q / p ^ R) := by omega
    have hQ_lt_Mp : Q + 1 ≤ M * p ^ R := by
      have h := Nat.lt_mul_div_succ Q (pow_pos hp_pos R)
      dsimp [M]; nlinarith
    let GoodQ := (range (M * p ^ R)).filter fun q =>
      ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card < e
    have hcard_le : BadN.card ≤ GoodQ.card := by
      apply card_le_card_of_injOn (fun n => (n - i) / p ^ e)
      · intro n hn
        simp only [BadN, mem_coe, mem_filter, mem_Ico] at hn
        rcases hn with ⟨⟨_, hn_lt⟩, hLn, hfac, _, hcb⟩
        have hne0 : n - i ≠ 0 := by omega
        have hdvd : p ^ e ∣ n - i := (hp.pow_dvd_iff_le_factorization hne0).mpr (by omega)
        simp only [GoodQ, mem_coe, mem_filter, mem_range]
        refine ⟨?_, ?_⟩
        · have hq_le : (n - i) / p ^ e ≤ Q := Nat.div_le_div_right (by omega)
          omega
        · have hld := large_digits_le_centralBinom_fac_pow (R := R) hp hdvd
          omega
      · intro a ha b' hb' h
        simp only [BadN, mem_coe, mem_filter, mem_Ico] at ha hb'
        dsimp only at h
        have ha_dvd : p ^ e ∣ a - i :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        have hb_dvd : p ^ e ∣ b' - i :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        have ha_eq : a - i = p ^ e * ((a - i) / p ^ e) := (Nat.mul_div_cancel' ha_dvd).symm
        have hb_eq : b' - i = p ^ e * ((b' - i) / p ^ e) := (Nat.mul_div_cancel' hb_dvd).symm
        rw [h] at ha_eq
        omega
    have hGoodQ : 4 ^ R * GoodQ.card ≤ M * 3 ^ e * 3 ^ R * p ^ R :=
      card_digits_lt_e_large (by omega) R M e (by omega)
    have h4R_bad : 4 ^ R * BadN.card ≤ 2 * Q * 3 ^ e * 3 ^ R := by
      calc 4 ^ R * BadN.card
          ≤ 4 ^ R * GoodQ.card := Nat.mul_le_mul_left _ hcard_le
        _ ≤ M * 3 ^ e * 3 ^ R * p ^ R := hGoodQ
        _ ≤ (2 * (Q / p ^ R)) * 3 ^ e * 3 ^ R * p ^ R :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM_le))
        _ = 2 * ((Q / p ^ R) * p ^ R) * 3 ^ e * 3 ^ R := by ring
        _ ≤ 2 * Q * 3 ^ e * 3 ^ R :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
              (Nat.div_mul_le_self Q (p ^ R))))
    have hpow_shift : 4 ^ R₀ * (3 ^ e * 3 ^ R) ≤ 3 ^ R₀ * 4 ^ R := by
      set t := R - (R₀ + 4 * e)
      have hR_eq : R = R₀ + 4 * e + t := by omega
      have h35_44 : 3 ^ (5 * e) ≤ 4 ^ (4 * e) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 4 ^ 4) e
      have h34_t : 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by decide) t
      rw [hR_eq, pow_add, pow_add, pow_add, pow_add]
      have h5e : 3 ^ e * 3 ^ (4 * e) = 3 ^ (5 * e) := by rw [← pow_add]; congr 1; omega
      calc 4 ^ R₀ * (3 ^ e * (3 ^ R₀ * 3 ^ (4 * e) * 3 ^ t))
          = 4 ^ R₀ * 3 ^ R₀ * (3 ^ e * 3 ^ (4 * e)) * 3 ^ t := by ring
        _ = 4 ^ R₀ * 3 ^ R₀ * 3 ^ (5 * e) * 3 ^ t := by rw [h5e]
        _ ≤ 4 ^ R₀ * 3 ^ R₀ * 4 ^ (4 * e) * 4 ^ t :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h35_44) h34_t
        _ = 3 ^ R₀ * (4 ^ R₀ * 4 ^ (4 * e) * 4 ^ t) := by ring
    have hQ_le : Q ≤ (2 * 2 ^ (J - 3 * b)) / 2 ^ (e - 3) := by
      have h3b_le_J : 3 * b ≤ J := le_trans (by
        have h1 : 3 * 1 * b ≤ 3 * d * b :=
          Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 (by omega : 1 ≤ d))
        simpa using h1) hJ
      have h2pow_le : 2 ^ (3 * b) * 2 ^ (e - 3) ≤ p ^ e := by
        have h1 : 3 * b + (e - 3) ≤ e * b := by
          have heq : e * b = 3 * b + (e - 3) * b := by
            rw [← Nat.add_mul, show 3 + (e - 3) = e by omega]
          rw [heq]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right (e - 3) (by omega)) (3 * b)
        calc 2 ^ (3 * b) * 2 ^ (e - 3)
            = 2 ^ (3 * b + (e - 3)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (e * b) := Nat.pow_le_pow_right (by decide) h1
          _ = (2 ^ b) ^ e := by rw [Nat.mul_comm e b, pow_mul]
          _ ≤ p ^ e := Nat.pow_le_pow_left h2b_le_p e
      have hdiv1 : Q ≤ 2 ^ (J + 1) / (2 ^ (3 * b) * 2 ^ (e - 3)) :=
        Nat.div_le_div_left h2pow_le (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      rw [← Nat.div_div_eq_div_mul] at hdiv1
      have hpow : 2 ^ (J + 1) = (2 * 2 ^ (J - 3 * b)) * 2 ^ (3 * b) := by
        have h1 : 2 * 2 ^ (J - 3 * b) = 2 ^ (J - 3 * b + 1) := by rw [pow_succ, Nat.mul_comm]
        rw [h1, ← pow_add, show J - 3 * b + 1 + 3 * b = J + 1 by omega]
      rw [hpow, Nat.mul_div_cancel _ (pow_pos (by decide) _)] at hdiv1
      exact hdiv1
    have h4R_pos : 0 < 4 ^ R := by positivity
    apply Nat.le_of_mul_le_mul_right _ h4R_pos
    calc (4 ^ R₀ * BadN.card) * 4 ^ R
        = 4 ^ R₀ * (4 ^ R * BadN.card) := by ring
      _ ≤ 4 ^ R₀ * (2 * Q * 3 ^ e * 3 ^ R) := Nat.mul_le_mul_left _ h4R_bad
      _ = 2 * Q * (4 ^ R₀ * (3 ^ e * 3 ^ R)) := by ring
      _ ≤ 2 * Q * (3 ^ R₀ * 4 ^ R) := Nat.mul_le_mul_left _ hpow_shift
      _ = (2 * 3 ^ R₀ * Q) * 4 ^ R := by ring
      _ ≤ (2 * 3 ^ R₀ * ((2 * 2 ^ (J - 3 * b)) / 2 ^ (e - 3))) * 4 ^ R :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ_le)
  · have hemp : BadN = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [BadN, hemp]

private lemma sum_div_two_pow_le (A E : ℕ) :
    ∑ j ∈ range E, A / 2 ^ j ≤ 2 * A := by
  have hpos : 0 < 2 ^ E := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [mul_sum]
  have hgeom_eq : ∑ j ∈ range E, 2 ^ (E - j) + 2 = 2 * 2 ^ E := by
    induction E with
    | zero => simp
    | succ E ih =>
      rw [sum_range_succ, show E + 1 - E = 1 by omega, pow_one]
      have hshift : ∑ j ∈ range E, 2 ^ (E + 1 - j) = 2 * ∑ j ∈ range E, 2 ^ (E - j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have hlt := mem_range.mp hj
        rw [show E + 1 - j = (E - j) + 1 by omega, pow_succ, Nat.mul_comm]
      rw [hshift, pow_succ]
      omega
  have hgeom : ∑ j ∈ range E, 2 ^ (E - j) ≤ 2 * 2 ^ E := by omega
  calc ∑ j ∈ range E, 2 ^ E * (A / 2 ^ j)
      ≤ ∑ j ∈ range E, 2 ^ (E - j) * A := by
        apply sum_le_sum
        intro j hj
        have hlt := mem_range.mp hj
        have hE : 2 ^ E = 2 ^ (E - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
        rw [hE, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le A (2 ^ j))
    _ = (∑ j ∈ range E, 2 ^ (E - j)) * A := (sum_mul _ _ _).symm
    _ ≤ (2 * 2 ^ E) * A := Nat.mul_le_mul_right A hgeom
    _ = 2 ^ E * (2 * A) := by ring

private lemma sq_mul_six_pow_le_seven_pow : ∀ r ≥ 60, (r + 1) ^ 2 * 6 ^ r ≤ 7 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hstep : 6 * (r + 2) ^ 2 ≤ 7 * (r + 1) ^ 2 := by nlinarith
    calc (r + 1 + 1) ^ 2 * 6 ^ (r + 1)
        = (6 * (r + 2) ^ 2) * 6 ^ r := by rw [pow_succ]; ring
      _ ≤ (7 * (r + 1) ^ 2) * 6 ^ r := Nat.mul_le_mul_right _ hstep
      _ = 7 * ((r + 1) ^ 2 * 6 ^ r) := by ring
      _ ≤ 7 * 7 ^ r := Nat.mul_le_mul_left 7 ih
      _ = 7 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]

private lemma const_mul_seven_pow_le_eight_pow (K : ℕ) :
    ∀ r ≥ 6 * K, K * 7 ^ r ≤ 8 ^ r := by
  have hbase : ∀ m : ℕ, 2 ^ m * 7 ^ (6 * m) ≤ 8 ^ (6 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h6 : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
      calc 2 ^ (m + 1) * 7 ^ (6 * (m + 1))
          = (2 * 7 ^ 6) * (2 ^ m * 7 ^ (6 * m)) := by
              rw [pow_succ, Nat.mul_add, pow_add]; ring
        _ ≤ 8 ^ 6 * 8 ^ (6 * m) := Nat.mul_le_mul h6 ih
        _ = 8 ^ (6 * (m + 1)) := by rw [← pow_add]; congr 1; omega
  have hK2 : K ≤ 2 ^ K := (Nat.lt_two_pow_self (n := K)).le
  intro r hr
  set t := r - 6 * K
  have hr_eq : r = 6 * K + t := by omega
  rw [hr_eq, pow_add, pow_add]
  have h78 : 7 ^ t ≤ 8 ^ t := Nat.pow_le_pow_left (by decide) t
  calc K * (7 ^ (6 * K) * 7 ^ t)
      = (K * 7 ^ (6 * K)) * 7 ^ t := by ring
    _ ≤ (2 ^ K * 7 ^ (6 * K)) * 8 ^ t :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hK2) h78
    _ ≤ 8 ^ (6 * K) * 8 ^ t := Nat.mul_le_mul_right _ (hbase K)

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    let L := k + 2
    ∃ C₁ : ℕ, ∃ d₁ : ℕ, ∀ d ≥ d₁, ∃ J₁ : ℕ, ∀ J ≥ J₁,
      ∀ b : ℕ, 4 ≤ b → 3 * d * b ≤ J →
        let B := (Ico (2 ^ b) (2 ^ (b + 1))).filter fun p => p.Prime ∧ L < p
        let Bg := B.filter fun p => p ^ (3 * d) ≤ 3 * 2 ^ (J - 1)
        B.card ≤ C₁ * d * Bg.card

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ m : ℕ, m.descFactorial (k + 1) ∣ m.centralBinom) →
    let L := k + 2
    let M := L.factorial * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p
    ∃ C₂ : ℕ, ∃ d₂ : ℕ, ∀ d ≥ d₂, ∃ J₂ : ℕ, ∀ J ≥ J₂,
      let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
          p ^ (d * (n - i).factorization p) ≤ n - i
      ∀ i ∈ range L, ∀ b : ℕ, 4 ≤ b → 3 * d * b ≤ J →
        ∀ p ∈ (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun p => p.Prime ∧ L < p),
          p ^ (3 * d) ≤ 3 * 2 ^ (J - 1) →
          2 ^ (J - 3 * b) ≤ C₂ * (T.filter fun n => (n - i).factorization p = 3).card

theorem main :
    H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hk hm L M
  obtain ⟨C₁, d₁, hd₁⟩ := h1 k hk
  obtain ⟨C₂, d₂, hd₂⟩ := h2 k hk hm
  let C := C₁ * C₂
  let K := 64 * L * C
  refine ⟨max (max d₁ d₂) (max 60 (6 * K)), ?_⟩
  intro d hd
  have hd_ge_d1 : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd_ge_d2 : d₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd_ge_60 : 60 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_ge_6K : 6 * K ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  obtain ⟨J₁, hJ₁⟩ := hd₁ d hd_ge_d1
  obtain ⟨J₂, hJ₂⟩ := hd₂ d hd_ge_d2
  refine ⟨max J₁ J₂, ?_⟩
  intro J hJ T i hi b hb h3db P3
  have hJ_ge1 : J₁ ≤ J := le_trans (le_max_left _ _) hJ
  have hJ_ge2 : J₂ ≤ J := le_trans (le_max_right _ _) hJ
  let B := (Ico (2 ^ b) (2 ^ (b + 1))).filter fun p => p.Prime ∧ L < p
  have hP3_sub : ∀ n ∈ T, P3 n ⊆ B := by
    intro n _ p hp
    simp only [P3, mem_filter] at hp
    rcases hp with ⟨⟨⟨hpf, hLp⟩, hlog⟩, _⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    simp only [B, mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, hpp, hLp⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 hpp.pos.ne'
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hP3_iff : ∀ n ∈ T, ∀ p ∈ B, p ∈ P3 n ↔ 3 ≤ (n - i).factorization p := by
    intro n hn p hp
    simp only [B, mem_filter, mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, hpp, hLp⟩
    have hlog : Nat.log 2 p = b := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hpp.pos.ne').mpr hp_hi)
      · exact Nat.le_log_of_pow_le (by decide) hp_lo
    simp only [P3, mem_filter]
    constructor
    · intro h; exact h.2
    · intro hfac
      have hLn : L ≤ n := (mem_filter.mp hn).2.1
      have hne0 : n - i ≠ 0 := by have := mem_range.mp hi; omega
      have hpf : p ∈ (n - i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos (by omega), hne0⟩
      exact ⟨⟨⟨hpf, hLp⟩, hlog⟩, hfac⟩
  have hrhs_ge :
      ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 3).card ≤
      ∑ n ∈ T, ∑ p ∈ P3 n, (n - i).factorization p := by
    calc ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 3).card
        = ∑ p ∈ B, ∑ n ∈ T, if (n - i).factorization p = 3 then 1 else 0 := by
            apply sum_congr rfl; intro p _; rw [card_filter]
      _ = ∑ n ∈ T, ∑ p ∈ B, if (n - i).factorization p = 3 then 1 else 0 := sum_comm
      _ ≤ ∑ n ∈ T, ∑ p ∈ P3 n, (n - i).factorization p := by
            apply sum_le_sum
            intro n hn
            have h1 : ∑ p ∈ B, (if (n - i).factorization p = 3 then 1 else 0) =
                ∑ p ∈ P3 n, (if (n - i).factorization p = 3 then 1 else 0) := by
              symm
              apply sum_subset (hP3_sub n hn)
              intro p hpB hpNot
              have hnot3 : ¬ 3 ≤ (n - i).factorization p := fun h => hpNot ((hP3_iff n hn p hpB).mpr h)
              simp [show (n - i).factorization p ≠ 3 by omega]
            rw [h1]
            apply sum_le_sum
            intro p _
            split_ifs with h
            · omega
            · exact Nat.zero_le _
  have hlhs_swap :
      ∑ n ∈ T, ((P3 n).filter fun p =>
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
          (n - i).factorization p).card ≤
      ∑ p ∈ B, (T.filter fun n =>
        3 ≤ (n - i).factorization p ∧
        (n - i).centralBinom.factorization p < (n - i).factorization p).card := by
    calc ∑ n ∈ T, ((P3 n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card
        ≤ ∑ n ∈ T, ((P3 n).filter fun p =>
            (n - i).centralBinom.factorization p < (n - i).factorization p).card := by
            apply sum_le_sum
            intro n _
            apply card_le_card
            intro p hp
            simp only [mem_filter] at hp ⊢
            exact ⟨hp.1, by omega⟩
      _ = ∑ n ∈ T, ∑ p ∈ B,
            if p ∈ P3 n ∧ (n - i).centralBinom.factorization p < (n - i).factorization p
            then 1 else 0 := by
            apply sum_congr rfl
            intro n hn
            rw [← card_filter]
            congr 1
            ext p
            simp only [mem_filter]
            exact ⟨fun h => ⟨hP3_sub n hn h.1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
      _ = ∑ p ∈ B, ∑ n ∈ T,
            if p ∈ P3 n ∧ (n - i).centralBinom.factorization p < (n - i).factorization p
            then 1 else 0 := sum_comm
      _ = ∑ p ∈ B, (T.filter fun n =>
            3 ≤ (n - i).factorization p ∧
            (n - i).centralBinom.factorization p < (n - i).factorization p).card := by
            apply sum_congr rfl
            intro p hp
            rw [card_filter]
            apply sum_congr rfl
            intro n hn
            simp [hP3_iff n hn p hp]
  set R₀ := (J + 1) / (2 * (b + 1))
  have hR₀_ge_d : d ≤ R₀ := by
    have h1 : d * (2 * (b + 1)) ≤ J + 1 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hJ1_le : J + 1 ≤ 4 * b * (R₀ + 1) := by
    have hdiv : J + 1 < 2 * (b + 1) * (R₀ + 1) := Nat.lt_mul_div_succ (J + 1) (by omega)
    nlinarith
  have hsum_bad :
      4 ^ R₀ * (∑ p ∈ B, (T.filter fun n =>
        3 ≤ (n - i).factorization p ∧
        (n - i).centralBinom.factorization p < (n - i).factorization p).card) ≤
      B.card * (8 * 3 ^ R₀ * 2 ^ (J - 3 * b)) := by
    rw [mul_sum]
    calc ∑ p ∈ B, 4 ^ R₀ * (T.filter fun n =>
            3 ≤ (n - i).factorization p ∧
            (n - i).centralBinom.factorization p < (n - i).factorization p).card
        ≤ ∑ p ∈ B, 8 * 3 ^ R₀ * 2 ^ (J - 3 * b) := by
            apply sum_le_sum
            intro p hp
            simp only [B, mem_filter, mem_Ico] at hp
            rcases hp with ⟨⟨hp_lo, hp_hi⟩, hpp, hLp⟩
            have hlog : Nat.log 2 p = b := by
              apply le_antisymm
              · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hpp.pos.ne').mpr hp_hi)
              · exact Nat.le_log_of_pow_le (by decide) hp_lo
            let Sp := T.filter fun n =>
              3 ≤ (n - i).factorization p ∧
              (n - i).centralBinom.factorization p < (n - i).factorization p
            have hSp_sub : Sp ⊆ (range (J + 1)).biUnion (fun j =>
                (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
                  L ≤ n ∧ (n - i).factorization p = j + 3 ∧ p ^ (d * (j + 3)) ≤ n - i ∧
                  (n - i).centralBinom.factorization p < j + 3) := by
              intro n hn
              simp only [Sp, T, mem_filter, mem_Ico] at hn
              rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hLn, _, hsm⟩, hfac3, hcb⟩
              set e := (n - i).factorization p
              have hne0 : n - i ≠ 0 := by have := mem_range.mp hi; omega
              have hpf : p ∈ (n - i).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos (by omega), hne0⟩
              have hpde : p ^ (d * e) ≤ n - i := hsm i hi p hpf hLp
              have h2e : 2 ^ e < 2 ^ (J + 1) := by
                have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hpp.two_le e
                have h2 : p ^ e ≤ p ^ (d * e) := Nat.pow_le_pow_right hpp.pos (by nlinarith)
                omega
              have he_lt : e < J + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2e
              simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
              refine ⟨e - 3, by omega, ⟨hn_lo, hn_hi⟩, hLn, by omega, ?_, by omega⟩
              simpa [show e - 3 + 3 = e by omega] using hpde
            have hcard_Sp : 4 ^ R₀ * Sp.card ≤
                ∑ j ∈ range (J + 1), 2 * 3 ^ R₀ * ((2 * 2 ^ (J - 3 * b)) / 2 ^ j) := by
              calc 4 ^ R₀ * Sp.card
                  ≤ 4 ^ R₀ * ∑ j ∈ range (J + 1),
                      ((Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
                        L ≤ n ∧ (n - i).factorization p = j + 3 ∧ p ^ (d * (j + 3)) ≤ n - i ∧
                        (n - i).centralBinom.factorization p < j + 3).card :=
                    Nat.mul_le_mul_left _ ((card_le_card hSp_sub).trans card_biUnion_le)
                _ = ∑ j ∈ range (J + 1), 4 ^ R₀ *
                      ((Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
                        L ≤ n ∧ (n - i).factorization p = j + 3 ∧ p ^ (d * (j + 3)) ≤ n - i ∧
                        (n - i).centralBinom.factorization p < j + 3).card := mul_sum _ _ _
                _ ≤ ∑ j ∈ range (J + 1), 2 * 3 ^ R₀ * ((2 * 2 ^ (J - 3 * b)) / 2 ^ j) := by
                    apply sum_le_sum
                    intro j _
                    simpa [Nat.add_sub_cancel] using
                      per_prime_exp_bad_bound hpp hLp (by omega) hb hlog (by omega) h3db
                        (mem_range.mp hi) (show 3 ≤ j + 3 by omega)
            calc 4 ^ R₀ * Sp.card
                ≤ 2 * 3 ^ R₀ * ∑ j ∈ range (J + 1), (2 * 2 ^ (J - 3 * b)) / 2 ^ j := by
                  simpa [mul_sum] using hcard_Sp
              _ ≤ 2 * 3 ^ R₀ * (2 * (2 * 2 ^ (J - 3 * b))) :=
                  Nat.mul_le_mul_left _ (sum_div_two_pow_le _ _)
              _ = 8 * 3 ^ R₀ * 2 ^ (J - 3 * b) := by ring
      _ = B.card * (8 * 3 ^ R₀ * 2 ^ (J - 3 * b)) := by simp
  have hlower :
      B.card * 2 ^ (J - 3 * b) ≤
        (C * d) * (∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 3).card) := by
    let Bg := B.filter fun p => p ^ (3 * d) ≤ 3 * 2 ^ (J - 1)
    have hBg : B.card ≤ C₁ * d * Bg.card := hJ₁ J hJ_ge1 b hb h3db
    have hsum_Bg : Bg.card * 2 ^ (J - 3 * b) ≤
        C₂ * ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 3).card := by
      rw [mul_sum]
      calc Bg.card * 2 ^ (J - 3 * b)
          = ∑ _p ∈ Bg, 2 ^ (J - 3 * b) := by simp
        _ ≤ ∑ p ∈ Bg, C₂ * (T.filter fun n => (n - i).factorization p = 3).card := by
            apply sum_le_sum
            intro p hp
            have hpm := mem_filter.mp hp
            exact hJ₂ J hJ_ge2 i hi b hb h3db p hpm.1 hpm.2
    have hsub_sum :
        ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 3).card ≤
        ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 3).card :=
      sum_le_sum_of_subset (filter_subset _ B)
    calc B.card * 2 ^ (J - 3 * b)
        ≤ (C₁ * d * Bg.card) * 2 ^ (J - 3 * b) := Nat.mul_le_mul_right _ hBg
      _ = (C₁ * d) * (Bg.card * 2 ^ (J - 3 * b)) := by ring
      _ ≤ (C₁ * d) * (C₂ * ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 3).card) :=
          Nat.mul_le_mul_left _ hsum_Bg
      _ = (C * d) * ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 3).card := by
          dsimp [C]; ring
      _ ≤ (C * d) * ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 3).card :=
          Nat.mul_le_mul_left _ hsub_sum
  have hexp : K * R₀ * (R₀ + 1) * 3 ^ R₀ ≤ 4 ^ R₀ := by
    have h2pos : 0 < 2 ^ R₀ := by positivity
    apply Nat.le_of_mul_le_mul_right _ h2pos
    have hsq := sq_mul_six_pow_le_seven_pow R₀ (by omega)
    have hconst := const_mul_seven_pow_le_eight_pow K R₀ (by omega)
    have hle : R₀ * (R₀ + 1) ≤ (R₀ + 1) ^ 2 := by nlinarith
    have h36 : 3 ^ R₀ * 2 ^ R₀ = 6 ^ R₀ := by rw [← Nat.mul_pow]
    have h48 : 4 ^ R₀ * 2 ^ R₀ = 8 ^ R₀ := by rw [← Nat.mul_pow]
    rw [h48]
    calc (K * R₀ * (R₀ + 1) * 3 ^ R₀) * 2 ^ R₀
        = K * (R₀ * (R₀ + 1) * (3 ^ R₀ * 2 ^ R₀)) := by ring
      _ = K * (R₀ * (R₀ + 1) * 6 ^ R₀) := by rw [h36]
      _ ≤ K * ((R₀ + 1) ^ 2 * 6 ^ R₀) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ hle)
      _ ≤ K * 7 ^ R₀ := Nat.mul_le_mul_left K hsq
      _ ≤ 8 ^ R₀ := hconst
  have h4_pos : 0 < 4 ^ R₀ := by positivity
  apply Nat.le_of_mul_le_mul_left _ h4_pos
  set S3 := ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 3).card
  calc 4 ^ R₀ * ((2 * L * (J + 1)) *
        ∑ n ∈ T, ((P3 n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card)
      ≤ (2 * L * (J + 1)) * (4 ^ R₀ * ∑ p ∈ B, (T.filter fun n =>
          3 ≤ (n - i).factorization p ∧
          (n - i).centralBinom.factorization p < (n - i).factorization p).card) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlhs_swap)
    _ ≤ (2 * L * (J + 1)) * (B.card * (8 * 3 ^ R₀ * 2 ^ (J - 3 * b))) :=
        Nat.mul_le_mul_left _ hsum_bad
    _ = (16 * L * (J + 1) * 3 ^ R₀) * (B.card * 2 ^ (J - 3 * b)) := by ring
    _ ≤ (16 * L * (4 * b * (R₀ + 1)) * 3 ^ R₀) * ((C * d) * S3) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ1_le)
        · exact hlower
    _ = b * (K * d * (R₀ + 1) * 3 ^ R₀) * S3 := by dsimp [K]; ring
    _ ≤ b * (K * R₀ * (R₀ + 1) * 3 ^ R₀) * S3 := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hR₀_ge_d))
    _ ≤ b * 4 ^ R₀ * S3 := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left b hexp
    _ = 4 ^ R₀ * (b * S3) := by ring
    _ ≤ 4 ^ R₀ * (b * ∑ n ∈ T, ∑ p ∈ P3 n, (n - i).factorization p) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b hrhs_ge)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1_H2_R1
