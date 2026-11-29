import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1

/-!
Eliminate the central binomial coefficient and Kummer carry condition completely from
`Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R1.H2.R1.H1`:

1. Swap both sums over `n ∈ T` and `p ∈ P2 n` to sums over primes
   `p ∈ B := (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun p => p.Prime ∧ L < p)`, dropping the
   optional `+ (if p ≤ 2 * i then 1 else 0)` term on the LHS.
2. For every `p ∈ B` and `n ∈ T` with `(n - i).factorization p = 2`, write `q = (n - i) / p ^ 2`.
   By Kummer's theorem (`Nat.factorization_choose'`), each base-`p` digit `r < R₀` of `q` with
   `p ≤ 2 * ((q / p ^ r) % p)` forces a carry at `p ^ (r + 3)` in `(n - i).centralBinom`.
3. By an elementary base-`p` digit induction on `R₀ := (J + 1) / (b + 1) - 3`, the number of
   `q ≤ Q := 2 ^ (J + 1) / p ^ 2` with at most one large base-`p` digit among the bottom `R₀`
   digits is at most `(Q / p ^ R₀ + 1) * (R₀ + 1) * ((p + 1) / 2) ^ R₀`.
   Since `5 * ((p + 1) / 2) ≤ 3 * p` for `p ≥ 5` and `p ^ R₀ ≤ Q`, this yields the unconditional
   per-prime upper bound
     `5 ^ R₀ * |T_bad(p)| ≤ 4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b)`.
4. For `d` sufficiently large (depending only on `k` and the constant `C` below), the exponential
   decay `(3 / 5) ^ R₀` beats `8 * L * C * R₀ * (R₀ + 4) * (R₀ + 1)`, reducing the entire target
   to the purely prime-square counting lower bound `H1` with no `centralBinom` or carry condition.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private lemma card_digits_zero_large {p : ℕ} (hp : 2 ≤ p) (R M : ℕ) :
    ((range (M * p ^ R)).filter fun q =>
      ∀ r < R, 2 * ((q / p ^ r) % p) < p).card ≤ M * ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    simpa using (card_filter_le (range M) _)
  | succ R ih =>
    let S := (range (M * p ^ (R + 1))).filter fun q =>
      ∀ r < R + 1, 2 * ((q / p ^ r) % p) < p
    let A := (range (M * p ^ R)).filter fun q =>
      ∀ r < R, 2 * ((q / p ^ r) % p) < p
    let D := range ((p + 1) / 2)
    have hcard : S.card ≤ (A ×ˢ D).card := by
      apply card_le_card_of_injOn (fun q => (q / p, q % p))
      · intro q hq
        simp only [S, mem_coe, mem_filter, mem_range] at hq
        simp only [A, D, mem_coe, mem_product, mem_filter, mem_range]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
          simpa [pow_succ, Nat.mul_assoc] using hq.1
        · intro r hr
          have hstep := hq.2 (r + 1) (by omega)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hstep
        · have h0 := hq.2 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h0
          omega
      · intro a _ b _ h
        have h1 : a / p = b / p := congrArg Prod.fst h
        have h2 : a % p = b % p := congrArg Prod.snd h
        rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    calc S.card ≤ A.card * D.card := by simpa [card_product] using hcard
      _ ≤ (M * ((p + 1) / 2) ^ R) * ((p + 1) / 2) := by
          rw [card_range]
          exact Nat.mul_le_mul_right _ ih
      _ = M * ((p + 1) / 2) ^ (R + 1) := by rw [pow_succ, Nat.mul_assoc]

private lemma card_digits_le_one_large {p : ℕ} (hp : 2 ≤ p) (R M : ℕ) :
    ((range (M * p ^ R)).filter fun q =>
      ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card ≤ 1).card ≤
      M * (R + 1) * ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    simpa using (card_filter_le (range M) _)
  | succ R ih =>
    let S := (range (M * p ^ (R + 1))).filter fun q =>
      ((range (R + 1)).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card ≤ 1
    let S0 := S.filter fun q => 2 * (q % p) < p
    let S1 := S.filter fun q => p ≤ 2 * (q % p)
    have hsplit : S.card ≤ S0.card + S1.card := by
      have hsub : S ⊆ S0 ∪ S1 := by
        intro q hq
        simp only [S0, S1, mem_union, mem_filter]
        by_cases h : 2 * (q % p) < p
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, by omega⟩
      exact (card_le_card hsub).trans (card_union_le S0 S1)
    have hshift : ∀ q : ℕ,
        ((range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)).card +
          (if p ≤ 2 * (q % p) then 1 else 0) =
        ((range (R + 1)).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card := by
      intro q
      let F := (range (R + 1)).filter fun r => p ≤ 2 * ((q / p ^ r) % p)
      let G := (range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)
      have hG : (G.image (· + 1)) = F.erase 0 := by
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
          intro h
          exact h0 h.2
        have her : F.erase 0 = F := erase_eq_of_notMem hnot0
        rw [her] at hG
        simp only [h0, ↓reduceIte, add_zero]
        exact hcard_img.symm.trans (congrArg card hG)
    let A1 := (range (M * p ^ R)).filter fun q =>
      ((range R).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card ≤ 1
    let D0 := range ((p + 1) / 2)
    have hS0 : S0.card ≤ A1.card * D0.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun q => (q / p, q % p))
      · intro q hq
        simp only [S0, S, mem_coe, mem_filter, mem_range] at hq
        simp only [A1, D0, mem_coe, mem_product, mem_filter, mem_range]
        have hs := hshift q
        have hnot : ¬ p ≤ 2 * (q % p) := by omega
        simp only [hnot, ↓reduceIte, add_zero] at hs
        refine ⟨⟨?_, by omega⟩, by omega⟩
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
        simpa [pow_succ, Nat.mul_assoc] using hq.1.1
      · intro a _ b _ h
        have h1 : a / p = b / p := congrArg Prod.fst h
        have h2 : a % p = b % p := congrArg Prod.snd h
        rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    let A0 := (range (M * p ^ R)).filter fun q =>
      ∀ r < R, 2 * ((q / p ^ r) % p) < p
    let D1 := Ico ((p + 1) / 2) p
    have hS1 : S1.card ≤ A0.card * D1.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun q => (q / p, q % p))
      · intro q hq
        simp only [S1, S, mem_coe, mem_filter, mem_range] at hq
        simp only [A0, D1, mem_coe, mem_product, mem_filter, mem_range, mem_Ico]
        have hs := hshift q
        simp only [hq.2, ↓reduceIte] at hs
        have hzero : ((range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)).card = 0 := by
          omega
        refine ⟨⟨?_, ?_⟩, ⟨by omega, Nat.mod_lt q (by omega)⟩⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
          simpa [pow_succ, Nat.mul_assoc] using hq.1.1
        · intro r hr
          by_contra hge
          have hmem : r ∈ (range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p) := by
            simp only [mem_filter, mem_range]
            exact ⟨hr, by omega⟩
          have hpos : 0 < ((range R).filter fun r => p ≤ 2 * (((q / p) / p ^ r) % p)).card :=
            card_pos.mpr ⟨r, hmem⟩
          omega
      · intro a _ b _ h
        have h1 : a / p = b / p := congrArg Prod.fst h
        have h2 : a % p = b % p := congrArg Prod.snd h
        rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    have hD0 : D0.card = (p + 1) / 2 := card_range _
    have hD1 : D1.card ≤ (p + 1) / 2 := by
      simp only [D1, Nat.card_Ico]
      omega
    have hA0 : A0.card ≤ M * ((p + 1) / 2) ^ R := card_digits_zero_large hp R M
    calc S.card ≤ S0.card + S1.card := hsplit
      _ ≤ A1.card * D0.card + A0.card * D1.card := Nat.add_le_add hS0 hS1
      _ ≤ (M * (R + 1) * ((p + 1) / 2) ^ R) * ((p + 1) / 2) +
            (M * ((p + 1) / 2) ^ R) * ((p + 1) / 2) := by
          apply Nat.add_le_add
          · rw [hD0]; exact Nat.mul_le_mul_right _ ih
          · exact Nat.mul_le_mul hA0 hD1
      _ = M * (R + 1 + 1) * ((p + 1) / 2) ^ (R + 1) := by
          rw [pow_succ]; ring

private lemma large_digits_le_centralBinom_fac {p m R₀ : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ m) :
    ((range R₀).filter fun r => p ≤ 2 * (((m / p ^ 2) / p ^ r) % p)).card ≤
      m.centralBinom.factorization p := by
  let B := Nat.log p (m + m) + R₀ + 4
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (m + m) < B by dsimp [B]; omega)]
  apply card_le_card_of_injOn (fun r => r + 3)
  · intro r hr
    simp only [mem_coe, mem_filter, mem_range] at hr
    simp only [mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by dsimp [B]; omega⟩, ?_⟩
    set q := m / p ^ 2
    have hm : m = p ^ 2 * q := (Nat.mul_div_cancel' hdvd).symm
    have hmod1 : m % p ^ (r + 3) = p ^ 2 * (q % p ^ (r + 1)) := by
      rw [hm, show r + 3 = 2 + (r + 1) by omega, pow_add, Nat.mul_mod_mul_left]
    have hmod2 : p ^ r * ((q / p ^ r) % p) ≤ q % p ^ (r + 1) := by
      have h := Nat.mod_mul_right_div_self q (p ^ r) p
      rw [← pow_succ] at h
      rw [← h]
      exact Nat.mul_div_le _ _
    have hmul : p ^ (r + 2) * ((q / p ^ r) % p) ≤ m % p ^ (r + 3) := by
      rw [hmod1, show r + 2 = 2 + r by omega, pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (p ^ 2) hmod2
    calc p ^ (r + 3)
        = p ^ (r + 2) * p := by rw [pow_succ]
      _ ≤ p ^ (r + 2) * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hr.2
      _ = p ^ (r + 2) * ((q / p ^ r) % p) + p ^ (r + 2) * ((q / p ^ r) % p) := by ring
      _ ≤ m % p ^ (r + 3) + m % p ^ (r + 3) := Nat.add_le_add hmul hmul
  · intro a _ b _ h
    dsimp only at h
    omega

private lemma per_prime_bad_bound {L J i b p d : ℕ}
    (hp : p.Prime) (hLp : L < p) (hL : 19 ≤ L) (hb : 4 ≤ b) (hlog : Nat.log 2 p = b)
    (hd : 10 ≤ d) (hJ : 2 * d * b ≤ J) (hi : i < L) :
    let R₀ := (J + 1) / (b + 1) - 3
    5 ^ R₀ * ((Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
      L ≤ n ∧ (n - i).factorization p = 2 ∧
      (n - i).centralBinom.factorization p < 2).card ≤
    4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b) := by
  intro R₀
  set Q := 2 ^ (J + 1) / p ^ 2
  have hp_pos : 0 < p := hp.pos
  have hp5 : 5 ≤ p := by omega
  have hp2_pos : 0 < p ^ 2 := by positivity
  have h2b_le_p : 2 ^ b ≤ p := by
    rw [← hlog]
    exact Nat.pow_log_le_self 2 hp_pos.ne'
  have hp_lt_2b1 : p < 2 ^ (b + 1) := by
    rw [← hlog]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hQ_pos : 0 < Q := by
    have h1 : p ^ 2 < 2 ^ (2 * (b + 1)) := by
      rw [Nat.mul_comm 2 (b + 1), pow_mul]
      exact Nat.pow_lt_pow_left hp_lt_2b1 (by decide)
    have h2 : 2 * (b + 1) ≤ J + 1 := by nlinarith
    have h3 : p ^ 2 ≤ 2 ^ (J + 1) :=
      le_trans h1.le (Nat.pow_le_pow_right (by decide) h2)
    exact Nat.div_pos h3 hp2_pos
  have hR₀_le_log : R₀ ≤ Nat.log p Q := by
    set R := Nat.log p Q
    have hQ_lt : Q < p ^ (R + 1) := Nat.lt_pow_succ_log_self hp.one_lt Q
    have h1 : 2 ^ (J + 1) < p ^ 2 * (Q + 1) := Nat.lt_mul_div_succ (2 ^ (J + 1)) hp2_pos
    have h2 : p ^ 2 * (Q + 1) ≤ p ^ 2 * p ^ (R + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hQ_lt)
    have h3 : p ^ 2 * p ^ (R + 1) = p ^ (R + 3) := by rw [← pow_add]; congr 1; omega
    have h4 : p ^ (R + 3) < (2 ^ (b + 1)) ^ (R + 3) :=
      Nat.pow_lt_pow_left hp_lt_2b1 (by omega)
    rw [← pow_mul] at h4
    have h5 : 2 ^ (J + 1) < 2 ^ ((b + 1) * (R + 3)) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (by omega)
    have h6 : J + 1 < (b + 1) * (R + 3) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h5
    have h7 : (J + 1) / (b + 1) < R + 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h6)
    omega
  have hpR₀_le_Q : p ^ R₀ ≤ Q :=
    le_trans (Nat.pow_le_pow_right hp_pos hR₀_le_log) (Nat.pow_log_le_self p hQ_pos.ne')
  have hQdiv_pos : 1 ≤ Q / p ^ R₀ := Nat.div_pos hpR₀_le_Q (pow_pos hp_pos R₀)
  set M := Q / p ^ R₀ + 1
  have hM_le : M ≤ 2 * (Q / p ^ R₀) := by omega
  have hQ_lt_Mp : Q + 1 ≤ M * p ^ R₀ := by
    have h := Nat.lt_mul_div_succ Q (pow_pos hp_pos R₀)
    dsimp [M]
    nlinarith
  let BadN := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
    L ≤ n ∧ (n - i).factorization p = 2 ∧
    (n - i).centralBinom.factorization p < 2
  let GoodQ := (range (M * p ^ R₀)).filter fun q =>
    ((range R₀).filter fun r => p ≤ 2 * ((q / p ^ r) % p)).card ≤ 1
  have hcard_le : BadN.card ≤ GoodQ.card := by
    apply card_le_card_of_injOn (fun n => (n - i) / p ^ 2)
    · intro n hn
      simp only [BadN, mem_coe, mem_filter, mem_Ico] at hn
      rcases hn with ⟨⟨_, hn_lt⟩, hLn, hfac, hcb⟩
      have hne0 : n - i ≠ 0 := by omega
      have hdvd : p ^ 2 ∣ n - i := (hp.pow_dvd_iff_le_factorization hne0).mpr (by omega)
      simp only [GoodQ, mem_coe, mem_filter, mem_range]
      refine ⟨?_, ?_⟩
      · have hq_le : (n - i) / p ^ 2 ≤ Q := Nat.div_le_div_right (by omega)
        omega
      · have hld := large_digits_le_centralBinom_fac (R₀ := R₀) hp hdvd
        omega
    · intro a ha b' hb' h
      simp only [BadN, mem_coe, mem_filter, mem_Ico] at ha hb'
      dsimp only at h
      have ha_dvd : p ^ 2 ∣ a - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hb_dvd : p ^ 2 ∣ b' - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have ha_eq : a - i = p ^ 2 * ((a - i) / p ^ 2) := (Nat.mul_div_cancel' ha_dvd).symm
      have hb_eq : b' - i = p ^ 2 * ((b' - i) / p ^ 2) := (Nat.mul_div_cancel' hb_dvd).symm
      rw [h] at ha_eq
      omega
  have hGoodQ : GoodQ.card ≤ M * (R₀ + 1) * ((p + 1) / 2) ^ R₀ :=
    card_digits_le_one_large hp.two_le R₀ M
  have h5_step : 5 * ((p + 1) / 2) ≤ 3 * p := by omega
  have h5_pow : 5 ^ R₀ * ((p + 1) / 2) ^ R₀ ≤ 3 ^ R₀ * p ^ R₀ := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h5_step R₀
  have hQ_le_2 : Q ≤ 2 * 2 ^ (J - 2 * b) := by
    have h2b2 : 2 ^ (2 * b) ≤ p ^ 2 := by
      rw [Nat.mul_comm 2 b, pow_mul]
      exact Nat.pow_le_pow_left h2b_le_p 2
    have hdiv : Q ≤ 2 ^ (J + 1) / 2 ^ (2 * b) := Nat.div_le_div_left h2b2 (by positivity)
    have h2b_le_J : 2 * b ≤ J := by nlinarith
    have hpow : 2 ^ (J + 1) = (2 * 2 ^ (J - 2 * b)) * 2 ^ (2 * b) := by
      rw [show 2 * 2 ^ (J - 2 * b) = 2 ^ (J - 2 * b + 1) by rw [pow_succ, Nat.mul_comm],
        ← pow_add]
      congr 1; omega
    rw [hpow, Nat.mul_div_cancel _ (by positivity)] at hdiv
    exact hdiv
  calc 5 ^ R₀ * BadN.card
      ≤ 5 ^ R₀ * (M * (R₀ + 1) * ((p + 1) / 2) ^ R₀) :=
        Nat.mul_le_mul_left _ (hcard_le.trans hGoodQ)
    _ = M * (R₀ + 1) * (5 ^ R₀ * ((p + 1) / 2) ^ R₀) := by ring
    _ ≤ (2 * (Q / p ^ R₀)) * (R₀ + 1) * (3 ^ R₀ * p ^ R₀) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_right _ hM_le
        · exact h5_pow
    _ = 2 * (R₀ + 1) * 3 ^ R₀ * ((Q / p ^ R₀) * p ^ R₀) := by ring
    _ ≤ 2 * (R₀ + 1) * 3 ^ R₀ * Q :=
        Nat.mul_le_mul_left _ (Nat.div_mul_le_self Q (p ^ R₀))
    _ ≤ 2 * (R₀ + 1) * 3 ^ R₀ * (2 * 2 ^ (J - 2 * b)) :=
        Nat.mul_le_mul_left _ hQ_le_2
    _ = 4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b) := by ring

private lemma poly_mul_three_pow_le_four_pow : ∀ r ≥ 40, (r + 4) ^ 3 * 3 ^ r ≤ 4 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hsq : 40 * r ≤ r ^ 2 := by nlinarith
    have hcu : 40 * r ^ 2 ≤ r ^ 3 := by nlinarith
    have hstep : 3 * (r + 5) ^ 3 ≤ 4 * (r + 4) ^ 3 := by nlinarith
    calc (r + 1 + 4) ^ 3 * 3 ^ (r + 1)
        = (3 * (r + 5) ^ 3) * 3 ^ r := by rw [pow_succ]; ring
      _ ≤ (4 * (r + 4) ^ 3) * 3 ^ r := Nat.mul_le_mul_right _ hstep
      _ = 4 * ((r + 4) ^ 3 * 3 ^ r) := by ring
      _ ≤ 4 * 4 ^ r := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]

private lemma const_mul_four_pow_le_five_pow (K : ℕ) :
    ∀ r ≥ 4 * K, K * 4 ^ r ≤ 5 ^ r := by
  have hbase : ∀ m : ℕ, 2 ^ m * 4 ^ (4 * m) ≤ 5 ^ (4 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h625 : 2 * 4 ^ 4 ≤ 5 ^ 4 := by decide
      calc 2 ^ (m + 1) * 4 ^ (4 * (m + 1))
          = (2 * 4 ^ 4) * (2 ^ m * 4 ^ (4 * m)) := by
              rw [pow_succ, Nat.mul_add, pow_add]; ring
        _ ≤ 5 ^ 4 * 5 ^ (4 * m) := Nat.mul_le_mul h625 ih
        _ = 5 ^ (4 * (m + 1)) := by rw [← pow_add]; congr 1; omega
  have hK2 : K ≤ 2 ^ K := (Nat.lt_two_pow_self (n := K)).le
  intro r hr
  set t := r - 4 * K
  have hr_eq : r = 4 * K + t := by omega
  rw [hr_eq, pow_add, pow_add]
  have h45 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by decide) t
  calc K * (4 ^ (4 * K) * 4 ^ t)
      = (K * 4 ^ (4 * K)) * 4 ^ t := by ring
    _ ≤ (2 ^ K * 4 ^ (4 * K)) * 5 ^ t :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hK2) h45
    _ ≤ 5 ^ (4 * K) * 5 ^ t := Nat.mul_le_mul_right _ (hbase K)

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    let L := k + 2
    ∃ C₁ : ℕ, ∃ d₁ : ℕ, ∀ d ≥ d₁, ∃ J₁ : ℕ, ∀ J ≥ J₁,
      ∀ b : ℕ, 4 ≤ b → 2 * d * b ≤ J →
        let B := (Ico (2 ^ b) (2 ^ (b + 1))).filter fun p => p.Prime ∧ L < p
        let Bg := B.filter fun p => p ^ (2 * d) ≤ 3 * 2 ^ (J - 1)
        B.card ≤ C₁ * d * Bg.card

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ m : ℕ, m.descFactorial (k + 1) ∣ m.centralBinom) →
    let L := k + 2
    let M := L.factorial * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p
    ∃ C₂ : ℕ, ∃ d₂ : ℕ, ∀ d ≥ d₂, ∃ J₂ : ℕ, ∀ J ≥ J₂,
      let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
          p ^ (d * (n - i).factorization p) ≤ n - i
      ∀ i ∈ range L, ∀ b : ℕ, 4 ≤ b → 2 * d * b ≤ J →
        ∀ p ∈ (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun p => p.Prime ∧ L < p),
          p ^ (2 * d) ≤ 3 * 2 ^ (J - 1) →
          2 ^ (J - 2 * b) ≤ C₂ * (T.filter fun n => (n - i).factorization p = 2).card

theorem main :
    H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hk hm L M
  obtain ⟨C₁, d₁, hd₁⟩ := h1 k hk
  obtain ⟨C₂, d₂, hd₂⟩ := h2 k hk hm
  let C := C₁ * C₂
  let K := 8 * L * C
  refine ⟨max (max d₁ d₂) (max 40 (4 * K)), ?_⟩
  intro d hd
  have hd_ge_d1 : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd_ge_d2 : d₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd_ge_40 : 40 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_ge_4K : 4 * K ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  obtain ⟨J₁, hJ₁⟩ := hd₁ d hd_ge_d1
  obtain ⟨J₂, hJ₂⟩ := hd₂ d hd_ge_d2
  refine ⟨max J₁ J₂, ?_⟩
  intro J hJ T i hi b hb h2db P2
  have hJ_ge1 : J₁ ≤ J := le_trans (le_max_left _ _) hJ
  have hJ_ge2 : J₂ ≤ J := le_trans (le_max_right _ _) hJ
  let B := (Ico (2 ^ b) (2 ^ (b + 1))).filter fun p => p.Prime ∧ L < p
  have hP2_sub : ∀ n ∈ T, P2 n ⊆ B := by
    intro n _ p hp
    simp only [P2, mem_filter] at hp
    rcases hp with ⟨⟨⟨hpf, hLp⟩, hlog⟩, _⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    simp only [B, mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, hpp, hLp⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 hpp.pos.ne'
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hP2_iff : ∀ n ∈ T, ∀ p ∈ B, p ∈ P2 n ↔ (n - i).factorization p = 2 := by
    intro n hn p hp
    simp only [B, mem_filter, mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, hpp, hLp⟩
    have hlog : Nat.log 2 p = b := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hpp.pos.ne').mpr hp_hi)
      · exact Nat.le_log_of_pow_le (by decide) hp_lo
    simp only [P2, mem_filter]
    constructor
    · intro h; exact h.2
    · intro hfac
      have hLn : L ≤ n := (mem_filter.mp hn).2.1
      have hne0 : n - i ≠ 0 := by have := mem_range.mp hi; omega
      have hpf : p ∈ (n - i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos (by omega), hne0⟩
      exact ⟨⟨⟨hpf, hLp⟩, hlog⟩, hfac⟩
  have hrhs_swap :
      ∑ n ∈ T, (P2 n).card = ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 2).card := by
    calc ∑ n ∈ T, (P2 n).card
        = ∑ n ∈ T, ∑ p ∈ B, if p ∈ P2 n then 1 else 0 := by
            apply sum_congr rfl
            intro n hn
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hP2_sub n hn)]
      _ = ∑ p ∈ B, ∑ n ∈ T, if p ∈ P2 n then 1 else 0 := sum_comm
      _ = ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 2).card := by
            apply sum_congr rfl
            intro p hp
            rw [card_filter]
            apply sum_congr rfl
            intro n hn
            simp [hP2_iff n hn p hp]
  have hlhs_swap :
      ∑ n ∈ T, ((P2 n).filter fun p =>
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) < 2).card ≤
      ∑ p ∈ B, (T.filter fun n =>
        (n - i).factorization p = 2 ∧ (n - i).centralBinom.factorization p < 2).card := by
    calc ∑ n ∈ T, ((P2 n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) < 2).card
        ≤ ∑ n ∈ T, ((P2 n).filter fun p =>
            (n - i).centralBinom.factorization p < 2).card := by
            apply sum_le_sum
            intro n _
            apply card_le_card
            intro p hp
            simp only [mem_filter] at hp ⊢
            exact ⟨hp.1, by omega⟩
      _ = ∑ n ∈ T, ∑ p ∈ B, if p ∈ P2 n ∧ (n - i).centralBinom.factorization p < 2 then 1 else 0 := by
            apply sum_congr rfl
            intro n hn
            rw [← card_filter]
            congr 1
            ext p
            simp only [mem_filter]
            exact ⟨fun h => ⟨hP2_sub n hn h.1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
      _ = ∑ p ∈ B, ∑ n ∈ T, if p ∈ P2 n ∧ (n - i).centralBinom.factorization p < 2 then 1 else 0 :=
            sum_comm
      _ = ∑ p ∈ B, (T.filter fun n =>
            (n - i).factorization p = 2 ∧ (n - i).centralBinom.factorization p < 2).card := by
            apply sum_congr rfl
            intro p hp
            rw [card_filter]
            apply sum_congr rfl
            intro n hn
            simp [hP2_iff n hn p hp]
  set R₀ := (J + 1) / (b + 1) - 3
  have hR₀_ge_d : d ≤ R₀ := by
    have h1 : 8 * d * (b + 1) ≤ 5 * (J + 1) := by nlinarith
    have h2 : (8 * d) / 5 ≤ (J + 1) / (b + 1) := by
      have h3 : (8 * d / 5) * (b + 1) ≤ J + 1 := by
        have h4 : 5 * ((8 * d / 5) * (b + 1)) ≤ 5 * (J + 1) := by
          calc 5 * ((8 * d / 5) * (b + 1))
              = (5 * (8 * d / 5)) * (b + 1) := by ring
            _ ≤ (8 * d) * (b + 1) := Nat.mul_le_mul_right _ (Nat.mul_div_le (8 * d) 5)
            _ ≤ 5 * (J + 1) := h1
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h3
    omega
  have hJ1_le : J + 1 ≤ 2 * b * (R₀ + 4) := by
    have hdiv : J + 1 < (b + 1) * ((J + 1) / (b + 1) + 1) :=
      Nat.lt_mul_div_succ (J + 1) (by omega)
    have h3 : 3 ≤ (J + 1) / (b + 1) := by omega
    have hR4 : (J + 1) / (b + 1) + 1 = R₀ + 4 := by omega
    rw [hR4] at hdiv
    nlinarith
  have hsum_bad :
      5 ^ R₀ * (∑ p ∈ B, (T.filter fun n =>
        (n - i).factorization p = 2 ∧ (n - i).centralBinom.factorization p < 2).card) ≤
      B.card * (4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b)) := by
    rw [mul_sum]
    calc ∑ p ∈ B, 5 ^ R₀ * (T.filter fun n =>
            (n - i).factorization p = 2 ∧ (n - i).centralBinom.factorization p < 2).card
        ≤ ∑ p ∈ B, 4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b) := by
            apply sum_le_sum
            intro p hp
            simp only [B, mem_filter, mem_Ico] at hp
            rcases hp with ⟨⟨hp_lo, hp_hi⟩, hpp, hLp⟩
            have hlog : Nat.log 2 p = b := by
              apply le_antisymm
              · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hpp.pos.ne').mpr hp_hi)
              · exact Nat.le_log_of_pow_le (by decide) hp_lo
            have hsub : (T.filter fun n =>
                (n - i).factorization p = 2 ∧ (n - i).centralBinom.factorization p < 2) ⊆
                ((Ico (2 ^ J) (2 ^ (J + 1))).filter fun n =>
                  L ≤ n ∧ (n - i).factorization p = 2 ∧
                  (n - i).centralBinom.factorization p < 2) := by
              intro n hn
              simp only [T, mem_filter] at hn ⊢
              exact ⟨hn.1.1, hn.1.2.1, hn.2.1, hn.2.2⟩
            exact le_trans (Nat.mul_le_mul_left _ (card_le_card hsub))
              (per_prime_bad_bound hpp hLp (by omega) hb hlog (by omega) h2db (mem_range.mp hi))
      _ = B.card * (4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b)) := by simp
  have hlower :
      B.card * 2 ^ (J - 2 * b) ≤
        (C * d) * (∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 2).card) := by
    let Bg := B.filter fun p => p ^ (2 * d) ≤ 3 * 2 ^ (J - 1)
    have hBg : B.card ≤ C₁ * d * Bg.card := hJ₁ J hJ_ge1 b hb h2db
    have hsum_Bg : Bg.card * 2 ^ (J - 2 * b) ≤
        C₂ * ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 2).card := by
      rw [mul_sum]
      calc Bg.card * 2 ^ (J - 2 * b)
          = ∑ _p ∈ Bg, 2 ^ (J - 2 * b) := by simp
        _ ≤ ∑ p ∈ Bg, C₂ * (T.filter fun n => (n - i).factorization p = 2).card := by
            apply sum_le_sum
            intro p hp
            have hpm := mem_filter.mp hp
            exact hJ₂ J hJ_ge2 i hi b hb h2db p hpm.1 hpm.2
    have hsub_sum :
        ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 2).card ≤
        ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 2).card :=
      sum_le_sum_of_subset (filter_subset _ B)
    calc B.card * 2 ^ (J - 2 * b)
        ≤ (C₁ * d * Bg.card) * 2 ^ (J - 2 * b) := Nat.mul_le_mul_right _ hBg
      _ = (C₁ * d) * (Bg.card * 2 ^ (J - 2 * b)) := by ring
      _ ≤ (C₁ * d) * (C₂ * ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 2).card) :=
          Nat.mul_le_mul_left _ hsum_Bg
      _ = (C * d) * ∑ p ∈ Bg, (T.filter fun n => (n - i).factorization p = 2).card := by
          dsimp [C]; ring
      _ ≤ (C * d) * ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 2).card :=
          Nat.mul_le_mul_left _ hsub_sum
  have hexp : K * R₀ * (R₀ + 4) * (R₀ + 1) * 3 ^ R₀ ≤ 5 ^ R₀ := by
    have hpoly := poly_mul_three_pow_le_four_pow R₀ (by omega)
    have hconst := const_mul_four_pow_le_five_pow K R₀ (by omega)
    have hcube : R₀ * (R₀ + 4) * (R₀ + 1) ≤ (R₀ + 4) ^ 3 := by nlinarith
    calc K * R₀ * (R₀ + 4) * (R₀ + 1) * 3 ^ R₀
        = K * (R₀ * (R₀ + 4) * (R₀ + 1) * 3 ^ R₀) := by ring
      _ ≤ K * ((R₀ + 4) ^ 3 * 3 ^ R₀) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ hcube)
      _ ≤ K * 4 ^ R₀ := Nat.mul_le_mul_left K hpoly
      _ ≤ 5 ^ R₀ := hconst
  have h5_pos : 0 < 5 ^ R₀ := by positivity
  apply Nat.le_of_mul_le_mul_left _ h5_pos
  rw [hrhs_swap]
  set S_good := ∑ p ∈ B, (T.filter fun n => (n - i).factorization p = 2).card
  calc 5 ^ R₀ * ((2 * L * (J + 1)) *
        ∑ n ∈ T, ((P2 n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) < 2).card)
      ≤ (2 * L * (J + 1)) * (5 ^ R₀ * ∑ p ∈ B, (T.filter fun n =>
          (n - i).factorization p = 2 ∧ (n - i).centralBinom.factorization p < 2).card) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlhs_swap)
    _ ≤ (2 * L * (J + 1)) * (B.card * (4 * (R₀ + 1) * 3 ^ R₀ * 2 ^ (J - 2 * b))) :=
        Nat.mul_le_mul_left _ hsum_bad
    _ = (8 * L * (J + 1) * (R₀ + 1) * 3 ^ R₀) * (B.card * 2 ^ (J - 2 * b)) := by ring
    _ ≤ (8 * L * (2 * b * (R₀ + 4)) * (R₀ + 1) * 3 ^ R₀) * ((C * d) * S_good) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ1_le))
        · exact hlower
    _ = 2 * b * (K * d * (R₀ + 4) * (R₀ + 1) * 3 ^ R₀) * S_good := by dsimp [K]; ring
    _ ≤ 2 * b * (K * R₀ * (R₀ + 4) * (R₀ + 1) * 3 ^ R₀) * S_good := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left K hR₀_ge_d)))
    _ ≤ 2 * b * 5 ^ R₀ * S_good := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ hexp
    _ = 5 ^ R₀ * (2 * b * S_good) := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1_H1_R1
