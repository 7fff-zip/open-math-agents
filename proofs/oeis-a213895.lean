import OMAStatements.S_oeis_a213895
import Mathlib

/-! Proof of DuPre's conjecture for A213895 (k = 6). Generic in an even k = 2r: the continuant
calculation of A213648 gives A262216(n) = z(n) - 1 with z(n) the least j ≥ 1 with n ∣ U(j),
U the Lucas sequence U(0)=0, U(1)=1, U(j+2) = k U(j+1) + U(j). Fixed points: z(n) = n+1.
Primality: Frobenius in 2x2 matrices over ZMod p gives p ∣ U(p-1), U(p) or U(p+1); lifting to
prime powers and a product bound then show n ∣ U(L) for some L with gcd(L, n+1) ≤ n when n is
composite. The characterization of prime terms: the ratios U(j)/U(j+1) mod p and d'Ocagne's identity. -/

namespace OMA.PCF


/-- The Lucas sequence U(k,-1): U 0 = 0, U 1 = 1, U (n+2) = k U (n+1) + U n. -/
def U (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => k * U k (n + 1) + U k n

theorem U_zero (k : ℕ) : U k 0 = 0 := rfl
theorem U_one (k : ℕ) : U k 1 = 1 := rfl
theorem U_succ_succ (k n : ℕ) : U k (n + 2) = k * U k (n + 1) + U k n := rfl

theorem U_add (k m : ℕ) : ∀ n : ℕ, U k (m + n + 1) = U k (m + 1) * U k (n + 1) + U k m * U k n
  | 0 => by simp [U]
  | 1 => by
    show U k (m + 2) = _
    rw [U_succ_succ]; simp [U]; ring
  | n + 2 => by
    have h1 := U_add k m (n + 1)
    have h0 := U_add k m n
    have e : m + (n + 2) + 1 = (m + n + 1) + 2 := by omega
    rw [e, U_succ_succ, show m + n + 1 + 1 = m + (n + 1) + 1 by omega, h1, h0,
      U_succ_succ k (n + 1), U_succ_succ k n]
    ring

theorem U_coprime (k : ℕ) : ∀ n : ℕ, Nat.Coprime (U k n) (U k (n + 1))
  | 0 => by simp [U]
  | n + 1 => by
    have ih := U_coprime k n
    rw [U_succ_succ]
    have h2 : Nat.Coprime (U k (n + 1)) (U k n) := ih.symm
    simpa [Nat.coprime_mul_left_add_right] using h2

theorem U_dvd_mul (k a : ℕ) : ∀ b : ℕ, U k a ∣ U k (a * b)
  | 0 => by simp [U]
  | b + 1 => by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have e : (c + 1) * (b + 1) = (c + 1) * b + c + 1 := by ring
    rw [e, U_add]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (U_dvd_mul k (c + 1) b) _)

theorem U_dvd_of_dvd (k : ℕ) {a b : ℕ} (h : a ∣ b) : U k a ∣ U k b := by
  obtain ⟨c, rfl⟩ := h; exact U_dvd_mul k a c

/-- If d divides U a and U (a+b) then d divides U b. -/
theorem dvd_U_sub (k d a b : ℕ) (ha : d ∣ U k a) (hab : d ∣ U k (a + b)) : d ∣ U k b := by
  rcases b with _ | n
  · simp [U]
  have e := U_add k a n
  rw [show a + (n + 1) = a + n + 1 by omega, e] at hab
  have h2 : d ∣ U k (a + 1) * U k (n + 1) := (Nat.dvd_add_left (dvd_mul_of_dvd_left ha _)).1 hab
  have hc : Nat.Coprime d (U k (a + 1)) := Nat.Coprime.coprime_dvd_left ha (U_coprime k a)
  exact hc.dvd_of_dvd_mul_left h2

theorem dvd_U_gcd (k d : ℕ) : ∀ a b : ℕ, d ∣ U k a → d ∣ U k b → d ∣ U k (Nat.gcd a b) := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n hm ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hq : d ∣ U k (m * (n / m)) := dvd_trans ha (U_dvd_mul k m _)
    apply dvd_U_sub k d (m * (n / m)) _ hq
    rw [Nat.div_add_mod]; exact hb

theorem U_pos (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, 1 ≤ n → 1 ≤ U k n
  | 0, h => absurd h (by omega)
  | 1, _ => le_refl _
  | n + 2, _ => by
    rw [U_succ_succ]; have := U_pos k hk (n + 1) (by omega); nlinarith

theorem U_mono (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, U k n ≤ U k (n + 1)
  | 0 => by simp [U]
  | n + 1 => by
    rw [U_succ_succ]; nlinarith

theorem cassini (k : ℕ) : ∀ j : ℕ, (U k j : ℤ) * U k (j + 2) - (U k (j + 1) : ℤ) ^ 2 = (-1) ^ (j + 1)
  | 0 => by simp [U]
  | j + 1 => by
    have ih := cassini k j
    rw [U_succ_succ k (j + 1), U_succ_succ k j] at *
    push_cast at *
    have h : (-1 : ℤ) ^ (j + 1 + 1) = -(-1) ^ (j + 1) := by ring
    rw [h, ← ih]; ring


theorem lift_mod1 (k m : ℕ) : ∀ g : ℕ,
    (U k (m + 1) : ℤ) ∣ (U k (g * (m + 1) + 1) : ℤ) - (U k m : ℤ) ^ g
  | 0 => by simp [U]
  | g + 1 => by
    have ih := lift_mod1 k m g
    have e : (g + 1) * (m + 1) + 1 = g * (m + 1) + (m + 1) + 1 := by ring
    rw [e, U_add, U_succ_succ k m]
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * U k m + (k * U k (g * (m + 1) + 1) + U k (g * (m + 1))), ?_⟩
    push_cast
    linear_combination (U k m : ℤ) * hs

theorem lift_mod2 (k m : ℕ) : ∀ g : ℕ,
    (U k (m + 1) : ℤ) ^ 2 ∣ (U k ((g + 1) * (m + 1)) : ℤ) - (g + 1) * (U k m : ℤ) ^ g * U k (m + 1)
  | 0 => by simp
  | g + 1 => by
    have ih := lift_mod2 k m g
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := lift_mod1 k m (g + 1)
    have e : (g + 1 + 1) * (m + 1) = (g + 1) * (m + 1) + m + 1 := by ring
    rw [e, U_add]
    refine ⟨s + t * U k m, ?_⟩
    push_cast
    linear_combination (U k (m + 1) : ℤ) * hs + (U k m : ℤ) * ht

theorem lift (k p a c : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (h : p ^ a ∣ U k c) :
    p ^ (a + 1) ∣ U k (p * c) := by
  rcases c with _ | m
  · simp [U]
  obtain ⟨g, hg⟩ : ∃ g, p = g + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h2 := lift_mod2 k m g
  rw [← hg] at h2
  have hX : ((p ^ a : ℕ) : ℤ) ∣ (U k (m + 1) : ℤ) := Int.natCast_dvd_natCast.2 h
  have h3 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (U k (m + 1) : ℤ) ^ 2 := by
    have : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ((p ^ a : ℕ) : ℤ) ^ 2 := by
      push_cast; rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    exact dvd_trans this (pow_dvd_pow_of_dvd hX 2)
  have h4 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ((g : ℤ) + 1) * (U k m : ℤ) ^ g * U k (m + 1) := by
    have e1 : ((p ^ (a + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ a : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((g : ℤ) + 1) * (U k m : ℤ) ^ g * U k (m + 1) = (p : ℤ) * ((U k m : ℤ) ^ g * U k (m + 1)) := by
      rw [hg]; push_cast; ring
    rw [e1, e2]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hX _)
  have h5 := (dvd_trans h3 h2).add h4
  rw [sub_add_cancel] at h5
  exact Int.natCast_dvd_natCast.1 h5

theorem lift_pow (k p c : ℕ) (hp : p.Prime) (h : p ∣ U k c) : ∀ e : ℕ, p ^ (e + 1) ∣ U k (p ^ e * c)
  | 0 => by simpa using h
  | e + 1 => by
    have := lift k p (e + 1) (p ^ e * c) hp (by omega) (lift_pow k p c hp h e)
    rwa [show p ^ (e + 1) * c = p * (p ^ e * c) by ring]


theorem Mpow (p r : ℕ) : ∀ j : ℕ,
    (!![((2 * r : ℕ) : ZMod p), 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (j + 1) =
      !![(U (2 * r) (j + 2) : ZMod p), U (2 * r) (j + 1); U (2 * r) (j + 1), U (2 * r) j]
  | 0 => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  | j + 1 => by
    rw [pow_succ, Mpow p r j, U_succ_succ (2 * r) (j + 1), U_succ_succ (2 * r) j]
    ext i l; fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem frob (r p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ U (2 * r) (p - 1) ∨ p ∣ U (2 * r) p ∨ p ∣ U (2 * r) (p + 1) := by
  have := Fact.mk hp
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · exact absurd h hp2
    · exact ⟨t, ht⟩
  have ht1 : 1 ≤ t := by have := hp.two_le; omega
  set R : ZMod p := (r : ZMod p)
  set N : Matrix (Fin 2) (Fin 2) (ZMod p) := !![R, 1; 1, -R] with hN
  set s : ZMod p := R ^ 2 + 1 with hs
  have hM : (!![((2 * r : ℕ) : ZMod p), 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      R • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hN, R] <;> ring
  have hNN : N * N = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hN, hs, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcomm : Commute (R • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) N :=
    (Commute.one_left N).smul_left R
  have hNp : N ^ p = s ^ t • N := by
    rw [congrArg (fun e => N ^ e) ht, pow_succ, pow_mul, sq, hNN, smul_pow, one_pow]
    rw [Matrix.smul_mul, one_mul]
  have hRp : (R • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ^ p = R • 1 := by
    rw [smul_pow, one_pow, ZMod.pow_card]
  have key := Mpow p r (p - 1)
  rw [Nat.sub_add_cancel hp.one_le, hM, add_pow_char_of_commute (p := p) (h := hcomm), hNp, hRp,
    show p - 1 + 2 = p + 1 by omega] at key
  have e01 := congrFun (congrFun key 0) 1
  have e00 := congrFun (congrFun key 0) 0
  have e11 := congrFun (congrFun key 1) 1
  simp [hN] at e01 e00 e11
  by_cases hs0 : s = 0
  · right; left
    rw [← ZMod.natCast_eq_zero_iff, ← e01, hs0, zero_pow (by omega)]
  · have hsq : s ^ t * s ^ t = 1 := by
      rw [← pow_add, show t + t = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hs0
    rcases mul_self_eq_one_iff.1 hsq with h1 | h1
    · left
      rw [← ZMod.natCast_eq_zero_iff, ← e11, h1]; ring
    · right; right
      rw [← ZMod.natCast_eq_zero_iff, ← e00, h1]; ring


theorem pp (r p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∃ d, 1 ≤ d ∧ 2 * d ≤ p + 1 ∧ p ^ e ∣ U (2 * r) (p ^ e * (2 * d)) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h3 := hp.two_le
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, le_refl _, by norm_num, ?_⟩
    have h2 : 2 ∣ U (2 * r) 2 := ⟨r, by simp [U]⟩
    have := lift_pow (2 * r) 2 2 hp h2 e'
    rw [show 2 ^ e' * 2 = 2 ^ (e' + 1) by ring] at this
    exact dvd_trans this (U_dvd_mul _ _ _)
  rcases frob r p hp hp2 with h | h | h
  · refine ⟨(p - 1) / 2, ?_, by omega, ?_⟩
    · have : p ≠ 2 := hp2
      have h4 : 3 ≤ p := by omega
      omega
    · have hodd : 2 * ((p - 1) / 2) = p - 1 := by
        rcases hp.eq_two_or_odd' with h' | ⟨t, ht⟩
        · exact absurd h' hp2
        · omega
      rw [hodd]
      have := lift_pow (2 * r) p (p - 1) hp h e'
      exact dvd_trans this (U_dvd_of_dvd _ ⟨p, by ring⟩)
  · refine ⟨1, le_refl _, by omega, ?_⟩
    have := lift_pow (2 * r) p p hp h e'
    rw [show p ^ e' * p = p ^ (e' + 1) by ring] at this
    exact dvd_trans this (U_dvd_mul _ _ _)
  · refine ⟨(p + 1) / 2, by omega, by omega, ?_⟩
    have hodd : 2 * ((p + 1) / 2) = p + 1 := by
      rcases hp.eq_two_or_odd' with h' | ⟨t, ht⟩
      · exact absurd h' hp2
      · omega
    rw [hodd]
    have := lift_pow (2 * r) p (p + 1) hp h e'
    exact dvd_trans this (U_dvd_of_dvd _ ⟨p, by ring⟩)

theorem keyQ (r : ℕ) : ∀ n : ℕ, 1 ≤ n → ∃ B, 1 ≤ B ∧ n ∣ U (2 * r) (2 * n * B) ∧ 2 * B ≤ n + 1 ∧
    (2 ≤ n → ¬ n.Prime → 2 * B ≤ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      exact ⟨1, le_refl _, one_dvd _, by norm_num, fun h => absurd h (by norm_num)⟩
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    set p := n.minFac with hpdef
    obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hnm; omega
      · exact h
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · exfalso; rw [h, pow_zero, one_mul] at hnm
        exact hpm (hnm ▸ Nat.minFac_dvd n)
      · exact h
    have hp2 := hp.two_le
    have hpe : p ≤ p ^ e := Nat.le_self_pow (by omega) p
    have hmn : m < n := by
      rw [hnm]; nlinarith
    obtain ⟨Bm, hBm1, hBmd, hBm2, hBm3⟩ := ih m hmn hm1
    obtain ⟨d, hd1, hd2, hdd⟩ := pp r p e hp he
    refine ⟨d * Bm, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, ?_⟩
    · have hcop : Nat.Coprime (p ^ e) m :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
      rw [hnm]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
      · exact dvd_trans hdd (U_dvd_of_dvd _ ⟨m * Bm, by ring⟩)
      · exact dvd_trans hBmd (U_dvd_of_dvd _ ⟨p ^ e * d, by ring⟩)
    · rcases Nat.lt_or_ge m 2 with hm | hm
      · have hm1' : m = 1 := by omega
        subst hm1'
        have hB1 : Bm = 1 := by omega
        subst hB1
        rw [mul_one] at hnm
        refine ⟨by rw [hnm]; omega, fun _ hnp => ?_⟩
        have he2 : 2 ≤ e := by
          by_contra hc
          have : e = 1 := by omega
          rw [this, pow_one] at hnm
          exact hnp (hnm ▸ hp)
        have : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
        rw [hnm]; nlinarith
      · have hpm2 : 3 ≤ p ∨ 3 ≤ m := by
          by_contra hc
          push Not at hc
          have e1 : p = 2 := by omega
          have e2 : m = 2 := by omega
          exact hpm (by rw [e1, e2])
        have hkey : (p + 1) * (m + 1) ≤ 2 * p * m := by
          rcases hpm2 with h | h <;> nlinarith
        have h4 : 2 * d * (2 * Bm) ≤ (p + 1) * (m + 1) := Nat.mul_le_mul hd2 hBm2
        have h5 : p * m ≤ n := by rw [hnm]; exact Nat.mul_le_mul_right m hpe
        constructor
        · nlinarith
        · intro _ _; nlinarith

theorem prime_of_fix (r n : ℕ) (hn : 2 ≤ n) (h1 : n ∣ U (2 * r) (n + 1))
    (h2 : ∀ j, 1 ≤ j → j ≤ n → ¬ n ∣ U (2 * r) j) : n.Prime := by
  by_contra hnp
  obtain ⟨B, hB1, hdiv, _, hb⟩ := keyQ r n (by omega)
  have hb' := hb hn hnp
  set g0 := Nat.gcd (2 * n * B) (n + 1) with hg0
  have hg := dvd_U_gcd (2 * r) n _ _ hdiv h1
  have hgpos : 0 < g0 := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcop : Nat.Coprime g0 n := by
    have : Nat.Coprime (n + 1) n := by simp
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) this
  have hgB : g0 ∣ 2 * B := by
    apply hcop.dvd_of_dvd_mul_left
    have := Nat.gcd_dvd_left (2 * n * B) (n + 1)
    rw [← hg0] at this
    exact dvd_trans this ⟨1, by ring⟩
  have hle : g0 ≤ 2 * B := Nat.le_of_dvd (by omega) hgB
  exact h2 g0 hgpos (by omega) hg


theorem seq_formula (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) :
    ∀ j, f (j + 2) = U k (j + 1) * f 2 + U k j * f 1 := by
  have key : ∀ j, f (j + 2) = U k (j + 1) * f 2 + U k j * f 1 ∧
      f (j + 3) = U k (j + 2) * f 2 + U k (j + 1) * f 1 := by
    intro j
    induction j with
    | zero => refine ⟨by simp [U], ?_⟩; rw [hf 1 le_rfl]; simp [U]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show j + 1 + 3 = (j + 2) + 2 by omega, hf (j + 2) (by omega),
        show j + 2 + 1 = j + 3 by omega, ih.2, ih.1, show j + 1 + 2 = (j + 1) + 2 by omega,
        U_succ_succ k (j + 1), show j + 1 + 1 = j + 2 by omega, U_succ_succ k j]
      ring
  exact fun j => (key j).1

theorem ocagne (k : ℕ) (d : ℕ) : ∀ i : ℕ,
    (U k (i + d + 1) : ℤ) * U k i - (U k (i + d) : ℤ) * U k (i + 1) = (-1) ^ (i + 1) * U k d
  | 0 => by simp [U]
  | i + 1 => by
    have ih := ocagne k d i
    rw [show i + 1 + d + 1 = (i + d) + 2 by omega, show i + 1 + d = i + d + 1 by omega,
      U_succ_succ k (i + d), show i + 1 + 1 = i + 2 by omega, U_succ_succ k i]
    push_cast
    rw [pow_succ]
    linear_combination -ih

theorem ratio_inj (k p : ℕ) [Fact p.Prime] (N : ℕ) (h : ∀ d, 1 ≤ d → d ≤ N → ¬ p ∣ U k d) :
    Function.Injective (fun j : Fin N => (U k j : ZMod p) / U k (j + 1)) := by
  have hnz : ∀ d, 1 ≤ d → d ≤ N → (U k d : ZMod p) ≠ 0 := by
    intro d h1 h2 h0
    exact h d h1 h2 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have main : ∀ i j : ℕ, i < j → j < N →
      (U k i : ZMod p) / U k (i + 1) ≠ (U k j : ZMod p) / U k (j + 1) := by
    intro i j hij hjN heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    rw [div_eq_div_iff (hnz _ (by omega) (by omega)) (hnz _ (by omega) (by omega))] at heq
    have e := ocagne k d i
    have e' := congrArg (Int.cast : ℤ → ZMod p) e
    push_cast at e'
    have h0 : ((-1 : ZMod p) ^ (i + 1)) * (U k d : ZMod p) = 0 := by
      rw [← e']; linear_combination heq
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by simp))
    · exact hnz d (by omega) (by omega) h1
  intro a b hab
  rcases lt_trichotomy a.val b.val with h1 | h1 | h1
  · exact absurd hab (main _ _ h1 b.isLt)
  · exact Fin.ext h1
  · exact absurd hab.symm (main _ _ h1 a.isLt)

theorem exists_upper (k p : ℕ) (hp : p.Prime) : ∃ j, 1 ≤ j ∧ j ≤ p + 1 ∧ p ∣ U k j := by
  have := Fact.mk hp
  by_contra hc
  push Not at hc
  have hinj := ratio_inj k p (p + 1) (fun d h1 h2 hd => hc d h1 h2 hd)
  have := Fintype.card_le_of_injective _ hinj
  simp [ZMod.card] at this

theorem all_hit (k p : ℕ) (hp : p.Prime) (h : ∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ U k j)
    (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) : ∃ i, 1 ≤ i ∧ p ∣ f i := by
  have := Fact.mk hp
  by_cases h1 : p ∣ f 1
  · exact ⟨1, le_rfl, h1⟩
  have hb : (f 1 : ZMod p) ≠ 0 := fun h0 => h1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have hinj := ratio_inj k p p h
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [ZMod.card]⟩
  obtain ⟨j, hj⟩ := hbij.2 (-(f 2 : ZMod p) / f 1)
  have hnz : (U k (j.val + 1) : ZMod p) ≠ 0 := fun h0 =>
    h (j.val + 1) (by omega) (by have := j.isLt; omega) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  simp only at hj
  rw [div_eq_div_iff hnz hb] at hj
  refine ⟨j.val + 2, by omega, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, seq_formula k f hf]
  push_cast
  linear_combination hj

theorem no_common (k p t : ℕ) (hp : p.Prime) : ¬ (p ∣ U k t ∧ p ∣ U k (t + 1)) := by
  rintro ⟨h1, h2⟩
  have := Nat.dvd_gcd h1 h2
  rw [(U_coprime k t).gcd_eq_one] at this
  exact hp.not_dvd_one this

/-- A sequence with prescribed first values. -/
def lin (k x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | n + 2 => k * lin k x y (n + 1) + lin k x y n

theorem periodic (k p w : ℕ) (hw : p ∣ U k (w + 1)) (f : ℕ → ℕ)
    (hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) :
    ∀ i, 1 ≤ i → (f (i + (w + 1)) : ZMod p) = (U k w : ZMod p) * f i := by
  have hz : (U k (w + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hw
  have hsf := seq_formula k f hf
  have key : ∀ i, (f (i + 1 + (w + 1)) : ZMod p) = (U k w : ZMod p) * f (i + 1) ∧
      (f (i + 2 + (w + 1)) : ZMod p) = (U k w : ZMod p) * f (i + 2) := by
    intro i
    induction i with
    | zero =>
      constructor
      · rw [show 0 + 1 + (w + 1) = w + 2 by omega, hsf w]
        push_cast; rw [hz]; ring
      · rw [show 0 + 2 + (w + 1) = (w + 1) + 2 by omega, hsf (w + 1),
          show w + 1 + 1 = w + 2 by omega, U_succ_succ k w]
        push_cast; rw [hz]; ring
    | succ i ih =>
      refine ⟨by rw [show i + 1 + 1 = i + 2 by omega]; exact ih.2, ?_⟩
      rw [show i + 1 + 2 + (w + 1) = (i + 1 + (w + 1)) + 2 by omega, hf _ (by omega),
        show i + 1 + (w + 1) + 1 = i + 2 + (w + 1) by omega, show i + 1 + 2 = (i + 1) + 2 by omega,
        hf (i + 1) (by omega), show i + 1 + 1 = i + 2 by omega]
      push_cast
      rw [ih.1, ih.2]; ring
  intro i hi
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  exact (key i').1

theorem avoid (k p z : ℕ) (hp : p.Prime) (hz1 : 1 ≤ z) (hzp : z ≤ p) (hz : p ∣ U k z) :
    ∃ f : ℕ → ℕ, 0 < f 1 ∧ 0 < f 2 ∧ (∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) ∧
      ∀ i, 1 ≤ i → ¬ p ∣ f i := by
  have := Fact.mk hp
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  set E : Finset (ZMod p) := (Finset.range w).image (fun t => -(U k t : ZMod p) / U k (t + 1)) with hE
  have hcard : E.card < (Finset.univ : Finset (ZMod p)).card := by
    have : E.card ≤ w := by rw [hE]; exact Finset.card_image_le.trans (by simp)
    rw [Finset.card_univ, ZMod.card]; omega
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  set A := a.val + p with hA
  have hAa : (A : ZMod p) = a := by rw [hA]; push_cast; simp
  set f : ℕ → ℕ := fun i => lin k 1 A (i - 1) with hfdef
  have hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i := by
    intro i hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [hfdef, show i' + 1 + 2 - 1 = i' + 2 by omega, show i' + 1 + 1 - 1 = i' + 1 by omega,
      show i' + 1 - 1 = i' by omega]
    rfl
  have hf1 : f 1 = 1 := rfl
  have hf2 : f 2 = A := rfl
  have hcw : (U k w : ZMod p) ≠ 0 := by
    intro h0
    exact no_common k p w hp ⟨(ZMod.natCast_eq_zero_iff _ _).1 h0, hz⟩
  refine ⟨f, by rw [hf1]; norm_num, by rw [hf2, hA]; have := hp.pos; omega, hf, ?_⟩
  have hper := periodic k p w hz f hf
  have hred : ∀ i, 1 ≤ i → (f i : ZMod p) = 0 → ∃ i0, 1 ≤ i0 ∧ i0 ≤ w + 1 ∧ (f i0 : ZMod p) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi h0
      by_cases hle : i ≤ w + 1
      · exact ⟨i, hi, hle, h0⟩
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + (w + 1) := ⟨i - (w + 1), by omega⟩
        rw [hper i' (by omega)] at h0
        exact ih i' (by omega) (by omega) ((mul_eq_zero.1 h0).resolve_left hcw)
  intro i hi hdvd
  obtain ⟨i0, h1, h2, h0⟩ := hred i hi ((ZMod.natCast_eq_zero_iff _ _).2 hdvd)
  rcases Nat.lt_or_ge i0 2 with hlt | hge
  · have : i0 = 1 := by omega
    subst this
    rw [hf1] at h0; simp at h0
  · obtain ⟨t, rfl⟩ : ∃ t, i0 = t + 2 := ⟨i0 - 2, by omega⟩
    rw [seq_formula k f hf t, hf1, hf2] at h0
    push_cast at h0
    rw [hAa] at h0
    by_cases hu : (U k (t + 1) : ZMod p) = 0
    · rw [hu, zero_mul, zero_add, mul_one] at h0
      exact no_common k p t hp ⟨(ZMod.natCast_eq_zero_iff _ _).1 h0, (ZMod.natCast_eq_zero_iff _ _).1 hu⟩
    · apply ha
      rw [hE, Finset.mem_image]
      refine ⟨t, Finset.mem_range.2 (by omega), ?_⟩
      field_simp
      linear_combination -h0


open OMA.S_oeis_a213895

structure M2 where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

def mat : List ℕ → M2
  | [] => ⟨1, 0, 0, 1⟩
  | t :: l => ⟨t * (mat l).p + (mat l).q, t * (mat l).p' + (mat l).q', (mat l).p, (mat l).p'⟩

theorem cfList_succ (a b : ℕ) (hb : b ≠ 0) : cfList a b = (a / b) :: cfList b (a % b) := by
  rw [cfList]; simp [hb]

theorem cfList_zero (a : ℕ) : cfList a 0 = [] := by
  rw [cfList]; simp

theorem mat_cf : ∀ b a : ℕ, 0 < b → Nat.Coprime a b → (mat (cfList a b)).p = a ∧ (mat (cfList a b)).q = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hc
    rw [cfList_succ a b hb.ne']
    by_cases hr : a % b = 0
    · have hdv : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      have hb1 : b = 1 := Nat.Coprime.eq_one_of_dvd hc.symm hdv
      subst hb1
      simp [hr, cfList_zero, mat]
    · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
      have hc' : Nat.Coprime b (a % b) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact hc.symm
      obtain ⟨h1, h2⟩ := ih (a % b) (Nat.mod_lt _ hb) b hr' hc'
      simp only [mat, h1, h2, and_true]
      rw [mul_comm]; exact Nat.div_add_mod a b

theorem mat_concat (t : ℕ) : ∀ l : List ℕ, mat (l ++ [t]) =
    ⟨t * (mat l).p + (mat l).p', (mat l).p, t * (mat l).q + (mat l).q', (mat l).q⟩
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_concat t l
    simp only [List.cons_append, mat, ih, M2.mk.injEq, and_true]
    ring

theorem mat_det : ∀ l : List ℕ, ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = 1 ∨
    ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = -1
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_det l
    simp only [mat]; push_cast
    rcases ih with h | h
    · right; linear_combination -h
    · left; linear_combination -h

theorem mat_inv : ∀ l : List ℕ, (∀ t ∈ l, 1 ≤ t) → (mat l).p' ≤ (mat l).p ∧
    (mat l).p' + (mat l).q' ≤ (mat l).p + (mat l).q ∧ 1 ≤ (mat l).p
  | [] => by simp [mat]
  | s :: l => by
    intro h
    obtain ⟨h1, h2, h3⟩ := mat_inv l (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hs : 1 ≤ s := h s List.mem_cons_self
    simp only [mat]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cf_pos : ∀ b a : ℕ, 0 < b → b ≤ a → ∀ t ∈ cfList a b, 1 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cfList_succ a b hb.ne'] at ht
    rcases List.mem_cons.1 ht with h | h
    · subst h; exact (Nat.one_le_div_iff hb).2 hba
    · by_cases hr : a % b = 0
      · rw [hr, cfList_zero] at h; simp at h
      · exact ih (a % b) (Nat.mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb).le t h

theorem cf_last : ∀ b a : ℕ, 0 < b → b < a → ∀ t ∈ (cfList a b).getLast?, 2 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cfList_succ a b hb.ne'] at ht
    by_cases hr : a % b = 0
    · rw [hr, cfList_zero] at ht
      simp at ht; subst ht
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      rw [Nat.mul_div_cancel_left _ hb]
      by_contra hk; push Not at hk
      interval_cases k <;> simp_all
    · have hne : cfList b (a % b) ≠ [] := by
        rw [cfList_succ b _ hr]; simp
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at ht
      simp at ht
      apply ih (a % b) (Nat.mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb)
      rw [List.getLast?_eq_some_getLast hne]; simp [ht]

theorem cf_main (A B : ℕ) (hc : Nat.Coprime A B) (hB : 2 ≤ B) (hAB : 2 * B ≤ A) :
    ∃ x : ℕ, 0 < x ∧ x < A ∧ ((A : ℤ) ∣ (x : ℤ) * B - 1 ∨ (A : ℤ) ∣ (x : ℤ) * B + 1) ∧
      (cfList A B).head? = some (A / B) ∧ (cfList A B).getLast? = some (A / x) ∧ 2 ≤ A / x := by
  have hB0 : B ≠ 0 := by omega
  have hc1 : cfList A B = (A / B) :: cfList B (A % B) := cfList_succ A B hB0
  have hr : A % B ≠ 0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hc.symm (Nat.dvd_of_mod_eq_zero h)
    omega
  have hd : cfList B (A % B) ≠ [] := by rw [cfList_succ B _ hr]; simp
  have hne : cfList A B ≠ [] := by rw [hc1]; simp
  set c := cfList A B with hcdef
  set l := c.dropLast with hl
  set t := c.getLast hne with ht
  have hct : c = l ++ [t] := (List.dropLast_append_getLast hne).symm
  have hl1 : l = (A / B) :: (cfList B (A % B)).dropLast := by
    rw [hl, hc1, List.dropLast_cons_of_ne_nil hd]
  set l1 := (cfList B (A % B)).dropLast
  have hmc := mat_cf B A (by omega) hc
  rw [← hcdef, hct, mat_concat] at hmc
  simp only at hmc
  obtain ⟨hA, hBq⟩ := hmc
  have hdet := mat_det c
  rw [hct, mat_concat] at hdet
  simp only at hdet
  have hpos : ∀ s ∈ c, 1 ≤ s := cf_pos B A (by omega) (by omega)
  have hinv := mat_inv l (fun s hs => hpos s (List.mem_of_mem_dropLast hs))
  have hinv1 := mat_inv l1 (fun s hs => hpos s (by
    rw [hc1]; exact List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hs)))
  have hP2 : 2 ≤ (mat l).p := by
    have h2 : 2 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [hl1]; simp only [mat]; nlinarith [hinv1.2.2]
  set P := (mat l).p
  set P' := (mat l).p'
  set Q := (mat l).q
  set Q' := (mat l).q'
  have hPP : P' < P := by
    rcases Nat.lt_or_ge P' P with h | h
    · exact h
    · exfalso
      have he : P' = P := le_antisymm hinv.1 h
      rw [he] at hA
      have hdv : (P : ℤ) ∣ 1 := by
        rw [he] at hdet; push_cast at hdet
        rcases hdet with h1 | h1
        · exact ⟨Q - Q', by linear_combination -h1⟩
        · exact ⟨Q' - Q, by linear_combination h1⟩
      have := Int.eq_one_of_dvd_one (by positivity) hdv
      omega
  have hlast : (cfList A B).getLast? = some t := by
    rw [← hcdef, hct]; simp
  have ht2 : 2 ≤ t := cf_last B A (by omega) (by omega) t (by rw [hlast]; rfl)
  have hdivt : A / P = t := by
    apply Nat.div_eq_of_lt_le
    · rw [← hA]; nlinarith
    · rw [← hA]; nlinarith
  refine ⟨P, by omega, by rw [← hA]; nlinarith, ?_, by rw [hc1]; rfl, by rw [hdivt]; exact hlast,
    by rw [hdivt]; exact ht2⟩
  rw [hA, hBq] at hdet
  rcases hdet with h1 | h1
  · right; exact ⟨Q, by linear_combination -h1⟩
  · left; exact ⟨Q, by linear_combination -h1⟩

/-- With m copies of k, the canonical continued fraction of n * [n, k, ..., k, n] starts and ends
with the same quotient. -/
def condK (k n m : ℕ) : Prop :=
  let x : ℚ := (n : ℚ) * cfValue ([n] ++ List.replicate m k ++ [n])
  let c := cfList x.num.toNat x.den
  c.head? = c.getLast?

theorem cfValue_cons (a : ℕ) (l : List ℕ) (hl : l ≠ []) : cfValue (a :: l) = a + 1 / cfValue l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

theorem val_k (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : ∀ j : ℕ, cfValue (List.replicate (j + 1) k ++ [n]) =
    ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) / ((n * U k (j + 1) + U k j : ℕ) : ℚ)
  | 0 => by
    simp [cfValue, U]
    have : (n : ℚ) ≠ 0 := by positivity
    field_simp
  | j + 1 => by
    rw [List.replicate_succ, List.cons_append, cfValue_cons _ _ (by simp), val_k k n hk hn j]
    have h1 : (0 : ℚ) < ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) := by
      have : 0 < U k (j + 2) := U_pos k hk (j + 2) (by omega)
      positivity
    have h2 : (0 : ℚ) < ((n * U k (j + 1) + U k j : ℕ) : ℚ) := by
      have : 0 < U k (j + 1) := U_pos k hk (j + 1) (by omega)
      positivity
    rw [show j + 1 + 2 = (j + 1) + 2 by rfl, U_succ_succ k (j + 1)]
    have hU2 := U_succ_succ k j
    generalize U k (j + 2) = F at *
    generalize U k (j + 1) = G at *
    generalize U k j = H at *
    subst hU2
    field_simp
    push_cast
    ring

theorem value_eq (k n j : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) k ++ [n]) =
      ((n * (n * (n * U k (j + 2) + U k (j + 1)) + (n * U k (j + 1) + U k j)) : ℕ) : ℚ) /
      ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) := by
  rw [List.singleton_append, List.cons_append, cfValue_cons _ _ (by simp), val_k k n hk hn j]
  have h1 : (0 : ℚ) < ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) := by
    have : 0 < U k (j + 2) := U_pos k hk (j + 2) (by omega)
    positivity
  have h2 : (0 : ℚ) < ((n * U k (j + 1) + U k j : ℕ) : ℚ) := by
    have : 0 < U k (j + 1) := U_pos k hk (j + 1) (by omega)
    positivity
  field_simp
  push_cast
  ring

theorem cond_iff_aux (k n j P Q A B g : ℕ)
    (hval : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) k ++ [n]) = ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ))
    (hA : A * g = n * P) (hB : B * g = Q) (hg : 1 ≤ g) (hB0 : 0 < B) (hcop : Nat.Coprime A B) :
    condK k n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast? := by
  have hx : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) k ++ [n]) = ((A : ℤ) : ℚ) / ((B : ℤ) : ℚ) := by
    rw [hval, ← hA, ← hB]
    have : (g : ℚ) ≠ 0 := by have : (0 : ℚ) < g := by exact_mod_cast hg
                             exact this.ne'
    have : (B : ℚ) ≠ 0 := by have : (0 : ℚ) < B := by exact_mod_cast hB0
                             exact this.ne'
    push_cast
    field_simp
  have hc' : Nat.Coprime (A : ℤ).natAbs (B : ℤ).natAbs := by simpa using hcop
  have hnum := Rat.num_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast hB0) hc'
  have hden := Rat.den_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast hB0) hc'
  have hden' : (((A : ℤ) : ℚ) / ((B : ℤ) : ℚ)).den = B := by exact_mod_cast hden
  dsimp only [condK]
  rw [hx, hnum, hden', Int.toNat_natCast]

theorem setup (k n j : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) : ∃ F G H Q R P g A B : ℕ,
    F = U k (j + 2) ∧ F = k * G + H ∧ 1 ≤ G ∧ H ≤ G ∧ Nat.Coprime F G ∧
    Q = n * F + G ∧ R = n * G + H ∧ P = n * Q + R ∧
    (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (P : ℤ) * F - (Q : ℤ) ^ 2 = s) ∧
    g ∣ n ∧ 1 ≤ g ∧ A * g = n * P ∧ B * g = Q ∧ Nat.Coprime A B ∧
    (condK k n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast?) := by
  have hF : U k (j + 2) = k * U k (j + 1) + U k j := U_succ_succ k j
  have hG1 : 1 ≤ U k (j + 1) := U_pos k hk (j + 1) (by omega)
  have hHG : U k j ≤ U k (j + 1) := U_mono k hk j
  have hcop : Nat.Coprime (U k (j + 2)) (U k (j + 1)) := (U_coprime k (j + 1)).symm
  have hcasF := cassini k j
  set F := U k (j + 2)
  set G := U k (j + 1)
  set H := U k j
  set Q := n * F + G with hQ
  set R := n * G + H with hR
  set P := n * Q + R with hP
  have hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = (-1) ^ (j + 1) := by
    rw [hP, hQ, hR]; push_cast; linear_combination hcasF
  have hs : ((-1 : ℤ) ^ (j + 1) = 1 ∨ (-1 : ℤ) ^ (j + 1) = -1) := by
    rcases neg_one_pow_eq_or ℤ (j + 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hPQ : Nat.Coprime P Q := by
    rw [← Nat.isCoprime_iff_coprime]
    rcases hs with h | h
    · exact ⟨F, -Q, by linear_combination hcas + h⟩
    · exact ⟨-F, Q, by linear_combination -hcas - h⟩
  set g := Nat.gcd n Q with hg
  have hgnP : Nat.gcd (n * P) Q = g := Nat.Coprime.gcd_mul_right_cancel n hPQ
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by
    rw [hg]; intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
  refine ⟨F, G, H, Q, R, P, g, n * P / g, Q / g, rfl, hF, hG1, hHG, hcop, rfl, rfl, rfl,
    ⟨_, hs, hcas⟩, Nat.gcd_dvd_left _ _, hg1, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  · have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
    rwa [hgnP] at this
  · have hval : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) k ++ [n]) =
        ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ) := value_eq k n j hk (by omega)
    have hQg : g ∣ Q := Nat.gcd_dvd_right _ _
    have hgQ : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hB0 : 0 < Q / g := Nat.div_pos (by rw [hQ]; nlinarith [U_pos k hk (j + 2) (by omega)]) (by omega)
    exact cond_iff_aux k n j P Q _ _ g hval (Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _))
      (Nat.div_mul_cancel hQg) hg1 hB0 (by
        have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
        rwa [hgnP] at this)

theorem dvd_pm (M x Q e s c : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (h1 : M ∣ x * Q - e * c) (h2 : M ∣ Q ^ 2 + s) : M ∣ x - c * Q ∨ M ∣ x + c * Q := by
  have h3 := (h2.mul_left (s * x)).sub (h1.mul_left (s * Q))
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · right; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - 1 * c) = x + c * Q := by ring
    rwa [this] at h3
  · left; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - -1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · left; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - 1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · right; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - -1 * c) = x + c * Q := by ring
    rwa [this] at h3


theorem eq_one_of_window (M y : ℤ) (c : ℤ) (hc : y = M * c) (h0 : 0 < y) (h2 : y < M * 2) : c = 1 := by
  have hM : 0 < M := by nlinarith
  have hc0 : 0 < c := by
    by_contra hh; push Not at hh
    nlinarith
  have : c < 2 := by
    by_contra hh; push Not at hh
    nlinarith
  omega

theorem bwd_aux (A Q x : ℕ) (e s : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s) (hdv : (A : ℤ) ∣ (x : ℤ) * Q - e * 1) (hx0 : 0 < x)
    (hxA : x < A) (hQ5 : 4 * Q ≤ A) (hQ : 1 ≤ Q) (hlast2 : 2 ≤ A / x) : x = Q := by
  rcases dvd_pm A x Q e s 1 hs he hdv hA2 with h | h
  · have h0 : (x : ℤ) - 1 * Q = 0 := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]; constructor <;> push_cast <;> omega)
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h
    have hc1 := eq_one_of_window A _ c hc (by push_cast; omega) (by push_cast; omega)
    rw [hc1] at hc
    have hxA' : x + Q = A := by omega
    have : A / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

theorem fwd_g1 (n P Q F : ℕ) (s e : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hP6 : 6 ≤ P)
    (hdv : (n : ℤ) * P ∣ Q * Q - e) : n ∣ F := by
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - 1) - (Q ^ 2 + 1) = -2 := by ring
      rw [this] at h3; exact (dvd_neg).1 h3
    have := Int.le_of_dvd (by norm_num) this
    omega
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - -1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - 1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - -1) - (Q ^ 2 + -1) = 2 := by ring
      rwa [this] at h3
    have := Int.le_of_dvd (by norm_num) this
    omega

/-- The case x + g Q = P is impossible. -/
theorem fwd_far (k n g Q R G H F h x A B : ℕ) (hn : 2 ≤ n) (hg1 : 1 ≤ g) (hgle : g ≤ n)
    (hF : F = k * G + H) (hG1 : 1 ≤ G) (hQ : Q = n * F + G) (hR : R = n * G + H) (hR1 : 1 ≤ R)
    (hhn : n * n ≤ h) (hxP' : x + g * Q = n * Q + R) (hA : A * g = n * (n * Q + R)) (hB : B * g = Q)
    (hhB : h * B ≤ A) (hhB' : A < (h + 1) * B) (hxl : h * x ≤ A) (hxu : A < (h + 1) * x) : False := by
  rcases Nat.lt_or_ge g n with hgn | hgn
  · have hxQR : Q + R ≤ x := by
      have : (g + 1) * Q ≤ n * Q := Nat.mul_le_mul_right Q hgn
      nlinarith
    have b1 : n * n * (Q + R) ≤ h * x := Nat.mul_le_mul hhn hxQR
    have b2 : h * x * g ≤ A * g := Nat.mul_le_mul_right g hxl
    have b3 : h * x ≤ h * x * g := Nat.le_mul_of_pos_right _ (by omega)
    have b4 : n * (n * R) ≤ n * R := by linarith
    have b5 : n * R ≤ R := Nat.le_of_mul_le_mul_left b4 (by omega : 0 < n)
    nlinarith
  · have hgn' : g = n := le_antisymm hgle hgn
    subst hgn'
    have hxR : x = R := by omega
    subst hxR
    have hA' : A = g * Q + x := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < g by omega)
      rw [hA]; ring
    subst hA'
    have i3 : h * Q ≤ g * (g * Q + x) := by
      have := Nat.mul_le_mul_right g hhB
      rw [mul_assoc, hB] at this; linarith
    have i4 : g * (g * Q + x) < (h + 1) * Q := by
      have := Nat.mul_lt_mul_of_pos_right hhB' (show 0 < g by omega)
      rw [mul_assoc, hB] at this; linarith
    have hne : Q ≠ g * x := by
      intro hQx
      have e0 : g * (k * G + H) + G = g * (g * G + H) := by rw [← hF, ← hR, ← hQ]; exact hQx
      have e1 : G * (g * g) = G * (g * k + 1) := by ring_nf; ring_nf at e0; linarith
      have e2 : g * g = g * k + 1 := Nat.eq_of_mul_eq_mul_left (by omega) e1
      have : g ∣ g * k + 1 := ⟨g, by linarith⟩
      have := (Nat.dvd_add_right (dvd_mul_right g k)).1 this
      have := Nat.le_of_dvd one_pos this
      omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hh : h ≤ g * g
      · have t1 : (h + 1) * Q ≤ (g * g + 1) * Q := Nat.mul_le_mul_right Q (by omega)
        linarith
      · have t2 : (g * g + 1) * x ≤ h * x := Nat.mul_le_mul_right x (by omega)
        have t3 : g * (g * x) ≤ g * Q := by linarith
        have := Nat.le_of_mul_le_mul_left t3 (by omega : 0 < g)
        omega
    · have hh : h ≤ g * g := by
        by_contra hc
        have t : (g * g + 1) * Q ≤ h * Q := Nat.mul_le_mul_right Q (by omega)
        linarith
      have t : h * x ≤ g * g * x := Nat.mul_le_mul_right x hh
      have t4 : g * Q < g * (g * x) := by linarith
      have := Nat.lt_of_mul_lt_mul_left t4
      omega

theorem fwd (k n F G H Q R P g A B n' x h : ℕ) (s e : ℤ) (hn : 2 ≤ n) (hF : F = k * G + H)
    (hG1 : 1 ≤ G) (hQ : Q = n * F + G) (hR : R = n * G + H) (hP : P = n * Q + R) (hs : s = 1 ∨ s = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hg1 : 1 ≤ g) (hgle : g ≤ n) (hA : A * g = n * P)
    (hB : B * g = Q) (hn' : n = g * n') (hA' : A = n' * P) (hP6 : 6 ≤ P)
    (hR1 : 1 ≤ R) (hx0 : 0 < x) (he : e = 1 ∨ e = -1) (hdv : (A : ℤ) ∣ (x : ℤ) * B - e)
    (hhB : h * B ≤ A) (hhB' : A < (h + 1) * B) (hxl : h * x ≤ A) (hxu : A < (h + 1) * x)
    (hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s) : n ∣ F := by
  have hn'n : n' ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left n' (by omega)
  have hhn : n * n ≤ h := by
    have h1 : n * P < (h + 1) * Q := by
      have := Nat.mul_lt_mul_of_pos_right hhB' (show 0 < g by omega)
      rw [mul_assoc, hB, hA] at this; exact this
    have h2 : n * n * Q ≤ n * P := by rw [hP, mul_add, mul_assoc]; exact Nat.le_add_right _ _
    have h3 : n * n * Q < (h + 1) * Q := lt_of_le_of_lt h2 h1
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hxP : x < P := by
    have e1 : n * n * x ≤ h * x := Nat.mul_le_mul_right x hhn
    have e2 : n' * P ≤ n * P := Nat.mul_le_mul_right P hn'n
    have e3 : n * (n * x) ≤ n * P := by rw [hA'] at hxl; linarith
    have e4 : n * x ≤ P := Nat.le_of_mul_le_mul_left e3 (by omega)
    nlinarith
  have hgQP : g * Q < P := by
    have := Nat.mul_le_mul_right Q hgle
    omega
  have hPA : (P : ℤ) ∣ A := ⟨n', by rw [hA']; push_cast; ring⟩
  have h1 : (P : ℤ) ∣ (x : ℤ) * Q - e * g := by
    have := (dvd_trans hPA hdv).mul_left (g : ℤ)
    rw [← hB]; push_cast
    have h' : (g : ℤ) * (x * B - e) = x * (B * g) - e * g := by ring
    rwa [h'] at this
  rcases dvd_pm P x Q e s g hs he h1 hQ2 with hd | hd
  · have h0 : (x : ℤ) - g * Q = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this
      rw [abs_lt]; constructor <;> omega)
    have hxg : x = g * Q := by
      have : (x : ℤ) = g * Q := by linarith
      exact_mod_cast this
    have hg1' : g = 1 := by
      by_contra hne
      have hg2 : 2 ≤ g := by omega
      have hx4 : 4 * B ≤ x := by
        rw [hxg, ← hB]
        have := Nat.mul_le_mul hg2 hg2
        calc 4 * B = (2 * 2) * B := by ring
          _ ≤ (g * g) * B := Nat.mul_le_mul_right B this
          _ = g * (B * g) := by ring
      have h4 : h * (4 * B) ≤ h * x := Nat.mul_le_mul_left h hx4
      have h5 : h * (4 * B) = 4 * (h * B) := by ring
      have h6 : (h + 1) * B = h * B + B := by ring
      have h7 : B ≤ h * B := Nat.le_mul_of_pos_left B (by nlinarith [hhn])
      omega
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    rw [hAn, hBQ, hxg] at hdv
    push_cast at hdv
    exact fwd_g1 n P Q F s e hs he hcas hP6 (by simpa using hdv)
  · exfalso
    obtain ⟨c, hc⟩ := hd
    have hc1 := eq_one_of_window P _ c hc (by push_cast; omega) (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this ⊢; omega)
    rw [hc1] at hc
    have hxP' : x + g * Q = n * Q + R := by
      rw [← hP]
      have : ((x + g * Q : ℕ) : ℤ) = (P : ℤ) := by push_cast; rw [hc, mul_one]
      exact_mod_cast this
    exact fwd_far k n g Q R G H F h x A B hn hg1 hgle hF hG1 hQ hR hR1 hhn hxP' (by rw [hA, hP]) hB
      hhB hhB' hxl hxu

theorem core (k n j : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) : condK k n (j + 1) ↔ n ∣ U k (j + 2) := by
  obtain ⟨F, G, H, Q, R, P, g, A, B, hFdef, hF, hG1, hHG, hcop, hQ, hR, hP, ⟨s, hs, hcas⟩, hgn, hg1,
    hA, hB, hAB, hiff⟩ := setup k n j hk hn
  rw [hiff, ← hFdef]
  clear hiff
  have hF1 : 1 ≤ F := by rw [hFdef]; exact U_pos k hk _ (by omega)
  have hnP : n * n * Q ≤ n * P := by rw [hP, mul_add, mul_assoc]; exact Nat.le_add_right _ _
  have hQn : n < Q := by rw [hQ]; nlinarith
  have hgle : g ≤ n := Nat.le_of_dvd (by omega) hgn
  have hB2 : 2 ≤ B := by
    by_contra hc; push Not at hc
    have : B * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hAB5 : n * n * B ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g by omega)
    rw [hA, mul_assoc, hB]; exact hnP
  obtain ⟨n', hn'⟩ := hgn
  have hA' : A = n' * P := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g by omega)
    rw [hA, hn']; ring
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hP6 : 6 ≤ P := by rw [hP]; nlinarith
  have hA5 : 4 * B ≤ A := le_trans (Nat.mul_le_mul_right B (show 4 ≤ n * n by nlinarith)) hAB5
  obtain ⟨x, hx0, hxA, hcong, hhead, hlast, hlast2⟩ := cf_main A B hAB hB2 (by omega)
  rw [hhead, hlast]
  simp only [Option.some.injEq]
  obtain ⟨e, he, hdv⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (A : ℤ) ∣ (x : ℤ) * B - e := by
    rcases hcong with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  clear hcong
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  have hhB := Nat.div_mul_le_self A B
  have hhB' : A < (A / B + 1) * B := by
    have h1 := Nat.div_add_mod A B
    have h2 := Nat.mod_lt A (show 0 < B by omega)
    have h3 : (A / B + 1) * B = B * (A / B) + B := by ring
    omega
  constructor
  · intro heq
    have hxl : A / B * x ≤ A := by rw [heq]; exact Nat.div_mul_le_self A x
    have hxu : A < (A / B + 1) * x := by
      rw [heq]
      have h1 := Nat.div_add_mod A x
      have h2 := Nat.mod_lt A hx0
      have h3 : (A / x + 1) * x = x * (A / x) + x := by ring
      omega
    exact fwd k n F G H Q R P g A B n' x (A / B) s e hn hF hG1 hQ hR hP hs hcas hg1 hgle hA hB hn' hA'
      hP6 hR1 hx0 he hdv hhB hhB' hxl hxu hQ2
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hg1' : g = 1 := by
      have hgF : g ∣ F := dvd_trans ⟨n', hn'⟩ ⟨c, hc⟩
      have hgQ : g ∣ Q := ⟨B, by rw [← hB]; ring⟩
      have hgG : g ∣ G := by
        have : g ∣ n * F := dvd_mul_of_dvd_right hgF n
        rw [hQ] at hgQ; exact (Nat.dvd_add_right this).1 hgQ
      have := Nat.dvd_gcd hgF hgG
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact Nat.dvd_one.1 this
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    have hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨c, by
      rw [hAn]; push_cast; rw [hc] at hcas; push_cast at hcas; linear_combination -hcas⟩
    have h1 : (A : ℤ) ∣ (x : ℤ) * Q - e * 1 := by rw [← hBQ, mul_one]; exact hdv
    have hxQ := bwd_aux A Q x e s hs he hA2 h1 hx0 hxA (hBQ ▸ hA5) (by omega) hlast2
    rw [hxQ, hBQ]


theorem fix_iff (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    sInf {m : ℕ | 1 ≤ m ∧ condK k n m} = n ↔
      (n ∣ U k (n + 1) ∧ ∀ j, 1 ≤ j → j ≤ n → ¬ n ∣ U k j) := by
  have hset : {m : ℕ | 1 ≤ m ∧ condK k n m} = {m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)} := by
    ext m
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (core k n j hk hn).1 hc⟩
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (core k n j hk hn).2 hc⟩
  rw [hset]
  constructor
  · intro hs
    have hne : ({m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)}).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Nat.sInf_empty] at hs; omega
    have hmem := Nat.sInf_mem hne
    rw [hs] at hmem
    refine ⟨hmem.2, fun j hj1 hjn hdv => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · have : j = 1 := by omega
      subst this
      rw [U_one] at hdv
      have := Nat.le_of_dvd one_pos hdv
      omega
    · have hle : sInf {m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)} ≤ j - 1 :=
        Nat.sInf_le ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hdv⟩
      omega
  · rintro ⟨h1, h2⟩
    have hmem : n ∈ {m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)} := ⟨by omega, h1⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨n, hmem⟩
    intro m hm
    by_contra hc
    exact h2 (m + 1) (by omega) (by omega) hm.2

theorem mainK (k r : ℕ) (hkr : k = 2 * r) (hr : 1 ≤ r) :
    (∀ n : ℕ, (2 ≤ n ∧ sInf {m : ℕ | 1 ≤ m ∧ condK k n m} = n) → n.Prime) ∧
    (∀ p : ℕ, p.Prime → ((2 ≤ p ∧ sInf {m : ℕ | 1 ≤ m ∧ condK k p m} = p) ↔
      ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 →
        (∀ i : ℕ, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) → ∃ i : ℕ, 1 ≤ i ∧ p ∣ f i)) := by
  have hk : 1 ≤ k := by omega
  refine ⟨fun n ⟨hn, hs⟩ => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := (fix_iff k n hk hn).1 hs
    subst hkr
    exact prime_of_fix r n hn h1 h2
  · have hp2 := hp.two_le
    constructor
    · rintro ⟨_, hs⟩ f _ _ hf
      obtain ⟨_, h2⟩ := (fix_iff k p hk hp2).1 hs
      exact all_hit k p hp h2 f hf
    · intro hall
      have h2 : ∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ U k j := by
        intro j hj1 hjp hdv
        obtain ⟨f, hf1, hf2, hf, hno⟩ := avoid k p j hp hj1 hjp hdv
        obtain ⟨i, hi, hdi⟩ := hall f hf1 hf2 hf
        exact hno i hi hdi
      obtain ⟨j, hj1, hjp, hdv⟩ := exists_upper k p hp
      have hj : j = p + 1 := by
        by_contra hc
        exact h2 j hj1 (by omega) hdv
      subst hj
      exact ⟨hp2, (fix_iff k p hk hp2).2 ⟨hdv, h2⟩⟩

end OMA.PCF

theorem OMA.solution : type_of% @OMA.S_oeis_a213895.main := OMA.PCF.mainK 6 3 rfl (by norm_num)
