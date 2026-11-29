import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R3
-- Credit: @ChristFollower873461

/-!
# Unitary perfect numbers with at most eleven factors of two

Write a unitary perfect number as `n = 2 ^ a * q₁ ⋯ q_k` with its odd unitary prime-power parts
`q_i`. They are pairwise coprime, at least `3`, and
`(∏ (1 + q_i)) * (2 ^ a + 1) = (2 * 2 ^ a) * ∏ q_i`.
For `a < 5` the classification is in the reduction of the problem. For `5 ≤ a ≤ 11` a certified
kernel enumeration of the sorted odd parts, with the power of two fixed first, shows that the only
solution is `87360`. Three facts keep the enumeration small: every `1 + q_i` is even, so with `r`
parts left the reduced denominator of the running ratio times `2 ^ r` must be odd (the 2-adic
budget, which also gives `k ≤ a + 1`); a chosen part is coprime to the remaining ones, so the
reduced denominator of the running ratio is coprime to the chosen parts; and the last part is
given by a linear equation.

The fuel loop and the reduced-denominator lemma follow the certified search in the merged proof
of the step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1 (pull request 52887).
-/

namespace OMA.W9Exp

/-- Loop over `q, q + 1, ...` with fuel: stops with `true` once `(q + 1) ^ k * D < N * q ^ k`,
otherwise requires `f q`. -/
def lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 1))) fuel

theorem lp_succ (k N D : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    lp k N D f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && lp k N D f fuel (q + 1)) := rfl

theorem lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [lp])
  | succ fuel ih =>
    intro q h hq x hqx hx
    rw [lp_succ] at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exfalso
      have h1 : (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by nlinarith) k
      have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
      have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
      have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
        calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
          _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
          _ = (q + 1) ^ k * D * x ^ k := by ring
      have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
        Nat.mul_lt_mul_of_pos_right hc hxk
      have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
      omega
    · have hb : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
        cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
        · rfl
        · rw [Nat.blt_eq] at hh; exact absurd hh hc
      rw [hb, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 1) h.2 (by omega) x hlt hx

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- If `R1 * D = N * R0`, the reduced denominator `D / gcd D N` divides `R0`. -/
theorem red_dvd (D N R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0) :
    D / Nat.gcd D N ∣ R0 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  exact h1.dvd_of_dvd_mul_left h4

/-- Last part `e = D / (N - D)`, from the linear equation `(1 + e) D = N e`: fails only if it is
at least `m`, coprime to `P`, and the full product `P * e` is not `X`. -/
def last (X P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)) &&
      Nat.beq (Nat.gcd (D / (N - D)) P) 1)
    (Nat.beq (P * (D / (N - D))) X) true

theorem last_sound (X P m N D : ℕ) (hL : last X P m N D = true) (hD : 0 < D) (e : ℕ)
    (hme : m ≤ e) (h : (1 + e) * D = N * e) (hc : Nat.Coprime e P) : P * e = X := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold last at hL
  rw [hs, hdiv, hmod, blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  have hfin : Nat.beq (P * e) X = true := by simpa using hL
  exact Nat.eq_of_beq_eq_true hfin

/-- The search with `r` odd parts left, all at least `m` and coprime to `P`, whose shifted
product over their product must equal `N / D`. It returns `true` when every solution has full
product `X`. -/
def srch (X : ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun P _ N D => cond (Nat.beq N D) (Nat.beq P X) true)
    (fun r ih P m N D =>
      cond (Nat.ble N D) true
        (cond (Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0) true
          (cond (Nat.beq r 0) (last X P m N D)
            (lp (r + 1) N D (fun q =>
              cond (Nat.beq (Nat.gcd q P) 1 &&
                  Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
                (ih (P * q) (q + 1) (N * q) (D * (q + 1))) true) 400 m)))) r

theorem srch_zero (X P m N D : ℕ) :
    srch X 0 P m N D = cond (Nat.beq N D) (Nat.beq P X) true := rfl

theorem srch_succ (X r P m N D : ℕ) :
    srch X (r + 1) P m N D =
      cond (Nat.ble N D) true
        (cond (Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0) true
          (cond (Nat.beq r 0) (last X P m N D)
            (lp (r + 1) N D (fun q =>
              cond (Nat.beq (Nat.gcd q P) 1 &&
                  Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
                (srch X r (P * q) (q + 1) (N * q) (D * (q + 1))) true) 400 m))) := rfl

theorem ratio_le (S : Finset ℕ) (x : ℕ) (hx : ∀ y ∈ S, x ≤ y) :
    (∏ y ∈ S, (1 + y)) * x ^ S.card ≤ (1 + x) ^ S.card * ∏ y ∈ S, y := by
  have h : ∀ y ∈ S, (1 + y) * x ≤ (1 + x) * y := fun y hy => by nlinarith [hx y hy]
  calc (∏ y ∈ S, (1 + y)) * x ^ S.card = ∏ y ∈ S, ((1 + y) * x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ y ∈ S, ((1 + x) * y) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h
    _ = (1 + x) ^ S.card * ∏ y ∈ S, y := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem srch_sound (X : ℕ) : ∀ (r P m N D : ℕ), srch X r P m N D = true → 0 < D → 1 ≤ m →
    ∀ S : Finset ℕ, S.card = r → (∀ x ∈ S, m ≤ x) → (∀ x ∈ S, x % 2 = 1) →
      (∀ x ∈ S, Nat.Coprime x P) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) →
      (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x → P * ∏ x ∈ S, x = X := by
  intro r
  induction r with
  | zero =>
    intro P m N D h hD hm S hcard _ _ _ _ heq
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simp only [Finset.prod_empty, one_mul, mul_one] at heq ⊢
    rw [srch_zero, ← heq] at h
    have hb : Nat.beq D D = true := Nat.beq_refl D
    rw [hb, cond_true] at h
    exact Nat.eq_of_beq_eq_true h
  | succ r ih =>
    intro P m N D h hD hm S hcard hmS hodd hcopP hpair heq
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hposS : ∀ x ∈ S, 0 < x := fun x hx => by
      have := hmS x hx
      omega
    have hprod_pos : 0 < ∏ x ∈ S, x := Finset.prod_pos hposS
    have hND : D < N := by
      by_contra hcon
      have hle : N ≤ D := by omega
      have h1 : ∏ x ∈ S, x < ∏ x ∈ S, (1 + x) :=
        Finset.prod_lt_prod_of_nonempty hposS (fun x _ => by omega) hne
      have h2 : N * ∏ x ∈ S, x ≤ D * ∏ x ∈ S, x := Nat.mul_le_mul_right _ hle
      have h3 : D * ∏ x ∈ S, x < D * ∏ x ∈ S, (1 + x) := Nat.mul_lt_mul_of_pos_left h1 hD
      have h4 : (∏ x ∈ S, (1 + x)) * D = D * ∏ x ∈ S, (1 + x) := Nat.mul_comm _ _
      omega
    rw [srch_succ] at h
    have hble : Nat.ble N D = false := by
      cases hh : Nat.ble N D
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hh) (by omega)
    rw [hble, cond_false] at h
    have h2pow : 2 ^ (r + 1) ∣ ∏ x ∈ S, (1 + x) := by
      have h2c : ∏ _x ∈ S, 2 ∣ ∏ x ∈ S, (1 + x) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun x hx => by
          have := hodd x hx
          omega)
      rwa [Finset.prod_const, hcard] at h2c
    obtain ⟨M, hM⟩ := h2pow
    have hoddprod : (∏ x ∈ S, x) % 2 = 1 :=
      Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
        (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
          rw [Nat.mul_mod, ha, hb])
        (show 1 % 2 = 1 by rfl) (fun x hx => hodd x hx)
    have hV : D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N ∣ ∏ x ∈ S, x :=
      red_dvd (D * 2 ^ (r + 1)) N (∏ x ∈ S, x) M (Nat.mul_pos hD (by positivity)) (by
        rw [← heq, hM]
        ring)
    have hVodd : D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2 = 1 := by
      obtain ⟨c, hc⟩ := hV
      rw [hc, Nat.mul_mod] at hoddprod
      rcases Nat.mod_two_eq_zero_or_one (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N) with
        h0 | h1
      · rw [h0] at hoddprod
        simp at hoddprod
      · exact h1
    have hbV : Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0 = false := by
      rw [hVodd]
      rfl
    rw [hbV, cond_false] at h
    obtain ⟨x, hxS, hxmin⟩ : ∃ x ∈ S, ∀ y ∈ S, x ≤ y :=
      ⟨S.min' hne, Finset.min'_mem S hne, fun y hy => Finset.min'_le S y hy⟩
    have hsplit1 : (1 + x) * ∏ y ∈ S.erase x, (1 + y) = ∏ y ∈ S, (1 + y) :=
      Finset.mul_prod_erase S (fun y => 1 + y) hxS
    have hsplit2 : x * ∏ y ∈ S.erase x, y = ∏ y ∈ S, y :=
      Finset.mul_prod_erase S (fun y => y) hxS
    have hcardE : (S.erase x).card = r := by
      rw [Finset.card_erase_of_mem hxS, hcard]
      omega
    have hxm : m ≤ x := hmS x hxS
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      have hSx : S.erase x = ∅ := Finset.card_eq_zero.mp hcardE
      rw [hSx, Finset.prod_empty, mul_one] at hsplit1 hsplit2
      rw [← hsplit1, ← hsplit2] at heq
      rw [← hsplit2]
      have hb0 : Nat.beq 0 0 = true := rfl
      rw [hb0, cond_true] at h
      exact last_sound X P m N D h hD x hxm heq (hcopP x hxS)
    · have hb0 : Nat.beq r 0 = false := by
        cases hh : Nat.beq r 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) (by omega)
      rw [hb0, cond_false] at h
      have hratio := ratio_le S x hxmin
      rw [hcard] at hratio
      have hbound : N * x ^ (r + 1) ≤ (x + 1) ^ (r + 1) * D := by
        refine Nat.le_of_mul_le_mul_right (c := ∏ y ∈ S, y) ?_ hprod_pos
        calc N * x ^ (r + 1) * ∏ y ∈ S, y = (N * ∏ y ∈ S, y) * x ^ (r + 1) := by ring
          _ = (∏ y ∈ S, (1 + y)) * D * x ^ (r + 1) := by rw [heq]
          _ = (∏ y ∈ S, (1 + y)) * x ^ (r + 1) * D := by ring
          _ ≤ (1 + x) ^ (r + 1) * (∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ hratio
          _ = (x + 1) ^ (r + 1) * D * ∏ y ∈ S, y := by ring
      have hf := lp_sound (r + 1) N D _ 400 m h hm x hxm hbound
      have hc1 : Nat.gcd x P = 1 := hcopP x hxS
      have heq' : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) =
          (N * x) * ∏ y ∈ S.erase x, y := by
        have h' := heq
        rw [← hsplit1, ← hsplit2] at h'
        calc (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1))
            = (1 + x) * (∏ y ∈ S.erase x, (1 + y)) * D := by ring
          _ = N * (x * ∏ y ∈ S.erase x, y) := h'
          _ = (N * x) * ∏ y ∈ S.erase x, y := by ring
      have hcopE : Nat.Coprime (∏ y ∈ S.erase x, y) (P * x) :=
        Nat.coprime_prod_left_iff.mpr (fun y hy =>
          Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
            (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
      have hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1 :=
        Nat.Coprime.coprime_dvd_left
          (red_dvd (D * (x + 1)) (N * x) _ _ (Nat.mul_pos hD (by omega)) heq') hcopE
      simp only [hc1, hval, Nat.beq_refl, Bool.and_self, cond_true] at hf
      have hres := ih (P * x) (x + 1) (N * x) (D * (x + 1)) hf (Nat.mul_pos hD (by omega))
        (by omega) (S.erase x) hcardE
        (fun y hy => by
          have hyS := Finset.mem_of_mem_erase hy
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have := hxmin y hyS
          omega)
        (fun y hy => hodd y (Finset.mem_of_mem_erase hy))
        (fun y hy => Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
          (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
        (fun y hy z hz hyz =>
          hpair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
        heq'
      rw [← hsplit2, ← mul_assoc]
      exact hres

/-- The certified enumeration: for `5 ≤ a ≤ 11` and at most `a + 1` odd parts, every solution
has full product `87360`. -/
theorem tab : ∀ a < 12, ∀ k < a + 2, 5 ≤ a →
    srch 87360 k (2 ^ a) 3 (2 * 2 ^ a) (2 ^ a + 1) = true := by
  decide +kernel

theorem part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne)

theorem part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.mem_primeFactors.mp hp).2.1
  exact Nat.le_self_pow (by omega) p

theorem classify (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2 ≤ 11) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  by_cases h5 : n.factorization 2 < 5
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn h5 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2n : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
    have hform : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
      exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
    have hf1 : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2n
    have hf2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2n
    have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
      intro p hp q hq hpq
      by_contra hne
      have hcop := part_cop n p q hp hq hne
      simp only at hpq
      rw [hpq, Nat.coprime_self] at hcop
      have h1 := part_ge n q hq
      have h2 := (Nat.mem_primeFactors.mp hq).1.two_le
      omega
    have hinjO : Set.InjOn (fun p => p ^ n.factorization p)
        ((n.primeFactors.erase 2 : Finset ℕ) : Set ℕ) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset 2 _))
    have hQ1 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) =
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [Finset.prod_image hinjO]
    have hQ2 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q =
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
      rw [Finset.prod_image hinjO]
    have heqQ : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q)) *
        (2 ^ n.factorization 2 + 1) =
        (2 * 2 ^ n.factorization 2) *
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
      rw [hQ1, hQ2]
      calc (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) *
            (2 ^ n.factorization 2 + 1)
          = (1 + 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := by rw [hf1, hform]
        _ = 2 * (2 ^ n.factorization 2 *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by rw [hf2, hself]
        _ = (2 * 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by ring
    have hmemQ : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        ∃ p, p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ^ n.factorization p = q := by
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      exact ⟨p, Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp, hpq⟩
    have hQodd : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q % 2 = 1 := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      have hp1 : p % 2 = 1 := by
        rcases (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      rw [Nat.pow_mod, hp1, one_pow]
      norm_num
    have hQge : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        3 ≤ q := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      have h1 := part_ge n p hp
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
    have hQcop : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        Nat.Coprime q (2 ^ n.factorization 2) := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      exact Nat.Coprime.pow _ _
        ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 Nat.prime_two).mpr hp2)
    have hQpair : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        ∀ q' ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q ≠ q' → Nat.Coprime q q' := by
      intro q hq q' hq' hne
      obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
      obtain ⟨p', hp', _, rfl⟩ := hmemQ q' hq'
      exact part_cop n p p' hp hp' (fun h => hne (by rw [h]))
    have hoddprod : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q)
        % 2 = 1 :=
      Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
        (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
          rw [Nat.mul_mod, ha, hb])
        (show 1 % 2 = 1 by rfl) (fun x hx => hQodd x hx)
    have hcard : ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ≤
        n.factorization 2 + 1 := by
      have h2c : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) := by
        have h2d : ∏ _q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), 2 ∣
            ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by
            have := hQodd q hq
            omega)
        rwa [Finset.prod_const] at h2d
      have h3 : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
          2 ^ (n.factorization 2 + 1) *
            ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
        have h4 := Dvd.dvd.mul_right h2c (2 ^ n.factorization 2 + 1)
        rw [heqQ] at h4
        rwa [show 2 * 2 ^ n.factorization 2 = 2 ^ (n.factorization 2 + 1) by ring] at h4
      have hcop2 : Nat.Coprime
          (2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card)
          (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have h5 := hcop2.dvd_of_dvd_mul_right h3
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h5
    have htab := tab (n.factorization 2) (by omega)
      ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card (by omega) (by omega)
    have hres := srch_sound 87360 _ _ _ _ _ htab (by positivity) (by norm_num)
      ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)) rfl hQge hQodd hQcop
      hQpair heqQ
    rw [hQ2, hf2, hself] at hres
    exact hres

end OMA.W9Exp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3.H1 :=
  fun n hn ha => OMA.W9Exp.classify n hn ha
