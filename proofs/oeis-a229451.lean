import OMAStatements.S_oeis_a229451
import Mathlib

/-!
Proof that for every `m ≥ 1`, the power series `E(x) = exp(∑_{n ≥ 1} c(m, n) x^n / n)`
has integer coefficients, where `c(m, n) = (m * n)! / (n!^m * m!)`.

1. For `k ≥ 1`, `c(m, k) = ∏_{j ∈ range m} ((j + 1) * k - 1).choose (k - 1)`, so `c(m, k) ∈ ℕ`.
2. For every prime `p` and `1 ≤ B ≤ A`, the factorial product decomposition of
   `((A * p - 1).choose (B * p - 1))` modulo `M = p ^ (B.factorization p + 1)` cancels the
   multiples of `p` to yield `((A - 1).choose (B - 1))` and leaves a ratio of products over
   units modulo `M` shifted by `(A - B) * p`, giving the Jacobson-Kazandzidis congruence
   `(A * p - 1).choose (B * p - 1) ≡ (A - 1).choose (B - 1) (mod p ^ (B.factorization p + 1))`.
   Taking the product over `j ∈ range m` with `A = (j + 1) * k` and `B = k` establishes the Dwork
   congruence `p ^ (k.factorization p + 1) ∣ (c(m, p * k) - c(m, k))`.
3. By Dwork's lemma via formal power series ODEs, `E(x) ∈ ℤ_(p)[[x]]` for every prime `p`, hence
   `E(x) ∈ ℤ[[x]]`.
-/

namespace OeisA229451Proof

open OMA.S_oeis_a229451 Finset PowerSeries

/-! ### p-adic integrality and divisibility over ℚ -/

private def pInt (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  Rat.padicValuation p x ≤ 1

private def pDvd (p e : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  pInt p (x / (p : ℚ) ^ e)

private lemma pInt_zero (p : ℕ) [Fact p.Prime] : pInt p 0 := by
  simp [pInt]

private lemma pInt_one (p : ℕ) [Fact p.Prime] : pInt p 1 := by
  simp [pInt]

private lemma pInt_int (p : ℕ) [Fact p.Prime] (z : ℤ) : pInt p z :=
  Int.padicValuation_le_one p z

private lemma pInt_nat (p : ℕ) [Fact p.Prime] (n : ℕ) : pInt p n :=
  mod_cast pInt_int p n

private lemma pInt_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) :=
  (Rat.padicValuation p).map_add_le hx hy

private lemma pInt_sub {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x - y) :=
  (Rat.padicValuation p).map_sub_le hx hy

private lemma pInt_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma pInt_pow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (k : ℕ) :
    pInt p (x ^ k) := by
  induction k with
  | zero => simp [pInt_one]
  | succ k ih => rw [pow_succ]; exact pInt_mul ih hx

private lemma pInt_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) :=
  (Rat.padicValuation p).map_sum_le hf

private lemma pInt_coprime_div {p : ℕ} [Fact p.Prime] (a : ℤ) {b : ℕ} (hb : b.Coprime p) :
    pInt p ((a : ℚ) / (b : ℚ)) := by
  rw [pInt, Rat.padicValuation_le_one_iff]
  by_cases hb0 : b = 0
  · subst hb0
    exfalso
    exact (Fact.out : p.Prime).ne_one ((Nat.coprime_zero_left p).mp hb)
  · have hdvd : ((a : ℚ) / (b : ℚ)).den ∣ b := by
      have hq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by
        simp [Rat.divInt_eq_div]
      rw [hq]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp (hb.coprime_dvd_left hdvd).symm

private lemma pInt_div_of_coprime {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x)
    {b : ℕ} (hb : b.Coprime p) : pInt p (x / b) := by
  rw [div_eq_mul_one_div]
  exact pInt_mul hx (by simpa using pInt_coprime_div 1 hb)

private lemma pDvd_zero_iff {p : ℕ} [Fact p.Prime] (x : ℚ) : pDvd p 0 x ↔ pInt p x := by
  simp [pDvd]

private lemma pDvd_add {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e x) (hy : pDvd p e y) : pDvd p e (x + y) := by
  unfold pDvd at hx hy ⊢
  rw [add_div]
  exact pInt_add hx hy

private lemma pDvd_sub {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e x) (hy : pDvd p e y) : pDvd p e (x - y) := by
  unfold pDvd at hx hy ⊢
  rw [sub_div]
  exact pInt_sub hx hy

private lemma pDvd_sum {p e : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pDvd p e (f i)) : pDvd p e (∑ i ∈ s, f i) := by
  unfold pDvd at hf ⊢
  rw [sum_div]
  exact pInt_sum s _ hf

private lemma pDvd_mul {p e₁ e₂ : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e₁ x) (hy : pDvd p e₂ y) : pDvd p (e₁ + e₂) (x * y) := by
  unfold pDvd at hx hy ⊢
  rw [pow_add, ← div_mul_div_comm]
  exact pInt_mul hx hy

private lemma pDvd_mul_right {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e x) (hy : pInt p y) : pDvd p e (x * y) := by
  simpa using pDvd_mul hx ((pDvd_zero_iff y).mpr hy)

private lemma pDvd_pow_nat {p e : ℕ} [Fact p.Prime] (k : ℕ) (hk : e ≤ k) :
    pDvd p e ((p : ℚ) ^ k) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd
  have heq : (p : ℚ) ^ k / (p : ℚ) ^ e = (p : ℚ) ^ (k - e) := by
    rw [div_eq_iff (pow_ne_zero e hp_ne), ← pow_add, Nat.sub_add_cancel hk]
  rw [heq]
  exact pInt_pow (pInt_nat p p) _

private lemma pDvd_int_of_dvd {p e : ℕ} [Fact p.Prime] {z : ℤ} (hz : ((p ^ e : ℕ) : ℤ) ∣ z) :
    pDvd p e (z : ℚ) := by
  obtain ⟨q, rfl⟩ := hz
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero e hp_ne)]
  exact pInt_int p q

private lemma pDvd_of_pDvd_div_nat {p e N : ℕ} [Fact p.Prime] {x : ℚ} (hN : N ≠ 0)
    (hx : pDvd p (e + N.factorization p) x) : pDvd p e (x / N) := by
  set a := N.factorization p
  set N' := N / p ^ a
  have hN'_cop : N'.Coprime p := (Nat.coprime_ordCompl Fact.out hN).symm
  have hdecomp : p ^ a * N' = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have heq : (x / (N : ℚ)) / (p : ℚ) ^ e = (x / (p : ℚ) ^ (e + a)) / (N' : ℚ) := by
    rw [← hdecomp]
    push_cast
    rw [pow_add]
    ring
  unfold pDvd at hx ⊢
  rw [heq]
  exact pInt_div_of_coprime hx hN'_cop

private lemma pDvd_mul_cancel_prime {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : pDvd p 1 ((p : ℚ) * x)) : pInt p x := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd at hx
  simpa [pow_one, mul_div_cancel_left₀ x hp_ne] using hx

private lemma pInt_fermat {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) :
    pDvd p 1 (x ^ p - x) := by
  rw [pInt, Rat.padicValuation_le_one_iff] at hx
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hcop : Nat.Coprime x.den p := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hx |>.symm
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hdiff : x ^ p - x =
      ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((x.den ^ p : ℕ) : ℚ) := by
    conv_lhs => rw [hx_eq, div_pow]
    have h1 : (x.den : ℚ) ^ p = (x.den : ℚ) * (x.den : ℚ) ^ (p - 1) := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
    push_cast
    rw [div_sub_div _ _ (pow_ne_zero p hden_ne) hden_ne, div_eq_div_iff
      (mul_ne_zero (pow_ne_zero p hden_ne) hden_ne) (pow_ne_zero p hden_ne), h1]
    ring
  rw [hdiff]
  have hdvd : ((p : ℕ) : ℤ) ∣ x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hden_unit : IsUnit ((x.den : ℕ) : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime]
      exact hcop
    obtain ⟨u, hu⟩ := hden_unit
    have hpow_u : ((x.den : ZMod p) ^ (p - 1)) = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one]
    have hnum_pow : (x.num : ZMod p) ^ p = (x.num : ZMod p) := ZMod.pow_card _
    rw [hnum_pow, hpow_u, mul_one, sub_self]
  have h1 : pDvd p 1 ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) :=
    pDvd_int_of_dvd (p := p) (e := 1) (by simpa using hdvd)
  have hcop_pow : (x.den ^ p).Coprime p := hcop.pow_left p
  unfold pDvd at h1 ⊢
  rw [div_right_comm]
  exact pInt_div_of_coprime h1 hcop_pow

/-! ### Dwork's lemma via formal power series ODEs -/

private lemma coeff_X_mul_derivative (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring

private lemma ode_unique {Y₁ Y₂ H : PowerSeries ℚ} (hc : constantCoeff Y₁ = constantCoeff Y₂)
    (hH0 : constantCoeff H = 0)
    (h1 : X * derivative ℚ Y₁ = Y₁ * H) (h2 : X * derivative ℚ Y₂ = Y₂ * H) :
    Y₁ = Y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa [coeff_zero_eq_constantCoeff] using hc
      | succ n =>
          have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have he1 : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) Y₁ = coeff (n + 1) (Y₁ * H) := by
            rw [← coeff_X_mul_derivative, h1]
          have he2 : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) Y₂ = coeff (n + 1) (Y₂ * H) := by
            rw [← coeff_X_mul_derivative, h2]
          have hmul_eq : coeff (n + 1) (Y₁ * H) = coeff (n + 1) (Y₂ * H) := by
            rw [coeff_mul, coeff_mul]
            refine sum_congr rfl fun ij hij => ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            cases hij_snd : ij.2 with
            | zero =>
                have hH0' : coeff 0 H = 0 := by simpa [coeff_zero_eq_constantCoeff] using hH0
                simp [hH0']
            | succ k =>
                have hi_lt : ij.1 < n + 1 := by omega
                rw [ih ij.1 hi_lt]
          rw [hmul_eq, ← he2] at he1
          exact mul_left_cancel₀ hn_ne he1

private lemma pInt_coeff_mul {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ n, pInt p (coeff n A)) (hB : ∀ n, pInt p (coeff n B)) (n : ℕ) :
    pInt p (coeff n (A * B)) := by
  rw [coeff_mul]
  exact pInt_sum _ _ fun ij _ => pInt_mul (hA ij.1) (hB ij.2)

private lemma pInt_coeff_pow {p : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (hA : ∀ n, pInt p (coeff n A)) (k n : ℕ) :
    pInt p (coeff n (A ^ k)) := by
  induction k generalizing n with
  | zero =>
      rw [pow_zero, coeff_one]
      split_ifs <;> [exact pInt_one p; exact pInt_zero p]
  | succ k ih =>
      rw [pow_succ]
      exact pInt_coeff_mul ih hA n

private lemma pDvd_coeff_pow_add_sub {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ n, pInt p (coeff n A)) (hB : ∀ n, pInt p (coeff n B)) (n : ℕ) :
    pDvd p 1 (coeff n ((A + B) ^ p - A ^ p - B ^ p)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hexp : (A + B) ^ p - A ^ p - B ^ p =
      ∑ k ∈ Ioo 0 p, (p.choose k) • (A ^ k * B ^ (p - k)) := by
    rw [add_pow]
    rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1), sum_Ico_succ_top hp_pos]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, mul_one,
      show Ico 1 p = Ioo 0 p from by ext x; simp only [mem_Ico, mem_Ioo]; omega]
    have hsmul : ∑ k ∈ Ioo 0 p, A ^ k * B ^ (p - k) * ((p.choose k : ℕ) : PowerSeries ℚ) =
        ∑ k ∈ Ioo 0 p, (p.choose k) • (A ^ k * B ^ (p - k)) :=
      sum_congr rfl fun k _ => by rw [mul_comm, nsmul_eq_mul]
    rw [← hsmul]
    ring
  rw [hexp, map_sum]
  refine pDvd_sum _ _ fun k hk => ?_
  rw [mem_Ioo] at hk
  have hdvd_ch : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self hk.1.ne' hk.2
  rw [map_nsmul, nsmul_eq_mul]
  exact pDvd_mul (pDvd_int_of_dvd (by simpa using Int.natCast_dvd_natCast.mpr hdvd_ch))
    ((pDvd_zero_iff _).mpr (pInt_coeff_mul (pInt_coeff_pow hA k) (pInt_coeff_pow hB (p - k)) n))

private noncomputable def truncPS (n : ℕ) (E : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ j ∈ range n, C (coeff j E) * X ^ j

private lemma constantCoeff_truncPS {n : ℕ} (hn : 0 < n) (E : PowerSeries ℚ) :
    constantCoeff (truncPS n E) = constantCoeff E := by
  unfold truncPS
  rw [map_sum]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hn)]
  have h0 : constantCoeff (C (coeff 0 E) * X ^ 0) = constantCoeff E := by
    simp [coeff_zero_eq_constantCoeff]
  have hrest : ∑ j ∈ (range n).erase 0, constantCoeff (C (coeff j E) * X ^ j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_erase] at hj
    simp [hj.1]
  rw [h0, hrest, add_zero]

private lemma coeff_truncPS {n k : ℕ} (E : PowerSeries ℚ) :
    coeff k (truncPS n E) = if k < n then coeff k E else 0 := by
  unfold truncPS
  rw [map_sum]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [if_pos hk, sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact False.elim (h (mem_range.mpr hk))
  · rw [if_neg hk]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [if_neg (by omega)]

private lemma pDvd_coeff_truncPS_pow {p : ℕ} [Fact p.Prime] (E : PowerSeries ℚ) (n : ℕ)
    (hE : ∀ j < n, pInt p (coeff j E)) :
    ∀ m, pDvd p 1 (coeff m ((truncPS n E) ^ p -
      ∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j))) := by
  induction n with
  | zero =>
      intro m
      simp only [truncPS, range_zero, sum_empty, zero_pow (Fact.out : p.Prime).ne_zero,
        sub_zero, map_zero]
      unfold pDvd
      simp [pInt_zero]
  | succ n ih =>
      intro m
      have ih' := ih (fun j hj => hE j (by omega))
      have htrunc : truncPS (n + 1) E = truncPS n E + C (coeff n E) * X ^ n := by
        unfold truncPS
        rw [sum_range_succ]
      have hsum_frob : ∑ j ∈ range (n + 1), C (coeff j E ^ p) * X ^ (p * j) =
          (∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) +
            (C (coeff n E) * X ^ n) ^ p := by
        rw [sum_range_succ, mul_pow, ← map_pow (C : ℚ →+* PowerSeries ℚ), ← pow_mul, mul_comm n p]
      rw [htrunc, hsum_frob]
      have hsplit : (truncPS n E + C (coeff n E) * X ^ n) ^ p -
          ((∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) + (C (coeff n E) * X ^ n) ^ p) =
          ((truncPS n E + C (coeff n E) * X ^ n) ^ p - (truncPS n E) ^ p -
            (C (coeff n E) * X ^ n) ^ p) +
          ((truncPS n E) ^ p - ∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) := by
        ring
      rw [hsplit, map_add]
      refine pDvd_add ?_ (ih' m)
      refine pDvd_coeff_pow_add_sub ?_ ?_ m
      · intro k
        rw [coeff_truncPS]
        split_ifs with hk
        · exact hE k (by omega)
        · exact pInt_zero p
      · intro k
        rw [coeff_C_mul_X_pow]
        split_ifs with hk
        · exact hE n (Nat.lt_succ_self n)
        · exact pInt_zero p

private lemma coeff_pow_eq_coeff_truncPS_add {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (E : PowerSeries ℚ) (hE0 : constantCoeff E = 1) :
    coeff n (E ^ p) = coeff n ((truncPS n E) ^ p) + (p : ℚ) * coeff n E := by
  let Q := truncPS n E
  let A := Q + C (coeff n E) * X ^ n
  have hdiff_zero : ∀ k ≤ n, coeff k (E - A) = 0 := by
    intro k hk
    rw [map_sub, map_add, coeff_truncPS, coeff_C_mul_X_pow]
    rcases lt_or_eq_of_le hk with hlt | hk_eq
    · rw [if_pos hlt, if_neg (by omega)]; ring
    · subst hk_eq; rw [if_neg (lt_irrefl k), if_pos rfl]; ring
  have hpow_diff : coeff n (E ^ p) = coeff n (A ^ p) := by
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨W, hW⟩ := sub_dvd_pow_sub_pow E A p
    rw [hW, coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [hdiff_zero ij.1 (by omega), zero_mul]
  rw [hpow_diff]
  dsimp [A]
  rw [add_comm Q _, add_pow, map_sum]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1),
    sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
  have hk0 : coeff n ((C (coeff n E) * X ^ n) ^ 0 * Q ^ (p - 0) * ((p.choose 0 : ℕ) : PowerSeries ℚ)) =
      coeff n (Q ^ p) := by simp
  have hk1 : coeff n ((C (coeff n E) * X ^ n) ^ 1 * Q ^ (p - 1) * ((p.choose 1 : ℕ) : PowerSeries ℚ)) =
      (p : ℚ) * coeff n E := by
    simp only [Nat.choose_one_right, pow_one]
    rw [mul_comm _ (p : PowerSeries ℚ), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
      mul_assoc (C (coeff n E))]
    have hcQ0 : constantCoeff (Q ^ (p - 1)) = 1 := by
      rw [map_pow, constantCoeff_truncPS hn, hE0, one_pow]
    have hmul : coeff n (C (coeff n E) * (X ^ n * Q ^ (p - 1))) = coeff n E := by
      have hxpow : coeff (0 + n) (X ^ n * Q ^ (p - 1)) = coeff 0 (Q ^ (p - 1)) :=
        coeff_X_pow_mul ..
      rw [zero_add] at hxpow
      rw [coeff_C_mul, hxpow, coeff_zero_eq_constantCoeff, hcQ0, mul_one]
    rw [hmul]
  have hrest : ∑ k ∈ Ico 2 (p + 1),
      coeff n ((C (coeff n E) * X ^ n) ^ k * Q ^ (p - k) * ((p.choose k : ℕ) : PowerSeries ℚ)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_Ico] at hk
    rw [mul_pow, ← map_pow (C : ℚ →+* PowerSeries ℚ), ← pow_mul,
      mul_comm _ ((p.choose k : ℕ) : PowerSeries ℚ), ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul, coeff_mul]
    have hzero_term : ∀ ij ∈ antidiagonal n,
        coeff ij.1 (C (coeff n E ^ k) * X ^ (n * k)) * coeff ij.2 (Q ^ (p - k)) = 0 := by
      intro ij hij
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      rw [coeff_C_mul_X_pow]
      have hne : ij.1 ≠ n * k := by nlinarith
      rw [if_neg hne, zero_mul]
    rw [sum_eq_zero hzero_term, mul_zero]
  rw [hk0, hk1, hrest, add_zero]

private lemma dwork_lemma {p : ℕ} [Fact p.Prime] {c : ℕ → ℚ} (hc0 : c 0 = 0)
    (hc_int : ∀ n, pInt p (c n))
    (hc_dwork : ∀ k, 1 ≤ k → pDvd p (k.factorization p + 1) (c (p * k) - c k))
    {E : PowerSeries ℚ} (hE0 : constantCoeff E = 1)
    (hODE : X * derivative ℚ E = E * PowerSeries.mk c) :
    ∀ n, pInt p (coeff n E) := by
  set C_ser : PowerSeries ℚ := PowerSeries.mk c
  let g : ℕ → ℚ := fun n =>
    if n = 0 then 0 else if p ∣ n then (c n - c (n / p)) / n else c n / n
  let G_ser : PowerSeries ℚ := PowerSeries.mk g
  have hG_int : ∀ n, pInt p (coeff n G_ser) := by
    intro n
    rw [coeff_mk]
    dsimp [g]
    split_ifs with hn0 hpdvd
    · exact pInt_zero p
    · obtain ⟨k, rfl⟩ := hpdvd
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        exact hn0 (mul_zero p)
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.mul_div_cancel_left k hp_pos]
      have hdvd := hc_dwork k hk_pos
      have hfac : (p * k).factorization p = k.factorization p + 1 := by
        rw [Nat.factorization_mul (Fact.out : p.Prime).ne_zero (by omega),
          Finsupp.add_apply, (Fact.out : p.Prime).factorization_self, add_comm]
      rw [← hfac] at hdvd
      have hpk_ne : p * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp_pos hk_pos)
      have hdvd' : pDvd p (0 + (p * k).factorization p) (c (p * k) - c k) := by
        rw [zero_add]
        exact hdvd
      have h0 := pDvd_of_pDvd_div_nat hpk_ne hdvd'
      rwa [pDvd_zero_iff] at h0
    · have hn_cop : n.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpdvd).symm
      exact pInt_div_of_coprime (hc_int n) hn_cop
  have hG0 : constantCoeff G_ser = 0 := by simp [G_ser, g]
  have hhas : HasSubst ((p : ℚ) • G_ser) :=
    HasSubst.of_constantCoeff_zero (by
      change MvPowerSeries.constantCoeff ((p : ℚ) • G_ser) = 0
      rw [MvPowerSeries.constantCoeff_smul]
      have : MvPowerSeries.constantCoeff G_ser = 0 := hG0
      rw [this, smul_zero])
  let F : PowerSeries ℚ := (exp ℚ).subst ((p : ℚ) • G_ser)
  have hF0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hhas]
    rw [finsum_eq_single _ 0]
    · simp
    · intro k hk
      have hpow0 : constantCoeff (((p : ℚ) • G_ser) ^ k) = 0 := by
        rw [map_pow, constantCoeff_smul, hG0, smul_zero, zero_pow hk]
      rw [coeff_zero_eq_constantCoeff, hpow0, smul_zero]
  have hF_dvd : ∀ n, 1 ≤ n → pDvd p 1 (coeff n F) := by
    intro n hn
    rw [coeff_subst' hhas]
    have hsum : finsum (fun k => coeff k (exp ℚ) • coeff n (((p : ℚ) • G_ser) ^ k)) =
        ∑ k ∈ Icc 1 n, coeff k (exp ℚ) * ((p : ℚ) ^ k * coeff n (G_ser ^ k)) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Icc 1 n)]
      · refine sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul, smul_pow, coeff_smul, smul_eq_mul]
      · intro k hk
        rw [Function.mem_support] at hk
        rw [Finset.mem_coe, mem_Icc]
        by_contra hnot
        apply hk
        cases k with
        | zero => simp [Nat.ne_of_gt hn]
        | succ k =>
            have hlt : n < k + 1 := by omega
            have hord : coeff n (((p : ℚ) • G_ser) ^ (k + 1)) = 0 := by
              rw [smul_pow, coeff_smul, smul_eq_mul]
              have hG_pow : coeff n (G_ser ^ (k + 1)) = 0 := by
                have hX : G_ser = X * PowerSeries.mk (fun j => g (j + 1)) := by
                  ext j
                  cases j with
                  | zero => simp [G_ser, g]
                  | succ j => simp [G_ser]
                rw [hX, mul_pow, coeff_mul]
                refine sum_eq_zero fun ij hij => ?_
                rw [HasAntidiagonal.mem_antidiagonal] at hij
                rw [coeff_X_pow, if_neg (by omega), zero_mul]
              rw [hG_pow, mul_zero]
            simp [hord]
    rw [hsum]
    refine pDvd_sum _ _ fun k hk => ?_
    rw [mem_Icc] at hk
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]
    have hterm_eq : (Nat.factorial k : ℚ)⁻¹ * ((p : ℚ) ^ k * coeff n (G_ser ^ k)) =
        ((p : ℚ) * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ))) * coeff n (G_ser ^ k) := by
      have hk_pow : (p : ℚ) ^ k = p * (p : ℚ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      rw [hk_pow]
      ring
    rw [hterm_eq]
    have hfac_lt : (Nat.factorial k).factorization p ≤ k - 1 := by
      have h1 : p ^ (Nat.factorial k).factorization p ∣ Nat.factorial k := Nat.ordProj_dvd _ p
      have h2 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp h1
      have h3 := padicValNat_factorial_lt_of_ne_zero p (by omega : k ≠ 0)
      omega
    have hpk_int : pInt p ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
      have := pDvd_of_pDvd_div_nat (p := p) (e := 0) (Nat.factorial_ne_zero k)
        (pDvd_pow_nat (k - 1) (by omega))
      rwa [pDvd_zero_iff] at this
    have hG_pow_int : pInt p (coeff n (G_ser ^ k)) := pInt_coeff_pow hG_int k n
    have h1 : pDvd p 1 ((p : ℚ) * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ))) := by
      simpa using pDvd_mul (pDvd_pow_nat 1 le_rfl) ((pDvd_zero_iff _).mpr hpk_int)
    exact pDvd_mul_right h1 hG_pow_int
  have hG_ode : X * derivative ℚ G_ser = C_ser - C_ser.subst (X ^ p) := by
    ext n
    rw [coeff_X_mul_derivative, map_sub, coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
      Algebra.algebraMap_self, RingHom.id_apply]
    cases n with
    | zero => simp [C_ser, hc0]
    | succ n =>
        have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp [G_ser, C_ser]
        rw [coeff_mk, coeff_mk]
        dsimp [g]
        split_ifs with hpdvd
        · rw [coeff_mk, mul_div_cancel₀ _ hn_ne]
        · rw [sub_zero, mul_div_cancel₀ _ hn_ne]
  have hF_ode : X * derivative ℚ F = F * ((p : ℚ) • (C_ser - C_ser.subst (X ^ p))) := by
    have hder : derivative ℚ F = (derivative ℚ (exp ℚ)).subst ((p : ℚ) • G_ser) *
        derivative ℚ ((p : ℚ) • G_ser) := derivative_subst hhas
    rw [derivative_exp] at hder
    have hX : X * derivative ℚ F = F * (X * derivative ℚ ((p : ℚ) • G_ser)) := by
      rw [hder]; ring
    rw [hX, Derivation.map_smul, mul_smul_comm, hG_ode]
  have hEp_sub_ode : X * derivative ℚ (E.subst (X ^ p)) =
      E.subst (X ^ p) * ((p : ℚ) • C_ser.subst (X ^ p)) := by
    have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hhas_p : HasSubst (X ^ p : PowerSeries ℚ) := .X_pow hp_ne
    have hder : derivative ℚ (E.subst (X ^ p)) = (derivative ℚ E).subst (X ^ p) *
        derivative ℚ (X ^ p) := derivative_subst hhas_p
    rw [derivative_pow, derivative_X, mul_one] at hder
    have hX : X * derivative ℚ (E.subst (X ^ p)) =
        (p : ℚ) • ((X * derivative ℚ E).subst (X ^ p)) := by
      rw [hder]
      have hXp : X * ((p : PowerSeries ℚ) * X ^ (p - 1)) = (p : ℚ) • (X ^ p : PowerSeries ℚ) := by
        rw [← mul_assoc, mul_comm X (p : PowerSeries ℚ), mul_assoc, ← pow_succ',
          show (p - 1) + 1 = p by omega]
        simp [Algebra.smul_def]
      rw [mul_left_comm, hXp, mul_smul_comm]
      congr 1
      rw [subst_mul hhas_p, subst_X hhas_p, mul_comm]
    rw [hX, hODE, subst_mul hhas_p, mul_smul_comm]
  have hFE_eq : E ^ p = F * E.subst (X ^ p) := by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    refine ode_unique (H := (p : ℚ) • C_ser) ?_ ?_ ?_ ?_
    · rw [map_pow, hE0, one_pow, map_mul, hF0,
        constantCoeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
        Algebra.algebraMap_self, RingHom.id_apply, hE0, mul_one]
    · simp [C_ser, hc0]
    · rw [derivative_pow]
      have hEpow : E ^ (p - 1) * E = E ^ p := by
        rw [← pow_succ, show p - 1 + 1 = p by omega]
      calc X * ((p : PowerSeries ℚ) * E ^ (p - 1) * derivative ℚ E)
          = (p : ℚ) • (E ^ (p - 1) * (X * derivative ℚ E)) := by simp [Algebra.smul_def]; ring
        _ = (p : ℚ) • (E ^ (p - 1) * (E * C_ser)) := by rw [hODE]
        _ = (p : ℚ) • ((E ^ (p - 1) * E) * C_ser) := by ring
        _ = E ^ p * ((p : ℚ) • C_ser) := by rw [hEpow]; simp [Algebra.smul_def]; ring
    · simp only [Derivation.leibniz, smul_eq_mul, mul_add]
      rw [mul_left_comm X F, hEp_sub_ode, mul_left_comm X (E.subst (X ^ p)), hF_ode]
      simp only [Algebra.smul_def]
      ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          rw [coeff_zero_eq_constantCoeff, hE0]
          exact pInt_one p
      | succ n =>
          set m := n + 1
          have hm_pos : 0 < m := Nat.succ_pos n
          have hLHS := coeff_pow_eq_coeff_truncPS_add (p := p) hm_pos E hE0
          have hfrob := pDvd_coeff_truncPS_pow E m ih m
          have hLHS_cong : pDvd p 1 (coeff m (E ^ p) -
              (if p ∣ m then coeff (m / p) E ^ p else 0) - (p : ℚ) * coeff m E) := by
            have hsum_frob : coeff m (∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) =
                if p ∣ m then coeff (m / p) E ^ p else 0 := by
              rw [map_sum]
              simp_rw [coeff_C_mul_X_pow]
              split_ifs with hpm
              · obtain ⟨k, hk_eq⟩ := hpm
                have hk_lt : k < m := by
                  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
                  nlinarith
                have hk_div : m / p = k := by
                  rw [hk_eq, Nat.mul_div_cancel_left k (Fact.out : p.Prime).pos]
                rw [hk_div, sum_eq_single k]
                · simp [hk_eq]
                · intro j _ hjk
                  rw [if_neg]
                  intro heq
                  apply hjk
                  have := congr_arg (· / p) heq
                  simpa [hk_eq, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos] using this.symm
                · intro h; exact False.elim (h (mem_range.mpr hk_lt))
              · refine sum_eq_zero fun j _ => ?_
                rw [if_neg]
                intro heq
                exact hpm ⟨j, heq⟩
            rw [← hsum_frob]
            have heq : coeff m (E ^ p) -
                coeff m (∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) - (p : ℚ) * coeff m E =
                coeff m ((truncPS m E) ^ p -
                  ∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) := by
              rw [hLHS, map_sub]
              ring
            rw [heq]
            exact hfrob
          have hRHS_cong : pDvd p 1 (coeff m (F * E.subst (X ^ p)) -
              (if p ∣ m then coeff (m / p) E else 0)) := by
            rw [coeff_mul]
            have hmem0 : ((0, m) : ℕ × ℕ) ∈ antidiagonal m :=
              HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
            rw [← Finset.add_sum_erase _ _ hmem0]
            have h0 : coeff 0 F * coeff m (E.subst (X ^ p)) =
                if p ∣ m then coeff (m / p) E else 0 := by
              rw [coeff_zero_eq_constantCoeff, hF0, one_mul,
                coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
                Algebra.algebraMap_self, RingHom.id_apply]
            rw [h0, add_sub_cancel_left]
            refine pDvd_sum _ _ fun ij hij => ?_
            rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hij
            have hij1_pos : 1 ≤ ij.1 := by
              by_contra h01
              have hij1_eq : ij.1 = 0 := by omega
              have hij2_eq : ij.2 = m := by omega
              exact hij.1 (Prod.ext hij1_eq hij2_eq)
            have hFj : pDvd p 1 (coeff ij.1 F) := hF_dvd ij.1 hij1_pos
            have hEj : pInt p (coeff ij.2 (E.subst (X ^ p))) := by
              rw [coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
                Algebra.algebraMap_self, RingHom.id_apply]
              split_ifs with hpm
              · refine ih _ ?_
                have : ij.2 < m := by omega
                exact lt_of_le_of_lt (Nat.div_le_self _ _) this
              · exact pInt_zero p
            exact pDvd_mul_right hFj hEj
          have hFerm : pDvd p 1 ((if p ∣ m then coeff (m / p) E ^ p else 0) -
              (if p ∣ m then coeff (m / p) E else 0)) := by
            split_ifs with hpm
            · refine pInt_fermat (ih _ ?_)
              have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
              exact Nat.div_lt_self hm_pos hp2
            · simp only [sub_self]
              unfold pDvd
              simp [pInt_zero]
          have hpe : pDvd p 1 ((p : ℚ) * coeff m E) := by
            have heq : (p : ℚ) * coeff m E =
                (coeff m (F * E.subst (X ^ p)) - (if p ∣ m then coeff (m / p) E else 0)) -
                ((if p ∣ m then coeff (m / p) E ^ p else 0) -
                  (if p ∣ m then coeff (m / p) E else 0)) -
                (coeff m (E ^ p) - (if p ∣ m then coeff (m / p) E ^ p else 0) -
                  (p : ℚ) * coeff m E) := by
              rw [hFE_eq]
              ring
            rw [heq]
            exact pDvd_sub (pDvd_sub hRHS_cong hFerm) hLHS_cong
          exact pDvd_mul_cancel_prime hpe

/-! ### Integrality and Dwork congruence for `c(m, n) = (mn)! / (n!^m m!)` -/

private def cNat (m n : ℕ) : ℕ :=
  ∏ j ∈ range m, ((j + 1) * n - 1).choose (n - 1)

private lemma c_eq_cNat {m n : ℕ} (hn : 1 ≤ n) : c m n = (cNat m n : ℚ) := by
  induction m with
  | zero => simp [c, cNat]
  | succ m ih =>
      unfold c at ih ⊢
      have hstep : cNat (m + 1) n = cNat m n * ((m + 1) * n - 1).choose (n - 1) := by
        unfold cNat
        rw [prod_range_succ]
      rw [hstep, Nat.cast_mul, ← ih]
      have hsub : (m + 1) * n - 1 - (n - 1) = m * n := by
        rw [Nat.succ_mul]
        omega
      have hle : n - 1 ≤ (m + 1) * n - 1 := by
        rw [Nat.succ_mul]
        omega
      have hbinom := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hbinom
      have hfac_n : n.factorial = n * (n - 1).factorial := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, Nat.sub_add_cancel hn]
      have hfac_mn : ((m + 1) * n).factorial =
          (m + 1) * n * ((m + 1) * n - 1).factorial := by
        have hpos : 1 ≤ (m + 1) * n := Nat.mul_pos (Nat.succ_pos m) hn
        conv_lhs =>
          rw [show (m + 1) * n = ((m + 1) * n - 1) + 1 by omega, Nat.factorial_succ,
            Nat.sub_add_cancel hpos]
      have hcast_binom : (((((m + 1) * n - 1).choose (n - 1) : ℕ) : ℚ) *
          ((n - 1).factorial : ℚ) * ((m * n).factorial : ℚ)) =
          (((m + 1) * n - 1).factorial : ℚ) := by
        exact_mod_cast hbinom
      have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have hfn1_ne : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
      have hfm_ne : (m.factorial : ℚ) ≠ 0 := by positivity
      have hfnm_ne : ((n.factorial : ℚ) ^ m) ≠ 0 := by positivity
      have hfmn_ne : ((m * n).factorial : ℚ) ≠ 0 := by positivity
      rw [Nat.factorial_succ m, pow_succ, hfac_n, hfac_mn]
      push_cast
      have hch_eq : ((((m + 1) * n - 1).choose (n - 1) : ℕ) : ℚ) =
          (((m + 1) * n - 1).factorial : ℚ) /
            (((n - 1).factorial : ℚ) * ((m * n).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hfn1_ne hfmn_ne), ← hcast_binom]
        ring
      rw [hch_eq]
      field_simp [hm1_ne, hn_ne, hfn1_ne, hfm_ne, hfnm_ne, hfmn_ne]

private lemma prod_Ico_add_eq_factorial_mul_choose (x n : ℕ) :
    ∏ r ∈ Ico 1 (n + 1), (x + r) = n.factorial * (x + n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [prod_Ico_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]
      have hch : (x + n + 1) * (x + n).choose n = (n + 1) * (x + n + 1).choose (n + 1) := by
        refine Nat.mul_right_cancel (mul_pos (Nat.factorial_pos n) (Nat.factorial_pos x)) ?_
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ x + n)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ x + n + 1)
        rw [show x + n - n = x by omega] at h1
        rw [show x + n + 1 - (n + 1) = x by omega] at h2
        calc (x + n + 1) * (x + n).choose n * (n.factorial * x.factorial)
            = (x + n + 1) * ((x + n).choose n * n.factorial * x.factorial) := by ring
          _ = (x + n + 1) * (x + n).factorial := by rw [h1]
          _ = (x + n + 1).factorial := (Nat.factorial_succ (x + n)).symm
          _ = (x + n + 1).choose (n + 1) * (n + 1).factorial * x.factorial := h2.symm
          _ = (n + 1) * (x + n + 1).choose (n + 1) * (n.factorial * x.factorial) := by
              rw [Nat.factorial_succ n]; ring
      have h1 : x + n + 1 = x + (n + 1) := by omega
      calc n.factorial * (x + n).choose n * (x + (n + 1))
          = n.factorial * ((x + n + 1) * (x + n).choose n) := by rw [h1]; ring
        _ = n.factorial * ((n + 1) * (x + n + 1).choose (n + 1)) := by rw [hch]
        _ = (n + 1) * n.factorial * (x + (n + 1)).choose (n + 1) := by rw [h1]; ring

private lemma choose_dwork (p : ℕ) [Fact p.Prime] {A B : ℕ} (hB : 1 ≤ B) (hBA : B ≤ A) :
    ((p ^ (B.factorization p + 1) : ℕ) : ℤ) ∣
      (((A * p - 1).choose (B * p - 1) : ℕ) : ℤ) - (((A - 1).choose (B - 1) : ℕ) : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hBp_pos : 1 ≤ B * p := Nat.mul_pos hB hp_pos
  let D := A - B
  have hA_eq : A = D + B := (Nat.sub_add_cancel hBA).symm
  have hAm1 : A - 1 = D + (B - 1) := by omega
  have hAp_m1 : A * p - 1 = D * p + (B * p - 1) := by
    have : A * p = D * p + B * p := by rw [hA_eq, add_mul]
    omega
  let S := (Ico 1 (B * p)).filter (fun r => ¬ p ∣ r)
  let Qnum : ℕ := ∏ r ∈ S, (D * p + r)
  let Qden : ℕ := ∏ r ∈ S, r
  have hprod_den : ∏ r ∈ Ico 1 (B * p), r = (B * p - 1).factorial := by
    have h := prod_Ico_add_eq_factorial_mul_choose 0 (B * p - 1)
    simpa [show B * p - 1 + 1 = B * p by omega] using h
  have hprod_num : ∏ r ∈ Ico 1 (B * p), (D * p + r) =
      (B * p - 1).factorial * (A * p - 1).choose (B * p - 1) := by
    have h := prod_Ico_add_eq_factorial_mul_choose (D * p) (B * p - 1)
    rwa [show B * p - 1 + 1 = B * p by omega, ← hAp_m1] at h
  have hmul_den : (∏ r ∈ (Ico 1 (B * p)).filter (fun r => p ∣ r), r) =
      p ^ (B - 1) * (B - 1).factorial := by
    have hbij : (∏ j ∈ Ico 1 B, (p * j)) =
        ∏ r ∈ (Ico 1 (B * p)).filter (fun r => p ∣ r), r := by
      refine prod_bij (fun j _ => p * j) (fun j hj => ?_) (fun j₁ _ j₂ _ he => ?_)
        (fun r hr => ?_) (fun _ _ => rfl)
      · rw [mem_Ico] at hj
        rw [mem_filter, mem_Ico]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
        · exact Nat.mul_pos hp_pos hj.1
        · nlinarith
      · exact Nat.mul_left_cancel hp_pos he
      · rw [mem_filter, mem_Ico] at hr
        obtain ⟨⟨hr1, hr2⟩, j, rfl⟩ := hr
        refine ⟨j, mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hj0
          have : j = 0 := by omega
          subst this
          omega
        · nlinarith
    rw [← hbij, prod_mul_distrib, prod_const, Nat.card_Ico,
      show ∏ j ∈ Ico 1 B, j = (B - 1).factorial by
        have h := prod_Ico_add_eq_factorial_mul_choose 0 (B - 1)
        simpa [show B - 1 + 1 = B by omega] using h]
  have hmul_num : (∏ r ∈ (Ico 1 (B * p)).filter (fun r => p ∣ r), (D * p + r)) =
      p ^ (B - 1) * (B - 1).factorial * (A - 1).choose (B - 1) := by
    have hbij : (∏ j ∈ Ico 1 B, (p * (D + j))) =
        ∏ r ∈ (Ico 1 (B * p)).filter (fun r => p ∣ r), (D * p + r) := by
      refine prod_bij (fun j _ => p * j) (fun j hj => ?_) (fun j₁ _ j₂ _ he => ?_)
        (fun r hr => ?_) (fun j _ => by ring)
      · rw [mem_Ico] at hj
        rw [mem_filter, mem_Ico]
        exact ⟨⟨Nat.mul_pos hp_pos hj.1, by nlinarith⟩, dvd_mul_right p j⟩
      · exact Nat.mul_left_cancel hp_pos he
      · rw [mem_filter, mem_Ico] at hr
        obtain ⟨⟨hr1, hr2⟩, j, rfl⟩ := hr
        refine ⟨j, mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun hj0 => by simp [hj0] at hr1),
          by nlinarith⟩, rfl⟩
    rw [← hbij, prod_mul_distrib, prod_const, Nat.card_Ico,
      show ∏ j ∈ Ico 1 B, (D + j) = (B - 1).factorial * (A - 1).choose (B - 1) by
        have h := prod_Ico_add_eq_factorial_mul_choose D (B - 1)
        rwa [show B - 1 + 1 = B by omega, ← hAm1] at h,
      mul_assoc]
  have hsplit_den : (∏ r ∈ (Ico 1 (B * p)).filter (fun r => p ∣ r), r) * Qden =
      (B * p - 1).factorial := by
    rw [← hprod_den]
    exact prod_filter_mul_prod_filter_not (Ico 1 (B * p)) (fun r => p ∣ r) _
  have hsplit_num : (∏ r ∈ (Ico 1 (B * p)).filter (fun r => p ∣ r), (D * p + r)) * Qnum =
      (B * p - 1).factorial * (A * p - 1).choose (B * p - 1) := by
    rw [← hprod_num]
    exact prod_filter_mul_prod_filter_not (Ico 1 (B * p)) (fun r => p ∣ r) _
  have hnat_eq : (A - 1).choose (B - 1) * Qnum = (A * p - 1).choose (B * p - 1) * Qden := by
    have h1 : (p ^ (B - 1) * (B - 1).factorial) * ((A - 1).choose (B - 1) * Qnum) =
        (p ^ (B - 1) * (B - 1).factorial) * ((A * p - 1).choose (B * p - 1) * Qden) := by
      calc (p ^ (B - 1) * (B - 1).factorial) * ((A - 1).choose (B - 1) * Qnum)
          = (p ^ (B - 1) * (B - 1).factorial * (A - 1).choose (B - 1)) * Qnum := by ring
        _ = (B * p - 1).factorial * (A * p - 1).choose (B * p - 1) := by
            rw [← hmul_num, hsplit_num]
        _ = (A * p - 1).choose (B * p - 1) *
            ((p ^ (B - 1) * (B - 1).factorial) * Qden) := by
            rw [← hmul_den, hsplit_den]; ring
        _ = (p ^ (B - 1) * (B - 1).factorial) * ((A * p - 1).choose (B * p - 1) * Qden) := by ring
    exact Nat.mul_left_cancel (mul_pos (pow_pos hp_pos _) (Nat.factorial_pos _)) h1
  let v := B.factorization p
  let M := p ^ (v + 1)
  have hM_pos : 0 < M := pow_pos hp_pos _
  have hM_dvd : M ∣ B * p := by
    have hv : p ^ v ∣ B := Nat.ordProj_dvd B p
    rw [show M = p ^ v * p by dsimp [M]; rw [pow_succ]]
    exact mul_dvd_mul_right hv p
  obtain ⟨u, hu⟩ := hM_dvd
  have hS_eq : S = (range (M * u)).filter (fun r => ¬ p ∣ r) := by
    ext r
    simp only [S, mem_filter, mem_Ico, mem_range, ← hu]
    constructor
    · rintro ⟨⟨_, hr2⟩, hnd⟩
      exact ⟨hr2, hnd⟩
    · rintro ⟨hr2, hnd⟩
      have hr0 : r ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
      exact ⟨⟨Nat.pos_of_ne_zero hr0, hr2⟩, hnd⟩
  let SM := (range M).filter (fun i => ¬ p ∣ i)
  have hp_dvd_M : p ∣ M := dvd_pow_self p (Nat.succ_ne_zero v)
  have hQ_cast : ∀ offset : ℕ,
      ((∏ r ∈ S, (offset + r) : ℕ) : ZMod M) =
        (∏ i ∈ SM, ((offset + i : ℕ) : ZMod M)) ^ u := by
    intro offset
    rw [hS_eq, Nat.cast_prod]
    have hprod_bij :
        (∏ qi ∈ range u ×ˢ SM, ((offset + qi.2 : ℕ) : ZMod M)) =
          ∏ r ∈ (range (M * u)).filter (fun r => ¬ p ∣ r), ((offset + r : ℕ) : ZMod M) := by
      refine prod_bij (fun qi _ => qi.1 * M + qi.2) (fun qi hqi => ?_)
        (fun q₁ hq₁ q₂ hq₂ he => ?_) (fun r hr => ?_) (fun qi _ => ?_)
      · rw [mem_product, mem_range, mem_filter, mem_range] at hqi
        rw [mem_filter, mem_range]
        refine ⟨?_, ?_⟩
        · have : qi.1 * M + M ≤ u * M := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right M hqi.1
          nlinarith
        · intro hd
          exact hqi.2.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_M qi.1)).mp hd)
      · rw [mem_product, mem_filter, mem_range] at hq₁ hq₂
        have hq : q₁.1 * M + q₁.2 = q₂.1 * M + q₂.2 := he
        have h1 : (q₁.1 * M + q₁.2) % M = q₁.2 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (mem_range.mp hq₁.2.1)]
        have h2 : (q₂.1 * M + q₂.2) % M = q₂.2 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (mem_range.mp hq₂.2.1)]
        have he2 : q₁.2 = q₂.2 := by rw [← h1, ← h2, hq]
        have he1 : q₁.1 = q₂.1 := Nat.mul_right_cancel hM_pos (by omega)
        exact Prod.ext he1 he2
      · rw [mem_filter, mem_range] at hr
        refine ⟨(r / M, r % M), mem_product.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul hr.1),
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hM_pos), fun hd => ?_⟩⟩, ?_⟩
        · have hd_mod : p ∣ r % M := hd
          have : r = r / M * M + r % M := (Nat.div_add_mod' r M).symm
          rw [this] at hr
          exact hr.2 (dvd_add (dvd_mul_of_dvd_right hp_dvd_M _) hd_mod)
        · exact Nat.div_add_mod' r M
      · push_cast
        have hMz : (M : ZMod M) = 0 := ZMod.natCast_self M
        rw [hMz, mul_zero, zero_add]
    rw [← hprod_bij, prod_product]
    simp only [prod_const, card_range]
  have hshift : ∏ i ∈ SM, ((D * p + i : ℕ) : ZMod M) = ∏ i ∈ SM, (i : ZMod M) := by
    refine prod_bij (fun i _ => (D * p + i) % M) (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ he => ?_) (fun j hj => ?_) (fun i _ => ?_)
    · rw [mem_filter, mem_range] at hi ⊢
      refine ⟨Nat.mod_lt _ hM_pos, fun hd => ?_⟩
      have hdvd_sum : p ∣ (D * p + i) := by
        rw [← Nat.div_add_mod (D * p + i) M]
        exact dvd_add (dvd_mul_of_dvd_left hp_dvd_M _) hd
      exact hi.2 ((Nat.dvd_add_right (dvd_mul_left p D)).mp hdvd_sum)
    · rw [mem_filter, mem_range] at hi₁ hi₂
      have hzeq : (((D * p + i₁) % M : ℕ) : ZMod M) = (((D * p + i₂) % M : ℕ) : ZMod M) := by
        rw [he]
      rw [ZMod.natCast_mod, ZMod.natCast_mod] at hzeq
      push_cast at hzeq
      have hiz : (i₁ : ZMod M) = (i₂ : ZMod M) := add_left_cancel hzeq
      have h1 := congr_arg ZMod.val hiz
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi₁.1,
        Nat.mod_eq_of_lt hi₂.1] at h1
    · rw [mem_filter, mem_range] at hj
      let i := ((M - (D * p) % M) + j) % M
      refine ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM_pos), fun hd => ?_⟩, ?_⟩
      · have hd_sum : p ∣ (M - (D * p) % M) + j := by
          rw [← Nat.div_add_mod ((M - (D * p) % M) + j) M]
          exact dvd_add (dvd_mul_of_dvd_left hp_dvd_M _) hd
        have hp_mod : p ∣ (D * p) % M := by
          have : D * p = (D * p) / M * M + (D * p) % M := (Nat.div_add_mod' (D * p) M).symm
          have h1 : p ∣ D * p := dvd_mul_left p D
          rw [this] at h1
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_M _)).mp h1
        have hp_sub : p ∣ M - (D * p) % M := Nat.dvd_sub hp_dvd_M hp_mod
        exact hj.2 ((Nat.dvd_add_right hp_sub).mp hd_sum)
      · have hmod_lt : (D * p) % M < M := Nat.mod_lt _ hM_pos
        have hzeq : ((D * p + i : ℕ) : ZMod M) = (j : ZMod M) := by
          dsimp [i]
          rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hmod_lt.le,
            ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
          ring
        have h1 := congr_arg ZMod.val hzeq
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj.1] at h1
    · rw [ZMod.natCast_mod]
  have hQ_mod : (Qnum : ZMod M) = (Qden : ZMod M) := by
    have h1 := hQ_cast (D * p)
    have h2 := hQ_cast 0
    simp only [zero_add] at h2
    dsimp [Qnum, Qden]
    rw [h1, h2, hshift]
  have hQ_dvd : ((M : ℕ) : ℤ) ∣ (Qnum : ℤ) - (Qden : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hQ_mod, sub_self]
  have hQden_cop : Qden.Coprime M := by
    refine Nat.Coprime.prod_left fun r hr => ?_
    rw [mem_filter] at hr
    have hcop_p : r.Coprime p := (hp.coprime_iff_not_dvd.mpr hr.2).symm
    exact hcop_p.pow_right (v + 1)
  have hzeq : (((A * p - 1).choose (B * p - 1) : ℤ) - ((A - 1).choose (B - 1) : ℤ)) *
      (Qden : ℤ) = ((A - 1).choose (B - 1) : ℤ) * ((Qnum : ℤ) - (Qden : ℤ)) := by
    have hcast : (((A - 1).choose (B - 1) : ℕ) : ℤ) * (Qnum : ℤ) =
        (((A * p - 1).choose (B * p - 1) : ℕ) : ℤ) * (Qden : ℤ) := by
      exact_mod_cast hnat_eq
    linarith
  have hdvd_mul : ((M : ℕ) : ℤ) ∣
      (((A * p - 1).choose (B * p - 1) : ℤ) - ((A - 1).choose (B - 1) : ℤ)) * (Qden : ℤ) := by
    rw [hzeq]
    exact dvd_mul_of_dvd_right hQ_dvd _
  exact (Nat.isCoprime_iff_coprime.mpr hQden_cop.symm).dvd_of_dvd_mul_right hdvd_mul

private lemma c_dwork (p : ℕ) [Fact p.Prime] (m k : ℕ) (_hm : 1 ≤ m) (hk : 1 ≤ k) :
    pDvd p (k.factorization p + 1) (c m (p * k) - c m k) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpk : 1 ≤ p * k := Nat.mul_pos hp_pos hk
  rw [c_eq_cNat hpk, c_eq_cNat hk]
  have hdvd_int : ((p ^ (k.factorization p + 1) : ℕ) : ℤ) ∣
      ((cNat m (p * k) : ℤ) - (cNat m k : ℤ)) := by
    let M := p ^ (k.factorization p + 1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    unfold cNat
    rw [Nat.cast_prod, Nat.cast_prod]
    refine prod_congr rfl fun j _ => ?_
    have hj_pos : 1 ≤ j + 1 := Nat.succ_pos j
    have hBA : k ≤ (j + 1) * k := Nat.le_mul_of_pos_left k hj_pos
    have hcon := choose_dwork p (A := (j + 1) * k) (B := k) hk hBA
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hcon
    push_cast at hcon
    rw [sub_eq_zero] at hcon
    rwa [show (j + 1) * (p * k) = ((j + 1) * k) * p by ring, mul_comm p k]
  have hq := pDvd_int_of_dvd (p := p) (e := k.factorization p + 1) hdvd_int
  push_cast at hq
  exact hq

theorem solution_main : ∀ m : ℕ, 1 ≤ m → ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else c m n) →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n E = z := by
  intro m hm E hE0 hODE n
  refine ⟨(PowerSeries.coeff n E).num, (Rat.coe_int_num_of_den_eq_one ?_).symm⟩
  by_contra hden
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  have : Fact p.Prime := ⟨hp⟩
  let cfun : ℕ → ℚ := fun k => if k = 0 then 0 else c m k
  have hc0 : cfun 0 = 0 := if_pos rfl
  have hc_int : ∀ k, pInt p (cfun k) := by
    intro k
    dsimp [cfun]
    split_ifs with hk0
    · exact pInt_zero p
    · rw [c_eq_cNat (Nat.pos_of_ne_zero hk0)]
      exact pInt_nat p _
  have hc_dwork : ∀ k, 1 ≤ k → pDvd p (k.factorization p + 1) (cfun (p * k) - cfun k) := by
    intro k hk
    have hpk0 : p * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp.pos hk)
    have hk0 : k ≠ 0 := by omega
    dsimp [cfun]
    rw [if_neg hpk0, if_neg hk0]
    exact c_dwork p m k hm hk
  have hp_int := dwork_lemma hc0 hc_int hc_dwork hE0 hODE n
  rw [pInt, Rat.padicValuation_le_one_iff] at hp_int
  exact hp_int hdvd

end OeisA229451Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a229451.main :=
  OeisA229451Proof.solution_main
