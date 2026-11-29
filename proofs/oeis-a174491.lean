import OMAStatements.S_oeis_a174491
import Mathlib

namespace OMA_oeis_a174491_Proof

open OMA.S_oeis_a174491 Finset PowerSeries

-- Part 1: p-adic integrality and Dieudonné-Dwork lemma for odd primes.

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
      have hq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by simp [Rat.divInt_eq_div]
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
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hn), map_add, map_sum]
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
          = (p : PowerSeries ℚ) * E ^ (p - 1) * (X * derivative ℚ E) := by ring
        _ = (p : PowerSeries ℚ) * E ^ (p - 1) * (E * C_ser) := by rw [hODE]
        _ = (p : PowerSeries ℚ) * (E ^ (p - 1) * E) * C_ser := by ring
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

-- Part 2: Application to `expSeries` and exact 2-adic valuation.

private noncomputable def c_seq (m : ℕ) : ℚ :=
  if m = 0 then 0 else 1 / ((2 : ℚ) ^ (m ^ 2))

private lemma logSeries_const : constantCoeff logSeries = 0 := by
  simp [logSeries]

private lemma expSeries_const : constantCoeff expSeries = 1 := by
  have hhas : HasSubst logSeries := HasSubst.of_constantCoeff_zero logSeries_const
  rw [expSeries, ← coeff_zero_eq_constantCoeff, coeff_subst' hhas, finsum_eq_single _ 0]
  · simp
  · intro k hk
    have hpow0 : constantCoeff (logSeries ^ k) = 0 := by
      rw [map_pow, logSeries_const, zero_pow hk]
    rw [coeff_zero_eq_constantCoeff, hpow0, smul_zero]

private lemma expSeries_ode :
    X * derivative ℚ expSeries = expSeries * PowerSeries.mk c_seq := by
  have hhas : HasSubst logSeries := HasSubst.of_constantCoeff_zero logSeries_const
  have hder : derivative ℚ expSeries =
      (derivative ℚ (exp ℚ)).subst logSeries * derivative ℚ logSeries := by
    rw [expSeries]
    exact derivative_subst hhas
  rw [derivative_exp] at hder
  have hlog : X * derivative ℚ logSeries = PowerSeries.mk c_seq := by
    ext m
    rw [coeff_X_mul_derivative, coeff_mk]
    cases m with
    | zero => simp [c_seq]
    | succ m =>
        have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp [logSeries, c_seq]
        rw [coeff_mk]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        field_simp
  rw [← hlog]
  calc X * derivative ℚ expSeries
      = X * ((exp ℚ).subst logSeries * derivative ℚ logSeries) := by rw [hder]
    _ = expSeries * (X * derivative ℚ logSeries) := by rw [expSeries]; ring

private lemma den_is_pow_two (n : ℕ) : ∃ d : ℕ, (coeff n expSeries).den = 2 ^ d := by
  suffices h : ∀ p : ℕ, p.Prime → p ∣ (coeff n expSeries).den → p = 2 by
    set den := (coeff n expSeries).den
    have hden_pos : 0 < den := (coeff n expSeries).den_pos
    refine ⟨den.factorization 2, ?_⟩
    apply Nat.eq_of_factorization_eq hden_pos.ne' (by positivity)
    intro p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        simp [Nat.factorization_pow, Nat.prime_two.factorization_self]
      · have hndvd : ¬ p ∣ den := fun hd => hp2 (h p hp hd)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.factorization_pow, Finsupp.smul_apply]
        exact (mul_eq_zero.mpr (Or.inr (Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))))).symm
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  intro p hp hdvd
  by_contra hp2
  have : Fact p.Prime := ⟨hp⟩
  have hcop2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun h2 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))).symm
  have hc_int : ∀ m, pInt p (c_seq m) := by
    intro m
    dsimp [c_seq]
    split_ifs
    · exact pInt_zero p
    · simpa using pInt_coprime_div 1 (hcop2.pow_left (m ^ 2))
  have hc_dwork : ∀ k, 1 ≤ k → pDvd p (k.factorization p + 1) (c_seq (p * k) - c_seq k) := by
    intro k hk
    have hpk_ne : p * k ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
    have hk_ne : k ≠ 0 := by omega
    dsimp [c_seq]
    simp only [hpk_ne, ↓reduceIte, hk_ne]
    set a := k.factorization p
    have hpow_le : k ^ 2 ≤ (p * k) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left k hp.pos) 2
    have hdiff_eq : 1 / ((2 : ℚ) ^ ((p * k) ^ 2)) - 1 / ((2 : ℚ) ^ (k ^ 2)) =
        -((2 ^ ((p ^ 2 - 1) * k ^ 2) - 1 : ℕ) : ℚ) / ((2 ^ ((p * k) ^ 2) : ℕ) : ℚ) := by
      have h1 : 1 ≤ 2 ^ ((p ^ 2 - 1) * k ^ 2) := Nat.one_le_pow _ _ (by decide)
      have hmul_pow : (p ^ 2 - 1) * k ^ 2 + k ^ 2 = (p * k) ^ 2 := by
        have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
        zify [hp1]
        ring
      push_cast [Nat.cast_sub h1]
      rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
      have h2eq : (2 : ℚ) ^ ((p ^ 2 - 1) * k ^ 2) * (2 : ℚ) ^ (k ^ 2) = (2 : ℚ) ^ ((p * k) ^ 2) := by
        rw [← pow_add, hmul_pow]
      push_cast [Nat.cast_sub h1]
      rw [← h2eq]
      field_simp
      ring
    rw [hdiff_eq]
    have hdvd_tot : Nat.totient (p ^ (a + 1)) ∣ (p ^ 2 - 1) * k ^ 2 := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos a), Nat.succ_sub_one]
      have hd1 : p - 1 ∣ p ^ 2 - 1 := by
        refine ⟨p + 1, ?_⟩
        have hp1 : 1 ≤ p := hp.one_lt.le
        zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
        ring
      have hd2 : p ^ a ∣ k ^ 2 := by
        have hord : p ^ a ∣ k := Nat.ordProj_dvd k p
        exact dvd_trans hord (dvd_pow_self k (by decide))
      rw [mul_comm (p ^ a)]
      exact mul_dvd_mul hd1 hd2
    have hmod : 2 ^ ((p ^ 2 - 1) * k ^ 2) ≡ 1 [MOD p ^ (a + 1)] := by
      have hcop_tot : Nat.Coprime 2 (p ^ (a + 1)) := hcop2.pow_right (a + 1)
      have hphi := Nat.ModEq.pow_totient hcop_tot
      obtain ⟨q, hq⟩ := hdvd_tot
      rw [hq, pow_mul]
      simpa using hphi.pow q
    have hdvd_nat : p ^ (a + 1) ∣ 2 ^ ((p ^ 2 - 1) * k ^ 2) - 1 := by
      have h1 : 1 ≤ 2 ^ ((p ^ 2 - 1) * k ^ 2) := Nat.one_le_pow _ _ (by decide)
      have h1lt : 1 < p ^ (a + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt] at hmod
      have hadd : (2 ^ ((p ^ 2 - 1) * k ^ 2) - 1) + 1 = 2 ^ ((p ^ 2 - 1) * k ^ 2) :=
        Nat.sub_add_cancel h1
      rw [← hadd, Nat.add_mod, Nat.mod_eq_of_lt h1lt] at hmod
      have hr_lt : (2 ^ ((p ^ 2 - 1) * k ^ 2) - 1) % p ^ (a + 1) < p ^ (a + 1) :=
        Nat.mod_lt _ (by positivity)
      set r := (2 ^ ((p ^ 2 - 1) * k ^ 2) - 1) % p ^ (a + 1)
      have hr0 : r = 0 := by
        by_cases hr_top : r + 1 = p ^ (a + 1)
        · rw [hr_top, Nat.mod_self] at hmod
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
      exact Nat.dvd_of_mod_eq_zero hr0
    have hpint_num : pDvd p (a + 1) (-((2 ^ ((p ^ 2 - 1) * k ^ 2) - 1 : ℕ) : ℚ)) := by
      have h1 := pDvd_int_of_dvd (p := p) (e := a + 1) (Int.natCast_dvd_natCast.mpr hdvd_nat)
      unfold pDvd at h1 ⊢
      rw [neg_div]
      simpa [pInt] using h1
    unfold pDvd at hpint_num ⊢
    rw [div_right_comm]
    exact pInt_div_of_coprime hpint_num (hcop2.pow_left ((p * k) ^ 2))
  have hpint := dwork_lemma (c := c_seq) rfl hc_int hc_dwork expSeries_const expSeries_ode n
  rw [pInt, Rat.padicValuation_le_one_iff] at hpint
  exact hpint hdvd

private lemma padicValNat_two_lt (k : ℕ) (hk : 1 ≤ k) : padicValNat 2 k < k := by
  have hpow : 2 ^ padicValNat 2 k ≤ k := by
    have : 2 ^ padicValNat 2 k ∣ k := pow_padicValNat_dvd
    exact Nat.le_of_dvd hk this
  have hlt : padicValNat 2 k < 2 ^ padicValNat 2 k := Nat.lt_pow_self (by decide)
  omega

private lemma coeff_two_adic_form : ∀ n : ℕ, 1 ≤ n →
    ∃ a : ℤ, ∃ b : ℕ, a % 2 ≠ 0 ∧ b % 2 = 1 ∧
      coeff n expSeries = (a : ℚ) / ((b : ℚ) * (2 : ℚ) ^ (n ^ 2 + padicValNat 2 n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      have hode := congrArg (coeff n) expSeries_ode
      rw [coeff_X_mul_derivative, coeff_mul] at hode
      have hanti : ∑ ij ∈ antidiagonal n, coeff ij.1 expSeries * coeff ij.2 (PowerSeries.mk c_seq) =
          1 / ((2 : ℚ) ^ (n ^ 2)) +
          ∑ m ∈ Ico 1 n, (1 / ((2 : ℚ) ^ (m ^ 2))) * coeff (n - m) expSeries := by
        have hrange : ∑ ij ∈ antidiagonal n, coeff ij.1 expSeries * coeff ij.2 (PowerSeries.mk c_seq) =
            ∑ m ∈ range (n + 1), coeff (n - m) expSeries * c_seq m := by
          refine Finset.sum_nbij (fun ij => ij.2) ?_ ?_ ?_ ?_
          · intro ij hij
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            rw [mem_range]
            omega
          · intro ij1 hij1 ij2 hij2 heq
            rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal] at hij1 hij2
            dsimp only at heq
            exact Prod.ext (by omega) heq
          · intro m hm
            rw [Finset.mem_coe, mem_range] at hm
            exact ⟨(n - m, m), Finset.mem_coe.mpr (HasAntidiagonal.mem_antidiagonal.mpr (by omega)), rfl⟩
          · intro ij hij
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            rw [coeff_mk, show n - ij.2 = ij.1 by omega]
        rw [hrange, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
        have hm0 : coeff (n - 0) expSeries * c_seq 0 = 0 := by simp [c_seq]
        rw [hm0, zero_add, sum_Ico_succ_top hn]
        have hmn : coeff (n - n) expSeries * c_seq n = 1 / ((2 : ℚ) ^ (n ^ 2)) := by
          rw [Nat.sub_self, coeff_zero_eq_constantCoeff, expSeries_const, one_mul]
          simp [c_seq, show n ≠ 0 by omega]
        rw [hmn, add_comm]
        congr 1
        refine sum_congr rfl fun m hm => ?_
        rw [mem_Ico] at hm
        have hm_ne : m ≠ 0 := by omega
        simp [c_seq, hm_ne, mul_comm]
      have hsum_rec : (n : ℚ) * coeff n expSeries =
          1 / ((2 : ℚ) ^ (n ^ 2)) +
          ∑ m ∈ Ico 1 n, (1 / ((2 : ℚ) ^ (m ^ 2))) * coeff (n - m) expSeries := by
        rw [hode, hanti]
      have hmul2 : (n : ℚ) * coeff n expSeries * (2 : ℚ) ^ (n ^ 2) =
          1 + ∑ m ∈ Ico 1 n, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries := by
        rw [hsum_rec, add_mul]
        congr 1
        · field_simp
        · rw [sum_mul]
          refine sum_congr rfl fun m hm => ?_
          rw [mem_Ico] at hm
          have hm2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm.2.le 2
          have hpow : (2 : ℚ) ^ (n ^ 2) = (2 : ℚ) ^ (m ^ 2) * (2 : ℚ) ^ (n ^ 2 - m ^ 2) := by
            rw [← pow_add, Nat.add_sub_cancel' hm2]
          rw [hpow]
          field_simp
      have hsum_even : ∀ S : Finset ℕ, (∀ m ∈ S, m ∈ Ico 1 n) →
          ∃ E : ℤ, ∃ B : ℕ, E % 2 = 0 ∧ B % 2 = 1 ∧
            ∑ m ∈ S, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries = (E : ℚ) / (B : ℚ) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact ⟨0, 1, rfl, rfl, by simp⟩
        | @insert m S hmS ihS =>
            have hm_ico : m ∈ Ico 1 n := hS m (mem_insert_self m S)
            rw [mem_Ico] at hm_ico
            obtain ⟨E_S, B_S, hES, hBS, hsumS⟩ := ihS (fun k hk => hS k (mem_insert_of_mem hk))
            obtain ⟨a_m, b_m, ham, hbm, hcoeff_m⟩ := ih (n - m) (by omega) (by omega)
            have hv_lt : padicValNat 2 (n - m) < n - m := padicValNat_two_lt (n - m) (by omega)
            have hdiff_ge : (n - m) ^ 2 + padicValNat 2 (n - m) + 1 ≤ n ^ 2 - m ^ 2 := by
              have h1 : (n - m) ^ 2 + m ^ 2 ≤ n ^ 2 := by
                have h2 : n = (n - m) + m := by omega
                nlinarith
              have h2 : 2 * m * (n - m) = n ^ 2 - m ^ 2 - (n - m) ^ 2 := by
                zify [show m ≤ n by omega, show m ^ 2 ≤ n ^ 2 by nlinarith,
                  show (n - m) ^ 2 ≤ n ^ 2 - m ^ 2 by omega]
                ring
              have h3 : 2 * (n - m) ≤ 2 * m * (n - m) := by nlinarith [hm_ico.1]
              omega
            set d := n ^ 2 - m ^ 2 - ((n - m) ^ 2 + padicValNat 2 (n - m))
            have hd1 : 1 ≤ d := by omega
            have hterm_m : (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries =
                ((a_m * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℚ) / (b_m : ℚ) := by
              rw [hcoeff_m]
              have hpow : (2 : ℚ) ^ (n ^ 2 - m ^ 2) =
                  (2 : ℚ) ^ ((n - m) ^ 2 + padicValNat 2 (n - m)) * (2 : ℚ) ^ d := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              rw [hpow]
              push_cast
              have hbm_ne : (b_m : ℚ) ≠ 0 := by exact_mod_cast (by omega : b_m ≠ 0)
              field_simp
            have heven_m : (a_m * ((2 ^ d : ℕ) : ℤ)) % 2 = 0 := by
              have h2d : ((2 ^ d : ℕ) : ℤ) = 2 * ((2 ^ (d - 1) : ℕ) : ℤ) := by
                have : 2 ^ d = 2 * 2 ^ (d - 1) := by
                  rw [← pow_succ', show d - 1 + 1 = d by omega]
                exact_mod_cast this
              exact Int.dvd_iff_emod_eq_zero.mp ⟨a_m * ((2 ^ (d - 1) : ℕ) : ℤ), by rw [h2d]; ring⟩
            refine ⟨a_m * ((2 ^ d : ℕ) : ℤ) * (B_S : ℤ) + E_S * (b_m : ℤ), b_m * B_S, ?_, ?_, ?_⟩
            · rw [Int.add_emod, Int.mul_emod (a_m * ((2 ^ d : ℕ) : ℤ)) (B_S : ℤ), heven_m,
                Int.mul_emod E_S (b_m : ℤ), hES]; simp
            · rw [Nat.mul_mod, hbm, hBS]
            · rw [Finset.sum_insert hmS, hterm_m, hsumS]
              have hbm_ne : (b_m : ℚ) ≠ 0 := by exact_mod_cast (by omega : b_m ≠ 0)
              have hBS_ne : (B_S : ℚ) ≠ 0 := by exact_mod_cast (by omega : B_S ≠ 0)
              push_cast
              rw [div_add_div _ _ hbm_ne hBS_ne]
              ring
      obtain ⟨E, B, hE_even, hB_odd, hsum_eq⟩ := hsum_even (Ico 1 n) (fun _ h => h)
      rw [hsum_eq] at hmul2
      set v := padicValNat 2 n
      set n' := n / 2 ^ v
      have hfac_eq : n.factorization 2 = v := Nat.factorization_def n Nat.prime_two
      have hord_eq : 2 ^ v * n' = n := by
        rw [← hfac_eq]
        exact Nat.ordProj_mul_ordCompl_eq_self n 2
      have hn'_cop : n'.Coprime 2 := by
        dsimp only [n']
        rw [← hfac_eq]
        exact (Nat.coprime_ordCompl Nat.prime_two (by omega : n ≠ 0)).symm
      have hn'_odd : n' % 2 = 1 := by
        have hndvd : ¬ 2 ∣ n' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hn'_cop.symm
        omega
      have hB_ne : (B : ℚ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h2n_ne : (2 : ℚ) ^ (n ^ 2) ≠ 0 := by positivity
      refine ⟨(B : ℤ) + E, n' * B, by omega, by rw [Nat.mul_mod, hn'_odd, hB_odd], ?_⟩
      have h1EB : 1 + (E : ℚ) / (B : ℚ) = (((B : ℤ) + E : ℤ) : ℚ) / (B : ℚ) := by
        push_cast
        rw [one_add_div hB_ne]
      rw [h1EB] at hmul2
      have hn_cast : (n : ℚ) = (n' : ℚ) * (2 : ℚ) ^ v := by
        exact_mod_cast (by rw [mul_comm]; exact hord_eq.symm)
      push_cast
      rw [pow_add]
      calc coeff n expSeries
          = ((n : ℚ) * coeff n expSeries * (2 : ℚ) ^ (n ^ 2)) / ((n : ℚ) * (2 : ℚ) ^ (n ^ 2)) := by
            field_simp
        _ = ((((B : ℤ) + E : ℤ) : ℚ) / (B : ℚ)) / ((n : ℚ) * (2 : ℚ) ^ (n ^ 2)) := by rw [hmul2]
        _ = (((B : ℤ) + E : ℤ) : ℚ) / ((B : ℚ) * (n' : ℚ) * (2 : ℚ) ^ v * (2 : ℚ) ^ (n ^ 2)) := by
            rw [hn_cast]; ring
        _ = ((B : ℚ) + (E : ℚ)) / ((n' : ℚ) * (B : ℚ) * ((2 : ℚ) ^ (n ^ 2) * (2 : ℚ) ^ v)) := by
            push_cast; ring

end OMA_oeis_a174491_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a174491.main := by
  intro n hn
  obtain ⟨d, hd⟩ := OMA_oeis_a174491_Proof.den_is_pow_two n
  obtain ⟨a, b, ha, hb, hform⟩ := OMA_oeis_a174491_Proof.coeff_two_adic_form n hn
  set x := PowerSeries.coeff n OMA.S_oeis_a174491.expSeries
  set E := n ^ 2 + padicValNat 2 n
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  rw [hx_eq, hd] at hform
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hcross : (x.num : ℚ) * ((b : ℚ) * (2 : ℚ) ^ E) = (a : ℚ) * (2 : ℚ) ^ d := by
    push_cast at hform
    exact (div_eq_div_iff (by positivity) (by positivity)).mp hform
  have hcross_z : x.num * ((b : ℤ) * (2 ^ E : ℕ)) = a * (2 ^ d : ℕ) := by
    exact_mod_cast hcross
  have hcross_nat : x.num.natAbs * (b * 2 ^ E) = a.natAbs * 2 ^ d := by
    have h := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using h
  have ha_odd : a.natAbs % 2 = 1 := by omega
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, pow_zero, mul_one] at hcross_nat
    have hE1 : 1 ≤ E := by
      dsimp [E]
      have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
      omega
    have h2E : 2 ^ E = 2 * 2 ^ (E - 1) := by
      rw [← pow_succ', show E - 1 + 1 = E by omega]
    have h2div : 2 ∣ a.natAbs :=
      ⟨x.num.natAbs * b * 2 ^ (E - 1), by rw [← hcross_nat, h2E]; ring⟩
    omega
  have hnum_odd : x.num.natAbs % 2 = 1 := by
    have hcop : Nat.Coprime x.num.natAbs (2 ^ d) := by
      rw [← hd]
      exact x.reduced
    have hndvd : ¬ 2 ∣ x.num.natAbs := by
      intro h2
      have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      have := Nat.dvd_gcd h2 h2d
      rw [hcop.gcd_eq_one] at this
      omega
    omega
  have hde : d = E := by
    have h1 : (x.num.natAbs * b) * 2 ^ E = a.natAbs * 2 ^ d := by
      simpa [mul_assoc] using hcross_nat
    have hodd_l : (x.num.natAbs * b) % 2 = 1 := by rw [Nat.mul_mod, hnum_odd, hb]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : 2 ^ E = 2 ^ d * 2 ^ (E - d) := by
        rw [← pow_add, show d + (E - d) = E by dsimp [E] at hlt ⊢; omega]
      have h1' : (x.num.natAbs * b * 2 ^ (E - d)) * 2 ^ d = a.natAbs * 2 ^ d := by
        rw [← h1, hpow]; ring
      have hcancel := Nat.mul_right_cancel (by positivity : 0 < 2 ^ d) h1'
      have h2d : 2 ^ (E - d) = 2 * 2 ^ (E - d - 1) := by
        rw [← pow_succ', show E - d - 1 + 1 = E - d by dsimp [E] at hlt ⊢; omega]
      have h2div : 2 ∣ a.natAbs :=
        ⟨x.num.natAbs * b * 2 ^ (E - d - 1), by rw [← hcancel, h2d]; ring⟩
      omega
    · have hpow : 2 ^ d = 2 ^ E * 2 ^ (d - E) := by
        rw [← pow_add, show E + (d - E) = d by dsimp [E] at hlt ⊢; omega]
      have h1' : (x.num.natAbs * b) * 2 ^ E = (a.natAbs * 2 ^ (d - E)) * 2 ^ E := by
        rw [h1, hpow]; ring
      have hcancel := Nat.mul_right_cancel (by positivity : 0 < 2 ^ E) h1'
      have h2d : 2 ^ (d - E) = 2 * 2 ^ (d - E - 1) := by
        rw [← pow_succ', show d - E - 1 + 1 = d - E by dsimp [E] at hlt ⊢; omega]
      have h2div : 2 ∣ x.num.natAbs * b :=
        ⟨a.natAbs * 2 ^ (d - E - 1), by rw [hcancel, h2d]; ring⟩
      omega
  rw [hd, hde]

