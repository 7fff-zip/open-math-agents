import OMAStatements.S_oeis_a365093
import Mathlib

namespace OMA.A365093Aux
open OMA.S_oeis_a365093

/-- smallest divisor search with square-root cutoff -/
def sd : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, d => if n < d * d then n else if n % d = 0 then d else sd f n (d + 1)

theorem sd_eq (n : ℕ) (hn : 2 ≤ n) : ∀ f d, 2 ≤ d → d ≤ Nat.minFac n → n < d + f →
    sd f n d = Nat.minFac n := by
  intro f
  induction f with
  | zero =>
    intro d hd hm hlt
    have := Nat.minFac_le (show 0 < n by omega)
    omega
  | succ f ih =>
    intro d hd hm hlt
    simp only [sd]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      by_contra hne
      have hnp : ¬ n.Prime := fun hp => hne (hp.minFac_eq).symm
      have := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have : d * d ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul hm hm
      rw [sq] at *
      omega
    · rw [if_neg h1]
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        have := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero h2)
        omega
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) _ (by omega)
        rcases Nat.lt_or_ge d (Nat.minFac n) with h | h
        · omega
        · have : d = Nat.minFac n := le_antisymm hm h
          exfalso; apply h2
          rw [this]; exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)

/-- strip factors of p -/
def vp (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | f + 1, n => if n % p = 0 then ((vp p f (n / p)).1 + 1, (vp p f (n / p)).2) else (0, n)

theorem vp_spec (p : ℕ) (hp : 2 ≤ p) : ∀ f n, 1 ≤ n → n ≤ f →
    n = p ^ (vp p f n).1 * (vp p f n).2 ∧ ¬ p ∣ (vp p f n).2 := by
  intro f
  induction f with
  | zero => intro n h1 h2; omega
  | succ f ih =>
    intro n h1 h2
    by_cases h : n % p = 0
    · simp only [vp, if_pos h]
      have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h
      obtain ⟨c, hc⟩ := hd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; omega
        · omega
      have hdiv : n / p = c := by rw [hc]; exact Nat.mul_div_cancel_left c (by omega)
      have hcle : c ≤ f := by
        have : c < n := by rw [hc]; nlinarith
        omega
      rw [hdiv]
      obtain ⟨e1, e2⟩ := ih c hc1 hcle
      refine ⟨?_, e2⟩
      rw [pow_succ, hc]
      conv_lhs => rw [e1]
      ring
    · simp only [vp, if_neg h]
      refine ⟨by simp, fun hd => h (Nat.mod_eq_zero_of_dvd hd)⟩

noncomputable def G (q e : ℕ) : ℕ := (if q = 2 then 2 else 1 + A365092 (q - 1)) + A365092 e

theorem A_sum (n : ℕ) : A365092 n = ∑ q ∈ n.primeFactors, G q (n.factorization q) := by
  match n with
  | 0 => simp [A365092]
  | 1 => simp [A365092]
  | n + 2 =>
    rw [A365092]
    exact Finset.sum_attach (n + 2).primeFactors (fun q => G q ((n + 2).factorization q))

theorem A_mul (p e m : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    A365092 (p ^ e * m) = (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 e + A365092 m := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hm0 : m ≠ 0 := by omega
  have hpf : (p ^ e * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hpe hm0, Nat.primeFactors_prime_pow (by omega) hp]
    rfl
  have hnot : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
  have hfac : ∀ q, (p ^ e * m).factorization q = (if q = p then e else 0) + m.factorization q := by
    intro q
    rw [Nat.factorization_mul hpe hm0, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_apply]
    by_cases hq : q = p
    · subst hq; simp
    · rw [if_neg (Ne.symm hq), if_neg hq]
  rw [A_sum, hpf, Finset.sum_insert hnot, A_sum m]
  have h1 : (p ^ e * m).factorization p = e := by
    rw [hfac, if_pos rfl, Nat.factorization_eq_zero_of_not_dvd hpm]; simp
  rw [h1]
  have h2 : ∑ q ∈ m.primeFactors, G q ((p ^ e * m).factorization q) =
      ∑ q ∈ m.primeFactors, G q (m.factorization q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have : q ≠ p := fun h => hnot (h ▸ hq)
    rw [hfac, if_neg this, zero_add]
  rw [h2, G]

/-- computable mirror -/
def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else
      (if sd n n 2 = 2 then 2 else 1 + g f (sd n n 2 - 1)) +
        g f (vp (sd n n 2) n n).1 + g f (vp (sd n n 2) n n).2

theorem g_eq : ∀ f n, n ≤ f → g f n = A365092 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [g, A365092]
  | succ f ih =>
    intro n hn
    simp only [g]
    by_cases h2 : n < 2
    · rw [if_pos h2]
      interval_cases n <;> simp [A365092]
    · rw [if_neg h2]
      have hn2 : 2 ≤ n := by omega
      have hsd : sd n n 2 = Nat.minFac n :=
        sd_eq n hn2 n 2 le_rfl (Nat.Prime.two_le (Nat.minFac_prime (by omega))) (by omega)
      rw [hsd]
      set p := Nat.minFac n with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨e1, e2⟩ := vp_spec p hp.two_le n n (by omega) le_rfl
      set e := (vp p n n).1
      set m := (vp p n n).2
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at e1; omega
        · omega
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · rw [h0, pow_zero, one_mul] at e1; rw [← e1] at e2; exact absurd hpn e2
        · omega
      have hpe : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
      have hmlt : m < n := by
        rw [e1]; nlinarith
      have helt : e < n := by
        have : e < 2 ^ e := Nat.lt_two_pow_self
        have : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have : p ^ e ≤ n := by rw [e1]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hplt : p - 1 < n := by
        have := Nat.minFac_le (show 0 < n by omega); omega
      rw [ih e (by omega), ih m (by omega)]
      conv_rhs => rw [e1]
      rw [A_mul p e m hp he1 hm1 e2]
      by_cases hp2 : p = 2
      · simp [hp2]
      · rw [if_neg hp2, if_neg hp2, ih (p - 1) (by omega)]

theorem chk : (List.range 2210).all (fun k => g k k != 28) = true := by decide +kernel

theorem v47 : g 47 47 = 14 := by decide +kernel

theorem v2447 : g 2447 2447 = 28 := by decide +kernel

end OMA.A365093Aux

open OMA.S_oeis_a365093 OMA.A365093Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365093.main) := by
  intro h
  have h14 : a 14 ≤ 47 := by
    apply Nat.sInf_le
    refine ⟨by norm_num, ?_⟩
    rw [← g_eq 47 47 le_rfl]; exact v47
  have hne : ({k : ℕ | 1 ≤ k ∧ A365092 k = 28} : Set ℕ).Nonempty :=
    ⟨2447, by norm_num, by rw [← g_eq 2447 2447 le_rfl]; exact v2447⟩
  have h28 : 2209 < a 28 := by
    by_contra hc
    push Not at hc
    have hmem := Nat.sInf_mem hne
    obtain ⟨hk1, hk2⟩ := hmem
    have hk : sInf {k : ℕ | 1 ≤ k ∧ A365092 k = 28} < 2210 := by
      show a 28 < 2210; omega
    have := List.all_eq_true.mp chk _ (List.mem_range.mpr hk)
    rw [g_eq _ _ le_rfl, hk2] at this
    simp at this
  have : a 28 ≤ a 14 * a 14 := h 14 14 (by norm_num) (by norm_num)
  have h2 : a 14 * a 14 ≤ 47 * 47 := Nat.mul_le_mul h14 h14
  omega

-- The statement statements/oeis-a365093.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
