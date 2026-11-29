import OMAStatements.S_oeis_a343829
import Mathlib

namespace OMA.P_oeis_a343829

open Finset

variable (p : ℕ) [hp : Fact p.Prime]

lemma norm_inv_prime_le (q : ℕ) (hq : q.Prime) : ‖((1:ℚ_[p]) / (q:ℚ_[p]))‖ ≤ (p:ℝ) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  by_cases h : q = p
  · subst h
    rw [norm_div, norm_one, Padic.norm_p]; simp
  · have hc : p.Coprime q := (Nat.coprime_primes hp.out hq).mpr (Ne.symm h)
    rw [norm_div, norm_one, Padic.norm_natCast_eq_one_iff.mpr hc]; simpa using hp1

lemma norm_inv_prime_le_one (q : ℕ) (hq : q.Prime) (h : q ≠ p) :
    ‖((1:ℚ_[p]) / (q:ℚ_[p]))‖ ≤ 1 := by
  have hc : p.Coprime q := (Nat.coprime_primes hp.out hq).mpr (Ne.symm h)
  rw [norm_div, norm_one, Padic.norm_natCast_eq_one_iff.mpr hc]; simp

lemma bern_even_norm_le (k : ℕ) : ‖((bernoulli (2 * k) : ℚ) : ℚ_[p])‖ ≤ (p:ℝ) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  have h1 : ((bernoulli (2 * k) : ℚ) : ℚ_[p]) = (N : ℚ_[p]) -
      ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ_[p]) / (q : ℚ_[p]) := by
    have : bernoulli (2 * k) = (N:ℚ) -
      ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by
      rw [hN]; ring
    rw [this]; push_cast; rfl
  rw [h1]
  rw [sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · exact (Padic.norm_int_le_one N).trans hp1
  · rw [norm_neg]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro q hq
    rw [mem_filter] at hq
    exact norm_inv_prime_le p q hq.2.1

lemma bern_norm_le (n : ℕ) : ‖((bernoulli n : ℚ) : ℚ_[p])‖ ≤ (p:ℝ) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k, rfl⟩ := h
    rw [← two_mul]; exact bern_even_norm_le p k
  · by_cases h1 : n = 1
    · subst h1
      rw [bernoulli_one]
      have : (((-1 / 2 : ℚ)) : ℚ_[p]) = -((1:ℚ_[p]) / ((2:ℕ):ℚ_[p])) := by push_cast; ring
      rw [this, norm_neg]
      exact norm_inv_prime_le p 2 Nat.prime_two
    · rw [bernoulli_eq_zero_of_odd h (by have := h.pos; omega)]
      simp

lemma bern_norm_gt (k : ℕ) (hk : 1 ≤ k) (hd : (p - 1) ∣ 2 * k) :
    1 < ‖((bernoulli (2 * k) : ℚ) : ℚ_[p])‖ := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  have hpm : p ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) := by
    rw [mem_filter, mem_range]
    refine ⟨?_, hp.out, hd⟩
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1 : ((1 : ℚ_[p]) / (p : ℚ_[p])) = (N : ℚ_[p]) - ((bernoulli (2 * k) : ℚ) : ℚ_[p]) -
      ∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
        (1 : ℚ_[p]) / (q : ℚ_[p]) := by
    have : (N:ℚ) = bernoulli (2 * k) + ((1:ℚ) / p +
      ∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
        (1 : ℚ) / q) := by
      rw [hN, Finset.add_sum_erase _ (fun q : ℕ => (1:ℚ) / q) hpm]
    have h2 := congrArg (fun x : ℚ => (x : ℚ_[p])) this
    push_cast at h2
    rw [h2]; ring
  by_contra hcon
  push Not at hcon
  have h4 : ‖((1 : ℚ_[p]) / (p : ℚ_[p]))‖ ≤ 1 := by
    rw [h1, sub_eq_add_neg, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · exact Padic.norm_int_le_one N
      · rw [norm_neg]; exact hcon
    · rw [norm_neg]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro q hq
      rw [mem_erase, mem_filter] at hq
      exact norm_inv_prime_le_one p q hq.2.2.1 hq.1
  rw [norm_div, norm_one, Padic.norm_p] at h4
  simp at h4
  exact absurd hp.out.one_lt (by omega)

lemma num_dvd_iff (q : ℚ) : (p:ℤ) ∣ q.num ↔ ‖(q : ℚ_[p])‖ < 1 := by
  constructor
  · intro h
    have hden : ¬ p ∣ q.den := by
      intro h2
      have hc := q.reduced
      have h3 : p ∣ q.num.natAbs := Int.natCast_dvd.mp h
      have := Nat.dvd_gcd h3 h2
      rw [hc] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
    have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; rfl
    rw [hq, norm_div,
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hden),
      div_one]
    exact (Padic.norm_intCast_lt_one_iff).mpr h
  · intro h
    by_contra hn
    have h1 : ‖((q.num : ℤ) : ℚ_[p])‖ = 1 := by
      have := Padic.norm_int_le_one (p := p) q.num
      have h2 := (Padic.norm_intCast_lt_one_iff (p := p) (k := q.num)).not.mpr hn
      push Not at h2
      exact le_antisymm this h2
    have hq : (q.num : ℚ_[p]) = (q : ℚ_[p]) * (q.den : ℚ_[p]) := by
      have := Rat.mul_den_eq_num q
      have h2 := congrArg (fun x : ℚ => (x : ℚ_[p])) this
      push_cast at h2
      rw [h2]
    rw [hq, norm_mul] at h1
    have h3 : ‖((q.den : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) (q.den : ℤ)
    have : ‖(q : ℚ_[p])‖ * ‖((q.den : ℕ) : ℚ_[p])‖ < 1 := by
      calc _ ≤ ‖(q : ℚ_[p])‖ * 1 := by gcongr
        _ < 1 := by simpa using h
    linarith

end OMA.P_oeis_a343829

namespace OMA.P_oeis_a343829

open Finset

variable (p : ℕ) [hp : Fact p.Prime]

lemma norm_nat_lb (k e : ℕ) (h : ¬ p ^ (e + 1) ∣ k) : ((p:ℝ)⁻¹) ^ e ≤ ‖(k : ℚ_[p])‖ := by
  by_contra hc
  push Not at hc
  have h1 : ‖((k:ℤ) : ℚ_[p])‖ < (p:ℝ) ^ (-((e+1 : ℕ) : ℤ) + 1) := by
    have : (p:ℝ) ^ (-((e+1 : ℕ) : ℤ) + 1) = ((p:ℝ)⁻¹) ^ e := by
      push_cast
      rw [show -((e:ℤ) + 1) + 1 = -(e:ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
    rw [this]; simpa using hc
  rw [← Padic.norm_le_pow_iff_norm_lt_pow_add_one, Padic.norm_int_le_pow_iff_dvd] at h1
  apply h
  exact_mod_cast h1

lemma nat_not_dvd (k : ℕ) (hk : 3 ≤ k) (h5 : 5 ≤ p) : ¬ p ^ (k - 3 + 1) ∣ k := by
  intro h
  have hle := Nat.le_of_dvd (by omega) h
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · have : k = 3 := by omega
    subst this
    simp at hle; omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have e1 : j + 4 - 3 + 1 = j + 2 := by omega
    rw [e1] at hle
    have h1 : 4 ^ (j + 2) ≤ p ^ (j + 2) := Nat.pow_le_pow_left (by omega) _
    have h2 : (4:ℕ) ^ (j + 2) = 2 ^ (j + 4) * 2 ^ j := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
    have h3 : j + 4 < 2 ^ (j + 4) := Nat.lt_two_pow_self
    have h4 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    nlinarith

lemma norm_ppow_div (k : ℕ) (hk : 3 ≤ k) (h5 : 5 ≤ p) :
    ‖(p:ℚ_[p]) ^ k / (k : ℚ_[p])‖ ≤ ((p:ℝ)⁻¹) ^ 3 := by
  have hx : (0:ℝ) < (p:ℝ)⁻¹ := by
    have : (0:ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have hlb := norm_nat_lb p k (k - 3) (nat_not_dvd p k hk h5)
  have hpos : 0 < ‖(k : ℚ_[p])‖ := lt_of_lt_of_le (by positivity) hlb
  rw [norm_div, norm_pow, Padic.norm_p, div_le_iff₀ hpos]
  calc ((p:ℝ)⁻¹) ^ k = ((p:ℝ)⁻¹) ^ 3 * ((p:ℝ)⁻¹) ^ (k - 3) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ _ := by gcongr

lemma bern_odd_norm_le (i : ℕ) (hi : Odd i) (h5 : 5 ≤ p) :
    ‖((bernoulli i : ℚ) : ℚ_[p])‖ ≤ 1 := by
  by_cases h1 : i = 1
  · subst h1
    rw [bernoulli_one]
    have : (((-1 / 2 : ℚ)) : ℚ_[p]) = -((1:ℚ_[p]) / ((2:ℕ):ℚ_[p])) := by push_cast; ring
    rw [this, norm_neg]
    have hc : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr (by omega)
    rw [norm_div, norm_one, Padic.norm_natCast_eq_one_iff.mpr hc]; simp
  · rw [bernoulli_eq_zero_of_odd hi (by have := hi.pos; omega)]
    simp

end OMA.P_oeis_a343829

namespace OMA.P_oeis_a343829

open Finset

variable (p : ℕ) [hp : Fact p.Prime]

lemma term_bound (i m : ℕ) (hi : i < m) (he : Even m) (h5 : 5 ≤ p) :
    ‖((bernoulli i : ℚ) : ℚ_[p]) * ((m.choose i : ℕ) : ℚ_[p]) *
      ((p:ℚ_[p]) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ_[p]))‖ ≤ ((p:ℝ)⁻¹) ^ 2 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hx : (0:ℝ) < (p:ℝ)⁻¹ := by positivity
  have hC : ‖((m.choose i : ℕ) : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (m.choose i : ℤ)
  rw [norm_mul, norm_mul]
  rcases Nat.lt_or_ge (m + 1 - i) 3 with h3 | h3
  · have hk : m + 1 - i = 2 := by omega
    have hodd : Odd i := by
      obtain ⟨t, ht⟩ := he
      exact ⟨t - 1, by omega⟩
    have hB := bern_odd_norm_le p i hodd h5
    have h2 : ‖(p:ℚ_[p]) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ_[p])‖ = ((p:ℝ)⁻¹) ^ 2 := by
      rw [hk]
      have hc : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr (by omega)
      rw [norm_div, norm_pow, Padic.norm_p, Padic.norm_natCast_eq_one_iff.mpr hc, div_one]
    rw [h2]
    calc _ ≤ 1 * 1 * ((p:ℝ)⁻¹) ^ 2 := by gcongr
      _ = _ := by ring
  · have hB := bern_norm_le p i
    have h2 := norm_ppow_div p (m + 1 - i) h3 h5
    calc _ ≤ (p:ℝ) * 1 * ((p:ℝ)⁻¹) ^ 3 := by gcongr
      _ = _ := by field_simp

lemma term_eq (i m : ℕ) (hi : i < m) :
    bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) / ((m:ℚ) + 1) =
    bernoulli i * ((m.choose i : ℕ) : ℚ) * ((p:ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ)) := by
  have h := Nat.choose_mul_succ_eq m i
  have hk : ((m + 1 - i : ℕ) : ℚ) ≠ 0 := by
    have : 0 < m + 1 - i := by omega
    exact_mod_cast this.ne'
  have hm : ((m:ℚ) + 1) ≠ 0 := by positivity
  have h' : ((m.choose i : ℕ) : ℚ) * ((m:ℚ) + 1) = ((m + 1).choose i : ℚ) * ((m + 1 - i : ℕ) : ℚ) := by
    exact_mod_cast h
  field_simp
  linear_combination (-(bernoulli i * (p:ℚ) ^ (m + 1 - i))) * h'

lemma faul (m : ℕ) (hm : 2 ≤ m) (he : Even m) (h5 : 5 ≤ p) :
    ‖(((∑ a ∈ range p, (a:ℚ) ^ m : ℚ)) : ℚ_[p]) - (p:ℚ_[p]) * ((bernoulli m : ℚ) : ℚ_[p])‖
      ≤ ((p:ℝ)⁻¹) ^ 2 := by
  have hx : (0:ℝ) < (p:ℝ)⁻¹ := by
    have : (0:ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have h1 : (∑ a ∈ range p, (a:ℚ) ^ m : ℚ) = (∑ i ∈ range m,
      bernoulli i * ((m.choose i : ℕ) : ℚ) * ((p:ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ)))
      + (p:ℚ) * bernoulli m := by
    rw [sum_range_pow, sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      exact term_eq p i m (mem_range.mp hi)
    · have hm : ((m:ℚ) + 1) ≠ 0 := by positivity
      rw [Nat.choose_succ_self_right, show m + 1 - m = 1 by omega]
      push_cast
      field_simp
  rw [h1]
  push_cast
  rw [add_sub_cancel_right]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  exact term_bound p i m (mem_range.mp hi) he h5

end OMA.P_oeis_a343829

namespace OMA.P_oeis_a343829

open Finset

lemma binom2 (r z m : ℕ) : ∃ w : ℕ, (r + z) ^ (m + 1) = r ^ (m + 1) + (m + 1) * r ^ m * z + z ^ 2 * w := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨r * w + (m + 1) * r ^ m + z * w, ?_⟩
    rw [pow_succ, hw]; ring

variable (p : ℕ) [hp : Fact p.Prime]

/-- the Voronoi sum -/
def T (c n : ℕ) : ℕ := ∑ a ∈ range p, (c * a % p) ^ n * (c * a / p)

lemma perm_sum (c : ℕ) (hc : ¬ p ∣ c) (f : ℕ → ℕ) :
    ∑ a ∈ range p, f (c * a % p) = ∑ a ∈ range p, f a := by
  have hcop : Nat.Coprime p c := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hc
  have hinj : Set.InjOn (fun a => c * a % p) (range p : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 : c * a ≡ c * b [MOD p] := hab
    have h2 : a ≡ b [MOD p] := Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.coprime_iff_gcd_eq_one] at hcop) h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 ha hb
  have himg : (range p).image (fun a => c * a % p) = range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]

lemma voronoi (c n : ℕ) (hc : ¬ p ∣ c) : ∃ W : ℕ,
    c ^ (n + 1) * ∑ a ∈ range p, a ^ (n + 1) =
      ∑ a ∈ range p, a ^ (n + 1) + (n + 1) * p * T p c n + p ^ 2 * W := by
  choose w hw using fun a : ℕ => binom2 (c * a % p) (p * (c * a / p)) n
  refine ⟨∑ a ∈ range p, (c * a / p) ^ 2 * w a, ?_⟩
  conv_rhs => rw [← perm_sum p c hc (fun a => a ^ (n + 1))]
  rw [T, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have h := hw a
  rw [Nat.mod_add_div] at h
  rw [← mul_pow, h]; ring

lemma pow_per (x : ZMod p) (n t : ℕ) : x ^ (n + 1 + t * (p - 1)) = x ^ (n + 1) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

lemma T_per (c n t : ℕ) : ((T p c (n + 1 + t * (p - 1)) : ℕ) : ZMod p) = ((T p c (n + 1) : ℕ) : ZMod p) := by
  unfold T
  push_cast
  apply sum_congr rfl
  intro a _
  rw [pow_per]

lemma prim_root : ∃ c : ℕ, ¬ p ∣ c ∧ ∀ r : ℕ, (p:ℤ) ∣ (c:ℤ) ^ r - 1 → (p - 1) ∣ r := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hcg : (((g : ZMod p).val : ℕ) : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  refine ⟨(g : ZMod p).val, ?_, ?_⟩
  · intro h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [hcg] at h0
    exact g.ne_zero h0
  · intro r h
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at h0
    rw [hcg, sub_eq_zero] at h0
    have h1 : g ^ r = 1 := by
      apply Units.ext
      push_cast
      exact h0
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h1

end OMA.P_oeis_a343829

namespace OMA.P_oeis_a343829

open Finset

variable (p : ℕ) [hp : Fact p.Prime]

lemma inv_lt_one' : ((p:ℝ)⁻¹) < 1 := by
  have : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact inv_lt_one_of_one_lt₀ this

lemma norm_cpow_sub_one (c m : ℕ) : ‖(c:ℚ_[p]) ^ m - 1‖ ≤ 1 := by
  have : (c:ℚ_[p]) ^ m - 1 = (((c:ℤ) ^ m - 1 : ℤ) : ℚ_[p]) := by push_cast; ring
  rw [this]; exact Padic.norm_int_le_one _

lemma comb (c m n : ℕ) (hmn : m = n + 1) (hm : 2 ≤ m) (he : Even m) (h5 : 5 ≤ p) (hc : ¬ p ∣ c) :
    ‖((c:ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p]) - (m:ℚ_[p]) * ((T p c n : ℕ) : ℚ_[p])‖
      ≤ (p:ℝ)⁻¹ := by
  subst hmn
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hx : (0:ℝ) < (p:ℝ)⁻¹ := by positivity
  obtain ⟨W, hW⟩ := voronoi p c n hc
  have hW' := congrArg (Nat.cast : ℕ → ℚ_[p]) hW
  push_cast at hW'
  have hf := faul p (n + 1) hm he h5
  push_cast at hf
  have key : (p:ℚ_[p]) * (((c:ℚ_[p]) ^ (n + 1) - 1) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])
      - ((n:ℚ_[p]) + 1) * ((T p c n : ℕ) : ℚ_[p])) =
      ((c:ℚ_[p]) ^ (n + 1) - 1) * -(∑ a ∈ range p, (a:ℚ_[p]) ^ (n + 1)
        - (p:ℚ_[p]) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])) + (p:ℚ_[p]) ^ 2 * (W:ℚ_[p]) := by
    linear_combination hW'
  have hn : ‖(p:ℚ_[p]) * (((c:ℚ_[p]) ^ (n + 1) - 1) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])
      - ((n:ℚ_[p]) + 1) * ((T p c n : ℕ) : ℚ_[p]))‖ ≤ ((p:ℝ)⁻¹) ^ 2 := by
    rw [key]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_neg]
      calc _ ≤ 1 * ((p:ℝ)⁻¹) ^ 2 := by
            gcongr
            exact norm_cpow_sub_one p c (n + 1)
        _ = _ := one_mul _
    · rw [norm_mul, norm_pow, Padic.norm_p]
      have hWn : ‖((W:ℕ):ℚ_[p])‖ ≤ 1 := by
        simpa using Padic.norm_int_le_one (p := p) (W : ℤ)
      calc _ ≤ ((p:ℝ)⁻¹) ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
  rw [norm_mul, Padic.norm_p] at hn
  push_cast
  have : (p:ℝ)⁻¹ * ‖((c:ℚ_[p]) ^ (n + 1) - 1) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])
      - ((n:ℚ_[p]) + 1) * ((T p c n : ℕ) : ℚ_[p])‖ ≤ (p:ℝ)⁻¹ * (p:ℝ)⁻¹ := by
    rw [← sq]; exact hn
  exact le_of_mul_le_mul_left this hx

lemma irr (m : ℕ) (hm2 : 2 ≤ m) (he : Even m) (h5 : 5 ≤ p) (hd : ¬ (p - 1) ∣ m) (hpm : ¬ p ∣ m)
    (hB : ‖((bernoulli m : ℚ) : ℚ_[p])‖ < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ k + 3 ≤ p ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num := by
  have hx1 := inv_lt_one' p
  obtain ⟨c, hc, hprim⟩ := prim_root p
  have hpodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hpe : Even (p - 1) := by
    obtain ⟨u, hu⟩ := hpodd
    exact ⟨u, by omega⟩
  have hre : Even (m % (p - 1)) := Even.mod_even he hpe
  have hr0 : m % (p - 1) ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have hrlt : m % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
  have hdecomp := Nat.mod_add_div m (p - 1)
  obtain ⟨s, hs⟩ : ∃ s, m % (p - 1) = s + 2 := by
    obtain ⟨u, hu⟩ := hre
    exact ⟨m % (p - 1) - 2, by omega⟩
  set t := m / (p - 1) with ht
  set r := m % (p - 1) with hr
  have hm_eq : m = (s + 1 + t * (p - 1)) + 1 := by
    rw [← hdecomp, hs]; ring
  -- first use of the congruence, at m
  have A1 := comb p c m (s + 1 + t * (p - 1)) hm_eq hm2 he h5 hc
  have h1 : ‖((c:ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p])‖ < 1 := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖((bernoulli m : ℚ) : ℚ_[p])‖ := by
          gcongr
          exact norm_cpow_sub_one p c m
      _ < 1 := by rw [one_mul]; exact hB
  have h2 : ‖((m * T p c (s + 1 + t * (p - 1)) : ℕ) : ℚ_[p])‖ < 1 := by
    have : ((m * T p c (s + 1 + t * (p - 1)) : ℕ) : ℚ_[p]) =
        ((c:ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p]) +
        -(((c:ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p]) -
          (m:ℚ_[p]) * ((T p c (s + 1 + t * (p - 1)) : ℕ) : ℚ_[p])) := by
      push_cast; ring
    rw [this]
    refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h1 ?_)
    rw [norm_neg]
    exact lt_of_le_of_lt A1 hx1
  rw [Padic.norm_natCast_lt_one_iff] at h2
  have h3 : p ∣ T p c (s + 1 + t * (p - 1)) :=
    (hp.out.dvd_mul.mp h2).resolve_left hpm
  have h4 : p ∣ T p c (s + 1) := by
    rw [← ZMod.natCast_eq_zero_iff] at h3 ⊢
    rw [← T_per p c s t]; exact h3
  -- second use, at r
  have hr2 : 2 ≤ r := by omega
  have A2 := comb p c r (s + 1) (by omega) hr2 hre h5 hc
  have h5' : ‖((r * T p c (s + 1) : ℕ) : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_natCast_lt_one_iff]
    exact Dvd.dvd.mul_left h4 r
  have h6 : ‖((c:ℚ_[p]) ^ r - 1) * ((bernoulli r : ℚ) : ℚ_[p])‖ < 1 := by
    have : ((c:ℚ_[p]) ^ r - 1) * ((bernoulli r : ℚ) : ℚ_[p]) =
        (((c:ℚ_[p]) ^ r - 1) * ((bernoulli r : ℚ) : ℚ_[p]) -
          (r:ℚ_[p]) * ((T p c (s + 1) : ℕ) : ℚ_[p])) + ((r * T p c (s + 1) : ℕ) : ℚ_[p]) := by
      push_cast; ring
    rw [this]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt (lt_of_le_of_lt A2 hx1) h5')
  have h7 : ‖(c:ℚ_[p]) ^ r - 1‖ = 1 := by
    refine le_antisymm (norm_cpow_sub_one p c r) ?_
    by_contra hlt
    push Not at hlt
    have e : (c:ℚ_[p]) ^ r - 1 = (((c:ℤ) ^ r - 1 : ℤ) : ℚ_[p]) := by push_cast; ring
    rw [e, Padic.norm_intCast_lt_one_iff] at hlt
    have := Nat.le_of_dvd (by omega) (hprim r hlt)
    omega
  rw [norm_mul, h7, one_mul] at h6
  refine ⟨r, hr2, ?_, hre, (num_dvd_iff p _).mpr h6⟩
  obtain ⟨u, hu⟩ := hre
  obtain ⟨v, hv⟩ := hpe
  omega

end OMA.P_oeis_a343829

theorem OMA.solution : type_of% @OMA.S_oeis_a343829.main := by
  intro j hj q hq hdvd
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨hq, ?_⟩
  have hg : (q:ℤ) ∣ ((Int.gcd (bernoulli (2 * j)).num (bernoulli (2 * j + 2)).num : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdvd
  have h1 : (q:ℤ) ∣ (bernoulli (2 * j)).num := hg.trans (Int.gcd_dvd_left _ _)
  have h2 : (q:ℤ) ∣ (bernoulli (2 * j + 2)).num := hg.trans (Int.gcd_dvd_right _ _)
  have n1 := (OMA.P_oeis_a343829.num_dvd_iff q _).mp h1
  have n2 := (OMA.P_oeis_a343829.num_dvd_iff q _).mp h2
  have hd1 : ¬ (q - 1) ∣ 2 * j := fun h =>
    absurd (OMA.P_oeis_a343829.bern_norm_gt q j hj h) (not_lt.mpr n1.le)
  have hd2 : ¬ (q - 1) ∣ 2 * j + 2 := fun h => by
    have h' : (q - 1) ∣ 2 * (j + 1) := by rwa [mul_add, mul_one]
    have := OMA.P_oeis_a343829.bern_norm_gt q (j + 1) (by omega) h'
    rw [mul_add, mul_one] at this
    exact absurd this (not_lt.mpr n2.le)
  have h5 : 5 ≤ q := by
    by_contra hlt
    have h2le := hq.two_le
    have hq' : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq' with rfl | rfl | rfl
    · exact hd1 (by simp)
    · exact hd1 (by simp)
    · exact absurd hq (by norm_num)
  by_cases hq1 : q ∣ 2 * j
  · have hq2 : ¬ q ∣ 2 * j + 2 := by
      intro h
      have : q ∣ 2 := (Nat.dvd_add_right hq1).mp h
      have := Nat.le_of_dvd (by omega) this
      omega
    exact OMA.P_oeis_a343829.irr q (2 * j + 2) (by omega) ⟨j + 1, by ring⟩ h5 hd2 hq2 n2
  · exact OMA.P_oeis_a343829.irr q (2 * j) (by omega) ⟨j, by ring⟩ h5 hd1 hq1 n1
