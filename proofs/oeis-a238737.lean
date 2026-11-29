import OMAStatements.S_oeis_a238737

-- Problem: oeis-a238737
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a238737.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A238737

open Finset

private def correctionPrimes (k : ℕ) : Finset ℕ :=
  (range (2 * k + 2)).filter fun q => q.Prime ∧ q - 1 ∣ 2 * k

private theorem integralCorrection {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Rat.padicValuation p (bernoulli' (2 * k) +
      (if p ∈ correctionPrimes k then (1 : ℚ) / p else 0)) ≤ 1 := by
  let s := correctionPrimes k
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ s, (1 : ℚ) / q at hz
  have hsplit : (if p ∈ s then (1 : ℚ) / p else 0) +
      (∑ q ∈ s.erase p, (1 : ℚ) / q) = ∑ q ∈ s, (1 : ℚ) / q := by
    by_cases hp : p ∈ s
    · rw [if_pos hp]
      exact add_sum_erase s (fun q => (1 : ℚ) / q) hp
    · simp [hp]
  have hrest : Rat.padicValuation p (∑ q ∈ s.erase p, (1 : ℚ) / q) ≤ 1 := by
    apply (Rat.padicValuation p).map_sum_le
    intro q hq
    obtain ⟨hne, hmem⟩ := mem_erase.mp hq
    have hqprime : q.Prime := (mem_filter.mp hmem).2.1
    rw [Rat.padicValuation_le_one_iff, show ((1 : ℚ) / q).den = q by simp [hqprime.ne_zero]]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq Fact.out hqprime).mp hd).symm
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2 * k ≠ 1)]
  change Rat.padicValuation p (bernoulli (2 * k) + (if p ∈ s then (1 : ℚ) / p else 0)) ≤ 1
  rw [← hsplit] at hz
  have hrewrite : bernoulli (2 * k) + (if p ∈ s then (1 : ℚ) / p else 0) =
      (z : ℚ) - ∑ q ∈ s.erase p, (1 : ℚ) / q := by
    rw [hz]
    ring
  rw [hrewrite]
  exact (Rat.padicValuation p).map_sub_le (Int.padicValuation_le_one p z) hrest

theorem bern_integral {p j : ℕ} [Fact p.Prime] (h : j + 1 < p) :
    Rat.padicValuation p (bernoulli' j) ≤ 1 := by
  by_cases h1 : j = 1
  · subst j
    rw [Rat.padicValuation_le_one_iff, bernoulli'_one]
    rw [one_div, Rat.inv_ofNat_den]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rcases j.even_or_odd with ⟨k, hk⟩ | ho
  · have he : j = 2 * k := by omega
    rw [he]
    have hnot : p ∉ correctionPrimes k := fun hp => by
      have := mem_range.mp (mem_filter.mp hp).1
      omega
    simpa only [if_neg hnot, add_zero] using integralCorrection (p := p) k
  · have hgt : 1 < j := by obtain ⟨m, hm⟩ := ho; omega
    simp [bernoulli'_eq_zero_of_odd ho hgt]

theorem bern_regular {n p : ℕ} [Fact p.Prime] (_hn : 0 < n) (he : p = 2 * n + 1) :
    Rat.padicValuation p (bernoulli' (2 * n) + (1 : ℚ) / p) ≤ 1 := by
  have hm : p ∈ correctionPrimes n := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega), Fact.out, by rw [show p - 1 = 2 * n by omega]⟩
  simpa only [if_pos hm] using integralCorrection (p := p) n

open OMA.S_oeis_a238737

private def weight (n k : ℕ) : ℚ := (-1 : ℚ) ^ (n-k) * (n.choose k : ℚ)

private theorem weight_integral (p n k : ℕ) [Fact p.Prime] :
    Rat.padicValuation p (weight n k) ≤ 1 := by
  have h : Rat.padicValuation p ((((-1 : ℤ) ^ (n-k) * (n.choose k : ℤ)) : ℤ) : ℚ) ≤ 1 :=
    Int.padicValuation_le_one p _
  simpa only [weight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using h

private theorem integral_product {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Rat.padicValuation p x ≤ 1) (hy : Rat.padicValuation p y ≤ 1) :
    Rat.padicValuation p (x*y) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' hx hy

private def remainderSum (u : ℕ) : ℚ :=
  ∑ k ∈ range u, weight (u+1) k * bernoulli' (u+1+1+k)

theorem table_split (u : ℕ) :
    T (u+1) (u+1+1) = remainderSum u - (↑(u+1 : ℕ) : ℚ) * bernoulli' (2*(u+1)) := by
  have hz : bernoulli' (u+1+1+(u+1)) = 0 :=
    bernoulli'_eq_zero_of_odd ⟨u+1, by omega⟩ (by omega)
  change (∑ k ∈ range (u+1+1), weight (u+1) k * bernoulli' (u+1+1+k)) = _
  rw [sum_range_succ, sum_range_succ, hz]
  simp only [weight, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
    show u+1+1+u = 2*(u+1) by omega, mul_zero, add_zero]
  unfold remainderSum weight
  ring

theorem large_prime_integral {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hp : 2*n+1 < p) :
    Rat.padicValuation p (T n (n+1)) ≤ 1 := by
  unfold T
  apply (Rat.padicValuation p).map_sum_le
  intro k hk
  by_cases he : k = n
  · subst k
    rw [bernoulli'_eq_zero_of_odd (show Odd (n+1+n) from ⟨n, by omega⟩) (by omega), mul_zero]
    simp
  · have := mem_range.mp hk
    exact integral_product (weight_integral p n k) (bern_integral (by omega))

theorem greatest_le {n : ℕ} (hn : 0 < n) : A224911 n ≤ 2*n+1 := by
  apply Finset.sup_le
  intro q hq
  have ⟨hqPrime, hd, _⟩ := Nat.mem_primeFactors.mp hq
  let : Fact q.Prime := ⟨hqPrime⟩
  change q ≤ 2*n+1
  by_contra! hl
  exact Rat.padicValuation_le_one_iff.mp (large_prime_integral hn hl) hd

theorem critical_dvd (u : ℕ) {p : ℕ} [Fact p.Prime] (he : p = 2*(u+1)+1) :
    p ∣ (T (u+1) (u+1+1)).den := by
  have hrest : Rat.padicValuation p (remainderSum u) ≤ 1 := by
    apply (Rat.padicValuation p).map_sum_le
    intro k hk
    have := mem_range.mp hk
    exact integral_product (weight_integral p (u+1) k) (bern_integral (by omega))
  have hn : Rat.padicValuation p ((u+1 : ℕ) : ℚ) ≤ 1 := by
    exact_mod_cast Int.padicValuation_le_one p ((u+1 : ℕ) : ℤ)
  have hdiff : Rat.padicValuation p (T (u+1) (u+1+1) - ((u+1 : ℕ) : ℚ) / p) ≤ 1 := by
    rw [table_split]
    rw [show remainderSum u - (↑(u+1 : ℕ) : ℚ) * bernoulli' (2*(u+1)) - ↑(u+1 : ℕ)/p =
      remainderSum u - ↑(u+1 : ℕ) * (bernoulli' (2*(u+1)) + (1:ℚ)/p) by ring]
    exact (Rat.padicValuation p).map_sub_le hrest (integral_product hn (bern_regular (Nat.succ_pos u) he))
  by_contra h
  have ht := Rat.padicValuation_le_one_iff.mpr h
  have hf := (Rat.padicValuation p).map_sub_le ht hdiff
  rw [sub_sub_cancel] at hf
  have hcop : (u+1).Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hden := Rat.den_div_eq_of_coprime (a := ((u+1 : ℕ) : ℤ)) (b := (p : ℤ))
    (by exact_mod_cast (Fact.out : p.Prime).pos) hcop
  simp only [Int.cast_natCast, Int.natCast_inj] at hden
  exact Rat.padicValuation_le_one_iff.mp hf (by rw [hden])

theorem prime_of_one {n : ℕ} (h : a n = 1) : (2*n+1).Prime := by
  unfold a at h
  have hm : A224911 n = 2*n+1 := by omega
  unfold A224911 at hm
  have hne : (A190339 n).primeFactors.Nonempty := by
    by_contra! he
    simp [he] at hm
  obtain ⟨q,hq,hmax⟩ := exists_mem_eq_sup _ hne id
  change _ = q at hmax
  exact (hm ▸ hmax).symm ▸ Nat.prime_of_mem_primeFactors hq

theorem one_of_prime {n : ℕ} (hp : (2*n+1).Prime) : a n = 1 := by
  cases n with
  | zero => norm_num at hp
  | succ u =>
    let p := 2*(u+1)+1
    let : Fact p.Prime := ⟨hp⟩
    have hd := critical_dvd u (p := p) rfl
    have hmem : p ∈ (A190339 (u+1)).primeFactors :=
      hp.mem_primeFactors hd (Rat.den_nz _)
    have hlow : p ≤ A224911 (u+1) := le_sup (f := id) hmem
    have hhigh := greatest_le (n := u+1) (by omega)
    unfold a
    dsimp [p] at hlow
    omega

end A238737

theorem OMA.solution : type_of% @OMA.S_oeis_a238737.main := by
  intro n
  exact ⟨A238737.prime_of_one, A238737.one_of_prime⟩
