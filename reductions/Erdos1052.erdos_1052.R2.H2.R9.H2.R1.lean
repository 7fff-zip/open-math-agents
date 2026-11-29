import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9

/-! For a fixed core, count the primes p in a completion by the least odd
prime factor of p+1. The balance equation bounds each fixed divisor's count.
Combining these bounds with the two exceptional counts gives a uniform bound
on the number of primes. Dickson's lemma then gives finiteness of the exponents. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1

/-- Bound the number of Mersenne primes in a completion of the fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => ordCompl[2] (1+p) = 1)).card ≤ B

/-- Outside at most B exceptions, each nontrivial odd part of a shift has
a prime factor at most B. Both allowances are uniform in the exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => B < (ordCompl[2] (1+p)).minFac)).card ≤ B

-- The bounded-length ratio argument and valuation estimates are adapted from
-- Erdos1052 R2.H2.R1.H3.R2, including its demand counts from R2.H2.R3.
/-- Along a strictly increasing sequence, only finitely many terms can be
products of k reciprocal shifts. Dickson's lemma applies to the k denominators. -/
theorem finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hi
  obtain ⟨g, hg, h⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨a, ha, hNa⟩ := (Set.Infinite.exists_gt hi N)
    exact ⟨a, hNa, ha⟩)
  choose v hv heq using h
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun t _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    exact add_le_add_right (one_div_le_one_div_of_le hpos hden) _
  exact (hf (hg hij)).not_ge (by simpa only [heq] using hprod)

/-- A fixed upper bound on the number of positive terms suffices.
The values of individual denominators may grow without bound. -/
private theorem finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite := by
  classical
  apply (Set.finite_iUnion (fun k : Fin (B+1) => finite_fixed_length_ratios k.val hf)).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (B+1) := ⟨S.card, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, S.orderEmbOfFin rfl, fun j => hpos _ (S.orderEmbOfFin_mem rfl j), ?_⟩
  rw [heq]
  conv_lhs => rw [← S.map_orderEmbOfFin_univ (k := S.card) rfl, Finset.prod_map]
  rfl

/-- The balance in a fixed core makes the required ratio strictly increasing with a. -/
private theorem strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

private theorem product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

/-- The number of shifts divisible by a given prime is limited by its supply in c and S. -/
private theorem demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) {p : ℕ} (prime : p.Prime) :
    (S.filter (fun q => p ∣ d q)).card ≤ c.factorization p + (if p∈S then 1 else 0) := by
  classical
  have hS := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have hD := Finset.prod_ne_zero_iff.mpr hd
  have val := (Nat.factorization_le_iff_dvd hD (mul_ne_zero hc hS)).mpr balance p
  rw [Nat.factorization_mul hc hS, Finsupp.add_apply,
    product_valuation S hp,
    Nat.factorization_prod hd, Finsupp.finsetSum_apply] at val
  apply le_trans _ val
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with h
  · exact (prime.dvd_iff_one_le_factorization (hd q hq)).mp h
  · omega

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

/-- Translate the balanced product into the increasing rational ratio. -/
private theorem ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (pos : ∀ p ∈ S, 0 < p)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (2*(c:ℚ)/(K:ℚ))*(2:ℚ)^a/(2^a+1) = ∏ p ∈ S, (1+1/(p:ℚ)) := by
  have hcast : ((2:ℚ)^a+1)*K*(∏ p ∈ S, (1+(p:ℚ))) =
      2*(2^a*(c:ℚ))*(∏ p ∈ S, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) bal
  have hden : (∏ p ∈ S, (p:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (pos p hp).ne')
  have hpterm (p : ℕ) (hp : p ∈ S) : 1+1/(p:ℚ) = (1+p)/(p:ℚ) := by
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hpterm, Finset.prod_div_distrib]
  have hnK : (K:ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hseed : (2:ℚ)^a+1 ≠ 0 := by positivity
  field_simp [hnK, hden, hseed]
  linarith only [hcast]

/-- Count shifts by their least odd factor. Each small prime q can divide
at most v_q(c)+1 shifts, since S contains each prime at most once. -/
private theorem support_card {c M B : ℕ} {S : Finset ℕ} {d : ℕ → ℕ}
    (hc : c ≠ 0) (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, d p ≠ 0)
    (divides : (∏ p ∈ S, d p) ∣ c * ∏ p ∈ S, p)
    (mersenne : (S.filter (fun p => d p = 1)).card ≤ M)
    (large : (S.filter (fun p => B < (d p).minFac)).card ≤ B) :
    S.card ≤ M + B + ∑ q ∈ (Finset.Iic B).filter Nat.Prime, (c.factorization q + 1) := by
  classical
  let Q := (Finset.Iic B).filter Nat.Prime
  let F (q : ℕ) := S.filter (fun p => q ∣ d p)
  have cover : S ⊆ (S.filter (fun p => d p = 1) ∪
      S.filter (fun p => B < (d p).minFac)) ∪ Q.biUnion F := by
    intro p h
    by_cases h1 : d p = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,h1⟩))
    by_cases hB : B < (d p).minFac
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hB⟩))
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(d p).minFac,
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_of_not_gt hB), Nat.minFac_prime h1⟩,
      Finset.mem_filter.mpr ⟨h, Nat.minFac_dvd _⟩⟩
  have small : (Q.biUnion F).card ≤ ∑ q ∈ Q, (c.factorization q + 1) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro q hq
    have budget := demand_budget hc hp hd divides (Finset.mem_filter.mp hq).2
    exact budget.trans (Nat.add_le_add_left (by split <;> decide) _)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add mersenne large)) small))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9.H2 := by
  intro h₁ h₂ c hc powerful
  obtain ⟨M, hM⟩ := h₁ c hc powerful
  obtain ⟨B, hB⟩ := h₂ c hc powerful
  let K := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hK : 0 < K := Finset.prod_pos fun _ _ => by omega
  let N := M + B + ∑ q ∈ (Finset.Iic B).filter Nat.Prime, (c.factorization q + 1)
  apply (finite_bounded_support_ratios N (strictMono_core_ratio hc.pos hK)).subset
  rintro a ⟨⟨ho, restriction⟩, ha, S, hcard, hsub, hs, eq⟩
  have small := hM a ho restriction ha S hcard hsub hs eq
  have large := hB a ho restriction ha S hcard hsub hs eq
  have pos := fun p hp => (hs p hp).1.pos
  have bound : S.card ≤ N := support_card hc.pos.ne' (fun p hp => (hs p hp).1)
    (fun p _ => (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne')
    (odd_demands_divide eq) small large
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at eq
  exact ⟨S, bound, pos, ratio_of_balance hK pos eq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1
