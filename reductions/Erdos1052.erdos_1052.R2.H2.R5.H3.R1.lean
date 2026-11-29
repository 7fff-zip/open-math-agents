import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-!
For a fixed core, count the Mersenne primes separately. Every other shift
has a nontrivial odd part. If finitely many odd primes meet all these
parts, their valuations in the balance bound the number of shifts.
Dickson's lemma then bounds the exponents for this core.

The valuation and ratio lemmas below are adapted from R2.H2.R1.H3.R2
and the odd-demand calculation of @ubuwaits in R2.H2.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1

/-- Bound the number of shifts with trivial odd part. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → (S.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M

/-- The nontrivial odd parts missed by 3 have prime divisors in a fixed finite set. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D : Finset ℕ, (∀ q ∈ D, q.Prime ∧ 5 ≤ q) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ p ∈ S, ordCompl[2] (1 + p) ≠ 1 →
      ¬ 3 ∣ ordCompl[2] (1 + p) → ∃ q ∈ D, q ∣ ordCompl[2] (1 + p)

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
theorem finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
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
theorem strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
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
theorem demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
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

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]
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
theorem ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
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

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H3 := by
  classical
  intro mersenne cover c hc powerful
  obtain ⟨M, hM⟩ := mersenne c hc powerful
  obtain ⟨D, hD, hcover⟩ := cover c hc powerful
  let Q := insert 3 D
  let B := M + ∑ q ∈ Q, (c.factorization q + 1)
  let K := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  obtain ⟨A, hA⟩ := (finite_bounded_support_ratios B (strictMono_core_ratio hc.pos hK)).bddAbove
  refine ⟨A, ?_⟩
  intro a S
  dsimp only
  intro ha large interval primes balance four _ _
  let d (p : ℕ) := ordCompl[2] (1 + p)
  let P := S.filter (fun p => d p = 1)
  let F (q : ℕ) := S.filter (fun p => q ∣ d p)
  have hP : P.card ≤ M := hM a S ha large interval primes balance four
  have hsub : S ⊆ P ∪ Q.biUnion F := by
    intro p hp
    by_cases h : d p = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    by_cases h3 : 3 ∣ d p
    · exact ⟨3, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨hp, h3⟩⟩
    obtain ⟨q, hq, hqp⟩ := hcover a S ha large interval primes balance four p hp h h3
    exact ⟨q, Finset.mem_insert_of_mem hq, Finset.mem_filter.mpr ⟨hp, hqp⟩⟩
  have primeS (p : ℕ) (hp : p ∈ S) := (primes p hp).1
  have hn (p : ℕ) (_ : p ∈ S) : d p ≠ 0 :=
    (Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)).ne'
  have hF (q : ℕ) (hq : q ∈ Q) : (F q).card ≤ c.factorization q + 1 := by
    have prime : q.Prime := by
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · exact Nat.prime_three
      · exact (hD q hmem).1
    have h := demand_budget hc.pos.ne' primeS hn (odd_demands_divide balance) prime
    dsimp only [F]
    exact h.trans (Nat.add_le_add_left (by split_ifs <;> omega) _)
  have size : S.card ≤ B := calc
    S.card ≤ (P ∪ Q.biUnion F).card := Finset.card_le_card hsub
    _ ≤ P.card + (Q.biUnion F).card := Finset.card_union_le _ _
    _ ≤ M + ∑ q ∈ Q, (c.factorization q + 1) :=
      Nat.add_le_add hP (Finset.card_biUnion_le.trans (Finset.sum_le_sum hF))
  have pos := fun p hp => (primeS p hp).pos
  apply hA
  refine ⟨S, size, pos, ratio_of_balance hK pos ?_⟩
  rwa [sigma_power_two_times (by omega) hc hc.pos.ne'] at balance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1
