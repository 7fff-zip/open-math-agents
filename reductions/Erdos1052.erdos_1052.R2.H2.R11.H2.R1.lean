import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11

-- Credit: @bennybuoy

/-! For a fixed odd core, each simple prime on the right of the balance
   divides the fixed numerator K, the variable numerator 2^a+1, or a
   shift 1+q. A square factor of K away from 2*c rules out the core
   altogether. For example, at c=125 the numerator is 126. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1

/-- Bound the number of distinct prime divisors of the binary numerator. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        (2^a+1).primeFactors.card ≤ B

/-- Bound the number of distinct support primes supplied by another prime's shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        (S.filter (fun p => ∃ q ∈ S, p ∣ 1+q)).card ≤ B

-- The fixed-length argument and normalization below follow the repository's
-- reduction R2.H2.R1.H3.R2. Dickson's lemma compares the denominator tuples.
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

/-- An odd prime away from the core has room for at most one occurrence
on the numerator side of a unitary-perfect balance. -/
theorem no_external_square {c a p L : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬p ∣ c)
    (hS : ∀ q ∈ S, q.Prime)
    (balance : L = 2 ^ (a + 1) * c * ∏ q ∈ S, q) :
    ¬p * p ∣ L := by
  intro hd
  rw [balance] at hd
  have hc : p.Coprime (2 ^ (a + 1) * c) :=
    (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _).mul_right
      (hp.coprime_iff_not_dvd.mpr hpc)
  have hs : p * p ∣ ∏ q ∈ S, q := (hc.mul_left hc).dvd_of_dvd_mul_left hd
  have hmem : p ∈ S := by
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp
      ((dvd_mul_right p p).trans hs)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hdq]
  rw [← Finset.mul_prod_erase S (fun q => q) hmem] at hs
  have hrem := Nat.dvd_of_mul_dvd_mul_left hp.pos hs
  obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrem
  exact (Finset.ne_of_mem_erase hq)
    ((Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_of_mem_erase hq))).mp hdq).symm

private theorem core_square_sieve {a c K : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K := by
  intro p prime outside square
  have htwo : p ≠ 2 := fun h => outside (h ▸ dvd_mul_right 2 c)
  have hc : ¬ p ∣ c := fun h => outside (dvd_mul_of_dvd_right h 2)
  rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ac_rfl] at bal
  apply no_external_square prime htwo hc hp bal
  rw [pow_two] at square
  exact (square.mul_left _).mul_right _

private theorem support_cover {a c K : ℕ} {S : Finset ℕ} (hK : 0 < K)
    (primes : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    S ⊆ ((2^a+1).primeFactors ∪ K.primeFactors) ∪
      S.filter (fun p => ∃ q ∈ S, p ∣ 1+q) := by
  intro p hp
  have pr := primes p hp
  have hd := (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp).mul_left (2*(2^a*c))
  rw [← bal] at hd
  rcases pr.dvd_mul.mp hd with seed | shift
  · apply Finset.mem_union_left
    rcases pr.dvd_mul.mp seed with hv | hk
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pr,hv,by positivity⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pr,hk,hK.ne'⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hp,(pr.prime.dvd_finsetProd_iff _).mp shift⟩)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11.H2 := by
  classical
  intro seedBound shiftBound c odd powerful excluded
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  by_cases sieve : ∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K
  · obtain ⟨M, seed⟩ := seedBound c odd powerful excluded sieve
    obtain ⟨N, shifts⟩ := shiftBound c odd powerful excluded sieve
    apply (finite_bounded_support_ratios (M + K.primeFactors.card + N)
      (strictMono_core_ratio odd.pos hK)).subset
    rintro a ⟨ha,S,card,sub,hp,bal⟩
    have normalize := sigma_power_two_times (a := a) (by omega) odd odd.pos.ne'
    rw [normalize] at sub bal
    have hseed := seed a S ha card sub hp bal
    have hshift := shifts a S ha card sub hp bal
    have cover := support_cover hK (fun p h => (hp p h).1) bal
    have size := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have pair := Finset.card_union_le (s := (2^a+1).primeFactors) (t := K.primeFactors)
    have pos := fun p h => (hp p h).1.pos
    exact ⟨S, by omega, pos, ratio_of_balance hK pos bal⟩
  · apply Set.finite_empty.subset
    rintro a ⟨ha,S,_,_,hp,bal⟩
    rw [sigma_power_two_times (by omega) odd odd.pos.ne'] at bal
    exact (sieve (core_square_sieve (fun p h => (hp p h).1) bal)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1
