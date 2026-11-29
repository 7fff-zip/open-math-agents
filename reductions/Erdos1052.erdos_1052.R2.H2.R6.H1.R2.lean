import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6

/-!
For a fixed odd core c, let R be the simple primes congruent to one modulo
three. Send each q in R to the least prime factor of the odd part of q + 1,
using one when that odd part is one. The balance equation permits at most
one incoming edge at each prime of R. Outside R, the valuation at three
bounds the number of simple primes by the valuation of c at three plus one.

Each non-Mersenne chain exit consumes a prime factor of c or a simple prime
outside R, counted with multiplicity. A bound on the Mersenne exits and a
bound on chain length thus control the size of the entire simple support.
Dickson's lemma then gives finiteness of the exponents for this core.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R2

/-- Bound the number of Mersenne primes in the residue-one support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let R := S.filter (fun p => p % 3 = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (R.filter (fun q => ordCompl[2] (1 + q) = 1)).card ≤ B

/-- Starting at a residue-one prime, follow the least odd prime factor of its
shift. Bound the time to leave the residue-one support, uniformly in the exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let R := S.filter (fun p => p % 3 = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ R, ∃ n ≤ B, (fun q : ℕ => (ordCompl[2] (1 + q)).minFac)^[n] p ∉ R

open ArithmeticFunction

-- The chain encoding and Dickson argument are from R2.H2.R1.H3.R2.
-- The valuation and odd-part calculations there follow R2.H2.R3 by @ubuwaits.
private lemma card_of_bounded_chains (S : Finset ℕ) (d : ℕ → ℕ) (L : ℕ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, d x ∈ S → d x = d y → x = y)
    (depth : ∀ x ∈ S, ∃ n ≤ L, d^[n] x ∉ S) :
    S.card ≤ (L+1) * (S.filter (fun q => d q ∉ S)).card := by
  classical
  let E := S.filter (fun q => d q ∉ S)
  let parent (y : ℕ) := if h : ∃ x ∈ S, d x = y then h.choose else y
  have back {x : ℕ} (hx : x ∈ S) (hd : d x ∈ S) : parent (d x) = x := by
    have h : ∃ t ∈ S, d t = d x := ⟨x, hx, rfl⟩
    rw [show parent (d x) = h.choose by simp [parent, h]]
    exact inj _ h.choose_spec.1 _ hx (by rwa [h.choose_spec.2]) h.choose_spec.2
  have reach (n : ℕ) : ∀ x ∈ S, d^[n] x ∉ S →
      ∃ k ≤ n, ∃ e ∈ E, parent^[k] e = x := by
    induction n with
    | zero => intro x hx he; exact False.elim (he hx)
    | succ n ih =>
      intro x hx he
      by_cases hd : d x ∈ S
      · obtain ⟨k, hk, e, heE, hback⟩ := ih _ hd (by
          simpa only [Function.iterate_succ_apply] using he)
        refine ⟨k+1, by omega, e, heE, ?_⟩
        rw [Function.iterate_succ_apply', hback, back hx hd]
      · exact ⟨0, Nat.zero_le _, x, Finset.mem_filter.mpr ⟨hx, hd⟩, rfl⟩
  let intervals := Finset.range (L+1) ×ˢ E
  have sub : S ⊆ intervals.image (fun pair => parent^[pair.1] pair.2) := by
    intro x hx
    obtain ⟨n, hn, he⟩ := depth x hx
    obtain ⟨k, hk, e, heE, eq⟩ := reach n x hx he
    exact Finset.mem_image.mpr ⟨(k,e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), heE⟩, eq⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans
    (by simp [intervals, E]))

/-- Along a strictly increasing sequence, only finitely many terms can be
products of k reciprocal shifts. Dickson's lemma applies to the k denominators. -/
private lemma finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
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
private lemma finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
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
private lemma strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

private lemma omega_prod (s : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ q ∈ s, d q ≠ 0) :
    cardFactors (∏ q ∈ s, d q) = ∑ q ∈ s, cardFactors (d q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, cardFactors_mul (hd q (by simp))
      (Finset.prod_ne_zero_iff.mpr fun r hr => hd r (by simp [hr])), ih (fun r hr => hd r (by simp [hr]))]

private lemma omega_mono {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    cardFactors x ≤ cardFactors y := by
  obtain ⟨z,rfl⟩ := hd
  rw [cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private lemma product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

/-- The number of shifts divisible by a given prime is limited by its supply in c and S. -/
private lemma demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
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

/-- Two distinct shifts cannot both consume the same simple prime. -/
private lemma demand_inj {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬q ∣ c)
    (hd : ∀ q ∈ S, d q ≠ 0) (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q)
    {q r : ℕ} (hq : q∈S) (hr : r∈S) (hm : d q∈S) (he : d q=d r) : q=r := by
  classical
  have h := demand_budget hc hp hd balance (hp _ hm)
  rw [Nat.factorization_eq_zero_of_not_dvd (hout _ hm), if_pos hm] at h
  apply Finset.card_le_one.mp h q (Finset.mem_filter.mpr ⟨hq,dvd_rfl⟩) r
    (Finset.mem_filter.mpr ⟨hr,he ▸ dvd_rfl⟩)


private lemma odd_demands_divide {a c : ℕ} {S : Finset ℕ}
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
private lemma ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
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


/-- The core supplies a factor of three before any shifted simple prime is used. -/
private lemma outside_card {a c u : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hu : 3 ∣ u) (hp : ∀ q ∈ S, q.Prime)
    (E : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    (S \ S.filter (fun q => q % 3 = 1)).card ≤ c.factorization 3 + 1 := by
  classical
  let T := S.filter (fun q => q % 3 = 2)
  have hpow : 3 ^ T.card ∣ ∏ q ∈ T, (1 + q) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    omega
  have h := mul_dvd_mul hu (hpow.trans (Finset.prod_dvd_prod_of_subset T S
    (fun q => 1 + q) (Finset.filter_subset ..)))
  rw [E, ← pow_succ', show 2 * (2 ^ a * c) * (∏ q ∈ S, q) =
    2 ^ (a + 1) * (c * ∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at h
  have hs := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have val := (Nat.prime_three.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.two_pow_pos _).ne' (mul_ne_zero hc hs))).mp h
  have htwo : ¬ 3 ∣ 2 ^ (a + 1) :=
    fun hd => (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' (mul_ne_zero hc hs), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd htwo, zero_add, Nat.factorization_mul hc hs,
    Finsupp.add_apply, product_valuation S hp] at val
  have sub : S \ S.filter (fun q => q % 3 = 1) ⊆ insert 3 T := by
    intro q hq
    obtain ⟨hS, hR⟩ := Finset.mem_sdiff.mp hq
    apply Finset.mem_insert.mpr
    by_cases he : q % 3 = 0
    · exact Or.inl (((hp q hS).eq_one_or_self_of_dvd 3
        (Nat.dvd_of_mod_eq_zero he)).resolve_left (by decide)).symm
    · exact Or.inr (Finset.mem_filter.mpr ⟨hS, by
        have hn : q % 3 ≠ 1 := fun eq => hR (Finset.mem_filter.mpr ⟨hS, eq⟩)
        omega⟩)
  have hcT := (Finset.card_le_card sub).trans (Finset.card_insert_le 3 T)
  split_ifs at val <;> omega

/-- At a non-Mersenne exit the selected prime is outside R. Its occurrence
must be paid for by a factor of c or by one of the primes in the complement. -/
private lemma exit_card {c : ℕ} {S R : Finset ℕ} (hc : c ≠ 0) (hR : R ⊆ S)
    (hp : ∀ q ∈ S, q.Prime) (d : ℕ → ℕ)
    (hd : ∀ q ∈ R, d q ≠ 1 → (d q).Prime)
    (bal : (∏ q ∈ S, d q) ∣ c * ∏ p ∈ S, p) :
    (R.filter (fun q => d q ∉ R)).card ≤
      (R.filter (fun q => d q = 1)).card + cardFactors c + (S \ R).card := by
  classical
  let T := R.filter (fun q => d q ∉ R ∧ d q ≠ 1)
  have hTR : T ⊆ R := Finset.filter_subset ..
  have prime (q : ℕ) (hq : q ∈ T) := hd q (hTR hq) (Finset.mem_filter.mp hq).2.2
  have hdiv := (Finset.prod_dvd_prod_of_subset T S d (hTR.trans hR)).trans bal
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hR, ← mul_assoc] at hdiv
  have cop : (∏ q ∈ T, d q).Coprime (∏ p ∈ R, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro p hpr
    exact (Nat.coprime_primes (prime q hq) (hp p (hR hpr))).mpr
      (fun he => (Finset.mem_filter.mp hq).2.1 (he ▸ hpr))
  have px (p : ℕ) (h : p ∈ S \ R) := hp p (Finset.mem_sdiff.mp h).1
  have budget := omega_mono (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr
    (fun p h => (px p h).ne_zero))) (cop.dvd_of_dvd_mul_right hdiv)
  rw [omega_prod T d (fun q h => (prime q h).ne_zero), cardFactors_mul hc
    (Finset.prod_ne_zero_iff.mpr (fun p h => (px p h).ne_zero)),
    omega_prod (S \ R) (fun p => p) (fun p h => (px p h).ne_zero)] at budget
  have hTsum : (∑ q ∈ T, cardFactors (d q)) = T.card := by
    exact (Finset.sum_congr rfl (fun q h => cardFactors_apply_prime (prime q h))).trans (by simp)
  have hXsum : (∑ p ∈ S \ R, cardFactors p) = (S \ R).card := by
    exact (Finset.sum_congr rfl (fun p h => cardFactors_apply_prime (px p h))).trans (by simp)
  have sub : R.filter (fun q => d q ∉ R) ⊆ R.filter (fun q => d q = 1) ∪ T := by
    intro q h
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp h
    by_cases hu : d q = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, he, hu⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6.H1 := by
  classical
  intro mersenne depth c odd powerful three mass
  obtain ⟨M, hM⟩ := mersenne c odd powerful three mass
  obtain ⟨L, hL⟩ := depth c odd powerful three mass
  let K := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  let X := c.factorization 3 + 1
  let B := X + (L + 1) * (M + cardFactors c + X)
  apply (finite_bounded_support_ratios B (strictMono_core_ratio odd.pos hK)).subset
  rintro a ⟨ha, S, hcard, hsub, hs, E⟩
  let R := S.filter (fun q => q % 3 = 1)
  let d := fun q : ℕ => (ordCompl[2] (1 + q)).minFac
  have hR : R ⊆ S := Finset.filter_subset ..
  have hp (q : ℕ) (hq : q ∈ S) := (hs q hq).1
  have hout (q : ℕ) (hq : q ∈ S) (hh : q ∣ c) := (hs q hq).2 (dvd_mul_of_dvd_right hh _)
  have key := FixedCoreIsolatedThree.sigma_power_two_times (a := a) (by omega) odd odd.pos.ne'
  have hu := key ▸ (three.mul_left (2 ^ a + 1))
  have hX : (S \ R).card ≤ X := outside_card odd.pos.ne' hu hp E
  have div : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q :=
    (Finset.prod_dvd_prod_of_dvd d (fun q => ordCompl[2] (1 + q))
      (fun q _ => Nat.minFac_dvd _)).trans (odd_demands_divide E)
  have hprime (q : ℕ) (_ : q ∈ R) (hne : d q ≠ 1) : (d q).Prime :=
    Nat.minFac_prime (fun h => hne (Nat.minFac_eq_one_iff.mpr h))
  have exits := exit_card odd.pos.ne' hR hp d hprime div
  have hm : (R.filter (fun q => d q = 1)).card ≤ M := by
    simpa only [d, Nat.minFac_eq_one_iff] using hM a S ha hcard hsub hs E
  have bound := card_of_bounded_chains R d L (fun x hx y hy hh he =>
    demand_inj odd.pos.ne' hp hout (fun q _ => (Nat.minFac_pos _).ne') div
      (hR hx) (hR hy) (hR hh) he) (hL a S ha hcard hsub hs E)
  have hle : (R.filter (fun q => d q ∉ R)).card ≤ M + cardFactors c + X := by omega
  have size : S.card ≤ B := by
    rw [← Finset.card_sdiff_add_card_eq_card hR]
    exact Nat.add_le_add hX (bound.trans (Nat.mul_le_mul_left _ hle))
  refine ⟨S, size, fun p h => (hp p h).pos, ratio_of_balance hK (fun p h => (hp p h).pos) ?_⟩
  rwa [key] at E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R2
