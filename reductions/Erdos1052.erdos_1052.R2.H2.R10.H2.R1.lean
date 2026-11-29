import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-!
For a fixed odd core, consider the transition from a prime q to the odd part
of q+1. The balance equation makes transitions inside the support injective.
Counting Mersenne primes bounds the number of exits. Each sieving prime r
removes at most c.factorization r + 1 vertices and creates at most as many
new exits. A bound on the remaining chain lengths then bounds the support
size, so Dickson's lemma gives finiteness of the binary exponents.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1

/-- Count the Mersenne primes outside the fixed numerator that are supplied by shifts. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ M : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ 3 < q ∧
        ¬q ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ∧
        ∃ r ∈ S, q ∣ 1+r)).card ≤ M

/-- Choose finitely many sieving primes for a core. Bound the length of a chain
of odd parts only while its shifts avoid every one of these primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ (P : Finset ℕ) (L : ℕ), (∀ r ∈ P, r.Prime) ∧
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let T := S.filter (fun q => ∀ r ∈ P, ¬r ∣ d q)
      ∀ q ∈ T, ∃ j ≤ L, d^[j] q ∉ T

-- The Mersenne order argument is due to @witeg4, as recorded in R2.H2.R3.H1.R1.
lemma mersenne_not_dvd_seed {q k a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hk : q + 1 = 2 ^ k) : ¬ q ∣ 2 ^ a + 1 := by
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hko := hkp.odd_of_ne_two hk2
  intro hd
  have hqz := ZMod.natCast_self q
  have he : (2 : ZMod q) ^ k = 1 := by
    simpa [hqz] using congrArg (fun t : ℕ => (t : ZMod q)) hk.symm
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hn : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have bad : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ k) ^ a := by simp [he]
    _ = ((2 : ZMod q) ^ a) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hko.neg_one_pow]
  have two : (2 : ZMod q) = 0 := by linear_combination bad
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

-- Chain counting and fixed-length ratio lemmas from R2.H2.R1.H3.R2.
/-- An injective transition inside a finite support decomposes it into chains.
If each point exits within L steps, the exits and their distances index the support. -/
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

-- Prime multiplicity estimates from R2.H2.R3 by @ubuwaits.
open ArithmeticFunction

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

/-- Unary shifts with an ordinary predecessor are injective, including across unused branches. -/
private lemma demand_inj {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬q ∣ c)
    (hd : ∀ q ∈ S, d q ≠ 0) (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q)
    {q r : ℕ} (hq : q∈S) (hr : r∈S) (hm : d q∈S) (he : d q=d r) : q=r := by
  classical
  have h := demand_budget hc hp hd balance (hp _ hm)
  rw [Nat.factorization_eq_zero_of_not_dvd (hout _ hm), if_pos hm] at h
  apply Finset.card_le_one.mp h q (Finset.mem_filter.mpr ⟨hq,dvd_rfl⟩) r
    (Finset.mem_filter.mpr ⟨hr,he ▸ dvd_rfl⟩)

/-- Each composite shift spends at least one extra prime factor, and each
single outside prime spends a factor of c. -/
private lemma nonordinary_demands {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) :
    (S.filter (fun q => d q∉S)).card ≤
      2*cardFactors c + 2*(S.filter (fun q => d q=1)).card := by
  classical
  let V := S.filter (fun q => (d q).Prime ∧ d q∉S)
  have hV : V ⊆ S := Finset.filter_subset ..
  have div := (Finset.prod_dvd_prod_of_subset V S d hV).trans balance
  have cop : (∏ q ∈ V, d q).Coprime (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨hprime,hout⟩ := (Finset.mem_filter.mp hq).2
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply hprime.coprime_iff_not_dvd.mpr
    intro h
    exact hout (((hp _ hr).dvd_iff_eq hprime.ne_one).mp h ▸ hr)
  have hVC := omega_mono hc (cop.dvd_of_dvd_mul_right div)
  rw [omega_prod V d (fun q hq => hd q (hV hq))] at hVC
  have vone : ∑ q ∈ V, cardFactors (d q) = V.card := by
    exact (Finset.sum_congr rfl (fun q hq =>
      cardFactors_apply_prime (Finset.mem_filter.mp hq).2.1)).trans (by simp)
  rw [vone] at hVC
  have hsp := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have budget := omega_mono (mul_ne_zero hc hsp) balance
  rw [omega_prod S d hd, cardFactors_mul hc hsp,
    omega_prod S (fun q => q) (fun q hq => (hp q hq).ne_zero)] at budget
  have ones : ∑ q ∈ S, cardFactors q = S.card :=
    (Finset.sum_congr rfl (fun q hq => cardFactors_apply_prime (hp q hq))).trans (by simp)
  rw [ones] at budget
  have point (q : ℕ) (hq : q∈S) :
      (if d q∉S then 1 else 0) + 1 ≤ cardFactors (d q) +
      2*(if d q=1 then 1 else 0) + (if (d q).Prime ∧ d q∉S then 1 else 0) := by
    have zero := @cardFactors_eq_zero_iff_eq_zero_or_one (d q)
    have one := @cardFactors_eq_one_iff_prime (d q)
    have hz := hd q hq
    split_ifs <;> grind
  have hand := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ←Finset.mul_sum, ←Finset.card_filter] at hand
  dsimp only [V] at hVC
  omega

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

private lemma mersenne_count {a c K M : ℕ} {S : Finset ℕ} (hK : 0 < K)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p))
    (marked : (S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ 3 < q ∧
      ¬q ∣ K ∧ ∃ r ∈ S, q ∣ 1+r)).card ≤ M) :
    (S.filter (fun q => ordCompl[2] (1+q) = 1)).card ≤ K+4+M := by
  classical
  let F := S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ 3 < q ∧
    ¬q ∣ K ∧ ∃ r ∈ S, q ∣ 1+r)
  have cover : S.filter (fun q => ordCompl[2] (1+q) = 1) ⊆ Finset.range (K+4) ∪ F := by
    intro q hq
    obtain ⟨hq, hm⟩ := Finset.mem_filter.mp hq
    by_cases small : q < K+4
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr small)
    have large : 3 < q := by omega
    have hk : ¬q ∣ K := fun hd => small (by have := Nat.le_of_dvd hK hd; omega)
    have pow_eq := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [hm, mul_one] at pow_eq
    have hs := mersenne_not_dvd_seed (a := a) (pr q hq) large
      (show q+1 = 2^((1+q).factorization 2) by simpa [Nat.add_comm] using pow_eq.symm)
    have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) (2*(2^a*c))
    rw [← bal] at hd
    have hprod := ((pr q hq).dvd_mul.mp hd).resolve_left
      (fun h => ((pr q hq).dvd_mul.mp h).elim hs hk)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hq, hm, large, hk, ((pr q hq).prime.dvd_finsetProd_iff _).mp hprod⟩)
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_range] using h.trans (Nat.add_le_add_left marked _)

/-- Deleting a bounded set breaks at most one incoming link per deleted vertex. -/
private lemma sieve_chains (S T : Finset ℕ) (sub : T ⊆ S) (d : ℕ → ℕ) (L : ℕ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, d x ∈ S → d x = d y → x = y)
    (depth : ∀ x ∈ T, ∃ j ≤ L, d^[j] x ∉ T) :
    S.card ≤ (L+1)*((S.filter (fun q => d q ∉ S)).card + (S \ T).card) + (S \ T).card := by
  classical
  let exits := S.filter (fun q => d q ∉ S)
  let cuts := T.filter (fun q => d q ∈ S \ T)
  have hcut : cuts.card ≤ (S \ T).card := by
    apply Finset.card_le_card_of_injOn d (fun q hq => (Finset.mem_filter.mp hq).2)
    intro x hx y hy he
    exact inj x (sub (Finset.mem_filter.mp hx).1) y (sub (Finset.mem_filter.mp hy).1)
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).1 he
  have cover : T.filter (fun q => d q ∉ T) ⊆ exits ∪ cuts := by
    intro q hq
    obtain ⟨hq, hn⟩ := Finset.mem_filter.mp hq
    by_cases hs : d q ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨hs,hn⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨sub hq,hs⟩)
  have he := ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left hcut exits.card)
  have hT := (card_of_bounded_chains T d L
    (fun x hx y hy hm eq => inj x (sub hx) y (sub hy) (sub hm) eq) depth).trans
    (Nat.mul_le_mul_left (L+1) he)
  have hs := Finset.card_sdiff_add_card_eq_card sub
  dsimp only [exits] at hT
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H2 := by
  classical
  intro h₁ h₂ c hc powerful other
  obtain ⟨M, marked⟩ := h₁ c hc powerful other
  obtain ⟨P,L,hP,depth⟩ := h₂ c hc powerful other
  let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  let D := ∑ r ∈ P, (c.factorization r + 1)
  let E := 2*cardFactors c + 2*(K+4+M)
  apply (finite_bounded_support_ratios ((L+1)*(E+D)+D) (strictMono_core_ratio hc.pos hK)).subset
  rintro a ⟨ha,S,hs,hsub,hp,bal⟩
  let d (q : ℕ) := ordCompl[2] (1+q)
  let T := S.filter (fun q => ∀ r ∈ P, ¬r ∣ d q)
  have chain := depth a S ha hs hsub hp bal
  have hdiv := odd_demands_divide bal
  have sign := marked a S ha hs hsub hp bal
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at bal
  have pr (q : ℕ) (hq : q ∈ S) := (hp q hq).1
  have hout (q : ℕ) (hq : q ∈ S) (hd : q ∣ c) := (hp q hq).2 (dvd_mul_of_dvd_right hd _)
  have hn (q : ℕ) (_ : q ∈ S) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have hmer := mersenne_count hK pr bal sign
  have he : (S.filter (fun q => d q ∉ S)).card ≤ E :=
    (nonordinary_demands hc.pos.ne' pr hn hdiv).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmer) _)
  have deleted : (S \ T).card ≤ D := by
    let hits (r : ℕ) := S.filter (fun q => r ∣ d q)
    have cover : S \ T ⊆ P.biUnion hits := by
      intro q hq
      obtain ⟨hq, hnT⟩ := Finset.mem_sdiff.mp hq
      have miss : ¬∀ r ∈ P, ¬r ∣ d q := fun h => hnT (Finset.mem_filter.mpr ⟨hq,h⟩)
      push Not at miss
      obtain ⟨r,hr,hd⟩ := miss
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hq,hd⟩⟩
    apply ((Finset.card_le_card cover).trans (Finset.card_biUnion_le)).trans
    apply Finset.sum_le_sum
    intro r hr
    have budget := demand_budget hc.pos.ne' pr hn hdiv (hP r hr)
    change (hits r).card ≤ _ at budget
    split_ifs at budget <;> omega
  have size := sieve_chains S T (Finset.filter_subset ..) d L
    (fun _ hx _ hy hm eq => demand_inj hc.pos.ne' pr hout hn hdiv hx hy hm eq) chain
  refine ⟨S, size.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add he deleted)) deleted),
    fun p h => (pr p h).pos, ratio_of_balance hK (fun p h => (pr p h).pos) bal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1
