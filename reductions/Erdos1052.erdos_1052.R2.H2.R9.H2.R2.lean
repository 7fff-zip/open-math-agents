import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9

/-!
For odd exponents the seed consumes a factor of three. Deleting the
few primes outside residue one modulo three cuts the shift chains.
The two remaining questions concern their Mersenne ends and their lengths.
The bounded-chain, demand-count and fixed-length ratio arguments below
are adapted from R2.H2.R1.H3.R2 and the counts of @ubuwaits in R2.H2.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2

/-- Bound the number of Mersenne ends in the residue-one support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a → (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p) →
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      (S.filter (fun p => p % 3 = 1 ∧ ordCompl[2] (1+p) = 1)).card ≤ B

/-- Bound the time to leave the residue-one support under the odd-part map.
The prime sizes and the powers of two removed at each step may vary. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a → (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p) →
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let T := S.filter (fun p => p % 3 = 1)
      ∀ p ∈ T, ∃ j ≤ B, (fun q : ℕ => ordCompl[2] (1+q))^[j] p ∉ T

/-- An injective transition inside a finite support decomposes it into chains.
If each point exits within L steps, the exits and their distances index the support. -/
lemma card_of_bounded_chains (S : Finset ℕ) (d : ℕ → ℕ) (L : ℕ)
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
lemma finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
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
lemma finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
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
lemma strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

-- The following demand counts and numerator identities are from R2.H2.R3 by @ubuwaits.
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
lemma demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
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
lemma demand_inj {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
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
lemma nonordinary_demands {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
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
lemma ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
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

/-- The odd seed spends one of the available factors of three before
any shifted prime is counted. The only support prime divisible by three is 3. -/
private lemma outside_residue_one {a c K : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c ≠ 0) (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (S.filter (fun p => p % 3 ≠ 1)).card ≤ c.factorization 3 + 1 := by
  classical
  have h3 : Nat.Prime 3 := by decide
  have seed : 3 ∣ (2:ℕ)^a+1 := by
    simpa using ha.nat_add_dvd_pow_add_pow (2:ℕ) 1
  have dv : 3*(∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) := by
    rw [show 2^(a+1)*c = 2*(2^a*c) by rw [pow_succ]; ac_rfl, ← bal]
    exact mul_dvd_mul (seed.mul_right K) dvd_rfl
  have nz : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have snz : (∏ p ∈ S, (1+p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) snz)
    (mul_ne_zero (mul_ne_zero (by positivity) hc) nz)).mpr dv 3
  rw [Nat.factorization_mul (by decide : 3 ≠ (0:ℕ)) snz, Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero (by positivity) hc) nz, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, h3.factorization, product_valuation S hp,
    Nat.factorization_prod (fun p (_ : p ∈ S) => by omega : ∀ p ∈ S, 1+p ≠ 0),
    Finsupp.finsetSum_apply] at v
  simp only [Finsupp.single_apply, if_neg (by decide : (2:ℕ) ≠ 3), zero_add] at v
  let D := S.filter (fun p => 3 ∣ 1+p)
  have count : D.card ≤ ∑ p ∈ S, (1+p).factorization 3 := by
    rw [show D = S.filter (fun p => 3 ∣ 1+p) from rfl, Finset.card_filter]
    apply Finset.sum_le_sum
    intro p _
    split_ifs with hd
    · exact (h3.dvd_iff_one_le_factorization (by omega)).mp hd
    · omega
  have sub : S.filter (fun p => p % 3 ≠ 1) ⊆ insert 3 D := by
    intro p h
    obtain ⟨hm,hr⟩ := Finset.mem_filter.mp h
    by_cases hz : p % 3 = 0
    · have ep := (Nat.prime_dvd_prime_iff_eq h3 (hp p hm)).mp (Nat.dvd_of_mod_eq_zero hz)
      simp [ep]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm,by omega⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le 3 D)
  split_ifs at v <;> omega

/-- For an injective transition inside S, removing the points outside T creates at most
one additional end per removed point. -/
private lemma ends_after_cut (S T : Finset ℕ) (d : ℕ → ℕ) (sub : T ⊆ S)
    (inj : ∀ x ∈ S, ∀ y ∈ S, d x ∈ S → d x = d y → x = y) :
    (T.filter (fun q => d q ∉ T)).card ≤
      (S.filter (fun q => d q ∉ S)).card + (S \ T).card := by
  classical
  let A := T.filter (fun q => d q ∈ S \ T)
  have hA : A.image d ⊆ S \ T := Finset.image_subset_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have ci : A.card ≤ (S \ T).card := by
    have eq : (A.image d).card = A.card := Finset.card_image_of_injOn (by
      intro x hx y hy he
      obtain ⟨xt,dx⟩ := Finset.mem_filter.mp hx
      exact inj x (sub xt) y (sub (Finset.mem_filter.mp hy).1) (Finset.mem_sdiff.mp dx).1 he)
    exact eq ▸ Finset.card_le_card hA
  have cover : T.filter (fun q => d q ∉ T) ⊆ (S.filter (fun q => d q ∉ S)) ∪ A := by
    intro x hx
    obtain ⟨xt,dx⟩ := Finset.mem_filter.mp hx
    by_cases hs : d x ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xt,Finset.mem_sdiff.mpr ⟨hs,dx⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨sub xt,hs⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left ci _))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9.H2 := by
  classical
  intro h₁ h₂ c hc powerful
  obtain ⟨M,hM⟩ := h₁ c hc powerful
  obtain ⟨L,hL⟩ := h₂ c hc powerful
  let K := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hK : 0 < K := Finset.prod_pos fun q _ => by omega
  let C := c.factorization 3 + 1
  let E := 2*ArithmeticFunction.cardFactors c + 2*(M+C) + C
  let B := (L+1)*E+C
  apply (finite_bounded_support_ratios B (strictMono_core_ratio hc.pos hK)).subset
  rintro a ⟨⟨odd,rough⟩,ha,S,sc,ss,hs,bal⟩
  let T := S.filter (fun p => p % 3 = 1)
  let d (q : ℕ) := ordCompl[2] (1+q)
  have sub : T ⊆ S := Finset.filter_subset ..
  have hp (p : ℕ) (h : p ∈ S) := (hs p h).1
  have hout (p : ℕ) (h : p ∈ S) (hd : p ∣ c) : False := (hs p h).2 (hd.mul_left _)
  have hd (q : ℕ) (_ : q ∈ S) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have divides := odd_demands_divide bal
  have inj : ∀ x ∈ S, ∀ y ∈ S, d x ∈ S → d x = d y → x = y :=
    fun _ hx _ hy hm he => demand_inj hc.pos.ne' hp hout hd divides hx hy hm he
  have m := hM a S odd rough ha sc ss hs bal
  have chains := hL a S odd rough ha sc ss hs bal
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at bal
  have outside : (S \ T).card ≤ C := by
    have eq : S \ T = S.filter (fun p => p % 3 ≠ 1) := by ext p; simp [T]; tauto
    rw [eq]
    exact outside_residue_one odd hc.pos.ne' hp bal
  have ends : (S.filter (fun q => d q = 1)).card ≤ M+C := by
    have cover : S.filter (fun q => d q = 1) ⊆
        (S.filter (fun q => q % 3 = 1 ∧ d q = 1)) ∪ (S \ T) := by
      intro q h
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
      by_cases hr : q % 3 = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hr,he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm,by simp [T,hr]⟩)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add m outside))
  have oldEnds := nonordinary_demands hc.pos.ne' hp hd divides
  have newEnds : (T.filter (fun q => d q ∉ T)).card ≤ E :=
    (ends_after_cut S T d sub inj).trans (Nat.add_le_add
      (oldEnds.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ends) _)) outside)
  have sizeT := card_of_bounded_chains T d L
    (fun _ hx _ hy hm he => inj _ (sub hx) _ (sub hy) (sub hm) he) chains
  have size : S.card ≤ B := by
    have count := Finset.card_sdiff_add_card_eq_card sub
    dsimp only [B]
    have := sizeT.trans (Nat.mul_le_mul_left (L+1) newEnds)
    omega
  exact ⟨S,size,fun p h => (hp p h).pos,ratio_of_balance hK (fun p h => (hp p h).pos) bal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2
