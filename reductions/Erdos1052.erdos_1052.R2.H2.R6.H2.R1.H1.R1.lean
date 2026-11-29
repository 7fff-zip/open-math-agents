import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R1

/-- Bound the number of Mersenne primes congruent to one modulo three. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let R := S.filter (fun p => p % 3 = 1)
      5 ≤ a → (8 ∣ a ∨ (2 ∣ a ∧ ¬ 4 ∣ a ∧ ¬ 5 ∣ a)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (R.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ N

/-- Bound the length of a chain confined to primes congruent to one modulo three. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let R := S.filter (fun p => p % 3 = 1)
      5 ≤ a → (8 ∣ a ∨ (2 ∣ a ∧ ¬ 4 ∣ a ∧ ¬ 5 ∣ a)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ R, ∃ j ≤ N, (fun q : ℕ => ordCompl[2] (1 + q))^[j] p ∉ R

-- Chain counting and odd-part budgets from R2.H2.R1.H3.R2 and R2.H2.R3.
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

-- The fixed-cardinality argument is from R2.H2.R6.H1.R1.
lemma finite_product_level (n : ℕ) (t : ℚ) :
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hxprod⟩ := hx
  obtain ⟨_, hyprod⟩ := hy
  have hstrict : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hstrict
  have hlt : (∏ i, (1 + 1 / (y i : ℚ))) < ∏ i, (1 + 1 / (x i : ℚ)) := by
    apply Finset.prod_lt_prod
    · intro i hi
      positivity
    · intro i hi
      have hpos : 0 < (x i : ℚ) := by exact_mod_cast hxpos i
      have hxy : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hle i
      linarith [one_div_le_one_div_of_le hpos hxy]
    · have hpos : 0 < (x j : ℚ) := by exact_mod_cast hxpos j
      have hxy : (x j : ℚ) < (y j : ℚ) := by exact_mod_cast hj
      exact ⟨j, Finset.mem_univ _, by linarith [one_div_lt_one_div_of_lt hpos hxy]⟩
  rw [hxprod, hyprod] at hlt
  exact lt_irrefl _ hlt

/-- With a bound on the length, include the two-component as the first
coordinate. Its logarithm recovers the exponent from a finite set of tuples. -/
lemma finite_bounded_support (t : ℚ) (K : ℕ) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (1 + 1 / (2 : ℚ)^a) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = t}.Finite := by
  classical
  let L (n : ℕ) := {x : Fin (n + 1) → ℕ | (∀ i, 0 < x i) ∧
    (∏ i, (1 + 1 / (x i : ℚ))) = t}
  let A (n : ℕ) := (fun x : Fin (n + 1) → ℕ => (x 0).log2) '' L n
  have hA (n : ℕ) : (A n).Finite := (finite_product_level (n+1) t).image _
  apply ((Set.finite_Iic K).biUnion (t := A) (fun n _ => hA n)).subset
  rintro a ⟨S, hK, hp, hE⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨S.card, hK, ?_⟩
  let e := S.equivFin.symm
  let x : Fin (S.card + 1) → ℕ := Fin.cons (2 ^ a) (fun i => (e i).val)
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases (Nat.two_pow_pos _) (fun j => hp _ (e j).property) i
  · rw [Fin.prod_univ_succ]
    change (1 + 1 / ((2 ^ a : ℕ) : ℚ)) * (∏ i, (1 + 1 / ((e i).val : ℚ))) = t
    rw [e.prod_comp (fun p : S => 1 + 1 / (p.val : ℚ)), Finset.prod_coe_sort S (fun p : ℕ => 1 + 1 / (p : ℚ)), Nat.cast_pow,
      Nat.cast_ofNat]
    exact hE
  · exact Nat.log2_two_pow

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1.H1 := by
  classical
  intro hM hL c hc powerful hthree mass
  obtain ⟨M, hm⟩ := hM c hc powerful hthree mass
  obtain ⟨L, hl⟩ := hL c hc powerful hthree mass
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let K := (L + 1) * (2 * (cardFactors c + 2) + 2 * M) + 2
  apply (finite_bounded_support (2 / ((U : ℚ) / c)) K).subset
  rintro a ⟨ha, hclass, S, _, _, hp, bal⟩
  let R := S.filter (fun p => p % 3 = 1)
  let B := S \ R
  let T := S.filter (fun p => p % 3 = 2)
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  have hR : R ⊆ S := Finset.filter_subset ..
  have hB {q : ℕ} (h : q ∈ B) : q ∈ S := (Finset.mem_sdiff.mp h).1
  have prime (q : ℕ) (h : q ∈ S) := (hp q h).1
  have ha0 : 0 < a := by omega
  have hc3 : ¬ 3 ∣ c := FixedCoreAbundancy.no_small_divisor hc.pos.ne' mass
    (by decide) (by decide)
  have cap := FixedCoreBudget.power_budget hc.pos.ne' (by simp : 3 ^ 0 ∣ 2 ^ a + 1)
    prime (FixedCoreBudget.seed_dvd_u ha0 hc) bal (show T ⊆ S from Finset.filter_subset ..)
    (fun p h => (Finset.mem_filter.mp h).2)
  rw [Nat.factorization_eq_zero_of_not_dvd hc3] at cap
  have hT : T.card ≤ 1 := by split_ifs at cap <;> omega
  have hsub : B ⊆ insert 3 T := by
    intro q hq
    have hs := hB hq
    by_cases h : 3 ∣ q
    · exact Finset.mem_insert.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime q hs)).mp h).symm)
    · have hn : q % 3 ≠ 1 := fun he => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hs, he⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, by omega⟩)
  have small : B.card ≤ 2 := by
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
    omega
  have hd (q : ℕ) (_ : q ∈ S) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  have div := odd_demands_divide bal
  have supply : (∏ q ∈ R, d q) ∣ (c * ∏ q ∈ B, q) * ∏ q ∈ R, q := by
    rw [Nat.mul_assoc, show (∏ q ∈ B, q) * ∏ q ∈ R, q = ∏ q ∈ S, q from Finset.prod_sdiff hR]
    exact (Finset.prod_dvd_prod_of_subset R S d hR).trans div
  have bpos : (∏ q ∈ B, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (prime q (hB h)).ne_zero
  have cost : cardFactors (c * ∏ q ∈ B, q) = cardFactors c + B.card := by
    rw [cardFactors_mul hc.pos.ne' bpos, omega_prod B (fun q => q) (fun q h => (prime q (hB h)).ne_zero)]
    congr 1
    exact (Finset.sum_congr rfl (fun q h => cardFactors_apply_prime (prime q (hB h)))).trans (by simp)
  have ends := nonordinary_demands (mul_ne_zero hc.pos.ne' bpos) (fun q h => prime q (hR h))
    (fun q h => hd q (hR h)) supply
  rw [cost] at ends
  have hout (q : ℕ) (h : q ∈ S) : ¬ q ∣ c := fun e => (hp q h).2 (dvd_mul_of_dvd_right e _)
  have depth := hl a S ha hclass hp bal
  have width := hm a S ha hclass hp bal
  have chains := card_of_bounded_chains R d L (fun _ hx _ hy hv he =>
    demand_inj hc.pos.ne' prime hout hd div (hR hx) (hR hy) (hR hv) he) depth
  have ecap : (R.filter (fun p => d p ∉ R)).card ≤ 2 * (cardFactors c + 2) + 2 * M := by
    change (R.filter (fun p => d p = 1)).card ≤ M at width
    omega
  have size := chains.trans (Nat.mul_le_mul_left _ ecap)
  have total : B.card + R.card = S.card := Finset.card_sdiff_add_card_eq_card hR
  have pos (q : ℕ) (h : q ∈ S) := (prime q h).pos
  refine ⟨S, by dsimp only [K]; omega, pos, ?_⟩
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using bal
  have hu : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  have ratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' pos hb
  apply (eq_div_iff (div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hc.pos.ne'))).mpr
  calc
    _ = (1 + 1 / (2 : ℚ)^a) * ((U : ℚ) / c) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) := by ring
    _ = 2 := ratio

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R1
