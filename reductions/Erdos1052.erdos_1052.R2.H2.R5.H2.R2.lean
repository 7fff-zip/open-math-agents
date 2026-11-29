import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-!
For a simple odd prime q, descend to the odd part of q+1. When this is
   another simple prime, it determines q uniquely. Count the exceptional
   shifts, then bound the lengths of the paths between them. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2

-- Bound the number of Mersenne primes among the simple odd factors.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ m : ℕ, Odd m → 5 ≤ 2*m → ∀ S : Finset ℕ,
      let b := 2^(2*m)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1+q) = 1)).card ≤ K

-- Bound runs of simple primes under odd-part descent that avoid shifts
-- divisible by three or five. Neither the initial prime nor its size is fixed.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ m : ℕ, Odd m → 5 ≤ 2*m → ∀ S : Finset ℕ,
      let b := 2^(2*m)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q n : ℕ, (∀ i < n, let p := d^[i] q
        p ∈ S ∧ ¬3 ∣ d p ∧ ¬5 ∣ d p) → n ≤ K

-- The multiplicity estimates and the fixed-core product formula are from
-- the R2.H2.R3 reduction by @ubuwaits.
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

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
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

-- Bounded-length products of unitary abundancy factors, from R4.
-- Section 1. Finiteness of bounded-size solutions of `∏ (1 + 1 / q) = r`.

-- `(1 + x) ^ j ≤ 1 + (2 ^ j - 1) x` on `[0, 1]`.
lemma pow_le_linear {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ j : ℕ, (1 + x) ^ j ≤ 1 + ((2 : ℚ) ^ j - 1) * x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : (0 : ℚ) ≤ 2 ^ j - 1 := by
      have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := j)
      linarith
    have hxx : x * x ≤ x := by nlinarith
    calc (1 + x) ^ (j + 1) = (1 + x) ^ j * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℚ) ^ j - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 ^ j) * x + (2 ^ j - 1) * (x * x) := by ring
      _ ≤ 1 + (2 ^ j) * x + (2 ^ j - 1) * x := by
          have := mul_le_mul_of_nonneg_left hxx hc
          linarith
      _ = 1 + ((2 : ℚ) ^ (j + 1) - 1) * x := by ring

lemma one_le_prod_aux (S : Finset ℕ) :
    1 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
  have h := Finset.prod_le_prod (s := S) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun q : ℕ => 1 + 1 / (q : ℚ)) (fun _ _ => zero_le_one) (fun q _ => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  simpa using h

-- Bound on the least element.
lemma min_le_bound {k : ℕ} {r : ℚ} {T : Finset ℕ} (hT : T ∈ {T : Finset ℕ | T.card ≤ (k + 1) ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}) {m : ℕ}
    (hm : m ∈ T) (hmin : ∀ q ∈ T, m ≤ q) :
    m ≤ ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊ := by
  obtain ⟨hcard, hpos, hprod⟩ := hT
  have hm0 : 0 < m := hpos m hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have hx0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have hx1 : 1 / (m : ℚ) ≤ 1 := by
    rw [div_le_one hmq]; exact_mod_cast hm0
  -- lower bound: r ≥ 1 + 1 / m
  have hlow : 1 + 1 / (m : ℚ) ≤ r := by
    rw [← hprod, ← Finset.mul_prod_erase T _ hm]
    have h1 := one_le_prod_aux (T.erase m)
    have h2 : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by linarith
    nlinarith
  -- upper bound: r ≤ 1 + (2 ^ (k+1) - 1) / m
  have hup : r ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) := by
    have h1 : r ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
      rw [← hprod, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
      · have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith
      · have hq0 : (0 : ℚ) < q := by exact_mod_cast hpos q hq
        have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmin q hq
        have : 1 / (q : ℚ) ≤ 1 / (m : ℚ) := one_div_le_one_div_of_le hmq hmq'
        linarith
    have h2 : (1 + 1 / (m : ℚ)) ^ T.card ≤ (1 + 1 / (m : ℚ)) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) hcard
    exact h1.trans (h2.trans (pow_le_linear hx0 hx1 (k + 1)))
  have hm1 : (0 : ℚ) < 1 / (m : ℚ) := by positivity
  have hr : 0 < r - 1 := by linarith
  have key : (r - 1) * m ≤ (2 : ℚ) ^ (k + 1) := by
    have h3 : (r - 1) * m ≤ ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m :=
      mul_le_mul_of_nonneg_right (by linarith) hmq.le
    have h4 : ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m = (2 : ℚ) ^ (k + 1) - 1 := by
      field_simp
    linarith
  have hmle : (m : ℚ) ≤ (2 : ℚ) ^ (k + 1) / (r - 1) := by
    rw [le_div_iff₀ hr]; linarith
  have := hmle.trans (Nat.le_ceil _)
  exact_mod_cast this

lemma good_finite : ∀ (k : ℕ) (r : ℚ), {T : Finset ℕ | T.card ≤ k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}.Finite := by
  intro k
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    intro T hT
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hT.1)
  | succ k ih =>
    intro r
    set B := ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊
    refine ((Set.finite_singleton (∅ : Finset ℕ)).union
      ((Finset.range (B + 1)).finite_toSet.biUnion fun m _ =>
        (ih (r / (1 + 1 / (m : ℚ)))).image (insert m))).subset ?_
    intro T hT
    rcases T.eq_empty_or_nonempty with hE | hne
    · exact Or.inl hE
    right
    set m := T.min' hne
    have hm : m ∈ T := T.min'_mem hne
    have hmin : ∀ q ∈ T, m ≤ q := fun q hq => T.min'_le q hq
    have hB := min_le_bound hT hm hmin
    obtain ⟨hcard, hpos, hprod⟩ := hT
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨m, by omega, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hm⟩
    · rw [Finset.card_erase_of_mem hm]; omega
    · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
    · have hmq : (0 : ℚ) < m := by exact_mod_cast hpos m hm
      have hf : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
      rw [eq_div_iff hf.ne', mul_comm]
      exact (Finset.mul_prod_erase T (fun q : ℕ => 1 + 1 / (q : ℚ)) hm).trans hprod

-- Each vertex is determined by the first exceptional vertex on its path
-- and the number of steps taken to reach it.
private lemma count_paths {S E : Finset ℕ} {d : ℕ → ℕ} {L : ℕ}
    (step : ∀ q ∈ S, q ∉ E → d q ∈ S)
    (unique : ∀ q ∈ S, ∀ r ∈ S, d q ∈ S → d q = d r → q = r)
    (length_bound : ∀ q n : ℕ, (∀ i < n, d^[i] q ∈ S \ E) → n ≤ L) :
    S.card ≤ (L+1)*E.card := by
  classical
  let f (p : ℕ) := if h : ∃ x ∈ S, d x = p then h.choose else p
  have undo (x : ℕ) (hx : x ∈ S) (hd : d x ∈ S) : f (d x) = x := by
    have h : ∃ y ∈ S, d y = d x := ⟨x,hx,rfl⟩
    simp only [f, dif_pos h]
    exact (unique x hx _ h.choose_spec.1 hd h.choose_spec.2.symm).symm
  let indices := (Finset.range (L+1)) ×ˢ E
  have cover : S ⊆ indices.image (fun z : ℕ × ℕ => f^[z.1] z.2) := by
    intro q hq
    have hex : ∃ i : ℕ, d^[i] q ∉ S \ E := by
      by_contra! h
      have := length_bound q (L+1) (fun i _ => h i)
      omega
    let n := Nat.find hex
    have prior (i : ℕ) (hi : i < n) : d^[i] q ∈ S \ E :=
      not_not.mp (Nat.find_min hex hi)
    have inside (i : ℕ) (hi : i ≤ n) : d^[i] q ∈ S := by
      cases i with
      | zero => exact hq
      | succ i =>
        obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp (prior i (by omega))
        simpa only [Function.iterate_succ_apply'] using step _ hs he
    have recover (i : ℕ) (hi : i ≤ n) : f^[i] (d^[i] q) = q := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hnext := inside (i+1) hi
        rw [Function.iterate_succ_apply' d] at hnext ⊢
        rw [Function.iterate_succ_apply f, undo _ (inside i (by omega)) hnext, ih (by omega)]
    have endmem : d^[n] q ∈ E := by
      by_contra hn
      exact Nat.find_spec hex (Finset.mem_sdiff.mpr ⟨inside n le_rfl,hn⟩)
    exact Finset.mem_image.mpr ⟨(n,d^[n] q), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (length_bound q n prior)),endmem⟩,recover n le_rfl⟩
  simpa [indices] using (Finset.card_le_card cover).trans Finset.card_image_le

private lemma exponent_bound (c K : ℕ) (hc : Odd c) :
    ∃ A : ℕ, ∀ a (S : Finset ℕ), 0 < a → S.card ≤ K →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) →
      (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) → a ≤ A := by
  classical
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let r : ℚ := 2*c/σ
  have finite := (good_finite (K+1) r).biUnion (fun T _ => T.finite_toSet)
  obtain ⟨A,hA⟩ := finite.bddAbove
  refine ⟨A, ?_⟩
  intro a S ha hk hp balance
  have hnew : 2^a ∉ S := fun h => (hp _ h).2 (dvd_mul_right _ _)
  let T := insert (2^a) S
  have hg : T ∈ {T : Finset ℕ | T.card ≤ K+1 ∧ (∀ p ∈ T, 0 < p) ∧
      ∏ p ∈ T, (1 + 1/(p:ℚ)) = r} := by
    refine ⟨by simpa [T,hnew] using hk, ?_, ?_⟩
    · intro p h
      rcases Finset.mem_insert.mp h with rfl | hs
      · positivity
      · exact (hp _ hs).1.pos
    rw [sigma_power_two_times ha hc hc.pos.ne'] at balance
    have eqn : ((2:ℚ)^a+1)*(σ:ℚ)*(∏ p ∈ S, (1+(p:ℚ))) =
        2*(2^a*(c:ℚ))*(∏ p ∈ S, (p:ℚ)) := by
      change (2^a+1)*σ*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at balance
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
        Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) balance
    have σpos : 0 < σ := Finset.prod_pos (fun p _ => by positivity)
    have prodpos : 0 < ∏ p ∈ S, (p:ℚ) :=
      Finset.prod_pos (fun p h => by exact_mod_cast (hp p h).1.pos)
    have ratio : (∏ p ∈ S, (1+1/(p:ℚ))) =
        (∏ p ∈ S, (1+(p:ℚ))) / (∏ p ∈ S, (p:ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p h
      have pos : (0:ℚ) < p := by exact_mod_cast (hp p h).1.pos
      field_simp
      ring
    rw [Finset.prod_insert hnew,ratio]
    dsimp only [r]
    push_cast
    field_simp
    linarith only [eqn]
  have hmem : 2^a ∈ ⋃ t ∈ {T : Finset ℕ | T.card ≤ K+1 ∧ (∀ p ∈ T, 0 < p) ∧
      ∏ p ∈ T, (1 + 1/(p:ℚ)) = r}, (↑t : Set ℕ) :=
    Set.mem_iUnion.mpr ⟨T,Set.mem_iUnion.mpr ⟨hg,Finset.mem_insert_self _ _⟩⟩
  exact (Nat.lt_two_pow_self (n:=a)).le.trans (hA hmem)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H2 := by
  classical
  intro mersenne chains c hc powerful
  obtain ⟨J,hJ⟩ := mersenne c hc powerful
  obtain ⟨L,hL⟩ := chains c hc powerful
  let B := 2*cardFactors c + 2*J + (c.factorization 3+1) + (c.factorization 5+1)
  obtain ⟨A,hA⟩ := exponent_bound c ((L+1)*B) hc
  refine ⟨A, ?_⟩
  intro a S b u ha hs hsub hp balance m hm he _
  subst a
  have hM := hJ m hm ha S hs hsub hp balance
  have hC := hL m hm ha S hs hsub hp balance
  let d := fun q : ℕ => ordCompl[2] (1+q)
  have primes : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have outside : ∀ p ∈ S, ¬p ∣ c :=
    fun p h hd => (hp p h).2 (dvd_mul_of_dvd_right hd _)
  have hd : ∀ q ∈ S, d q ≠ 0 := fun q _ => (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  have supply := odd_demands_divide balance
  let N := S.filter (fun q => d q ∉ S)
  let threes := S.filter (fun q => 3 ∣ d q)
  let fives := S.filter (fun q => 5 ∣ d q)
  let E := (N ∪ threes) ∪ fives
  have boundN := nonordinary_demands hc.pos.ne' primes hd supply
  have bound3 := demand_budget hc.pos.ne' primes hd supply Nat.prime_three
  have bound5 := demand_budget hc.pos.ne' primes hd supply (by decide : Nat.Prime 5)
  have boundE : E.card ≤ B := by
    have u₁ := Finset.card_union_le N threes
    have u₂ := Finset.card_union_le (N ∪ threes) fives
    change E.card ≤ _ at u₂
    change N.card ≤ 2*cardFactors c + 2*(S.filter (fun q => d q = 1)).card at boundN
    change (S.filter (fun q => d q = 1)).card ≤ J at hM
    change threes.card ≤ _ at bound3
    change fives.card ≤ _ at bound5
    dsimp only [B]
    split_ifs at bound3 bound5 <;> omega
  have ordinary (q : ℕ) (hq : q ∈ S) (he : q ∉ E) :
      d q ∈ S ∧ ¬3 ∣ d q ∧ ¬5 ∣ d q := by
    simpa [E,N,threes,fives,hq,not_or] using he
  have count := count_paths (S:=S) (E:=E) (d:=d) (L:=L)
    (fun q h e => (ordinary q h e).1)
    (fun q h r k mem eqn => demand_inj hc.pos.ne' primes outside hd supply h k mem eqn)
    (by
      intro q n path
      apply hC q n
      intro i hi
      obtain ⟨h,e⟩ := Finset.mem_sdiff.mp (path i hi)
      exact ⟨h,(ordinary _ h e).2⟩)
  exact hA _ S (by omega) (count.trans (Nat.mul_le_mul_left _ boundE)) hp balance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2
