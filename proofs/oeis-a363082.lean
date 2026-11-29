import OMAStatements.S_oeis_a363082

/-!
# The divisor-sum inequality on A363082 and its equality cases

Proof and Lean formalization for bdolan02, assisted by Codex (gpt-6.2-astra).
Michael De Vlieger defined A363082. Antti Karttunen proposed the inclusion in
A389216 and asked about the global equality cases in A325977. Max-otc supplied
the A363082 declaration. The unitary divisor formula below is due to adammcarter
in Erdős 1052 reduction R1. Marcusbuffett proved the general non-strict bound in
the merged proofs of A401714 and A401715 (PRs 51029 and 51103).
Yatima1984 also submitted a proof of the A363082 inequality in PR 71244.

Sources: https://oeis.org/A363082 and https://oeis.org/A389216
Statement: https://github.com/lefttosolve2/open-math-agents/pull/61659

Set m = n / rad(n). All primes up to m divide n. For m below 1000, selected
prime factors give an exact finite lower bound for the two divisor sums.
Otherwise the square-times-squarefree decomposition bounds the harmonic sum
by twice the product of 1+1/p over the prime support. This bound and the
explicit contribution from primes up to 997 handle the remaining quotients.

On the larger family A393981, where n/rad(n) is smaller than the least prime
missing from n, the sums total exactly 2n at 1, 4 and 24. Only 24 is in
A363082. The sharpened finite comparison and strict growth of the squarefree
divisor ratio under inclusion of an additional prime give the classification.
The other known global equality cases, 240 and 349440, lie outside A393981.
Giovanni Resta reported that any sixth global solution would exceed 10^12.
Equality question and families: https://oeis.org/A325977, https://oeis.org/A325963,
and https://oeis.org/A393981.
-/

namespace Karttunen
open OMA.S_oeis_a363082 UniqueFactorizationMonoid

/- The unitary prime-power expansion and the lemmas through sum_udiv_eq_prod
are due to @adammcarter in Erdős 1052, reduction R1. -/
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


/-- Every prime at most n / rad(n) is forced into the support under the radical bound. -/
theorem prime_dvd_of_le_quotient {n p : ℕ} (thin : n < q n * rad n)
    (prime : p.Prime) (small : p ≤ n / rad n) : p ∣ n := by
  by_contra absent
  have min_le : q n ≤ p := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬ q ∣ n}) ⟨prime, absent⟩
  have quotient_lt : n / rad n < q n :=
    Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using thin)
  omega

/-- Removing one copy of each prime from a nonsquarefree positive number leaves at least 2. -/
theorem two_le_quotient {n : ℕ} (pos : 0 < n) (nonfree : ¬ Squarefree n) :
    2 ≤ n / rad n := by
  obtain ⟨m, hm⟩ := Nat.prod_primeFactors_dvd n
  change n = rad n * m at hm
  have prod_pos : 0 < rad n := by
    simpa only [rad, ← Nat.radical_eq_prod_primeFactors] using Nat.radical_pos n
  have two_le : 2 ≤ m := by
    by_contra! small
    interval_cases m
    · have zero : n = 0 := by simpa only [Nat.mul_zero] using hm
      omega
    · have eq : n = rad n := by simpa using hm
      have square : Squarefree (rad n) := by
        rw [rad, ← Nat.radical_eq_prod_primeFactors]
        exact squarefree_radical
      exact nonfree (eq.symm ▸ square)
  have cancel : n / rad n = m := by
    calc
      n / rad n = (rad n * m) / rad n :=
        congrArg (· / rad n) hm
      _ = m := Nat.mul_div_cancel_left _ prod_pos
  simpa only [cancel] using two_le

def weight (a : ℕ) : ℚ := 1 + (a : ℚ)⁻¹

def wprod (s : Finset ℕ) : ℚ := ∏ p ∈ s, weight p

lemma weight_one (a : ℕ) : 1 ≤ weight a := by unfold weight; exact le_add_of_nonneg_right (by positivity)
lemma wprod_one (s : Finset ℕ) : 1 ≤ wprod s := Finset.one_le_prod (fun p _ => weight_one p)

lemma wprod_mono {s t : Finset ℕ} (sub : s ⊆ t) : wprod s ≤ wprod t :=
  Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => (weight_one p).trans' zero_le_one)
    (fun p _ _ => weight_one p)

lemma wprod_lt_of_extra {s t : Finset ℕ} (sub : s ⊆ t) {p : ℕ}
    (present : p ∈ t) (absent : p ∉ s) (hp : 0 < p) : wprod s < wprod t := by
  have gain : 1 < weight p := by
    unfold weight
    exact lt_add_of_pos_right _ (by positivity)
  calc
    wprod s < weight p * wprod s :=
      lt_mul_of_one_lt_left (zero_lt_one.trans_le (wprod_one s)) gain
    _ = wprod (insert p s) := by simp [wprod, absent]
    _ ≤ wprod t := wprod_mono (Finset.insert_subset present sub)

lemma squarefree_product {n : ℕ} (hn : n ≠ 0) : sqfreeDivSum n = ∏ p ∈ n.primeFactors, (1+p) := by
  unfold sqfreeDivSum
  rw [Nat.sum_divisors_filter_squarefree hn (f := fun d => d), Finset.prod_one_add,
    UniqueFactorizationMonoid.toFinset_normalizedFactors,
    UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]
  simp only [Finset.prod_val, id_def]

lemma ratio_product (s : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p ∈ s, 0 < f p) :
    (∏ p ∈ s, (1 + f p : ℕ) : ℕ) / ((∏ p ∈ s, f p : ℕ) : ℚ) = ∏ p ∈ s, weight (f p) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold weight
  have h : (f p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
  field_simp
  ring

lemma unit_ratio {n : ℕ} (hn : n ≠ 0) :
    (unitarySum n : ℚ) / n = ∏ p ∈ n.primeFactors, weight (p ^ n.factorization p) := by
  rw [unitarySum, sum_udiv_eq_prod hn]
  convert (ratio_product n.primeFactors (fun p => p ^ n.factorization p)
    (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _)) using 2
  exact_mod_cast Nat.prod_primeFactors_pow_factorization hn

lemma sf_ratio {n m : ℕ} (hn : n ≠ 0) (eqn : n = rad n * m) :
    (sqfreeDivSum n : ℚ) / n = wprod n.primeFactors / m := by
  have castn : (n : ℚ) = (rad n : ℚ) * m := by exact_mod_cast eqn
  rw [squarefree_product hn, castn, ← div_div]
  rw [rad, ratio_product n.primeFactors (fun p => p) (fun _ h => Nat.pos_of_mem_primeFactors h)]
  rfl

lemma power_excess {n m p : ℕ} (hn : n ≠ 0) (eqn : n = rad n * m) (hp : p ∈ n.primeFactors) :
    n.factorization p = 1 + m.factorization p := by
  have hm : m ≠ 0 := fun h => hn (by simpa only [h, Nat.mul_zero] using eqn)
  have hr : rad n ≠ 0 := by rw [rad, ← Nat.radical_eq_prod_primeFactors]; exact radical_ne_zero
  have hrfree : Squarefree (rad n) := by rw [rad, ← Nat.radical_eq_prod_primeFactors]; exact squarefree_radical
  have hprd : p ∣ rad n := Finset.dvd_prod_of_mem id hp
  calc
    n.factorization p = (rad n * m).factorization p := congrArg (fun a : ℕ => a.factorization p) eqn
    _ = 1 + m.factorization p := by rw [Nat.factorization_mul hr hm, Finsupp.add_apply,
      Nat.factorization_eq_one_of_squarefree hrfree (Nat.prime_of_mem_primeFactors hp) hprd]

end Karttunen

namespace Karttunen

lemma invsquare_sum (m : ℕ) :
    (∑ b ∈ Finset.Icc 1 m, ((b : ℚ)⁻¹)^2) ≤ 2 - (m : ℚ)⁻¹ := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ t =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1)]
      have h : (0 : ℚ) < (t : ℚ) + 1 := by positivity
      have step : ((((t : ℚ)+1)+1)⁻¹)^2 ≤ ((t : ℚ)+1)⁻¹ - (((t : ℚ)+1)+1)⁻¹ := by
        field_simp
        nlinarith
      push_cast at ih ⊢
      linarith

lemma harmonic_mono_nat {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)

lemma dyadic_harmonic (k : ℕ) : 1 + (k : ℚ)/2 ≤ harmonic (2^k) := by
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
    let z := 2^k
    have hz : 0 < z := pow_pos (by decide) _
    have hq : (0 : ℚ) < z := by exact_mod_cast hz
    have block : (1/2 : ℚ) ≤ ∑ i ∈ Finset.range z, (↑(z+i+1) : ℚ)⁻¹ := by
      calc
        (1/2 : ℚ) = ∑ _i ∈ Finset.range z, ((z : ℚ)+(z : ℚ))⁻¹ := by simp; field_simp; ring
        _ ≤ _ := Finset.sum_le_sum fun i hi => by
          apply inv_anti₀ (by positivity)
          have := Finset.mem_range.mp hi
          exact_mod_cast (by omega : z+i+1 ≤ z+z)
    rw [pow_succ, Nat.mul_two, harmonic, Finset.sum_range_add]
    change 1 + (↑(k+1) : ℚ)/2 ≤ harmonic z + _
    change 1 + (↑(k+1) : ℚ)/2 ≤ harmonic z + ∑ i ∈ Finset.range z, (↑(z+i+1) : ℚ)⁻¹
    change 1 + (k : ℚ)/2 ≤ harmonic z at ih
    push_cast only [Nat.cast_add, Nat.cast_one] at *
    linarith

/-- Each positive integer is a square times a squarefree product.  Count the
resulting pairs among the subsets of the forced primes and the possible square roots. -/
lemma harmonic_support {m : ℕ} {s : Finset ℕ}
    (forced : ∀ p, p.Prime → p ≤ m → p ∈ s) : harmonic m ≤ 2 * wprod s := by
  classical
  choose a b ha hb fac free using fun i : ℕ => Nat.sq_mul_squarefree_of_pos (Nat.zero_lt_succ i)
  let f (i : ℕ) : Finset ℕ × ℕ := ((a i).primeFactors, b i)
  let g (v : Finset ℕ × ℕ) : ℚ := (∏ p ∈ v.1, (p : ℚ)⁻¹) * ((v.2 : ℚ)⁻¹)^2
  have ev (i : ℕ) : g (f i) = (↑(i+1) : ℚ)⁻¹ := by
    dsimp [f,g]
    rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (free i)]
    have qfac : (b i : ℚ)^2 * a i = ↑(i+1) := by exact_mod_cast fac i
    rw [← qfac, mul_inv_rev, inv_pow]
  have inj : Function.Injective f := by
    intro i j h
    have ha' := congrArg (fun v : Finset ℕ × ℕ => ∏ p ∈ v.1, p) h
    have hb' := congrArg Prod.snd h
    change b i = b j at hb'
    simp only [f, Nat.prod_primeFactors_of_squarefree (free _)] at ha'
    have hi := fac i
    rw [ha', hb', fac j] at hi
    omega
  let D := s.powerset ×ˢ Finset.Icc 1 m
  have sub : (Finset.range m).image f ⊆ D := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have him := Finset.mem_range.mp hi
    have fai : (b i)^2 * a i = i+1 := fac i
    have ha' := ha i
    have hb' := hb i
    have ale : a i ≤ i+1 := Nat.le_of_dvd (by omega) ⟨(b i)^2, by rw [← fai, Nat.mul_comm]⟩
    have ble : b i ≤ i+1 := Nat.le_of_dvd (by omega) ⟨b i * a i, by rw [← fai]; ring⟩
    change ((a i).primeFactors, b i) ∈ s.powerset ×ˢ Finset.Icc 1 m
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_Icc.mpr ⟨hb', ble.trans (by omega)⟩⟩
    intro p hp
    exact forced p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd ha' (Nat.dvd_of_mem_primeFactors hp)).trans (by omega))
  have wexp : (∑ t ∈ s.powerset, ∏ p ∈ t, (p : ℚ)⁻¹) = wprod s := by
    unfold wprod weight
    rw [Finset.prod_one_add]
  calc
    harmonic m = ∑ i ∈ Finset.range m, g (f i) := Finset.sum_congr rfl fun i _ => (ev i).symm
    _ = ∑ x ∈ (Finset.range m).image f, g x := (Finset.sum_image (fun _ _ _ _ h => inj h)).symm
    _ ≤ ∑ x ∈ D, g x := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => by dsimp [g]; positivity)
    _ = wprod s * (∑ b ∈ Finset.Icc 1 m, ((b : ℚ)⁻¹)^2) := by
      rw [← wexp, Finset.sum_mul_sum]
      exact Finset.sum_product _ _ _
    _ ≤ 2 * wprod s := by
      rw [mul_comm]
      gcongr
      · exact (wprod_one s).trans' zero_le_one
      · exact (invsquare_sum m).trans (sub_le_self _ (by positivity))

end Karttunen

namespace Karttunen
open OMA.S_oeis_a363082

def smallPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
def smallSet (m : ℕ) := smallPrimes.filter (· ≤ m)
def upperPower (m p : ℕ) := p * Nat.gcd m (p^10)

/-- Integer cross-products for the normalized sum on the forced primes. -/
def smallBounds (m : ℕ) : ℕ × ℕ :=
  let t := smallSet m
  let a := ∏ p ∈ t, upperPower m p
  let b := ∏ p ∈ t, (1 + upperPower m p)
  let c := ∏ p ∈ t, p
  let d := ∏ p ∈ t, (1 + p)
  (2 * a * c * m, b * c * m + d * a)

def smallNumerical (m : ℕ) : Prop := (smallBounds m).1 ≤ (smallBounds m).2

instance (m : ℕ) : Decidable (smallNumerical m) := by unfold smallNumerical; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
lemma small_numbers_sharp : ∀ i : Fin 999,
    let m := i.val + 1
    (smallBounds m).1 ≤ (smallBounds m).2 ∧
      ((smallBounds m).1 = (smallBounds m).2 → m = 1 ∨ m = 2 ∨ m = 4) := by
  decide +kernel

lemma small_numbers : ∀ i : Fin 998, smallNumerical (i.val+2) := by
  intro i
  exact (small_numbers_sharp ⟨i.val+1, by omega⟩).1

lemma small_members : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel

lemma bound_power {n m p : ℕ} (hn : n ≠ 0) (eqn : n = rad n * m)
    (hm : 0 < m) (small : m < 1000) (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p ≤ upperPower m p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have de : p ^ m.factorization p ∣ m := Nat.ordProj_dvd _ _
  have e_le : m.factorization p ≤ 10 := by
    by_contra! h
    have hpow : 2^10 ≤ p^m.factorization p :=
      (Nat.pow_le_pow_left pp.two_le 10).trans (Nat.pow_le_pow_right pp.pos (by omega))
    have := Nat.le_of_dvd hm de
    omega
  have hd : p ^ m.factorization p ∣ Nat.gcd m (p^10) :=
    Nat.dvd_gcd de (pow_dvd_pow p e_le)
  rw [power_excess hn eqn hp, pow_add, pow_one, upperPower]
  apply Nat.mul_le_mul_left
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hd

lemma fraction_test {a b c d m : ℕ} (ha : 0 < a) (hc : 0 < c) (hm : 0 < m)
    (raw : 2*a*c*m ≤ b*c*m+d*a) : (2 : ℚ) ≤ (b : ℚ)/a + (d : ℚ)/c/m := by
  have h : (2 : ℚ)*a*c*m ≤ (b : ℚ)*c*m+(d : ℚ)*a := by exact_mod_cast raw
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  field_simp
  nlinarith only [h]

lemma small_inequality_cases {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (small : m < 1000)
    (eqn : n = rad n * m) (forced : ∀ p, p.Prime → p ≤ m → p ∈ n.primeFactors) :
    2 * n ≤ unitarySum n + sqfreeDivSum n ∧
      (unitarySum n + sqfreeDivSum n = 2 * n → n = 1 ∨ n = 4 ∨ n = 24) := by
  let t := smallSet m
  have hp {p} (h : p ∈ t) : p.Prime := small_members p (Finset.mem_filter.mp h).1
  have sub : t ⊆ n.primeFactors := fun p h => forced p (hp h) (Finset.mem_filter.mp h).2
  have hpos {p} (h : p ∈ t) : 0 < upperPower m p :=
    Nat.mul_pos (hp h).pos (Nat.gcd_pos_of_pos_left _ (by omega))
  have umo : (∏ p ∈ t, weight (upperPower m p)) ≤ (unitarySum n : ℚ) / n := by
    rw [unit_ratio hn.ne']
    calc
      _ ≤ ∏ p ∈ t, weight (p ^ n.factorization p) := by
        refine Finset.prod_le_prod (fun p _ => (weight_one _).trans' zero_le_one) (fun p hx => ?_)
        unfold weight
        apply add_le_add (le_refl _)
        apply inv_anti₀ (by exact_mod_cast pow_pos (hp hx).pos (n.factorization p))
        exact_mod_cast bound_power hn.ne' eqn (by omega) small (sub hx)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => (weight_one _).trans' zero_le_one)
        (fun _ _ _ => weight_one _)
  have smo : wprod t / m ≤ (sqfreeDivSum n : ℚ) / n := by
    rw [sf_ratio hn.ne' eqn]
    exact div_le_div_of_nonneg_right (wprod_mono sub) (by positivity)
  have raw := small_numbers_sharp (⟨m-1, by omega⟩ : Fin 999)
  have eqm : m - 1 + 1 = m := by omega
  dsimp only at raw
  rw [eqm] at raw
  have finite : (2 : ℚ) ≤ (∏ p ∈ t, weight (upperPower m p)) + wprod t / m := by
    rw [← ratio_product t (upperPower m) (fun _ h => hpos h)]
    unfold wprod
    rw [← ratio_product t (fun p => p) (fun _ h => (hp h).pos)]
    exact fraction_test (Finset.prod_pos (fun _ h => hpos h))
      (Finset.prod_pos (fun _ h => (hp h).pos)) hm raw.1
  have total := finite.trans (add_le_add umo smo)
  rw [← add_div] at total
  have h := (le_div_iff₀ (by exact_mod_cast hn : (0 : ℚ) < n)).mp total
  refine ⟨by exact_mod_cast h, ?_⟩
  intro equal
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have total_eq : (unitarySum n : ℚ)/n + (sqfreeDivSum n : ℚ)/n = 2 := by
    rw [← add_div, ← Nat.cast_add, equal, Nat.cast_mul]
    field_simp
    norm_num
  have tight : (∏ p ∈ t, weight (upperPower m p)) + wprod t / m = 2 := by
    linarith only [finite, umo, smo, total_eq]
  have factors : n.primeFactors = t := by
    have same : wprod t / m = (sqfreeDivSum n : ℚ) / n := by
      linarith only [finite, umo, smo, total_eq]
    rw [sf_ratio hn.ne' eqn] at same
    have weq := (div_left_inj' hmq.ne').mp same
    apply Finset.Subset.antisymm _ sub
    intro p present
    by_contra absent
    exact (wprod_lt_of_extra sub present absent (Nat.pos_of_mem_primeFactors present)).ne weq
  have raw_eq : (smallBounds m).1 = (smallBounds m).2 := by
    rw [← ratio_product t (upperPower m) (fun _ h => hpos h)] at tight
    unfold wprod at tight
    rw [← ratio_product t (fun p => p) (fun _ h => (hp h).pos)] at tight
    let a := ∏ p ∈ t, upperPower m p
    let b := ∏ p ∈ t, (1 + upperPower m p)
    let c := ∏ p ∈ t, p
    let d := ∏ p ∈ t, (1 + p)
    change (b : ℚ)/a + (d : ℚ)/c/m = 2 at tight
    have ha : 0 < a := Finset.prod_pos (fun _ h => hpos h)
    have hc : 0 < c := Finset.prod_pos (fun _ h => (hp h).pos)
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hc' : (0 : ℚ) < c := by exact_mod_cast hc
    field_simp at tight
    change 2*a*c*m = b*c*m+d*a
    exact_mod_cast (by nlinarith only [tight] :
      (2:ℚ)*a*c*m = (b:ℚ)*c*m+(d:ℚ)*a)
  have exact_n : n = (∏ p ∈ smallSet m, p) * m := by
    simpa only [rad, factors] using eqn
  rcases raw.2 raw_eq with rfl | rfl | rfl
  · exact Or.inl (exact_n.trans (by decide +kernel))
  · exact Or.inr (Or.inl (exact_n.trans (by decide +kernel)))
  · exact Or.inr (Or.inr (exact_n.trans (by decide +kernel)))

lemma small_inequality {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (small : m < 1000)
    (eqn : n = rad n * m) (forced : ∀ p, p.Prime → p ≤ m → p ∈ n.primeFactors) :
    2 * n ≤ unitarySum n + sqfreeDivSum n :=
  (small_inequality_cases hn (by omega) small eqn forced).1

end Karttunen

namespace Karttunen

def firstTen : Finset ℕ := {2,3,5,7,11,13,17,19,23,29}

def testPrimes : Finset ℕ := ([
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997 ] : List ℕ).toFinset

lemma prime_small_complete : ∀ i : Fin 31, i.val.Prime → i.val ∈ firstTen := by decide +kernel

lemma firstTen_bound : wprod firstTen < 4 := by decide +kernel

/-- The product of the primes through 31 detects every composite from 2 to 997. -/
lemma test_members {p : ℕ} (mem : p ∈ testPrimes) : p.Prime ∧ p ≤ 997 := by
  have data : ∀ x ∈ testPrimes, 2 ≤ x ∧ x ≤ 997 ∧ ((x ≤ 31 ∧ x.Prime) ∨ x.Coprime 200560490130) := by
    decide +kernel
  obtain ⟨lo, hi, cert⟩ := data p mem
  refine ⟨?_, hi⟩
  rcases cert with h | cop
  · exact h.2
  by_contra comp
  have bound := Nat.minFac_sq_le_self (by omega : 0 < p) comp
  have ble : p.minFac < 32 := by nlinarith
  have divides : ∀ i : Fin 32, i.val.Prime → i.val ∣ 200560490130 := by decide +kernel
  have prime := Nat.minFac_prime (by omega : p ≠ 1)
  have both := Nat.dvd_gcd (Nat.minFac_dvd p) (divides ⟨_, ble⟩ prime)
  rw [cop.gcd_eq_one] at both
  exact prime.not_dvd_one both

set_option maxRecDepth 16000 in
lemma test_bound : (15:ℚ)/2 ≤ wprod testPrimes := by
  unfold wprod
  rw [← ratio_product testPrimes (fun p => p) (fun _ h => (test_members h).1.pos)]
  have nz : (0 : ℚ) < (∏ p ∈ testPrimes, p : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun _ h => (test_members h).1.pos)
  apply (le_div_iff₀ nz).mpr
  have cert : 15 * (∏ p ∈ testPrimes, p) ≤ 2 * (∏ p ∈ testPrimes, (1+p)) := by decide +kernel
  have h : (15:ℚ) * ((∏ p ∈ testPrimes, p : ℕ) : ℚ) ≤
      2 * ((∏ p ∈ testPrimes, (1+p) : ℕ) : ℚ) := by exact_mod_cast cert
  linarith

/-- For the chosen subset of the ten small primes and the count of larger primes,
test the lower bound 15/2 or the dyadic harmonic bound, in integer arithmetic. -/
def maskCondition (s : Finset ℕ) (j : ℕ) : Prop :=
  let r := ∏ p ∈ s, p
  let v := ∏ p ∈ s, (1+p)
  4*v*(30+j) ≤ 15*30*r ∨ 8*v*(30+j) ≤ (2+Nat.log2 r+4*j)*30*r

instance (s : Finset ℕ) (j : ℕ) : Decidable (maskCondition s j) := by
  unfold maskCondition
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma masks : ∀ s ∈ firstTen.powerset, ∀ j : Fin 11, maskCondition s j.val := by
  decide +kernel

end Karttunen

namespace Karttunen
open OMA.S_oeis_a363082

/-- Distinct integers at least 30 maximize this product when they are consecutive. -/
lemma tail_weight (s : Finset ℕ) (h : ∀ p ∈ s, 30 ≤ p) :
    wprod s ≤ (30 + (s.card : ℚ)) / 30 := by
  induction s using Finset.induction_on_max with
  | empty => norm_num [wprod]
  | insert a s greater ih =>
    have ha : 30 ≤ a := h _ (Finset.mem_insert_self _ _)
    have hs : ∀ p ∈ s, 30 ≤ p := fun p hx => h p (Finset.mem_insert_of_mem hx)
    have absent : a ∉ s := fun h => (lt_irrefl _) (greater _ h)
    have incl : s ⊆ Finset.Ico 30 a :=
      fun p hx => Finset.mem_Ico.mpr ⟨hs p hx, greater p hx⟩
    have card := Finset.card_le_card incl
    rw [Nat.card_Ico] at card
    have hq : (30:ℚ) + s.card ≤ a := by exact_mod_cast (by omega : 30+s.card ≤ a)
    have lpos : (0:ℚ) < 30+s.card := by positivity
    have wa : weight a ≤ 1 + (30 + (s.card : ℚ))⁻¹ :=
      add_le_add (le_refl _) (inv_anti₀ lpos hq)
    rw [wprod, Finset.prod_insert absent, Finset.card_insert_of_notMem absent]
    calc
      weight a * wprod s ≤ _ := mul_le_mul wa (ih hs) (le_trans zero_le_one (wprod_one _))
        (le_trans zero_le_one (le_add_of_nonneg_right (by positivity)))
      _ = _ := by push_cast; field_simp; ring

/-- The full support product is paid for by the unitary ratio and the primes dividing m. -/
lemma support_le_unit {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (eqn : n = rad n * m) :
    wprod n.primeFactors ≤ ((unitarySum n : ℚ)/n) * wprod m.primeFactors := by
  have hd : m ∣ n := ⟨rad n, eqn.trans (Nat.mul_comm _ _)⟩
  have sub := Nat.primeFactors_mono hd hn
  let t := n.primeFactors \ m.primeFactors
  have lower : wprod t ≤ (unitarySum n : ℚ) / n := by
    rw [unit_ratio hn]
    calc
      wprod t = ∏ p ∈ t, weight (p^n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨pn, pm⟩ := Finset.mem_sdiff.mp hp
        have nd : ¬ p ∣ m := fun hp' => pm (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pn, hp', hm⟩)
        rw [power_excess hn eqn pn, Nat.factorization_eq_zero_of_not_dvd nd]
        simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
        (fun _ _ => (weight_one _).trans' zero_le_one) (fun _ _ _ => weight_one _)
  calc
    wprod n.primeFactors = wprod t * wprod m.primeFactors := (Finset.prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right lower ((wprod_one _).trans' zero_le_one)

lemma mask_to_rat {r v j : ℕ} (pos : 0 < r)
    (h : 4*v*(30+j) ≤ 15*30*r ∨ 8*v*(30+j) ≤ (2+Nat.log2 r+4*j)*30*r) :
    2*((v:ℚ)/r)*((30+j)/30) ≤ 15/2 ∨
    4*((v:ℚ)/r)*((30+j)/30) ≤ 1+((Nat.log2 r:ℚ)+4*j)/2 := by
  have hr : (0:ℚ) < r := by exact_mod_cast pos
  rcases h with h|h
  · left
    have q : 4*(v:ℚ)*(30+j) ≤ 15*30*r := by exact_mod_cast h
    field_simp
    nlinarith only [q]
  · right
    have q : 8*(v:ℚ)*(30+j) ≤ (2+(Nat.log2 r:ℚ)+4*j)*30*r := by exact_mod_cast h
    field_simp
    nlinarith only [q]

lemma large_unitary {n m : ℕ} (hn : 0 < n) (hm : 1000 ≤ m)
    (eqn : n = rad n * m) (forced : ∀ p, p.Prime → p ≤ m → p ∈ n.primeFactors) :
    2 * n ≤ unitarySum n := by
  let s := m.primeFactors ∩ firstTen
  let t := m.primeFactors \ s
  let j := t.card
  let r := ∏ p ∈ s, p
  have sub : s ⊆ m.primeFactors := Finset.inter_subset_left
  have subten : s ⊆ firstTen := Finset.inter_subset_right
  have rpos : 0 < r := Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors (sub hp))
  have big : ∀ p ∈ t, 30 ≤ p := by
    intro p hp
    have hh := Finset.mem_sdiff.mp hp
    by_contra! lt
    have inTen := prime_small_complete ⟨p, by omega⟩ (Nat.prime_of_mem_primeFactors hh.1)
    exact hh.2 (Finset.mem_inter.mpr ⟨hh.1, inTen⟩)
  have cost : wprod m.primeFactors ≤ wprod s * ((30+(j:ℚ))/30) := by
    calc
      wprod m.primeFactors = wprod t * wprod s := (Finset.prod_sdiff sub).symm
      _ ≤ ((30+(j:ℚ))/30)*wprod s := mul_le_mul_of_nonneg_right (tail_weight _ big) ((wprod_one _).trans' zero_le_one)
      _ = _ := mul_comm _ _
  have span : 2^(Nat.log2 r+4*j) ≤ m := by
    have htail : 16^j ≤ ∏ p ∈ t, p := by
      calc
        16^j = ∏ _p ∈ t, 16 := by simp [j]
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (by omega : 16 ≤ 30).trans (big p hp))
    rw [pow_add, pow_mul]
    calc
      2^r.log2*(2^4)^j ≤ r*(∏ p ∈ t, p) := Nat.mul_le_mul (Nat.log2_self_le rpos.ne') htail
      _ = ∏ p ∈ m.primeFactors, p := by rw [mul_comm]; exact Finset.prod_sdiff sub
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  have hlo := (dyadic_harmonic (r.log2+4*j)).trans (harmonic_mono_nat span)
  push_cast at hlo
  have hupper := harmonic_support forced
  have fixed : (15:ℚ)/2 ≤ wprod n.primeFactors := test_bound.trans (wprod_mono (fun p hp =>
    forced p (test_members hp).1 ((test_members hp).2.trans (by omega))))
  have two : 2*wprod m.primeFactors ≤ wprod n.primeFactors := by
    by_cases hj : j < 11
    · have h := masks s (Finset.mem_powerset.mpr subten) ⟨j,hj⟩
      have bounds := mask_to_rat rpos h
      have eqw : ((∏ p ∈ s, (1+p) : ℕ) : ℚ)/r = wprod s :=
        ratio_product s (fun p => p) (fun _ hp => Nat.pos_of_mem_primeFactors (sub hp))
      rw [eqw] at bounds
      rcases bounds with q|q
      · linarith
      · linarith
    · have maxw := (wprod_mono subten).trans firstTen_bound.le
      have pos : (0:ℚ) ≤ (30+(j:ℚ))/30 :=
        div_nonneg (add_nonneg (by norm_num) (Nat.cast_nonneg j)) (by norm_num)
      have bound := cost.trans (mul_le_mul_of_nonneg_right maxw pos)
      have h11 : (11:ℚ) ≤ j := by exact_mod_cast (by omega : 11 ≤ j)
      have hlog : (0:ℚ) ≤ r.log2 := Nat.cast_nonneg _
      linarith
  have posD : 0 < wprod m.primeFactors := lt_of_lt_of_le zero_lt_one (wprod_one _)
  have hu := le_of_mul_le_mul_right (two.trans (support_le_unit hn.ne' (by omega) eqn)) posD
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  exact_mod_cast (le_div_iff₀ hnq).mp hu

lemma large_inequality {n m : ℕ} (hn : 0 < n) (hm : 1000 ≤ m)
    (eqn : n = rad n * m) (forced : ∀ p, p.Prime → p ≤ m → p ∈ n.primeFactors) :
    2 * n ≤ unitarySum n + sqfreeDivSum n :=
  (large_unitary hn hm eqn forced).trans (Nat.le_add_right _ _)

theorem a363082_inclusion (n : ℕ) (hn : InA363082 n) :
    Even n ∧ (¬ Squarefree n ∧ 2*n ≤ unitarySum n + sqfreeDivSum n) := by
  obtain ⟨pos, nonfree, _, thin⟩ := hn
  let m := n / OMA.S_oeis_a363082.rad n
  have eqn : n = OMA.S_oeis_a363082.rad n * m := (Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)).symm
  have hm : 2 ≤ m := Karttunen.two_le_quotient pos nonfree
  have forced (p : ℕ) (pp : p.Prime) (hp : p ≤ m) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, Karttunen.prime_dvd_of_le_quotient thin pp hp, pos.ne'⟩
  refine ⟨even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors (forced 2 Nat.prime_two hm)), nonfree, ?_⟩
  by_cases small : m < 1000
  · exact Karttunen.small_inequality pos hm small eqn forced
  · exact Karttunen.large_inequality pos (by omega) eqn forced

/-- Equality in the divisor-sum bound on A393981. -/
theorem equality_cases {n : ℕ} (hn : 0 < n) (thin : n / rad n < q n) :
    unitarySum n + sqfreeDivSum n = 2*n ↔ n = 1 ∨ n = 4 ∨ n = 24 := by
  let m := n / rad n
  have eqn : n = rad n * m := (Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)).symm
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 =>
    hn.ne' (by simpa only [h0, mul_zero] using eqn)
  have forced (p : ℕ) (pp : p.Prime) (hp : p ≤ m) : p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨pp, ?_, hn.ne'⟩
    by_contra absent
    have least : q n ≤ p := Nat.sInf_le (s := {p : ℕ | p.Prime ∧ ¬ p ∣ n}) ⟨pp, absent⟩
    exact (not_lt_of_ge (least.trans hp)) thin
  constructor
  · intro equal
    by_cases small : m < 1000
    · exact (small_inequality_cases hn hm small eqn forced).2 equal
    · have bound := large_unitary hn (by omega) eqn forced
      have pos : 0 < sqfreeDivSum n := by
        rw [squarefree_product hn.ne']
        exact Finset.prod_pos (fun _ _ => by omega)
      omega
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- A finite divisibility check for membership of the three witnesses in A393981. -/
private theorem below_missing {n p : ℕ} (witness : p.Prime ∧ ¬ p ∣ n)
    (small : ∀ i : Fin (n / rad n + 1), i.val.Prime → i.val ∣ n) :
    n / rad n < q n := by
  have spec : (q n).Prime ∧ ¬ q n ∣ n :=
    Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ n}) ⟨p, witness⟩
  by_contra! h
  exact spec.2 (small ⟨q n, by omega⟩ spec.1)

/-- The exact intersection of A393981 with Karttunen's equality sequence A325963. -/
theorem a393981_intersection (n : ℕ) :
    (0 < n ∧ n / rad n < q n ∧ unitarySum n + sqfreeDivSum n = 2*n) ↔
      n = 1 ∨ n = 4 ∨ n = 24 := by
  constructor
  · rintro ⟨pos, thin, equal⟩
    exact (equality_cases pos thin).mp equal
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, below_missing (p := 2) (by decide) (by decide +kernel), by decide +kernel⟩
    · exact ⟨by decide, below_missing (p := 3) (by decide) (by decide +kernel), by decide +kernel⟩
    · exact ⟨by decide, below_missing (p := 5) (by decide) (by decide +kernel), by decide +kernel⟩

/-- The unique equality case under the original A363082 membership conditions. -/
theorem a363082_intersection (n : ℕ) :
    (InA363082 n ∧ unitarySum n + sqfreeDivSum n = 2*n) ↔ n = 24 := by
  constructor
  · rintro ⟨⟨pos, nonfree, nonpower, thin⟩, equal⟩
    have below : n / rad n < q n := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using thin)
    rcases (equality_cases pos below).mp equal with rfl | rfl | h
    · exact (nonfree (by decide +kernel)).elim
    · have pp : IsPrimePow (4 : ℕ) := by rw [isPrimePow_iff_card_primeFactors_eq_one]; decide +kernel
      exact (nonpower pp).elim
    · exact h
  · rintro rfl
    obtain ⟨pos, thin, equal⟩ := (a393981_intersection 24).mpr (Or.inr (Or.inr rfl))
    exact ⟨⟨pos, by decide +kernel, by rw [isPrimePow_iff_card_primeFactors_eq_one]; decide +kernel,
      (Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < rad 24)).mp thin⟩, equal⟩

theorem strict_on_a363082 {n : ℕ} (mem : InA363082 n) :
    2*n < unitarySum n + sqfreeDivSum n ↔ n ≠ 24 := by
  have lower := (a363082_inclusion n mem).2.2
  have equal_iff : unitarySum n + sqfreeDivSum n = 2*n ↔ n = 24 := by
    simpa only [mem, true_and] using a363082_intersection n
  omega

end Karttunen

theorem OMA.solution : type_of% @OMA.S_oeis_a363082.main := by
  exact Karttunen.a363082_inclusion
