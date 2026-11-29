import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3

/-!
# Upper suppliers with bounded multiplicative order

Each upper prime t occurs to the first power in the unitary balance. It has
a unique odd source p. Half the multiplicative order of p modulo t is an odd
divisor m of both the source exponent and (t-1)/2, with t dividing p^m+1.
Lifting the exponent excludes t from the exponent of its source.

For p and m at most q, the prime divisors of the numbers p^m+1 give at most
(q+1)^2*(q^2+1) possible upper primes. Taking the odd part of t+1 can only
decrease the cardinality.
The remaining hypotheses concern small sources of large order, and large
sources. They are open bounds. The argument uses the unitary product identity
from the merged ancestor. The nonsquare obstruction at the upper prime was
also observed by sarrazola in event note 282394.
-/

-- uses note #282394

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R1

open Classical Finset

/-- Count targets whose upper witness has a small source but a large half-order. -/
def H1 : Prop := ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2*q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
        ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1) ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ t ∣ p ^ n.factorization p + 1 ∧ ¬ t ∣ n.factorization p ∧
          (∀ u ∈ n.primeFactors, t ∣ u ^ n.factorization u + 1 → u = p) ∧
          ∃ m : ℕ, Odd m ∧ m ∣ n.factorization p ∧ m ∣ (t-1)/2 ∧
            t ∣ p^m+1 ∧ orderOf (p : ZMod t) = 2*m ∧ p ≤ q ∧ q < m)).card ≤ B

/-- Count targets whose upper witness is supplied by a prime larger than q. -/
def H2 : Prop := ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2*q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
        ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1) ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ t ∣ p ^ n.factorization p + 1 ∧ ¬ t ∣ n.factorization p ∧
          (∀ u ∈ n.primeFactors, t ∣ u ^ n.factorization u + 1 → u = p) ∧
          ∃ m : ℕ, Odd m ∧ m ∣ n.factorization p ∧ m ∣ (t-1)/2 ∧
            t ∣ p^m+1 ∧ orderOf (p : ZMod t) = 2*m ∧ q < p)).card ≤ B

/-- An upper prime whose exponent is one receives its entire valuation
from a single factor of the unitary divisor sum. -/
theorem upper_unique_source {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (htn : t ∈ n.primeFactors) (ht1 : n.factorization t = 1) (ht8 : 8 ∣ t+1) :
    ∃ p ∈ n.primeFactors, t ∣ p ^ n.factorization p + 1 ∧
      ∀ u ∈ n.primeFactors, t ∣ u ^ n.factorization u + 1 → u = p := by
  classical
  have ht := Nat.prime_of_mem_primeFactors htn
  have htnz := hn.2.ne'
  have ht2 : t ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 8 ∣ 2+1) ht8
  let F (p : ℕ) := 1 + p ^ n.factorization p
  have balance : ∏ p ∈ n.primeFactors, F p = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hF (p : ℕ) : F p ≠ 0 := by simp [F]
  have hsum := congrArg (fun x : ℕ => x.factorization t) balance
  change (∏ p ∈ n.primeFactors, F p).factorization t = (2*n).factorization t at hsum
  rw [Nat.factorization_prod_apply (fun p _ => hF p),
      Nat.factorization_mul (by decide : 2 ≠ 0) htnz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun d =>
        ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp d)), zero_add, ht1] at hsum
  have hd : t ∣ ∏ p ∈ n.primeFactors, F p := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors htn) 2
  obtain ⟨p,hp,hdp⟩ := (ht.prime.dvd_finsetProd_iff F).mp hd
  refine ⟨p, hp, by simpa only [F, Nat.add_comm 1] using hdp, ?_⟩
  intro u hu hdu
  by_contra hne
  have huval := ht.factorization_pos_of_dvd (hF u)
    (show t ∣ F u by simpa only [F, Nat.add_comm 1] using hdu)
  have hpval := ht.factorization_pos_of_dvd (hF p) hdp
  rw [← Finset.sum_erase_add _ _ hp] at hsum
  have hle := Finset.single_le_sum (f := fun i => (F i).factorization t)
    (fun i _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,hu⟩ : u ∈ n.primeFactors.erase p)
  omega

lemma upper_supplier_order {p e t : ℕ} (ht : t.Prime) (h8 : 8 ∣ t+1)
    (hd : t ∣ p^e+1) :
    ∃ m : ℕ, Odd m ∧ m ∣ e ∧ m ∣ (t-1)/2 ∧ t ∣ p^m+1 ∧
      2*m = orderOf (p : ZMod t) := by
  haveI : Fact t.Prime := ⟨ht⟩
  have h2 : t ≠ 2 := by omega
  have he : e ≠ 0 := by
    rintro rfl
    have hh : t ∣ 2 := by simpa using hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  let a : ZMod t := p
  have ha : a^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hne : a ≠ 0 := by
    intro h
    simpa [h,zero_pow he] using ha
  have hfull : orderOf a ∣ t-1 := ZMod.orderOf_dvd_card_sub_one hne
  have hmid : orderOf (a^e) = 2 := (CharP.orderOf_eq_two_iff t h2).2 ha
  let m := Nat.gcd (orderOf a) e
  have hmD : m ∣ orderOf a := Nat.gcd_dvd_left _ _
  have hmE : m ∣ e := Nat.gcd_dvd_right _ _
  have hdiv : orderOf a / m = 2 := by simpa [m,orderOf_pow' a he] using hmid
  have ho : 2*m = orderOf a := by
    rw [← hdiv]
    exact Nat.div_mul_cancel hmD
  have hm0 : m ≠ 0 := fun hm => he (by simpa [hm] using hmE)
  have hmT : m ∣ (t-1)/2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [ho, show 2*((t-1)/2) = t-1 by omega]
    exact hfull
  have hmOdd : Odd m := Odd.of_dvd_nat (show Odd ((t-1)/2) from
    ⟨t/4, by omega⟩) hmT
  have hmNeg : a^m = -1 := (CharP.orderOf_eq_two_iff t h2).1 (by
    rw [orderOf_pow_of_dvd hm0 hmD, hdiv])
  refine ⟨m, hmOdd, hmE, hmT, ?_, ho⟩
  apply (ZMod.natCast_eq_zero_iff _ _).1
  push_cast
  change a^m+1 = 0
  simp [hmNeg]

lemma nonsource_of_square {t : ℕ} (ht : t.Prime) (h7 : t % 8 = 7)
    {v : ℕ} (hv : IsSquare (v : ZMod t)) : ¬ t ∣ v + 1 := by
  haveI : Fact (Nat.Prime t) := ⟨ht⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (v + 1) t).mpr h
  push_cast at hz
  have he : (v : ZMod t) = -1 := by linear_combination hz
  rw [he] at hv
  have := ZMod.exists_sq_eq_neg_one_iff.mp hv
  omega

lemma binary_nonsource {t : ℕ} (ht : t.Prime) (h7 : t % 8 = 7) (b : ℕ) :
    ¬ t ∣ 2 ^ b + 1 := by
  haveI : Fact (Nat.Prime t) := ⟨ht⟩
  apply nonsource_of_square ht h7
  push_cast
  exact ((ZMod.exists_sq_eq_two_iff (p := t) (by omega)).mpr (Or.inr h7)).pow b

/-- Every odd prime divisor of a shifted power occurs more often in the
shifted power than in the exponent. -/
theorem source_valuation_gt_exponent {t u e : ℕ} (ht : t.Prime) (hodd : Odd t)
    (hd : t ∣ 1 + u ^ e) :
    e.factorization t < (1 + u ^ e).factorization t := by
  let : Fact t.Prime := ⟨ht⟩
  obtain ⟨m, hm⟩ : t ^ padicValNat t e ∣ e := pow_padicValNat_dvd
  have he : (u ^ m) ^ (t ^ padicValNat t e) = u ^ e := by
    rw [← pow_mul, Nat.mul_comm, ← hm]
  have hred : t ∣ u ^ m + 1 := by
    have hmod := (ZMod.natCast_eq_zero_iff (1 + u ^ e) t).2 hd
    rw [← he] at hmod
    push_cast at hmod
    rw [ZMod.pow_card_pow] at hmod
    apply (ZMod.natCast_eq_zero_iff (u ^ m + 1) t).1
    push_cast
    rwa [add_comm]
  have hunit : ¬ t ∣ u ^ m := fun h => ht.not_dvd_one ((Nat.dvd_add_iff_right h).2 hred)
  have hbase := (ht.dvd_iff_one_le_factorization (by omega : u ^ m + 1 ≠ 0)).1 hred
  rw [Nat.factorization_def _ ht] at hbase
  have hlift := padicValNat.pow_add_pow hodd hred hunit (hodd.pow : Odd (t ^ padicValNat t e))
  rw [one_pow, he, padicValNat.prime_pow] at hlift
  rw [Nat.factorization_def _ ht, Nat.factorization_def _ ht, add_comm 1]
  omega

/-- An odd prime supplied with valuation one is coprime to the exponent
of its source. -/
theorem source_exponent_not_dvd {t u e : ℕ} (ht : t.Prime) (hodd : Odd t)
    (hv : (1 + u ^ e).factorization t = 1) : ¬ t ∣ e := by
  have hd := (ht.dvd_iff_one_le_factorization (by omega : 1 + u ^ e ≠ 0)).2 hv.ge
  have h := source_valuation_gt_exponent ht hodd hd
  intro hte
  rcases Nat.eq_zero_or_pos e with he | he
  · subst e
    simp only [pow_zero] at hd
    have ht2 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd
    exact (by decide : ¬ Odd 2) (ht2 ▸ hodd)
  · have hpos := (ht.dvd_iff_one_le_factorization he.ne').1 hte
    omega


/-- A shared odd prime divisor of the exponent and the shifted power
divides the shifted power at least twice. -/
theorem source_square_dvd {t u e : ℕ} (ht : t.Prime) (hodd : Odd t)
    (hte : t ∣ e) (hd : t ∣ 1 + u ^ e) : t ^ 2 ∣ 1 + u ^ e := by
  have hone := (ht.dvd_iff_one_le_factorization (by omega : 1 + u ^ e ≠ 0)).1 hd
  apply (ht.pow_dvd_iff_le_factorization (by omega : 1 + u ^ e ≠ 0)).2
  by_contra! hh
  have hh' : (1 + u ^ e).factorization t = 1 := by omega
  exact source_exponent_not_dvd ht hodd hh' hte

lemma small_source_pool_bound (q : ℕ) :
    (((Finset.range (q+1)).biUnion (fun p =>
      (Finset.range (q+1)).biUnion (fun m => (p^m+1).primeFactors))).card)
      ≤ (q+1)^2*(q^2+1) := by
  have hcell (p m : ℕ) (hp : p ≤ q) (hm : m ≤ q) :
      (p ^ m + 1).primeFactors.card ≤ q ^ 2 + 1 := by
    have hrad (x : ℕ) (hx : 0 < x) : 2 ^ x.primeFactors.card ≤ x := by
      calc
        2 ^ x.primeFactors.card = ∏ _p ∈ x.primeFactors, (2 : ℕ) := by simp
        _ ≤ ∏ t ∈ x.primeFactors, t :=
          Finset.prod_le_prod' (fun t ht => (Nat.prime_of_mem_primeFactors ht).two_le)
        _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
    have hbase : p ≤ 2 ^ q := hp.trans (Nat.lt_two_pow_self : q < 2 ^ q).le
    have hpow : p ^ m ≤ 2 ^ (q ^ 2) := calc
      p ^ m ≤ (2 ^ q) ^ m := Nat.pow_le_pow_left hbase m
      _ = 2 ^ (q * m) := (pow_mul 2 q m).symm
      _ ≤ 2 ^ (q ^ 2) := by
        apply Nat.pow_le_pow_right (by decide)
        simpa [pow_two] using Nat.mul_le_mul_left q hm
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    calc
      2 ^ (p ^ m + 1).primeFactors.card ≤ p ^ m + 1 := hrad _ (by omega)
      _ ≤ 2 ^ (q ^ 2 + 1) := by
        rw [pow_succ]
        have : 0 < 2 ^ (q ^ 2) := Nat.two_pow_pos _
        omega
  have h := Finset.card_biUnion_le_card_mul (Finset.range (q+1))
    (fun p => (Finset.range (q+1)).biUnion (fun m => (p^m+1).primeFactors))
    ((q+1)*(q^2+1)) (by
      intro p hp
      simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul
        (Finset.range (q+1)) (fun m => (p^m+1).primeFactors) (q^2+1) (by
          intro m hm
          exact hcell p m (by simpa using hp) (by simpa using hm)))
  simpa [pow_two, Nat.mul_assoc] using h

/-- The odd part of the upper shift recovers the counted target. -/
lemma paired_projection {s t a k r : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hl : s+1 = 2^a*r) (hu : t+1 = 4^(k+1)*(s+1)) :
    ordCompl[2] (t+1) = r := by
  have hfour : (4:ℕ)^(k+1) = 2^(2*(k+1)) := by rw [pow_mul]; rfl
  have htwo : ¬2 ∣ r := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp d
    omega
  rw [hu,hl,hfour,← Nat.mul_assoc,← pow_add,
      Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two htwo]

theorem tail_source {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : t ∈ n.primeFactors) (he : n.factorization t = 1) (h8 : 8 ∣ t+1) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ t ∣ p ^ n.factorization p + 1 ∧ ¬ t ∣ n.factorization p ∧
      (∀ u ∈ n.primeFactors, t ∣ u ^ n.factorization u + 1 → u = p) ∧
      ∃ m : ℕ, Odd m ∧ m ∣ n.factorization p ∧ m ∣ (t-1)/2 ∧
        t ∣ p^m+1 ∧ orderOf (p : ZMod t) = 2*m := by
  have hprime := Nat.prime_of_mem_primeFactors ht
  have hodd : Odd t := ⟨t / 2, by omega⟩
  obtain ⟨p, hp, hd, huniq⟩ := upper_unique_source hn ht he h8
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact binary_nonsource hprime (by omega) _ hd
  have hcop : ¬ t ∣ n.factorization p := by
    intro hte
    have hs := source_square_dvd hprime hodd hte (by simpa only [Nat.add_comm 1] using hd : t ∣ 1 + p ^ n.factorization p)
    have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have dv := hs.trans (Finset.dvd_prod_of_mem (fun u => 1 + u ^ n.factorization u) hp)
    rw [bal] at dv
    have nc : ¬ t ∣ 2 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h
      omega
    have hrpt := ((hprime.coprime_iff_not_dvd.mpr nc).pow_left 2).dvd_of_dvd_mul_left dv
    have := (hprime.pow_dvd_iff_le_factorization hn.2.ne').1 hrpt
    omega
  obtain ⟨m,hm,hem,htm,hdiv,hord⟩ := upper_supplier_order hprime h8 hd
  exact ⟨p,hp,hp2,hd,hcop,huniq,m,hm,hem,htm,hdiv,hord.symm⟩

/-- Bounded sources with bounded half-order contribute at most (q+1)^2*(q^2+1) targets. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3.H2 := by
  classical
  intro hsmall hlarge q
  obtain ⟨A,hA⟩ := hsmall q
  obtain ⟨B,hB⟩ := hlarge q
  let pool := (range (q+1)).biUnion (fun p =>
    (range (q+1)).biUnion (fun m => (p^m+1).primeFactors))
  let projected := pool.image (fun t => ordCompl[2] (t+1))
  have hpool : pool.card ≤ (q+1)^2*(q^2+1) := small_source_pool_bound q
  have hproj : projected.card ≤ pool.card := card_image_le
  refine ⟨(q+1)^2*(q^2+1)+A+B, ?_⟩
  intro n hn S hS hthree hq hne htable hbudget
  specialize hA n hn S hS hthree hq hne htable hbudget
  specialize hB n hn S hS hthree hq hne htable hbudget
  let branch := fun (cond : ℕ → ℕ → Prop) => (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
        ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1) ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ t ∣ p ^ n.factorization p + 1 ∧ ¬ t ∣ n.factorization p ∧
          (∀ u ∈ n.primeFactors, t ∣ u ^ n.factorization u + 1 → u = p) ∧
          ∃ m : ℕ, Odd m ∧ m ∣ n.factorization p ∧ m ∣ (t-1)/2 ∧
            t ∣ p^m+1 ∧ orderOf (p : ZMod t) = 2*m ∧ cond p m))
  let X := branch (fun p m => p ≤ q ∧ q < m)
  let Y := branch (fun p _ => q < p)
  let R := (n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1))))
  change X.card ≤ A at hA
  change Y.card ≤ B at hB
  change R.card ≤ _
  have cover : R ⊆ (projected ∪ X) ∪ Y := by
    intro r hr
    obtain ⟨hrp,hr,s,hs,t,ht,hst,hes,het,h8,a,k,ha,hk⟩ := mem_filter.mp hr
    obtain ⟨p,hp,hodd,hsupply,havoids,hu,m,hm,he,hd,htm,ho⟩ := tail_source hn ht het h8
    by_cases hsmallp : p ≤ q
    · by_cases hbigm : q < m
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨hrp,hr,s,hs,t,ht,hst,hes,het,h8,a,k,ha,hk,p,hp,hodd,hsupply,havoids,hu,m,hm,he,hd,htm,ho,hsmallp,hbigm⟩))))
      · have htp : t ∈ (p^m+1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ht, htm, by omega⟩
        have hmem : t ∈ pool := mem_biUnion.mpr ⟨p,mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),htp⟩⟩
        have hxproj := paired_projection (Nat.prime_of_mem_primeFactors hrp) hr ha hk
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨t,hmem,hxproj⟩))))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨hrp,hr,s,hs,t,ht,hst,hes,het,h8,a,k,ha,hk,p,hp,hodd,hsupply,havoids,hu,m,hm,he,hd,htm,ho,by omega⟩))
  have hc := card_le_card cover
  have hx := card_union_le (projected) X
  have hy := card_union_le (projected ∪ X) Y
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R1
