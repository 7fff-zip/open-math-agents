import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Refine the second-supplier branch of #62381 by the form of the supplier.
If the binary factor supplies r, its two-power order and the common odd
order s give complementary divisors of r−1. Otherwise the forced binary
prime is distinct from p and r, so at least three repeated odd primes occur.
A linear supplier is at least 4r−1, and the distinguished simple prime q
must be at least 2(s+1)r−1. A higher odd-power supplier is a fourth
repeated prime and its negative has odd order at least five at r.
A higher even-power supplier forces another two-power order constraint.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H3_R1

private lemma minus_one_ne_one {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) :
    (-1 : ZMod r) ≠ 1 := by
  intro h
  have z : (2 : ZMod r) = 0 := by linear_combination -h
  have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using z)
  exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)

private lemma pow_eq_minus_one {r x e : ℕ} (rd : r ∣ 1+x^e) :
    (x : ZMod r)^e = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ r).mpr rd
  push_cast at z
  linear_combination z

/-- Any power-plus-one supplier determines a two-power divisor of r−1. -/
theorem supplier_order_two {r x e : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (rd : r ∣ 1+x^e) : 2^(e.factorization 2+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let d := ordCompl[2] e
  let k := e.factorization 2
  let z : ZMod r := (x : ZMod r)^d
  have kd : 2^k*d = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have neg : z^(2^k) = -1 := by
    dsimp only [z]
    rw [← pow_mul, mul_comm d, kd]
    exact pow_eq_minus_one rd
  have up : z^(2^(k+1)) = 1 := by rw [pow_succ, pow_mul, neg, neg_one_sq]
  have plain := minus_one_ne_one rp r2
  have order : orderOf z = 2^(k+1) :=
    orderOf_eq_prime_pow (fun h => plain (neg.symm.trans h)) up
  have nonzero : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : (2 : ℕ)^k ≠ 0)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one nonzero

theorem supplier_order_with_odd {r x e s : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (rd : r ∣ 1+x^e) (so : Odd s) (sd : s ∣ r-1) :
    2^(e.factorization 2+1)*s ∣ r-1 :=
  ((Nat.coprime_two_left.mpr so).pow_left _).mul_dvd_of_dvd_of_dvd (supplier_order_two rp r2 rd) sd

theorem even_supplier_four {r x e : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (ep : 0 < e) (ee : Even e) (rd : r ∣ 1+x^e) : 4 ∣ r-1 := by
  have one : 1 ≤ e.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mp
    (by simpa only [pow_one] using ee.two_dvd)
  exact (show 4 ∣ (2 : ℕ)^(e.factorization 2+1) from
    pow_dvd_pow 2 (by omega : 2 ≤ e.factorization 2+1)).trans (supplier_order_two rp r2 rd)

/-- A supplier congruent tOdd minus one at r necessarily uses an odd exponent. -/
theorem linear_exponent_odd {r x e : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (plus : r ∣ x+1) (rd : r ∣ 1+x^e) : Odd e := by
  by_contra! ne
  have ev := Nat.not_odd_iff_even.mp ne
  have x : (x : ZMod r) = -1 := pow_one (x : ZMod r) ▸
    pow_eq_minus_one (e := 1) (by simpa [add_comm] using plus)
  have nz := pow_eq_minus_one rd
  rw [x, ev.neg_one_pow] at nz
  exact minus_one_ne_one rp r2 nz.symm

private lemma even_quotient {r t a : ℕ} (ro : Odd r) (tOdd : Odd t) (eq : t+1=r*a) :
    a%2=0 := by
  have tm : (t+1)%2=0 := by have := Nat.odd_iff.mp tOdd; omega
  rwa [eq, Nat.mul_mod, Nat.odd_iff.mp ro, one_mul, Nat.mod_mod] at tm

/-- A linear source of r cannot lie strictly between the first two even multiples. -/
theorem linear_supplier_gap {r t : ℕ} (ro : Odd r) (tOdd : Odd t)
    (rm : r%3=2) (tn : t%3≠0) (td : r ∣ t+1) : 4*r ≤ t+1 := by
  obtain ⟨a, eq⟩ := td
  have ae := even_quotient ro tOdd eq
  have ap : 0 < a := by by_contra! h; simp [show a=0 by omega] at eq
  have a2 : a ≠ 2 := by
    intro h
    rw [h] at eq
    omega
  rw [eq, mul_comm 4]
  exact Nat.mul_le_mul_left _ (by omega)

/-- If both primes have the same odd order, the linear source q is much larger than r. -/
theorem common_order_linear_gap {r q s : ℕ} (rp : 0 < r) (ro : Odd r) (qo : Odd q)
    (rm : r%3=2) (qm : q%3=2) (so : Odd s) (s2 : 2<s)
    (sd : s∣r-1) (sq : s∣q-1) (div : r∣q+1) : 2*(s+1)*r ≤ q+1 := by
  obtain ⟨a, eq⟩ := div
  have ae := even_quotient ro qo eq
  have q2 : q ≠ 0 := qo.pos.ne'
  have rq : r ≡ 1 [MOD s] := (Nat.modEq_of_dvd' (by omega) sd).symm
  have qq : q ≡ 1 [MOD s] := (Nat.modEq_of_dvd' (by omega) sq).symm
  have plus : q+1 ≡ 2 [MOD s] := by simpa only [Nat.reduceAdd] using qq.add_right 1
  have times : r*a ≡ a [MOD s] := by simpa only [one_mul] using rq.mul_right a
  have am : a % s = 2 := by
    have h := times.symm.trans (eq ▸ plus)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s2] using h
  let b := a/s
  have form : a = s*b+2 := by
    have h := Nat.div_add_mod a s
    rw [am] at h
    exact h.symm
  have be : b % 2 = 0 := by
    rw [form, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp so, one_mul] at ae
    simpa using ae
  have ap : b ≠ 0 := by
    intro h
    rw [form, h, mul_zero, zero_add] at eq
    omega
  have b2 : 2 ≤ b := (Nat.two_le_iff b).mpr ⟨ap, by intro h; simp [h] at be⟩
  have bound := Nat.mul_le_mul_left s b2
  have aBig : 2*(s+1) ≤ a := by rw [form]; omega
  rw [eq, mul_comm (2*(s+1))]
  exact Nat.mul_le_mul_left _ aBig

/-- An odd higher-power supplier has a nontrivial odd order prime to three. -/
theorem odd_supplier_order {r x e : ℕ} (rp : r.Prime) (r3 : r%3=2)
    (eo : Odd e) (rd : r ∣ 1+x^e) (nonlinear : ¬r∣x+1) :
    let u := orderOf (-(x : ZMod r))
    5 ≤ u ∧ u∣e ∧ u∣r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  intro u
  have minus := pow_eq_minus_one rd
  have one : (-(x : ZMod r))^e=1 := by rw [eo.neg_pow, minus, neg_neg]
  have ed : u∣e := orderOf_dvd_of_pow_eq_one one
  have z : -(x : ZMod r) ≠ 0 := by
    intro eq
    rw [eq, zero_pow eo.pos.ne'] at one
    exact zero_ne_one one
  have r1 : u∣r-1 := ZMod.orderOf_dvd_card_sub_one z
  have u1 : u ≠ 1 := by
    intro h
    have pow := pow_orderOf_eq_one (x:=-(x : ZMod r))
    change (-(x : ZMod r))^u = 1 at pow
    rw [h, pow_one] at pow
    apply nonlinear
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    linear_combination -pow
  have u3 : u ≠ 3 := by intro eq; rw [eq] at r1; omega
  have uo := Nat.odd_iff.mp (eo.of_dvd_nat ed)
  exact ⟨by omega, ed, r1⟩

private lemma triple_card {S : Finset ℕ} {p r c : ℕ}
    (pS : p∈S) (rS : r∈S) (cS : c∈S)
    (pr : p≠r) (pc : p≠c) (rc : r≠c) :
    ({p,r,c} : Finset ℕ) ⊆ S ∧ ({p,r,c} : Finset ℕ).card = 3 := by
  have sub := Finset.insert_subset pS (Finset.insert_subset rS (Finset.singleton_subset_iff.mpr cS))
  have rt : r ∉ ({c} : Finset ℕ) := by simpa using rc
  have pt : p ∉ ({r,c} : Finset ℕ) := by simp [pr, pc]
  exact ⟨sub, by rw [Finset.card_insert_of_notMem pt, Finset.card_insert_of_notMem rt, Finset.card_singleton]⟩

/-- Absence of binary supply forces a third repeated prime. In the branch
with a higher odd power as supplier, the supplier is a fourth repeated prime. -/
theorem supplier_cases {n : ℕ} {S : Finset ℕ} {p q r s : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (n3 : n.factorization 3 = 1)
    (q3 : q%3=2) (qe : n.factorization q=1)
    (unique : ∀ u∈n.primeFactors, u%3=2 → n.factorization u%2=1 → u=q)
    (pS : p∈S) (p3 : p%3=1)
    (rS : r∈S) (r3 : r%3=2) (rp : r≠p)
    (so : Odd s) (s2 : 2<s) (sq : s∣q-1) (sr : s∣r-1)
    (core : ∃ c∈S, c%3=2 ∧ c ∣ 2^padicValNat 2 n+1)
    (exists_source : ∃ t∈n.primeFactors, t≠p ∧ t≠r ∧ r∣1+t^n.factorization t) :
    let a := padicValNat 2 n
    (r∣2^a+1 ∧ 2^(a.factorization 2+1)*s ∣ r-1) ∨
    (¬r∣2^a+1 ∧ 3≤S.card ∧
      ∃ t∈n.primeFactors, t≠p ∧ t≠r ∧ r∣t+1 ∧ Odd (n.factorization t) ∧
      4*r≤t+1 ∧ (t=q → 2*(s+1)*r≤q+1)) ∨
    (¬r∣2^a+1 ∧ 4≤S.card ∧
      ∃ t∈S, t≠p ∧ t≠r ∧ t%3=1 ∧ Odd (n.factorization t) ∧
      r∣1+t^n.factorization t ∧ ¬r∣t+1 ∧
      let u := orderOf (-(t : ZMod r))
      5≤u ∧ u∣n.factorization t ∧ u∣r-1) ∨
    (¬r∣2^a+1 ∧ 3≤S.card ∧
      ∃ t∈S, t≠p ∧ t≠r ∧ Even (n.factorization t) ∧ r∣1+t^n.factorization t ∧
      ¬r∣t+1 ∧ 4∣r-1 ∧ 2^((n.factorization t).factorization 2+1)*s ∣ r-1) := by
  classical
  intro a
  obtain ⟨rPrime,r2,_⟩ := (support r).mp rS
  have r5 : 5≤r := by have := rPrime.two_le; omega
  have rOdd := rPrime.odd_of_ne_two r2
  by_cases binary : r∣2^a+1
  · exact Or.inl ⟨binary, supplier_order_with_odd (x := 2) (e := a) rPrime r2
      (by simpa only [add_comm] using binary) so sr⟩
  right
  obtain ⟨c,cS,c3,cBin⟩ := core
  have rc : r≠c := fun eq => binary (eq ▸ cBin)
  have pc : p≠c := by intro h; rw [h] at p3; omega
  obtain ⟨sub,card⟩ := triple_card pS rS cS rp.symm pc rc
  have card3 : 3≤S.card := by rw [←card]; exact Finset.card_le_card sub
  obtain ⟨t,tMem,tp,tr,sup⟩ := exists_source
  have tPrime := Nat.prime_of_mem_primeFactors tMem
  have t2 : t≠2 := by
    intro eq
    subst t
    apply binary
    change r∣2^padicValNat 2 n+1
    rw [← Nat.factorization_def n Nat.prime_two]
    simpa only [add_comm] using sup
  have t3 : t≠3 := by
    intro eq
    subst t
    rw [n3, pow_one] at sup
    have h := Nat.le_of_dvd (by decide : 0 < 1+3) sup
    omega
  have tNonzero : t%3≠0 := by
    intro ht
    exact t3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three tPrime).mp
      (Nat.dvd_of_mod_eq_zero ht)).symm
  by_cases lin : r∣t+1
  · refine Or.inl ⟨binary, card3, t,tMem,tp,tr,lin, linear_exponent_odd rPrime r2 lin sup,
      linear_supplier_gap rOdd (tPrime.odd_of_ne_two t2) r3 tNonzero lin, ?_⟩
    intro eq
    subst t
    exact common_order_linear_gap rPrime.pos rOdd (tPrime.odd_of_ne_two t2) r3 q3 so s2 sr sq lin
  right
  have ep := tPrime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors tMem)
  have e1 : n.factorization t ≠ 1 := by
    intro e
    exact lin (by simpa only [e, pow_one, add_comm] using sup)
  have tS : t∈S := (support t).mpr ⟨tPrime,t2,
    (tPrime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  rcases Nat.even_or_odd (n.factorization t) with ev | odd
  · exact Or.inr ⟨binary,card3,t,tS,tp,tr,ev,sup,lin,
      even_supplier_four rPrime r2 ep ev sup,
      supplier_order_with_odd rPrime r2 sup so sr⟩
  have two : t%3≠2 := by
    intro h
    have eq := unique t tMem h (Nat.odd_iff.mp odd)
    exact e1 (eq ▸ qe)
  have t1 : t%3=1 := by omega
  have tc : t≠c := by intro h; rw [h] at t1; omega
  have tRest : t ∉ ({p,r,c} : Finset ℕ) := by simp [tp,tr,tc]
  have extra := Finset.card_le_card (Finset.insert_subset tS sub)
  rw [Finset.card_insert_of_notMem tRest,card] at extra
  exact Or.inl ⟨binary,extra,t,tS,tp,tr,t1,odd,sup,lin,odd_supplier_order rPrime r3 odd sup lin⟩

/-- The binary factor supplies r. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            (r ∣ 2^padicValNat 2 n+1 ∧
              2^((padicValNat 2 n).factorization 2+1)*s ∣ r-1))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

/-- A linear supplier in the branch without binary supply. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            (¬r ∣ 2^padicValNat 2 n+1 ∧ 3 ≤ S.card ∧
              ∃ t ∈ n.primeFactors, t ≠ p ∧ t ≠ r ∧ r ∣ t+1 ∧ Odd (n.factorization t) ∧
                4*r ≤ t+1 ∧ (t=q → 2*(s+1)*r ≤ q+1)))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

/-- A higher odd-power supplier in the branch without binary supply. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            (¬r ∣ 2^padicValNat 2 n+1 ∧ 4 ≤ S.card ∧
              ∃ t ∈ S, t ≠ p ∧ t ≠ r ∧ t%3=1 ∧ Odd (n.factorization t) ∧
                r ∣ 1+t^n.factorization t ∧ ¬r ∣ t+1 ∧
                let u := orderOf (-(t : ZMod r))
                5 ≤ u ∧ u ∣ n.factorization t ∧ u ∣ r-1))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

/-- A higher even-power supplier in the branch without binary supply. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            (¬r ∣ 2^padicValNat 2 n+1 ∧ 3 ≤ S.card ∧
              ∃ t ∈ S, t ≠ p ∧ t ≠ r ∧ Even (n.factorization t) ∧
                r ∣ 1+t^n.factorization t ∧ ¬r ∣ t+1 ∧ 4 ∣ r-1 ∧
                2^((n.factorization t).factorization 2+1)*s ∣ r-1))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max A (max B (max C D)),?_⟩
  intro n hn S hS card bad three parity ex cover
  obtain ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,pq,qd,pe,p3,free,pS,nonlin,old,
    s2,se,sq,r,rS,rp,rq,r3,re,rd,rsNot,rsEq,sr,er,another⟩ := ex
  have core : ∃ c∈S, c%3=2 ∧ c∣2^padicValNat 2 n+1 := by
    obtain ⟨c,_,cm,cd,cs,_,_⟩ := bin
    exact ⟨c,cs,cm,cd⟩
  have so := (Nat.odd_iff.mpr pe).of_dvd_nat se
  rcases supplier_cases hn hS three q3 qe uniq pS p3 rS r3 rp so s2 sq sr core another with h|h|h|h
  · have hb := hA n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,pq,qd,pe,p3,free,pS,nonlin,old,
        s2,se,sq,r,rS,rp,rq,r3,re,rd,rsNot,rsEq,sr,er,h⟩ cover
    omega
  · have hb := hB n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,pq,qd,pe,p3,free,pS,nonlin,old,
        s2,se,sq,r,rS,rp,rq,r3,re,rd,rsNot,rsEq,sr,er,h⟩ cover
    omega
  · have hb := hC n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,pq,qd,pe,p3,free,pS,nonlin,old,
        s2,se,sq,r,rS,rp,rq,r3,re,rd,rsNot,rsEq,sr,er,h⟩ cover
    omega
  · have hb := hD n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,pq,qd,pe,p3,free,pS,nonlin,old,
        s2,se,sq,r,rS,rp,rq,r3,re,rd,rsNot,rsEq,sr,er,h⟩ cover
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H3_R1
