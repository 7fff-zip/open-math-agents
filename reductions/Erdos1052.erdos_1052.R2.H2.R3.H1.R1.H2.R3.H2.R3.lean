import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3
import Mathlib

/-!
# Counting forks by binary roots and their multiplicative orders

Above the fixed core, each counted fork has exactly one binary-seed ancestor.
The distinct odd prime divisors of the order of 2 modulo that ancestor give a
label. Only a core-bounded number of labels occur. H1 asks for a bound within
one root tree, and H2 bounds the active roots sharing one label.

The additive height is due to Colin Defant (2017). Sections 5–6 of @ubuwaits'
fixed-core notes, commit 3956165ebd, prove the height identity and the
unequal-pair bound. Here that bound controls the number of order signatures.
The older splits count grandchildren (PR 53070) or shifted parent types
(PR 73510). The source and order fibres in this reduction count different objects.
-/


/-
# Additive dyadic height on positive integers

The successor recurrence specializes the terminal weights introduced by
Pixelstorm44 in upstream commit 0ce76ed93f. Here the prime 2 has weight one
and the first odd prime follows the same recurrence as every other odd prime.
-/

namespace UnitaryDyadic

/-- The weights are pinned by their values on 2 and on the successor of every odd
prime. The resulting height gives an exponential upper bound for each integer. -/
theorem exists_height : ∃ h : ℕ → ℕ, h 2 = 1 ∧
    (∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n) ∧
    (∀ p : ℕ, p.Prime → 2 < p → h (p+1) = h p) ∧
    (∀ n : ℕ, n ≠ 0 → n ≤ 2^(h n)) := by
  let step (p : ℕ) (prior : (q : ℕ) → q < p → ℕ) :=
    if hp : 2 < p then
      1 + (((p+1)/2).primeFactorsList.attach.map fun q =>
        prior q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega)).sum
    else 1
  let w : ℕ → ℕ := fun p => Nat.strongRecOn p step
  let h : ℕ → ℕ := fun n => (n.primeFactorsList.map w).sum
  have unroll (p : ℕ) : w p = step p (fun q _ => w q) := Nat.strongRecOn_eq step p
  have hprime {p : ℕ} (hp : p.Prime) : h p = w p := by
    simp [h, Nat.primeFactorsList_prime hp]
  have htwo : h 2 = 1 := by
    rw [hprime Nat.prime_two, unroll]
    simp [step]
  have hadd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : h (m*n) = h m + h n := by
    simpa [h] using ((Nat.perm_primeFactorsList_mul hm hn).map w).sum_eq
  have wstep {p : ℕ} (hp : 2 < p) : w p = 1 + h ((p+1)/2) := by
    rw [unroll]
    simp [step, hp, h]
  refine ⟨h, htwo, fun _ _ => hadd, ?_, ?_⟩
  · intro p hp hl
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    have he : p + 1 = 2 * ((p + 1)/2) := by omega
    calc
      h (p+1) = h (2*((p+1)/2)) := congrArg h he
      _ = 1 + h ((p+1)/2) := by rw [hadd (by decide) (by omega), htwo]
      _ = h p := by rw [hprime hp, wstep hl]
  · have bound (l : List ℕ) (hb : ∀ q ∈ l, q ≤ 2^w q) : l.prod ≤ 2^(l.map w).sum := by
      induction l with
      | nil => simp
      | cons q l ih =>
        have hl := ih (fun t ht => hb t (List.mem_cons_of_mem q ht))
        simpa [pow_add] using Nat.mul_le_mul (hb q List.mem_cons_self) hl
    have primeBound (p : ℕ) (hp : p.Prime) : p ≤ 2^w p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        by_cases hl : 2 < p
        · have hb := bound ((p+1)/2).primeFactorsList fun q hq =>
            ih q (by have := Nat.le_of_mem_primeFactorsList hq; omega) (Nat.prime_of_mem_primeFactorsList hq)
          rw [Nat.prod_primeFactorsList (by omega)] at hb
          change (p+1)/2 ≤ 2 ^ h ((p+1)/2) at hb
          rw [wstep hl, Nat.pow_add]
          omega
        · have eqtwo : p = 2 := by have := hp.two_le; omega
          subst p
          rw [← hprime Nat.prime_two, htwo]
          decide
    intro n hn
    have hb := bound n.primeFactorsList fun q hq => primeBound q (Nat.prime_of_mem_primeFactorsList hq)
    rwa [Nat.prod_primeFactorsList hn] at hb

end UnitaryDyadic


namespace UnitaryDyadic

/- The factorization through pair_identity is from @Rexarrior, reduction R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R2. -/
/- Divisor-product lemmas adapted from @wtho704's Erdos1052Mersenne,
commit 420bc34fd939a27ce9b3a7270a2b36f474537ee4, note 211040. -/
private theorem divisors_double {m : ℕ} (hm : Odd m) :
    (2 * m).divisors = m.divisors ∪ m.divisors.image (fun d => 2 * d) := by
  ext d
  have hm0 := hm.pos.ne'
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors, mul_ne_zero (by decide : 2 ≠ 0) hm0,
    hm0, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro h
    by_cases hd : 2 ∣ d
    · obtain ⟨c, rfl⟩ := hd
      exact Or.inr ⟨c, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h, rfl⟩
    · exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)
  · rintro (hd | ⟨j, hj, rfl⟩)
    · exact hd.mul_left _
    · exact Nat.mul_dvd_mul_left 2 hj

private theorem disjoint_divisors_double {m : ℕ} (hm : Odd m) :
    Disjoint m.divisors (m.divisors.image (fun d => 2 * d)) := by
  rw [Finset.disjoint_left]
  intro d hd hm'
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm'
  exact hm.not_two_dvd_nat ((dvd_mul_right 2 e).trans (Nat.dvd_of_mem_divisors hd))

/-- A positive integer factor in the cyclotomic decomposition. -/

private theorem cyc_product {x n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d = x ^ n - 1 := by
  have h := congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  have hp : 1 ≤ x ^ n := Nat.pow_pos hx
  calc
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d =
        (∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      (map_prod Int.natAbsHom _ _).symm
    _ = ((x : ℤ) ^ n - 1).natAbs := congrArg Int.natAbs h
    _ = x ^ n - 1 := by
      rw [← Nat.cast_pow, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.ofNat_sub hp]
      rfl

theorem odd_cyc_product {x m : ℕ} (hx : 1 < x) (hm : Odd m) :
    ∏ d ∈ m.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2 * d) = x ^ m + 1 := by
  have h := cyc_product (x := x) (n := 2*m) (by omega) (Nat.mul_pos (by decide) hm.pos)
  rw [divisors_double hm, Finset.prod_union (disjoint_divisors_double hm),
    Finset.prod_image (by intro d _ e _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
    cyc_product (by omega) hm.pos] at h
  have hx' : 1 < x ^ m := Nat.one_lt_pow hm.pos.ne' hx
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x ^ m - 1)
  rw [h, mul_comm 2 m, pow_mul]
  simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (x^m) 1


private theorem prime_pair_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors = {1,p,q,p*q} := by
  ext d
  simp only [Nat.divisors_mul, Finset.mem_mul, hp.divisors, hq.divisors,
    Finset.mem_insert, Finset.mem_singleton]
  aesop (add simp [mul_one, one_mul])

theorem pair_identity {x p q : ℕ} (hx : 1 < x)
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hd : p ≠ q) :
    (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)) * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) := by
  have h1 := odd_cyc_product hx (show Odd 1 by decide)
  have h2 := odd_cyc_product hx hop
  have h3 := odd_cyc_product hx hoq
  have h4 := odd_cyc_product hx (hop.mul hoq)
  have hn : 1 ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hpq : p ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hqp : q ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  simp at h1
  rw [hp.divisors] at h2
  rw [hq.divisors] at h3
  rw [prime_pair_divisors hp hq] at h4
  simp [hp.ne_one.symm, hq.ne_one.symm, hn, hpq, hqp, hd] at h2 h3 h4
  rw [← h2, ← h3, ← h4, ← h1]
  ring

/-- The pair factor strictly exceeds its leading power for every integer base at least two. -/
theorem pair_above {x p q f : ℕ} (hx : 2 ≤ x) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (eqn : f * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1)) :
    x^((p-1)*(q-1)) < f := by
  let l := (p-1)*(q-1)
  let k := p+q-1
  have pp : p-1+1=p := by omega
  have qq : q-1+1=q := by omega
  have lk : l+k = p*q := by
    dsimp [l,k]
    have z := congrArg₂ Nat.mul pp qq
    nlinarith [show p+q-1+1=p+q by omega]
  have h4 (j : ℕ) (hj : 3 ≤ j) : 4 ≤ x^(j-1) := by
    calc 4 = 2^2 := by decide
         _ ≤ x^2 := Nat.pow_le_pow_left hx _
         _ ≤ x^(j-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP : 4*x^p ≤ x^k := by
    rw [show k=q-1+p by dsimp [k]; omega, pow_add]
    exact Nat.mul_le_mul_right _ (h4 q hq)
  have hQ : 4*x^q ≤ x^k := by
    rw [show k=p-1+q by dsimp [k]; omega, pow_add]
    exact Nat.mul_le_mul_right _ (h4 p hp)
  have hpos : 0 < x^p := pow_pos (by omega) _
  have small : x^p+x^q+1 < x^k := by omega
  have mulsmall := Nat.mul_lt_mul_of_pos_left small (pow_pos (by omega : 0<x) l)
  have hv : x^l*(x^p*x^q)=x^(p*q)*x := by
    rw [←pow_add, ←pow_add, ←pow_succ]
    congr 1
    have : k+1=p+q := by dsimp [k]; omega
    omega
  rw [←pow_add, lk] at mulsmall
  by_contra! bad
  have le := Nat.mul_le_mul_right ((x^p+1)*(x^q+1)) bad
  rw [eqn] at le
  change f ≤ x^l at bad
  nlinarith only [le, mulsmall, hv]

/-- Excess height is monotone along odd multiples of the exponent. -/
theorem excess_mono (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d m : ℕ} (_hd : 0 < d) (hm : Odd m) :
    h (2^d+1) - d ≤ h (2^(d*m)+1) - d*m := by
  have dv : 2^d+1 ∣ (2^(d*m)+1 : ℕ) := by
    simpa only [one_pow, ←pow_mul] using hm.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨t, ht⟩ := dv
  have htpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht
  have md : d ≤ d*m := Nat.le_mul_of_pos_right _ hm.pos
  have powid : (2:ℕ)^(d*m) = 2^d * 2^(d*m-d) := by rw [←pow_add]; congr 1; omega
  have lb : d*m-d ≤ h t := by
    by_contra! hh
    have powle := Nat.pow_le_pow_right (n:=2) (by decide) (show h t+1 ≤ d*m-d by omega)
    rw [pow_succ] at powle
    have bt := bound t htpos.ne'
    have pd : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
    rw [powid] at ht
    nlinarith only [ht, bt, Nat.mul_le_mul_left (2^d) powle, Nat.mul_le_mul_left (2^d) bt, Nat.mul_le_mul_right t pd]
  rw [ht, add _ _ (by positivity) htpos.ne']
  omega

/-- Introducing two distinct odd prime factors costs one additional unit even after
the two separate one-prime contributions have been charged. -/
theorem excess_mixed (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    (h (2^(d*p)+1)-d*p) + (h (2^(d*q)+1)-d*q) + 1 ≤
      (h (2^(d*p*q)+1)-d*p*q) + (h (2^d+1)-d) := by
  let x : ℕ := 2^d
  let f := ((Polynomial.cyclotomic (2*(p*q)) ℤ).eval (x : ℤ)).natAbs
  have hx : 2 ≤ x := Nat.one_lt_pow hd.ne' (by decide)
  have ep := pair_identity (x:=x) hx hp hq op oq ne
  change f * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) at ep
  have pp : 3 ≤ p := by have := hp.two_le; rcases op with ⟨i,hi⟩; omega
  have qq : 3 ≤ q := by have := hq.two_le; rcases oq with ⟨i,hi⟩; omega
  have below := pair_above hx pp qq ep
  have hf : f ≠ 0 := by omega
  have high : d*((p-1)*(q-1)) < h f := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]; exact below.trans_le (bound f hf)
  have e := congrArg h ep
  rw [add _ _ hf (by positivity), add _ _ (by positivity) (by positivity),
    add _ _ (by positivity) (by positivity)] at e
  dsimp [x] at e
  simp only [←pow_mul, ←Nat.mul_assoc] at e
  have each (t : ℕ) : t < h (2^t+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.lt_succ_self _).trans_le (bound _ (by positivity))
  have algebra : d*((p-1)*(q-1)) + (d*p+d*q) = d*p*q+d := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  have A := each (d*p)
  have B := each (d*q)
  have C := each (d*p*q)
  have D := each d
  omega

end UnitaryDyadic


/-
# Accumulating mixed increases at distinct primes

For each new factor, prior occurrences of that same prime are absorbed in
the base. Every occurrence of a different prime then contributes one unit
by the mixed inequality. No estimate along a pure prime-power tower is needed.
-/

namespace UnitaryDyadic

private theorem two_sublists_cons (p : ℕ) (l : List ℕ) :
    ((List.sublistsLen 2 (p :: l)).filter (fun s => decide s.Nodup)).length =
      (l.filter (fun q => q != p)).length +
      ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length := by
  rw [List.sublistsLen_succ_cons 1, List.sublistsLen_one]
  simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
    List.filter_reverse, List.length_reverse]
  have pred : (((fun s : List ℕ => decide s.Nodup) ∘ List.cons p) ∘ (fun x : ℕ => [x])) =
      (fun q => q != p) := by
    funext q
    by_cases he : q = p
    · simp [Function.comp_def, he]
    · simp [Function.comp_def, he, Ne.symm he]
  rw [pred]
  exact Nat.add_comm _ _

private theorem positive_prime_product {l : List ℕ} (hl : ∀ q ∈ l, q.Prime ∧ Odd q) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    exact Nat.mul_pos (hl p List.mem_cons_self).1.pos
      (ih (fun q hq => hl q (List.mem_cons_of_mem p hq)))

theorem marginal_of_mixed (E : ℕ → ℕ)
    (mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m))
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (p : ℕ) (hp : p.Prime) (hop : Odd p) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime ∧ Odd q) (d : ℕ) (hd : 0 < d) :
    E (d*l.prod) + (l.filter (fun q => q != p)).length ≤ E (d*l.prod*p) := by
  induction l generalizing d with
  | nil => simpa using mono d p hd hop
  | cons q l ih =>
    obtain ⟨hq, hoq⟩ := hl q List.mem_cons_self
    have htail : ∀ r ∈ l, r.Prime ∧ Odd r := fun r hr => hl r (List.mem_cons_of_mem q hr)
    by_cases he : q = p
    · subst q
      simpa [Nat.mul_assoc] using ih htail (d*p) (Nat.mul_pos hd hp.pos)
    · have prior := ih htail d hd
      have bound := mixed (d*l.prod) p q (Nat.mul_pos hd (positive_prime_product htail))
        hp hop hq hoq (Ne.symm he)
      have e1 : d * (q*l.prod) = d*l.prod*q := by ring
      have e2 : d*l.prod*q*p = d*l.prod*p*q := by ring
      simp only [List.prod_cons, List.filter_cons, bne_iff_ne.mpr he, if_true,
        List.length_cons, e1, e2]
      omega

theorem unequalPairs_le_of_mixed (E : ℕ → ℕ)
    (mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m))
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (l : List ℕ) (hl : ∀ q ∈ l, q.Prime ∧ Odd q) (d : ℕ) (hd : 0 < d) :
    E d + ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length ≤ E (d*l.prod) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hop⟩ := hl p List.mem_cons_self
    have htail : ∀ q ∈ l, q.Prime ∧ Odd q := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have base := ih htail
    have step := marginal_of_mixed E mono mixed p hp hop l htail d hd
    have idx : d * (p*l.prod) = d*l.prod*p := by ring
    simp only [two_sublists_cons, List.prod_cons, idx]
    omega

/-- A list containing two different values has at least one fewer unequal
pair than the total number of entries. -/
theorem length_le_pairs_succ (l : List ℕ) (het : ∃ p ∈ l, ∃ q ∈ l, p ≠ q) :
    l.length ≤ ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length + 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hmem : p ∈ l
    · obtain ⟨x, hx, y, hy, hxy⟩ := het
      have tail : ∀ z ∈ p :: l, z ∈ l := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hmem
        · exact hz
      have hx' := tail x hx
      have hy' := tail y hy
      have shorter := ih ⟨x, hx', y, hy', hxy⟩
      have hits : ∃ z ∈ l, z ≠ p := by
        by_cases he : x = p
        · exact ⟨y, hy', by omega⟩
        · exact ⟨x, hx', he⟩
      obtain ⟨z, hz, hzp⟩ := hits
      have pos : 0 < (l.filter (fun q => q != p)).length :=
        List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr ⟨hz, bne_iff_ne.mpr hzp⟩⟩
      rw [List.length_cons, two_sublists_cons]
      omega
    · have all : l.filter (fun q => q != p) = l :=
        List.filter_eq_self.mpr (fun q hq => bne_iff_ne.mpr (fun e => hmem (e ▸ hq)))
      rw [List.length_cons, two_sublists_cons, all]
      omega

/-- The factor list of the odd part of any positive exponent gives its full
unequal-pair bound. If two different odd primes occur, this bounds the total
number of odd prime factors counted with multiplicity. -/
theorem oddpart_factor_bounds (E : ℕ → ℕ)
    (mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m))
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (a : ℕ) (ha : a ≠ 0) :
    let l := (ordCompl[2] a).primeFactorsList
    E (ordProj[2] a) + ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length ≤ E a ∧
      ((∃ p ∈ l, ∃ q ∈ l, p ≠ q) → E (ordProj[2] a) + l.length ≤ E a + 1) := by
  let l := (ordCompl[2] a).primeFactorsList
  have hl : ∀ p ∈ l, p.Prime ∧ Odd p := by
    intro p hmem
    have hp := Nat.prime_of_mem_primeFactorsList hmem
    refine ⟨hp, hp.odd_of_ne_two ?_⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two ha (Nat.dvd_of_mem_primeFactorsList hmem)
  have bound := unequalPairs_le_of_mixed E mono mixed l hl _ (Nat.ordProj_pos a 2)
  have prod : l.prod = ordCompl[2] a := Nat.prod_primeFactorsList (Nat.ordCompl_pos 2 ha).ne'
  rw [prod, Nat.ordProj_mul_ordCompl_eq_self] at bound
  refine ⟨bound, ?_⟩
  intro het
  have lower := length_le_pairs_succ l het
  change E (ordProj[2] a) + l.length ≤ E a + 1
  omega


end UnitaryDyadic


/- Completely additive heights on unitary divisor products. -/

namespace UnitaryDyadic

private lemma additive_at_one (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y) : h 1 = 0 := by
  have eqn := hm 1 1 (by decide) (by decide)
  simp only [mul_one] at eqn
  omega

private lemma additive_at_power (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y)
    {p : ℕ} (hp : 0 < p) (e : ℕ) : h (p ^ e) = e * h p := by
  induction e with
  | zero => simp [additive_at_one h hm]
  | succ e ih => rw [pow_succ, hm _ _ (pow_pos hp _) hp, ih, Nat.succ_mul]

private lemma additive_at_product (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y)
    (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ P, 0 < f p) :
    h (∏ p ∈ P, f p) = ∑ p ∈ P, h (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [additive_at_one h hm]
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have hP : ∀ q ∈ P, 0 < f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [hm _ _ (hf p (Finset.mem_insert_self ..)) (Finset.prod_pos hP), ih hP]

/-- In the exact coordinates of the fixed-core reduction, the additive height
    cancels every prime in the variable simple support. -/
theorem fixed_core_height_balance (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y) (htwo : h 2 = 1)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → h (p+1) = h p) {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    h (2^a+1) + h (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) = a + 1 + h c := by
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have cpos : 0 < C := Finset.prod_pos (fun q _ => by positivity)
  have simplepos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hm => (hp p hm).1.pos)
  have shiftpos : 0 < ∏ p ∈ S, (1+p) := Finset.prod_pos (fun p _ => by omega)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  change ((2^a+1)*C)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) at bal
  have add := congrArg h bal
  rw [hm _ _ (Nat.mul_pos (by positivity) cpos) shiftpos,
    hm _ _ (Nat.mul_pos (by decide) (Nat.mul_pos (by positivity) hc.pos)) simplepos, hm _ _ (by positivity) cpos,
    hm _ _ (by decide) (Nat.mul_pos (by positivity) hc.pos),
    hm _ _ (by positivity) hc.pos, htwo, additive_at_power h hm (by decide : 0 < 2) a,
    htwo, Nat.mul_one] at add
  have shift := additive_at_product h hm S (fun p => 1+p) (by intros; omega)
  have simppr := additive_at_product h hm S id (fun p hmem => (hp p hmem).1.pos)
  have heq : h (∏ p ∈ S, (1+p)) = h (∏ p ∈ S, p) := by
    rw [shift]
    refine (Finset.sum_congr rfl ?_).trans simppr.symm
    intro p hmem
    simpa only [Nat.add_comm 1, id_eq] using hs p (hp p hmem).1 (hp p hmem).2
  rw [heq] at add
  change h (2^a+1) + h C = a + 1 + h c
  omega

end UnitaryDyadic

namespace UnitaryDyadic

/-- The binary seed pays at least one unit above its exponent, and one more
for every pair of unequal odd prime factors of the exponent, with multiplicity. -/
theorem seed_pair_budget (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n)) {a : ℕ} (ha : a ≠ 0) :
    let l := (ordCompl[2] a).primeFactorsList
    a + 1 + ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length ≤ h (2^a+1) := by
  let E (d : ℕ) := h (2^d+1)-d
  have mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m) :=
    fun _ _ hd hm => excess_mono h add bound hd hm
  have mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d :=
    fun _ _ _ hd hp op hq oq ne => excess_mixed h add bound hd hp hq op oq ne
  have high (t : ℕ) : t < h (2^t+1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.lt_succ_self _).trans_le (bound _ (by positivity)))
  have lower := (oddpart_factor_bounds E mono mixed a ha).1
  dsimp only [E] at lower
  have base := high (ordProj[2] a)
  have top := high a
  dsimp only
  omega

/-- A fixed odd core pays for every unequal pair in the exponent, irrespective
of the size of the simple support or its fork structure. -/
theorem fixed_core_pair_budget (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (two : h 2 = 1) (shift : ∀ p, Nat.Prime p → 2 < p → h (p+1) = h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n)) {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let l := (ordCompl[2] a).primeFactorsList
    let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
    ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length + h C ≤ h c := by
  have bal' := fixed_core_height_balance h (fun x y hx hy => add x y hx.ne' hy.ne') two
    (fun p pp pn => shift p pp (by have := pp.two_le; omega)) ha hc hp bal
  have pairs := seed_pair_budget h add bound ha.ne'
  dsimp only at pairs ⊢
  omega

end UnitaryDyadic



/- The half-period criterion below is the base-two case of Pieter Moree,
*On the divisors of a^k + b^k*, Proposition 2, Lemma 1 and Theorem 1.
We also test exclusions at the least exponent, including squared root moduli,
and give explicit compatible and incompatible successor trees. -/

namespace SeedCompatibility

/-- A prime sees a negative unit exactly at the strict half-period. -/
theorem prime_dvd_seed_iff (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    p ∣ 2 ^ a + 1 ↔ orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have he : (2 : ZMod p) = 0 := by linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have shift : p ∣ 2 ^ a + 1 ↔ (2 : ZMod p)^a = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  rw [shift, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, Nat.mul_comm 2 a, pow_mul]
  constructor
  · intro h
    simp [h, hne]
  · intro ⟨h,hn⟩
    exact (sq_eq_one_iff.mp h).resolve_left hn

end SeedCompatibility

namespace UnitaryDyadic

/-- The odd prime support of the order of every binary source is contained
in the odd prime support of the exponent. The dyadic part of the order
does not distinguish two sources at the same exponent. -/
theorem order_signature_subset {a t : ℕ} (ha : 0 < a) (hp : t.Prime)
    (hn : t ≠ 2) (ht : t ∣ 2^a+1) :
    (orderOf (2 : ZMod t)).primeFactors.erase 2 ⊆ (ordCompl[2] a).primeFactors := by
  have dv := ((SeedCompatibility.prime_dvd_seed_iff t hp hn a).mp ht).1
  intro q hq
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
  have prime := Nat.prime_of_mem_primeFactors mem
  have d2a := (Nat.dvd_of_mem_primeFactors mem).trans dv
  have nottwo : ¬ q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have da := (prime.dvd_mul.mp d2a).resolve_left nottwo
  rw [← Nat.ordProj_mul_ordCompl_eq_self a 2] at da
  have only : ¬ q ∣ ordProj[2] a := fun h => nottwo (prime.dvd_of_dvd_pow h)
  exact Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp da).resolve_left only,(Nat.ordCompl_pos 2 ha.ne').ne'⟩

/-- Every binary source, including sources of counted fork children, has
one of a core-bounded number of signatures. This holds also when the odd
part of the exponent is a prime power of arbitrarily high degree. -/
theorem signature_capacity (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (two : h 2 = 1) (shift : ∀ p, Nat.Prime p → 2 < p → h (p+1) = h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n)) {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (ordCompl[2] a).primeFactors.powerset.card ≤
      2^(h c - h (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) + 1) := by
  rw [Finset.card_powerset]
  apply Nat.pow_le_pow_right (by decide)
  let l := (ordCompl[2] a).primeFactorsList
  by_cases few : (ordCompl[2] a).primeFactors.card ≤ 1
  · omega
  have two' := Finset.one_lt_card.mp (by omega : 1 < (ordCompl[2] a).primeFactors.card)
  obtain ⟨p,hp',q,hq',ne⟩ := two'
  have mem (p : ℕ) (hv : p ∈ (ordCompl[2] a).primeFactors) : p ∈ l := by
    rw [← Nat.toFinset_factors] at hv
    exact List.mem_toFinset.mp hv
  have len := length_le_pairs_succ l ⟨p,mem _ hp',q,mem _ hq',ne⟩
  have pairs := fixed_core_pair_budget h add two shift bound ha hc hp bal
  have size : (ordCompl[2] a).primeFactors.card ≤ l.length := by
    simpa [l,Nat.toFinset_factors] using List.toFinset_card_le l
  change ((List.sublistsLen 2 l).filter (fun s => decide s.Nodup)).length + _ ≤ _ at pairs
  omega

end UnitaryDyadic


/- Ascending paths from simple primes to the fixed-core and binary seed factors. -/

namespace ForkAscend

open scoped Classical

theorem parent_above {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hr2 : 2 < r)
    (hp2 : 2 < p) (hd : r ∣ 1 + p) : r < p := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hd
  have hor := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hop := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hne : r ≠ p := by
    rintro rfl
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
  omega

theorem binary_parent_budget {S : Finset ℕ} {a c g U : ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : S ⊆ Finset.Icc 3 U)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) (hgS : g ∈ S) :
    (2^a+1).factorization g + (S.filter (fun p => g ∣ 1+p)).card ≤ 1 := by
  have pg := (hp g hgS).1
  have gn2 : g ≠ 2 := by have := (Finset.mem_Icc.mp (hS hgS)).1; omega
  have gnc : ¬g ∣ c := fun h => (hp g hgS).2 (dvd_mul_of_dvd_right h _)
  have pr := fun (q : ℕ) (hq : q ∈ S) => (hp q hq).1
  have cpos := hc.pos
  have nn : ∀ p : ℕ, 1+p ≠ 0 := by omega
  have hp0 : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (pr r h).pos)
  have hs : 0 < ∏ p ∈ S, (1+p) := Finset.prod_pos fun r _ => by omega
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hdiv : (2^a+1)*(∏ p ∈ S, (1+p)) ∣ (2*(2^a*c))*(∏ p ∈ S, p) := by
    rw [←hbal, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    exact ⟨C, by dsimp [C]; ac_rfl⟩
  have v := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hdiv g
  rw [Nat.factorization_mul (by positivity) hs.ne', Finsupp.add_apply,
    Nat.factorization_prod (fun r _ => nn r), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hp0.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) cpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne gn2, Finsupp.single_eq_of_ne gn2,
    Nat.factorization_eq_zero_of_not_dvd gnc,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val pr, if_pos hgS] at v
  have lower : (S.filter (fun p => g ∣ 1+p)).card ≤ ∑ p ∈ S, (1+p).factorization g := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro r hr
    split_ifs with h
    · exact pg.factorization_pos_of_dvd (nn r) h
    · exact Nat.zero_le _
  omega

/-- Two paths with deterministic steps that end at a terminal node have
the same endpoint. The invariant on the tails is supplied by the caller. -/
theorem deterministic_terminal {α : Type*} {R : α → α → Prop} {T : α → Prop}
    (det : ∀ {x y z}, R x y → R x z → y = z)
    (terminal : ∀ {x y}, T x → R x y → False)
    {x t u : α} (pt : Relation.ReflTransGen R x t) (pu : Relation.ReflTransGen R x u)
    (ht : T t) (hu : T u) : t = u := by
  induction pt using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases pu using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head step _ _ => exact (terminal ht step).elim
  | @head a b step rest ih =>
    cases pu using Relation.ReflTransGen.head_induction_on with
    | refl => exact (terminal hu step).elim
    | @head _ c other next _ =>
      have eq := det step other
      subst c
      exact ih next

/-- Ascending paths in the simple support end at a prime of one of the two seeds. -/
theorem reach_seed_of_balance {a c U : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : S ⊆ Finset.Icc 3 U) (hp : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    ∀ r ∈ S, ∃ t ∈ S,
      Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r t ∧
        (t ∣ ∏ q ∈ c.primeFactors, (1+q^c.factorization q) ∨ t ∣ 2^a+1) := by
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  change ((2^a+1)*C)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) at bal
  let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y
  have claim (k : ℕ) : ∀ r ∈ S, U - r = k →
      ∃ t ∈ S, Relation.ReflTransGen R r t ∧ (t ∣ C ∨ t ∣ 2^a+1) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r hr eqn
      have dv := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun p : ℕ => p) hr) (2*(2^a*c))
      rw [← bal] at dv
      rcases (hp r hr).dvd_mul.mp dv with dseed | dparent
      · exact ⟨r,hr,.refl, ((hp r hr).dvd_mul.mp dseed).symm⟩
      obtain ⟨p,hpS,hdiv⟩ := ((hp r hr).prime.dvd_finsetProd_iff _).mp dparent
      have rp := parent_above (hp r hr) (hp p hpS)
        (Finset.mem_Icc.mp (hS hr)).1 (Finset.mem_Icc.mp (hS hpS)).1 hdiv
      have pU := (Finset.mem_Icc.mp (hS hpS)).2
      obtain ⟨t,ht,path,dterminal⟩ := ih (U - p) (by omega) p hpS rfl
      exact ⟨t,ht,path.head ⟨hr,hpS,rp,hdiv⟩,dterminal⟩
  exact fun r hr => claim (U-r) r hr rfl

theorem path_le {S : Finset ℕ} {r t : ℕ} (path :
    Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r t) : r ≤ t := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans edge.2.2.1.le

/-- Above the fixed shift product, every ascending chain reaches the binary seed. -/
theorem reach_binary_above_core {a c U : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : S ⊆ Finset.Icc 3 U) (hp : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    {r : ℕ} (hr : r ∈ S) (large : (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) < r) :
    ∃ t ∈ S, Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r t ∧
      t ∣ 2^a+1 := by
  obtain ⟨t,ht,path,dv⟩ := reach_seed_of_balance ha hc hS hp bal r hr
  refine ⟨t,ht,path,dv.resolve_left ?_⟩
  intro dc
  have t_le := Nat.le_of_dvd (Finset.prod_pos (fun q (_ : q ∈ c.primeFactors) =>
    show 0 < 1+q^c.factorization q by omega)) dc
  exact (large.trans_le (path_le path)).not_ge t_le

/-- Any binary seed prime on an ascending path is its unique terminal
    binary prime, even if the first vertex is small. -/
theorem binary_ancestor_unique {a c U : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : S ⊆ Finset.Icc 3 U) (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) {r t u : ℕ}
    (pt : Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r t)
    (pu : Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r u)
    (dt : t ∣ 2^a+1) (du : u ∣ 2^a+1) : t = u := by
  refine deterministic_terminal (T := fun b => b ∣ 2^a+1) ?_ ?_ pt pu dt du
  · intro x y z e₁ e₂
    have val := binary_parent_budget ha hc hS hp bal e₁.1
    have small : (S.filter (fun p => x ∣ 1+p)).card ≤ 1 := by omega
    exact Finset.card_le_one_iff.mp small (Finset.mem_filter.mpr ⟨e₁.2.1,e₁.2.2.2⟩)
      (Finset.mem_filter.mpr ⟨e₂.2.1,e₂.2.2.2⟩)
  · intro x y dx edge
    have val := binary_parent_budget ha hc hS hp bal edge.1
    have seed := (hp x edge.1).1.factorization_pos_of_dvd (by positivity : 2^a+1 ≠ 0) dx
    have many : 0 < (S.filter (fun p => x ∣ 1+p)).card :=
      Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨edge.2.1,edge.2.2.2⟩⟩
    omega


/-- If each used root has a counted witness, and any witness reaches at most
one root, then the number of used roots cannot exceed the number counted. -/
theorem active_roots_le {α β : Type*} (X : Finset α) (T : Finset β)
    (P : α → β → Prop) (active : ∀ t ∈ T, ∃ r ∈ X, P r t)
    (single : ∀ {r t u}, r ∈ X → t ∈ T → u ∈ T → P r t → P r u → t = u) :
    T.card ≤ X.card := by
  classical
  choose witness hmem hrel using fun t : T => active t t.property
  let f : T → X := fun t => ⟨witness t,hmem t⟩
  have inj : Function.Injective f := by
    intro t u heq
    have same : witness t = witness u := congrArg Subtype.val heq
    apply Subtype.ext
    exact single (hmem u) t.property u.property (same ▸ hrel t) (hrel u)
  simpa using Fintype.card_le_of_injective f inj

end ForkAscend

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R3

open scoped Classical

private theorem covered_card {α β : Type*} [DecidableEq α] (X : Finset α) (Y : Finset β)
    (f : β → Finset α) (B : ℕ) (cover : ∀ x ∈ X, ∃ y ∈ Y, x ∈ f y)
    (cap : ∀ y ∈ Y, (f y).card ≤ B) : X.card ≤ Y.card*B := by
  classical
  have sub : X ⊆ Y.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (cover x hx)
  calc X.card ≤ (Y.biUnion f).card := Finset.card_le_card sub
       _ ≤ ∑ y ∈ Y, (f y).card := Finset.card_biUnion_le
       _ ≤ ∑ _y ∈ Y, B := Finset.sum_le_sum cap
       _ = _ := by simp



/-- Count qualifying fork children in one binary-rooted tree. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      let F := (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        (∃ g ∈ S, g ∣ 1+r) ∧
        ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → T < g ∧ g ∈ S))
      ∀ t ∈ S, t ∣ 2^a+1 → (F.filter (fun r => Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r t)).card ≤ K

/-- Count active roots with one fixed odd prime support of the order of two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      let F := (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        (∃ g ∈ S, g ∣ 1+r) ∧
        ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → T < g ∧ g ∈ S))
      ∀ L : Finset ℕ, (S.filter (fun t => t ∣ 2^a+1 ∧ (orderOf (2 : ZMod t)).primeFactors.erase 2 = L ∧
        ∃ r ∈ F, Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y) r t)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H2 := by
  classical
  intro perRoot perLabel c hc powC
  obtain ⟨T₁,B,branch⟩ := perRoot c hc powC
  obtain ⟨T₂,D,roots⟩ := perLabel c hc powC
  obtain ⟨h,two,add,shift,bound⟩ := UnitaryDyadic.exists_height
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  let T := max (C+1) (max T₁ T₂)
  let W := 2^(h c - h C + 1)
  refine ⟨T,(W*D)*B,?_⟩
  intro a S
  dsimp only
  intro ha hcS sub pr bal
  let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y
  let F (j : ℕ) := S.filter fun r =>
    (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
    (∃ g ∈ S, g ∣ 1+r) ∧
    ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → j < g ∧ g ∈ S
  let sig := fun t : ℕ => (orderOf (2 : ZMod t)).primeFactors.erase 2
  let A := S.filter fun t => t ∣ 2^a+1 ∧ ∃ r ∈ F T, Relation.ReflTransGen R r t
  let labs := (ordCompl[2] a).primeFactors.powerset
  have mono {i j : ℕ} (le : i ≤ j) : F j ⊆ F i := by
    intro r hr
    obtain ⟨hr, fork, grand, later⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hr,fork,grand,fun g pg ng dv =>
      ⟨le.trans_lt (later g pg ng dv).1,(later g pg ng dv).2⟩⟩
  have t₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have t₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have oddp (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨(pr p hp).1,by have := (Finset.mem_Icc.mp (sub hp)).1; omega⟩
  have lsize : labs.card ≤ W :=
    UnitaryDyadic.signature_capacity h add two shift bound (by omega) hc oddp bal
  have activeSize : A.card ≤ labs.card * D := by
    apply covered_card A labs (fun l => A.filter fun t => sig t = l) D
    · intro t ht
      obtain ⟨ts,seed,_⟩ := Finset.mem_filter.mp ht
      exact ⟨sig t, Finset.mem_powerset.mpr
        (UnitaryDyadic.order_signature_subset (by omega) (oddp t ts).1 (oddp t ts).2 seed),
        Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    · intro l _
      apply le_trans _ (roots a S ha hcS sub pr bal l)
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hta,lab⟩ := Finset.mem_filter.mp ht
      obtain ⟨hts,seed,r,hr,path⟩ := Finset.mem_filter.mp hta
      exact Finset.mem_filter.mpr ⟨hts,seed,lab,r,mono t₂ hr,path⟩
  have fsize : (F T).card ≤ A.card*B := by
    apply covered_card (F T) A (fun t => (F T).filter fun r => Relation.ReflTransGen R r t) B
    · intro r hr
      obtain ⟨rs,fork,⟨g,gs,gd⟩,large⟩ := Finset.mem_filter.mp hr
      have gsize := (large g (oddp g gs).1 (oddp g gs).2 gd).1
      have gle := Nat.le_of_dvd (by omega : 0 < 1+r) gd
      have cut : C+1 ≤ T := le_max_left ..
      have largeR : C < r := by omega
      obtain ⟨t,ts,path,bin⟩ := ForkAscend.reach_binary_above_core (by omega) hc sub
        (fun p hp => (pr p hp).1) bal rs largeR
      exact ⟨t,Finset.mem_filter.mpr ⟨ts,bin,r,hr,path⟩,Finset.mem_filter.mpr ⟨hr,path⟩⟩
    · intro t ht
      obtain ⟨hts,seed,_⟩ := Finset.mem_filter.mp ht
      apply le_trans _ (branch a S ha hcS sub pr bal t hts seed)
      exact Finset.card_le_card (Finset.filter_subset_filter _ (mono t₁))
  exact fsize.trans (Nat.mul_le_mul_right B (activeSize.trans (Nat.mul_le_mul_right D lsize)))

/-- The original fork estimate bounds each binary fibre and, for each order
signature, its active roots. Distinct active roots have disjoint fibres. -/
theorem converse (old : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H2) : H1 ∧ H2 := by
  classical
  constructor
  · intro c hc hpow
    obtain ⟨T,K,cap⟩ := old c hc hpow
    refine ⟨T,K,?_⟩
    intro a S
    dsimp only
    intro ha hsize hS hpr bal t ht hdiv
    apply le_trans _ (cap a S ha hsize hS hpr bal)
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · intro c hc hpow
    obtain ⟨T,K,cap⟩ := old c hc hpow
    refine ⟨T,K,?_⟩
    intro a S
    dsimp only
    intro ha hsize hS hpr bal lab
    let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ 1+y
    let F := S.filter fun r =>
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
      (∃ g ∈ S, g ∣ 1+r) ∧
      ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → T < g ∧ g ∈ S
    let A := S.filter fun t => t ∣ 2^a+1 ∧ (orderOf (2 : ZMod t)).primeFactors.erase 2 = lab ∧
      ∃ r ∈ F, Relation.ReflTransGen R r t
    change A.card ≤ K
    apply le_trans _ (show F.card ≤ K from cap a S ha hsize hS hpr bal)
    refine ForkAscend.active_roots_le F A (Relation.ReflTransGen R) ?_ ?_
    · intro t ht
      exact (Finset.mem_filter.mp ht).2.2.2
    · intro r t u _ ht hu pt pu
      exact ForkAscend.binary_ancestor_unique (by omega) hc hS hpr bal pt pu
        (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp hu).2.1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R3
