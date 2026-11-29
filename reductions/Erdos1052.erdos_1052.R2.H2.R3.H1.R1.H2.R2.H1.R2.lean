import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import Mathlib

/-!
# Incomparable high fork edges with dyadically thin child subtrees

Fix the odd core c. For any antichain of marked edges and any fixed
precision d, a fixed resource pays for every smaller child whose full odd-prime
descendant tree contains even one prime separated from its next power of two
by a factor at least 2^(1/d). This holds whatever its larger siblings look like.
The residual estimates bound incomparable high edges whose smaller children
are either Mersenne terminals near their next power of two or nonterminals with
every descendant trapped in the thin dyadic interval. Each estimate can choose
its precision from c before the binary exponent and simple support vary.

The precursor R2.H2.R3.H1.R1.H1.R3.H1.R2 rounds individual seed primes.
Here a scaled, additive weight changes at the antichain cut. Its change
across each marked edge counts that actual branch. We use the parent
reduction's order on support paths and the ancestor's core factorization.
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

namespace ForkMass

theorem weighted_mul (f : ℕ → ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x*y).primeFactorsList.map f).sum =
      (x.primeFactorsList.map f).sum + (y.primeFactorsList.map f).sum := by
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map f).sum_eq

theorem weighted_prod (f : ℕ → ℕ) (S : Finset ℕ) (g : ℕ → ℕ)
    (nz : ∀ p ∈ S, g p ≠ 0) :
    ((∏ p ∈ S, g p).primeFactorsList.map f).sum =
      ∑ p ∈ S, ((g p).primeFactorsList.map f).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hn : ∀ q ∈ S, g q ≠ 0 := fun q hq => nz q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert h, Finset.sum_insert h, weighted_mul f
      (nz p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hn), ih hn]

theorem list_height (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y)
    (l : List ℕ) (pos : ∀ p ∈ l, p ≠ 0) : (l.map h).sum = h l.prod := by
  induction l with
  | nil => simpa using (show 0 = h 1 by have := add 1 1 (by decide) (by decide); simp at this; omega)
  | cons p l ih =>
    have hp := pos p List.mem_cons_self
    have hl : ∀ q ∈ l, q ≠ 0 := fun q hq => pos q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add p l.prod hp
      (List.prod_ne_zero (fun hz => hl 0 hz rfl)), ih hl]

theorem list_round (d : ℕ) (l : List ℕ) :
    l.prod^d ≤ 2^(l.map (fun p => Nat.clog 2 (p^d))).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, mul_pow, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ih

theorem list_flag (l : List ℕ) (L : ℕ → ℕ) (flag : ℕ → Bool) :
    (l.map (fun p => L p + (if flag p then 1 else 0))).sum =
      (l.map L).sum + (l.filter flag).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases eqn : flag p <;> simp [eqn,ih] <;> omega

theorem separated_iff {d h q : ℕ} (hq : q ≠ 0) :
    Nat.clog 2 (q^d) < h ↔ 2*q^d ≤ 2^h := by
  cases h with
  | zero =>
    have pos := Nat.pow_pos (Nat.pos_of_ne_zero hq) (n:=d)
    simp only [Nat.not_lt_zero, pow_zero, false_iff]
    omega
  | succ k =>
    rw [Nat.lt_succ_iff, Nat.clog_le_iff_le_pow (by decide : 1<2), pow_succ, Nat.mul_comm (2^k)]
    exact (Nat.mul_le_mul_left_iff (by decide : 0<2)).symm

/-- Separation is inherited by every ancestor. Hence an unseparated child
has a whole descendant tree with 2^(d h(q)) strictly below 2 q^d. -/
theorem separated_parent (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    (shift : ∀ p, p.Prime → 2 < p → h (p+1)=h p)
    {p q d : ℕ} (pp : p.Prime) (big : 2<p) (factor : q ∣ 1+p) (hq : 0<q)
    (cost : Nat.clog 2 (q^d) < d*h q) : Nat.clog 2 (p^d) < d*h p := by
  obtain ⟨k, eqn⟩ := factor
  have nz : k ≠ 0 := by rintro rfl; simp at eqn
  have hh : h p = h q + h k := by
    rw [← shift p pp big, Nat.add_comm p 1, eqn, add q k hq.ne' nz]
  have kbound : k^d ≤ 2^(d*h k) := by
    simpa only [← pow_mul, Nat.mul_comm (h k)] using Nat.pow_le_pow_left (bound k nz) d
  apply (separated_iff pp.ne_zero).mpr
  calc
    2*p^d ≤ 2*(q*k)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = (2*q^d)*k^d := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ 2^(d*h q)*2^(d*h k) := Nat.mul_le_mul ((separated_iff hq.ne').mp cost) kbound
    _ = 2^(d*h p) := by rw [hh,Nat.mul_add,pow_add]

end ForkMass
namespace ForkMass

theorem separated_mono {d e q u : ℕ} (hq : 0 < q) (le : d ≤ e) (size : q ≤ 2^u)
    (rich : Nat.clog 2 (q^d) < d*u) : Nat.clog 2 (q^e) < e*u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  apply (separated_iff hq.ne').mpr
  have bk : q^k ≤ 2^(k*u) := by
    simpa only [←pow_mul,Nat.mul_comm u] using Nat.pow_le_pow_left size k
  have bd := (separated_iff hq.ne').mp rich
  simpa only [pow_add, Nat.add_mul, ←Nat.mul_assoc] using Nat.mul_le_mul bd bk

/-- If one descendant misses the dyadic interval at precision d, every ancestor
gets a unit of separated height at each higher precision e. The path may leave S. -/
theorem exposed_tree (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y)
    (shift : ∀ p, p.Prime → 2 < p → h (p+1)=h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d e q r : ℕ} (de : d ≤ e) (pr : q.Prime) (_big : 2 < q)
    (path : Relation.ReflTransGen
      (fun x y : ℕ => x.Prime ∧ 2 < x ∧ y.Prime ∧ 2 < y ∧ x ∣ 1+y) q r)
    (fails : 2*q^d ≤ 2^(d*Nat.clog 2 q)) : Nat.clog 2 (r^e) < e*h r := by
  have cl : Nat.clog 2 q ≤ h q := Nat.clog_le_of_le_pow (bound _ pr.ne_zero)
  have cq := (separated_iff pr.ne_zero).mpr
    (fails.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left d cl)))
  have start := separated_mono pr.pos de (bound _ pr.ne_zero) cq
  induction path with
  | refl => exact start
  | tail _ step ih =>
    exact separated_parent h add bound shift step.2.2.1 step.2.2.2.1 step.2.2.2.2 step.1.pos ih

end ForkMass


namespace ForkMass

/-- A one-sided charge for an antichain. Cut the downward support forest at
every marked child. Inside the cuts and outside the support use the exact
scaled height; elsewhere round the size up. Each selected edge into a child
with a separated height then costs one unit, even if its siblings are all
arbitrarily close to powers of two. -/
theorem separated_antichain (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y)
    (two : h 2 = 1) (shift : ∀ p, p.Prime → 2<p → h (p+1)=h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    (d : ℕ) (hd : 0<d) {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ 2<p)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (A : Finset (ℕ × ℕ))
    (edges : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ∣ 1+e.1 ∧ e.2<e.1)
    (anti : ∀ e ∈ A, ∀ f ∈ A, e ≠ f →
      ¬ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x) e.2 f.1)
    (rich : ∀ e ∈ A, Nat.clog 2 (e.2^d) < d*h e.2) :
    A.card + 1 + Nat.clog 2 ((∏ q ∈ c.primeFactors, (1+q^c.factorization q))^d)
      ≤ d*(1+h c) := by
  classical
  let E (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
  let below (p : ℕ) := ∃ e ∈ A, Relation.ReflTransGen E e.2 p
  let L (p : ℕ) := Nat.clog 2 (p^d)
  let g (q : ℕ) := if q ∈ S ∧ ¬below q then L q else d*h q
  let w (n : ℕ) := (n.primeFactorsList.map g).sum
  let row (p : ℕ) := S.filter (fun r => (p,r)∈A)
  have lower (q : ℕ) (nz : q ≠ 0) : L q ≤ d*h q := by
    apply Nat.clog_le_of_le_pow
    simpa only [←pow_mul,Nat.mul_comm (h q)] using Nat.pow_le_pow_left (bound q nz) d
  have low (q : ℕ) (nz : q ≠ 0) : L q ≤ g q := by
    dsimp only [g]; split <;> first | exact le_rfl | exact lower q nz
  have upper (q : ℕ) (nz : q ≠ 0) : g q ≤ d*h q := by
    dsimp only [g]; split <;> first | exact le_rfl | exact lower q nz
  have exact_at (q : ℕ) (de : q ∈ S → below q) : g q = d*h q := by
    simp [g,show ¬(q∈S ∧ ¬below q) from fun ⟨hs,hn⟩ => hn (de hs)]
  have below_child {e : ℕ × ℕ} (he : e∈A) : below e.2 := ⟨e,he,.refl⟩
  have above_parent {e : ℕ × ℕ} (he : e∈A) : ¬below e.1 := by
    rintro ⟨f,hf,path⟩
    by_cases ef : f=e
    · subst f
      have le := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.path_le
        (fun q hq => (hp q hq).2) (fun q hq => (hp q hq).1) path
      exact (edges e he).2.2.2.not_ge le
    · exact anti f hf e he ef path
  have mulsum (l : List ℕ) : (l.map (fun q => d*h q)).sum = d*(l.map h).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp [ih,Nat.mul_add]
  have nsum {n : ℕ} (hn : n ≠ 0) :
      (n.primeFactorsList.map (fun q => d*h q)).sum = d*h n := by
    rw [mulsum, list_height h add _ (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).ne_zero),
      Nat.prod_primeFactorsList hn]
  have compare (l : List ℕ) (a b : ℕ → ℕ) (per : ∀ q ∈ l, a q ≤ b q) :
      (l.map a).sum ≤ (l.map b).sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      exact Nat.add_le_add (per q List.mem_cons_self) (ih (fun r hr => per r (List.mem_cons_of_mem _ hr)))
  have wcap (n : ℕ) (hn : n ≠ 0) : w n ≤ d*h n :=
    (compare n.primeFactorsList g _ (fun q hq => upper q (Nat.prime_of_mem_primeFactorsList hq).ne_zero)).trans_eq (nsum hn)
  have rounded (n : ℕ) (hn : n ≠ 0) : L n ≤ (n.primeFactorsList.map L).sum := by
    apply Nat.clog_le_of_le_pow
    simpa only [L,Nat.prod_primeFactorsList hn] using list_round d n.primeFactorsList
  have wlow (n : ℕ) (hn : n ≠ 0) : L n ≤ w n :=
    (rounded n hn).trans (compare n.primeFactorsList L g (fun q hq => low q (Nat.prime_of_mem_primeFactorsList hq).ne_zero))
  have wprime {q : ℕ} (pr : q.Prime) : w q = g q := by simp [w,Nat.primeFactorsList_prime pr]
  have pay (p : ℕ) (hs : p ∈ S) : w p + (row p).card ≤ w (1+p) := by
    let l := (1+p).primeFactorsList
    have pos (q : ℕ) (hq : q ∈ l) : q ≠ 0 := (Nat.prime_of_mem_primeFactorsList hq).ne_zero
    by_cases deep : below p
    · have er : row p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq =>
        above_parent ((Finset.mem_filter.mp hq).2 : (p,q)∈A) deep
      rw [er,Finset.card_empty,Nat.add_zero,wprime (hp p hs).1,exact_at p (fun _ => deep)]
      have all (q : ℕ) (hq : q ∈ l) : g q = d*h q := by
        apply exact_at
        intro qs
        obtain ⟨e,he,path⟩ := deep
        exact ⟨e,he,path.tail ⟨hs,qs,Nat.dvd_of_mem_primeFactorsList hq⟩⟩
      have map := List.map_congr_left all
      have equal : w (1+p)=d*h (1+p) :=
        (congrArg List.sum map).trans (nsum (by omega : 1+p ≠ 0))
      rw [equal,Nat.add_comm 1 p,shift p (hp p hs).1 (hp p hs).2]
    · let mark := fun q : ℕ => decide (q∈row p)
      have adv (q : ℕ) (hq : q ∈ l) : L q + (if mark q then 1 else 0) ≤ g q := by
        by_cases qm : q ∈ row p
        · have used : (p,q)∈A := (Finset.mem_filter.mp qm).2
          have flag := rich _ used
          change L q < d*h q at flag
          rw [exact_at q (fun _ => below_child used)]
          simp [mark,qm]; omega
        · simpa [mark,qm] using low q (pos q hq)
      have sum := compare l _ g adv
      rw [list_flag l L mark] at sum
      have sub : row p ⊆ (l.filter mark).toFinset := by
        intro q hq
        have ed := edges (p,q) (Finset.mem_filter.mp hq).2
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(Nat.mem_primeFactorsList (by omega)).mpr ⟨(hp q ed.2.1).1,ed.2.2.1⟩,by simp [mark,hq]⟩)
      have cnt := (Finset.card_le_card sub).trans (List.toFinset_card_le ..)
      have Lb : L p ≤ (l.map L).sum :=
        (Nat.clog_mono_right 2 (Nat.pow_le_pow_left (by omega : p ≤ 1+p) d)).trans (rounded _ (by omega))
      rw [wprime (hp p hs).1,show g p = L p by simp [g,hs,deep]]
      exact (Nat.add_le_add Lb cnt).trans sum
  have cover : A ⊆ S.biUnion (fun p => (row p).image (Prod.mk p)) := by
    intro e he
    obtain ⟨hs,hr,_⟩ := edges e he
    exact Finset.mem_biUnion.mpr ⟨e.1,hs,Finset.mem_image.mpr
      ⟨e.2,Finset.mem_filter.mpr ⟨hr,he⟩,rfl⟩⟩
  have cards := (Finset.card_le_card cover).trans_eq
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.fibre_card S row)
  have wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y)=w x+w y := weighted_mul g hx hy
  have wprod (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
      w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := weighted_prod g S f hn
  have h2 : w 2 = d := by
    have exc : 2 ∉ S := fun m => lt_irrefl _ (hp 2 m).2
    simp [wprime Nat.prime_two,g,exc,two]
  have hpow (j : ℕ) : w (2^j) = j*d := by
    induction j with
    | zero => simp [w]
    | succ n ih => rw [pow_succ,wmul (by positivity) (by decide),h2,ih,Nat.succ_mul]
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have cpos : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have sn : ∀ p ∈ S, 1+p ≠ 0 := fun _ _ => by omega
  have pn : ∀ p ∈ S, p ≠ 0 := fun q m => (hp q m).1.ne_zero
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  change ((2^a+1)*C)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) at bal
  have rb := congrArg w bal
  rw [wmul (Nat.mul_ne_zero (by positivity) cpos) (Finset.prod_ne_zero_iff.mpr sn),
    wmul (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by positivity) hc.pos.ne')) (Finset.prod_ne_zero_iff.mpr pn),
    wmul (by positivity) cpos, wmul (by decide : 2 ≠ 0) (Nat.mul_ne_zero (by positivity) hc.pos.ne'),
    wmul (by positivity) hc.pos.ne',h2,hpow,wprod _ sn,wprod (fun p=>p) pn] at rb
  have seed : a*d < L (2^a+1) := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hd.ne'
  have scal := seed.trans_le (wlow _ (by positivity))
  have cup := wcap c hc.pos.ne'
  have clo := wlow C cpos
  have cost := Finset.sum_le_sum pay
  rw [Finset.sum_add_distrib] at cost
  change A.card+1+L C ≤ d*(1+h c)
  rw [Nat.mul_add,Nat.mul_one]
  omega

end ForkMass

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R2

open scoped Classical

/-- Marked Mersenne leaves in the thin dyadic interval. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ d B : ℕ, 0 < d ∧ ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) →
        (∀ e ∈ A, (∃ k : ℕ, e.2+1 = 2^k) ∧
          2^(d*Nat.clog 2 e.2) < 2*e.2^d) → A.card ≤ B

/-- Marked internal children whose full odd-prime trees lie in the interval. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ d B : ℕ, 0 < d ∧ ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) →
        (∀ e ∈ A, (¬∃ k : ℕ, e.2+1 = 2^k) ∧
          ∀ q : ℕ, q.Prime → 2<q →
            Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ 2<x ∧ y.Prime ∧ 2<y ∧ x ∣ 1+y) q e.2 →
            2^(d*Nat.clog 2 q) < 2*q^d) → A.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1 := by
  classical
  intro terminal internal c hc cp
  obtain ⟨d₁,K₁,hd₁,small⟩ := terminal c hc cp
  obtain ⟨d₂,K₂,hd₂,deep⟩ := internal c hc cp
  let d := max d₁ d₂
  have hd : 0 < d := hd₁.trans_le (le_max_left ..)
  obtain ⟨h,two,add,shift,bound⟩ := UnitaryDyadic.exists_height
  refine ⟨K₁+K₂+d*(1+h c),?_⟩
  intro a S b u children smaller marked high edge ha hSc hSu hp bal A hA anti
  let thin (e r : ℕ) := ∀ q : ℕ, q.Prime → 2 < q →
    Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ 2<x ∧ y.Prime ∧ 2<y ∧ x∣1+y) q r →
    2^(e*Nat.clog 2 q) < 2*q^e
  let leaf (r : ℕ) := ∃ k : ℕ, r+1 = 2^k
  let L := A.filter (fun e => leaf e.2 ∧ 2^(d₁*Nat.clog 2 e.2) < 2*e.2^d₁)
  let I := A.filter (fun e => ¬leaf e.2 ∧ thin d₂ e.2)
  let F := A.filter (fun e => Nat.clog 2 (e.2^d) < d*h e.2)
  have prim : ∀ p ∈ S, p.Prime ∧ 2 < p :=
    fun p m => ⟨(hp p m).1, (Finset.mem_Icc.mp (hSu m)).1⟩
  have edges {e : ℕ × ℕ} (he : e ∈ A) : e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ∣ 1+e.1 ∧ e.2<e.1 := by
    have marked' : e ∈ marked := (Finset.mem_filter.mp (hA he)).1
    obtain ⟨parent,sm⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.fibre_mem marked'
    have mem : e.2 ∈ children e.1 := (Finset.mem_filter.mp sm).1
    obtain ⟨hr,dr⟩ := Finset.mem_filter.mp mem
    obtain ⟨s,hs,lt⟩ := (Finset.mem_filter.mp sm).2
    obtain ⟨hs',ds⟩ := Finset.mem_filter.mp hs
    have drop := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.square_drop
      (prim _ hr).1 (prim _ hs').1 lt dr ds
    have gt : e.2 < e.2^2 := by
      simpa only [pow_one] using Nat.pow_lt_pow_right (by have := (prim _ hr).2; omega : 1 < e.2) (by decide : 1<2)
    exact ⟨parent,hr,dr,gt.trans_le drop⟩
  have cover : A ⊆ (L ∪ I) ∪ F := by
    intro e he
    have pp := prim e.2 (edges he).2.1
    by_cases m : leaf e.2
    · by_cases tight : 2^(d₁*Nat.clog 2 e.2) < 2*e.2^d₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,m,tight⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,ForkMass.exposed_tree
          h add shift bound (le_max_left ..) pp.1 pp.2 .refl (Nat.le_of_not_gt tight)⟩)
    · by_cases tight : thin d₂ e.2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,m,tight⟩))
      · change ¬ ∀ q : ℕ, q.Prime → 2<q → _ → _ at tight
        push Not at tight
        obtain ⟨q,pr,big,path,far⟩ := tight
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,ForkMass.exposed_tree
          h add shift bound (le_max_right ..) pr big path far⟩)
  have subL : L.card ≤ K₁ := small a S ha hSc hSu hp bal L
    ((Finset.filter_subset ..).trans hA)
    (fun e he f hf => anti e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1)
    (fun _ m => (Finset.mem_filter.mp m).2)
  have subI : I.card ≤ K₂ := deep a S ha hSc hSu hp bal I
    ((Finset.filter_subset ..).trans hA)
    (fun e he f hf => anti e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1)
    (fun _ m => (Finset.mem_filter.mp m).2)
  have mass := ForkMass.separated_antichain h add two shift bound d hd
    (by omega : 0<a) hc prim bal F
    (fun e he => edges (Finset.mem_filter.mp he).1)
    (fun e he f hf => anti e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1)
    (fun e he => (Finset.mem_filter.mp he).2)
  have c1 := Finset.card_le_card cover
  have c2 := Finset.card_union_le (L ∪ I) F
  have c3 := Finset.card_union_le L I
  omega

/-- An unrestricted bound gives both restricted bounds at any chosen precision. -/
theorem converse (orig : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1) : H1 ∧ H2 := by
  constructor <;> intro c hc cp
  all_goals
    obtain ⟨B,hB⟩ := orig c hc cp
    refine ⟨1,B,by decide,?_⟩
    intro a S b u children smaller marked high edge ha hSc hSu hp bal A hA anti _
    exact hB a S ha hSc hSu hp bal A hA anti

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R2
