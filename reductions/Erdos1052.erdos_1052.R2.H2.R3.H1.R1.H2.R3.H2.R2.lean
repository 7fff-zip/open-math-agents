import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3

/-!
For each odd prime q, mark q when q+1 has an odd prime divisor. Thus the
unmarked primes are the Mersenne primes. Count marked prime occurrences
on both sides of the odd unitary-divisor balance, retaining multiplicities.

At a simple prime p with a nontrivial odd part of p+1, reserve the largest
odd prime factor if it is marked. A marked smaller child cannot spend that
occurrence. A reservation is missing precisely when the largest factor is
Mersenne. The two hypotheses count those parents using just the factors of
one shift. Parents with only Mersenne factors receive one allowance per
distinct binary seed prime. All but possibly 3 of those seed primes are
marked. The remaining cost is at most the number of prime factors of the
fixed core with multiplicity, plus one.

The unitary product formula is from Subbarao and Warren (1966).
The odd balance and Mersenne seed exclusion are reused from the merged
ancestor. The earlier reduction of this step (PR #53070) splits on the
number of grandchildren of the smaller child.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq mersenne_not_dvd_seed)

/-- Counting selected prime occurrences is additive across any nonzero product. -/
private theorem count_product (P : ℕ → Bool) (S : Finset ℕ) (f : ℕ → ℕ)
    (nz : ∀ p ∈ S, f p ≠ 0) :
    ((∏ p ∈ S, f p).primeFactorsList.filter P).length =
      ∑ p ∈ S, ((f p).primeFactorsList.filter P).length := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have nzS : ∀ r ∈ S, f r ≠ 0 := fun r hr => nz r (mem_insert_of_mem hr)
    have perm := Nat.perm_primeFactorsList_mul (nz p (mem_insert_self p S))
      (prod_ne_zero_iff.mpr nzS)
    rw [(perm.filter P).length_eq, List.filter_append, List.length_append, ih nzS]

private theorem count_support (P : ℕ → Bool) (n : ℕ) :
    (n.primeFactors.filter (fun q => P q)).card ≤ (n.primeFactorsList.filter P).length := by
  rw [Nat.primeFactors, ← List.toFinset_filter]
  exact List.toFinset_card_le _

/-- All but at most one distinct binary-seed prime have a non-Mersenne shift type. -/
private theorem seed_count (a : ℕ) :
    (2^a+1).primeFactors.card ≤
      ((2^a+1).primeFactorsList.filter (fun q => decide (ordCompl[2] (1+q) ≠ 1))).length + 1 := by
  classical
  let Q := (2^a+1).primeFactors
  have sub : Q.erase 3 ⊆ Q.filter (fun q => decide (ordCompl[2] (1+q) ≠ 1) = true) := by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have prime := Nat.prime_of_mem_primeFactors mem
    refine mem_filter.mpr ⟨mem,decide_eq_true ?_⟩
    intro hm
    have large : 3 < q := by
      have := prime.two_le
      by_contra! le
      have eq : q = 2 := by omega
      subst q
      have three : 3 ∣ ordCompl[2] (1+2) :=
        Nat.dvd_ordCompl_of_dvd_not_dvd (by decide) (by decide)
      rw [hm] at three
      exact (by decide : ¬ 3 ∣ 1) three
    have form := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [hm,mul_one] at form
    exact mersenne_not_dvd_seed prime large (by simpa [Nat.add_comm] using form.symm)
      (Nat.dvd_of_mem_primeFactors mem)
  have h := (card_le_card sub).trans (count_support _ _)
  change Q.card ≤ _
  by_cases h3 : 3 ∈ Q
  · rw [card_erase_of_mem h3] at h; omega
  · rw [erase_eq_of_notMem h3] at h; omega

/-- At a nonempty shift, every marked nonmaximum factor and, when possible,
the marked maximum use distinct occurrences. -/
private theorem local_reservation (D : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (D.filter (fun r => P r ∧ ∃ s ∈ D, r < s)).card + (if D.Nonempty then 1 else 0) ≤
      (D.filter P).card + (if D.Nonempty ∧ ∀ q ∈ D, ¬ P q then 1 else 0) +
      (if (∃ m ∈ D, ¬ P m ∧ ∀ q ∈ D, q ≤ m) ∧ ∃ r ∈ D, P r then 1 else 0) := by
  classical
  let C := D.filter (fun r => P r ∧ ∃ s ∈ D, r < s)
  have inc : C ⊆ D.filter P := fun r hr =>
    mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩
  have le := card_le_card inc
  change C.card + _ ≤ _
  by_cases hd : D.Nonempty
  · rw [if_pos hd]
    let m := D.max' hd
    have hm : m ∈ D := D.max'_mem hd
    have top : ∀ q ∈ D, q ≤ m := D.le_max'
    by_cases hp : P m
    · have notin : m ∉ C := by
        intro h
        obtain ⟨s,hs,lt⟩ := (mem_filter.mp h).2.2
        exact lt.not_ge (top s hs)
      have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inc, fun eq => notin (eq ▸ mem_filter.mpr ⟨hm,hp⟩)⟩)
      omega
    · by_cases some : ∃ r ∈ D, P r
      · have yes : (∃ m ∈ D, ¬P m ∧ ∀ q ∈ D, q ≤ m) ∧ ∃ r ∈ D, P r :=
          ⟨⟨m,hm,hp,top⟩,some⟩
        rw [if_pos yes]; omega
      · rw [if_pos ⟨hd,fun q hq h => some ⟨q,hq,h⟩⟩]; omega
  · rw [if_neg hd]; omega

/-- Count prime factors with multiplicity only when their successors have an
odd prime divisor. Binary seed factors and factors of the odd part of the
core successor product already occupy slots in this count. -/
theorem marked_account {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ {p}, p ∈ S → p.Prime ∧ 3 ≤ p)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let W := fun n : ℕ => (n.primeFactorsList.filter (fun q => decide (ordCompl[2] (1+q) ≠ 1))).length
    let k := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
    let D := fun p : ℕ => (ordCompl[2] (1+p)).primeFactors
    (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        ∃ g ∈ S, g ∣ 1+r)).card + W (2^a+1) + W k ≤
      (S.filter (fun p => (D p).Nonempty ∧ ∀ q ∈ D p, ordCompl[2] (1+q) = 1)).card +
      (S.filter (fun p => (∃ m ∈ D p, ordCompl[2] (1+m) = 1 ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, ordCompl[2] (1+r) ≠ 1)).card + W c := by
  classical
  dsimp only
  let d (p : ℕ) := ordCompl[2] (1+p)
  let D (p : ℕ) := (d p).primeFactors
  let P (q : ℕ) : Prop := d q ≠ 1
  let W (n : ℕ) := (n.primeFactorsList.filter (fun q => decide (P q))).length
  let pure (p : ℕ) : Prop := (D p).Nonempty ∧ ∀ q ∈ D p, ¬P q
  let mixed (p : ℕ) : Prop :=
    (∃ m ∈ D p, ¬P m ∧ ∀ q ∈ D p, q ≤ m) ∧ ∃ r ∈ D p, P r
  let C (p : ℕ) := (D p).filter (fun r => P r ∧ ∃ s ∈ D p, r < s)
  have dn (p : ℕ) : d p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have live (p : ℕ) : (D p).Nonempty ↔ P p := by
    constructor
    · rintro ⟨q,hq⟩ one
      exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one (one ▸ Nat.dvd_of_mem_primeFactors hq)
    · intro h
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,dn p⟩⟩
  have inside {p q : ℕ} (hq : q ∈ S) (dvd : q ∣ 1+p) : q ∈ D p := by
    have three := (hp hq).2
    have h2 : ¬ 2 ∣ q := fun h => (by omega : q ≠ 2)
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp hq).1).mp h).symm)
    exact Nat.mem_primeFactors.mpr
      ⟨(hp hq).1,Nat.dvd_ordCompl_of_dvd_not_dvd dvd h2,dn p⟩
  have cover : S.filter (fun r =>
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
      (∃ g ∈ S, g ∣ 1+r)) ⊆ S.biUnion C := by
    intro r hr
    obtain ⟨hrS,⟨p,his,hrd,s,hs,hrs,hsd⟩,⟨g,hg,hgd⟩⟩ := mem_filter.mp hr
    exact mem_biUnion.mpr ⟨p,his,mem_filter.mpr
      ⟨inside hrS hrd,(live r).mp ⟨g,inside hg hgd⟩,s,inside hs hsd,hrs⟩⟩
  have fork_bound := (card_le_card cover).trans card_biUnion_le
  have each (p : ℕ) : (C p).card + (if P p then 1 else 0) ≤
      W (d p) + (if pure p then 1 else 0) + (if mixed p then 1 else 0) := by
    have cap : ((D p).filter P).card ≤ W (d p) := by
      simpa only [decide_eq_true_eq] using count_support (fun q => decide (P q)) (d p)
    have h := local_reservation (D p) P
    change (C p).card + (if (D p).Nonempty then 1 else 0) ≤
      ((D p).filter P).card + (if pure p then 1 else 0) + (if mixed p then 1 else 0) at h
    have flag : (if P p then 1 else 0 : ℕ) = (if (D p).Nonempty then 1 else 0) := by
      simp only [live p]
    rw [flag]
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right cap _) _)
  have charge := sum_le_sum (s := S) (fun p _ => each p)
  simp only [sum_add_distrib] at charge
  rw [← card_filter P S, ← card_filter pure S, ← card_filter mixed S] at charge
  let k := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
  have kpos : k ≠ 0 := (Nat.ordCompl_pos 2
    (prod_ne_zero_iff.mpr (fun q _ => by omega))).ne'
  have mass_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : W (x*y) = W x + W y := by
    dsimp only [W]
    rw [((Nat.perm_primeFactorsList_mul hx hy).filter _).length_eq,
      List.filter_append,List.length_append]
  have hp2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp h).1,by have := (hp h).2; omega⟩
  have oddbal := odd_balance_eq (by omega : 0 < a) hc hp2 balance
  change (2^a+1)*k*(∏ p ∈ S, d p) = c*(∏ p ∈ S, p) at oddbal
  have sums := congrArg W oddbal
  have seedpos : (2:ℕ)^a+1 ≠ 0 := Nat.succ_ne_zero _
  rw [mass_mul (mul_ne_zero seedpos kpos) (prod_ne_zero_iff.mpr (fun p _ => dn p)),
    mass_mul seedpos kpos, mass_mul hc.pos.ne' (prod_ne_zero_iff.mpr (fun p h => (hp h).1.ne_zero))] at sums
  have left : W (∏ p ∈ S, d p) = ∑ p ∈ S, W (d p) := count_product _ _ _ (fun p _ => dn p)
  have right : W (∏ p ∈ S, p) = (S.filter P).card := by
    rw [show W (∏ p ∈ S, p) = ∑ p ∈ S, W p from
      count_product _ S id (fun p h => (hp h).1.ne_zero),card_filter]
    apply sum_congr rfl
    intro p h
    simp only [W,Nat.primeFactorsList_prime (hp h).1]
    by_cases e : d p = 1 <;> simp [P,e]
  rw [left,right] at sums
  have finish {f m n t u v z w h : ℕ} (bound : f ≤ m) (charge : m+n ≤ t+u+v)
      (balance : z+w+t = h+n) : f+z+w ≤ u+v+h := by omega
  simpa only [pure,mixed,P,not_not] using finish fork_bound charge sums

/-- The number of nonmaximum simple children that themselves have a simple child,
plus the distinct binary seed primes, is limited by two counts of parent shifts
and a fixed-core error. No size cutoff on grandchildren is needed. -/
theorem fork_account {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ {p}, p ∈ S → p.Prime ∧ 3 ≤ p)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let D := fun p : ℕ => (ordCompl[2] (1+p)).primeFactors
    (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        ∃ g ∈ S, g ∣ 1+r)).card + (2^a+1).primeFactors.card ≤
      (S.filter (fun p => (D p).Nonempty ∧ ∀ q ∈ D p, ordCompl[2] (1+q) = 1)).card +
      (S.filter (fun p => (∃ m ∈ D p, ordCompl[2] (1+m) = 1 ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, ordCompl[2] (1+r) ≠ 1)).card + c.primeFactorsList.length + 1 := by
  classical
  let W (n : ℕ) := (n.primeFactorsList.filter (fun q => decide (ordCompl[2] (1+q) ≠ 1))).length
  have seed : (2^a+1).primeFactors.card ≤ W (2^a+1)+1 := seed_count a
  have core : W c ≤ c.primeFactorsList.length := List.length_filter_le ..
  have h := marked_account ha hc hp balance
  have weaken {f b k u v h s e : ℕ} (charge : f+b+k ≤ u+v+h)
      (seed : s ≤ b+1) (core : h ≤ e) : f+s ≤ u+v+e+1 := by omega
  exact weaken h seed core

private theorem match_bound {A B : Finset ℕ} {R : ℕ → ℕ → Prop}
    (hit : ∀ p ∈ A, ∃ r ∈ B, R p r)
    (unique : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ B, R p r → R q r → p = q) : A.card ≤ B.card := by
  classical
  let f (p : ℕ) := if h : p ∈ A then (hit p h).choose else 0
  have spec {p} (hp : p ∈ A) : f p ∈ B ∧ R p (f p) := by
    simpa only [f,dif_pos hp] using (hit p hp).choose_spec
  apply card_le_card_of_injOn f (fun p hp => (spec hp).1)
  intro p hp q hq eq
  exact unique p hp q hq (f p) (spec hp).1 (spec hp).2 (eq ▸ (spec hq).2)

/-- Conversely, both arithmetic counts are necessary up to explicit constants
depending only on c and the original cutoff T. -/
theorem reverse_account {a c T : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let D := fun p : ℕ => (ordCompl[2] (1+p)).primeFactors
    let F := S.filter (fun r =>
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ (∃ g ∈ S, g ∣ 1+r) ∧
      ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → T < g ∧ g ∈ S)
    let J := ∑ g ∈ range (max c T+1), (c.factorization g+1)
    let σ := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
    (S.filter (fun p => (D p).Nonempty ∧ ∀ q ∈ D p, ordCompl[2] (1+q) = 1)).card ≤
        (2^a+1).primeFactors.card + (σ.primeFactors.card + F.card + J) ∧
      (S.filter (fun p => (∃ m ∈ D p, ordCompl[2] (1+m) = 1 ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, ordCompl[2] (1+r) ≠ 1)).card ≤ F.card + 2*J := by
  classical
  intro D F J σ
  let d (p : ℕ) := ordCompl[2] (1+p)
  let N := S.filter (fun r => d r ≠ 1)
  let U := S.filter (fun p => (D p).Nonempty ∧ ∀ q ∈ D p, d q = 1)
  let V := S.filter (fun p => (∃ m ∈ D p, d m = 1 ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, d r ≠ 1)
  change U.card ≤ _ ∧ V.card ≤ _
  have hp2 (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨(hp p h).1,fun eq => (hp p h).2
      (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)⟩
  have dn (p : ℕ) : d p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have child {g p : ℕ} (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+p) : g ∈ D p := by
    exact Nat.mem_primeFactors.mpr ⟨hg,Nat.dvd_ordCompl_of_dvd_not_dvd hd
      (fun h => h2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hg).mp h).symm)),dn p⟩
  have dvd_shift {g p : ℕ} (hg : g ∈ D p) : g ∣ 1+p :=
    (Nat.dvd_of_mem_primeFactors hg).trans (Nat.ordCompl_dvd _ _)
  have oddbal := odd_balance_eq ha hc hp2 balance
  have div : (∏ p ∈ S, d p) ∣ c * ∏ p ∈ S, p := by
    rw [← oddbal]
    exact dvd_mul_left _ _
  have budget {g : ℕ} (pg : g.Prime) := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget
    hc.pos.ne' (fun p h => (hp p h).1) (fun p _ => dn p) div pg
  have unique {r p q : ℕ} (hr : r ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
      (h1 : r ∈ D p) (h2 : r ∈ D q) : p = q := by
    have no : ¬r ∣ c := fun hd => (hp r hr).2 (dvd_mul_of_dvd_right hd _)
    have b := budget (hp r hr).1
    rw [if_pos hr,Nat.factorization_eq_zero_of_not_dvd no,zero_add] at b
    exact card_le_one.mp b p (mem_filter.mpr ⟨hpS,Nat.dvd_of_mem_primeFactors h1⟩)
      q (mem_filter.mpr ⟨hqS,Nat.dvd_of_mem_primeFactors h2⟩)
  let Q := range (max c T+1)
  let E := S.filter (fun p => ∃ r ∈ D p, r ∈ Q)
  have cost : E.card ≤ J := by
    let fiber (g : ℕ) := if g.Prime then S.filter (fun p => g ∣ d p) else ∅
    have sub : E ⊆ Q.biUnion fiber := by
      intro p h
      obtain ⟨hs,r,hr,hrQ⟩ := mem_filter.mp h
      refine mem_biUnion.mpr ⟨r,hrQ,?_⟩
      rw [show fiber r = S.filter (fun p => r ∣ d p) by simp [fiber,Nat.prime_of_mem_primeFactors hr]]
      exact mem_filter.mpr ⟨hs,Nat.dvd_of_mem_primeFactors hr⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
    intro g _
    by_cases pg : g.Prime
    · have b := budget pg
      simp only [fiber,if_pos pg]
      split_ifs at b <;> omega
    · simp [fiber,pg]
  have clean {p g : ℕ} (hs : p ∈ S) (outside : p ∉ E) (hg : g ∈ D p) : T < g ∧ g ∈ S := by
    have large : max c T < g := by
      by_contra! small
      exact outside (mem_filter.mpr ⟨hs,g,hg,mem_range.mpr (by omega)⟩)
    have pg := Nat.prime_of_mem_primeFactors hg
    have divides := (Nat.dvd_of_mem_primeFactors hg).trans
      ((dvd_prod_of_mem d hs).trans div)
    rcases pg.dvd_mul.mp divides with dc | ds
    · have le := Nat.le_of_dvd hc.pos dc
      omega
    obtain ⟨r,hr,gr⟩ := (pg.prime.dvd_finsetProd_iff _).mp ds
    exact ⟨(le_max_right c T).trans_lt large,
      ((Nat.prime_dvd_prime_iff_eq pg (hp r hr).1).mp gr).symm ▸ hr⟩
  have paid {p r s : ℕ} (hpS : p ∈ S) (hr : r ∈ N) (hs : s ∈ S)
      (lt : r < s) (hrp : r ∣ 1+p) (hsp : s ∣ 1+p) (good : r ∉ E) : r ∈ F := by
    obtain ⟨hrS,hm⟩ := mem_filter.mp hr
    obtain ⟨g,pg,gd⟩ := Nat.exists_prime_and_dvd hm
    have hgd : g ∈ D r := Nat.mem_primeFactors.mpr ⟨pg,gd,dn r⟩
    exact mem_filter.mpr ⟨hrS,⟨p,hpS,hrp,s,hs,lt,hsp⟩,
      ⟨g,(clean hrS good hgd).2,dvd_shift hgd⟩,
      fun x px hx dx => clean hrS good (child px hx dx)⟩
  -- A parent of any marked simple child can reserve at most its greatest marked child.
  let A (p : ℕ) := N.filter (fun r => r ∣ 1+p)
  let L := S.filter (fun p => (A p).Nonempty)
  let best (p : ℕ) := if h : (A p).Nonempty then (A p).max' h else 0
  have room : L.card + U.card ≤ N.card := by
    have sub : L ∪ U ⊆ N := by
      intro p hpL
      rcases mem_union.mp hpL with h | h
      · obtain ⟨ps,r,hr⟩ := mem_filter.mp h
        have ⟨hrN,hd⟩ := mem_filter.mp hr
        have rs := (mem_filter.mp hrN).1
        have mem := child (hp2 r rs).1 (hp2 r rs).2 hd
        exact mem_filter.mpr ⟨ps, fun eq => (Nat.prime_of_mem_primeFactors mem).not_dvd_one
          (eq ▸ Nat.dvd_of_mem_primeFactors mem)⟩
      · obtain ⟨ps,⟨r,hr⟩,_⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨ps,fun eq => (Nat.prime_of_mem_primeFactors hr).not_dvd_one
          (eq ▸ Nat.dvd_of_mem_primeFactors hr)⟩
    have dis : Disjoint L U := by
      apply disjoint_left.mpr
      intro p hL hU
      obtain ⟨_,r,hr⟩ := mem_filter.mp hL
      obtain ⟨rn,hd⟩ := mem_filter.mp hr
      obtain ⟨rs,marked⟩ := mem_filter.mp rn
      exact marked ((mem_filter.mp hU).2.2 r (child (hp2 r rs).1 (hp2 r rs).2 hd))
    rw [← card_union_of_disjoint dis]
    exact card_le_card sub
  have feed := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.feeding_cover ha hc hp balance
  let seeds := (2^a+1).primeFactors ∪ σ.primeFactors
  have support : N ⊆ seeds ∪ (F ∪ E) ∪ L.image best := by
    intro r hr
    have rs := (mem_filter.mp hr).1
    rcases mem_union.mp (feed rs) with h | h
    · apply mem_union_left
      apply mem_union_left
      rcases mem_union.mp h with b | k
      · exact mem_union_left _ (Nat.mem_primeFactors.mpr
          ⟨(hp r rs).1,(mem_filter.mp b).2,Nat.succ_ne_zero _⟩)
      · exact mem_union_right _ (Nat.mem_primeFactors.mpr
          ⟨(hp r rs).1,(mem_filter.mp k).2,prod_ne_zero_iff.mpr (fun q _ => by omega)⟩)
    · obtain ⟨p,hpN,hrp⟩ := mem_biUnion.mp h
      have ps := (mem_filter.mp hpN).1
      have hd := (mem_filter.mp hrp).2
      have ra : r ∈ A p := mem_filter.mpr ⟨hr,hd⟩
      have non : (A p).Nonempty := ⟨r,ra⟩
      let s := (A p).max' non
      have sa : s ∈ A p := (A p).max'_mem non
      have le : r ≤ s := (A p).le_max' _ ra
      by_cases equal : r = s
      · exact mem_union_right _ (mem_image.mpr
          ⟨p,mem_filter.mpr ⟨ps,non⟩,by simpa only [best,dif_pos non] using equal.symm⟩)
      · apply mem_union_left
        apply mem_union_right
        by_cases bad : r ∈ E
        · exact mem_union_right _ bad
        · exact mem_union_left _ (paid ps hr (mem_filter.mp (mem_filter.mp sa).1).1
            (lt_of_le_of_ne le equal) hd (mem_filter.mp sa).2 bad)
  have split := (card_le_card support).trans (card_union_le _ _)
  have c1 := card_union_le seeds (F ∪ E)
  have c2 := card_union_le F E
  have c3 : seeds.card ≤ (2^a+1).primeFactors.card + σ.primeFactors.card := card_union_le _ _
  have c4 : (L.image best).card ≤ L.card := card_image_le
  constructor
  · omega
  -- A mixed parent has a marked child below a Mersenne sibling unless it spends a small factor.
  · have charge : (V \ E).card ≤ (F ∪ E).card := by
      apply match_bound (R := fun p r => r ∈ S ∧ r ∈ D p)
      · intro p h
        obtain ⟨vp,good⟩ := mem_sdiff.mp h
        obtain ⟨ps,⟨m,hm,unmarked,top⟩,r,hr,marked⟩ := mem_filter.mp vp
        have rs := (clean ps good hr).2
        have ms := (clean ps good hm).2
        have lt : r < m := lt_of_le_of_ne (top r hr) (fun eq => marked (eq ▸ unmarked))
        refine ⟨r,?_,rs,hr⟩
        by_cases bad : r ∈ E
        · exact mem_union_right _ bad
        · exact mem_union_left _ (paid ps (mem_filter.mpr ⟨rs,marked⟩) ms lt
            (dvd_shift hr) (dvd_shift hm) bad)
      · intro p hpA q hqA r _ pr qr
        exact unique pr.1 (mem_filter.mp (mem_sdiff.mp hpA).1).1
          (mem_filter.mp (mem_sdiff.mp hqA).1).1 pr.2 qr.2
    have cover : V ⊆ (V \ E) ∪ E := by
      intro p h
      by_cases e : p ∈ E
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,e⟩)
    have upper := (card_le_card cover).trans (card_union_le _ _)
    omega

/-- Excess of shifts supported entirely on odd Mersenne primes over binary seed primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      let D := fun p : ℕ => (ordCompl[2] (1+p)).primeFactors
      (S.filter (fun p => (D p).Nonempty ∧
        ∀ q ∈ D p, ordCompl[2] (1+q) = 1)).card ≤ (2^a+1).primeFactors.card + K

/-- Shifts with a Mersenne largest odd factor and a non-Mersenne odd factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      let D := fun p : ℕ => (ordCompl[2] (1+p)).primeFactors
      (S.filter (fun p => (∃ m ∈ D p, ordCompl[2] (1+m) = 1 ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, ordCompl[2] (1+r) ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H2 := by
  classical
  intro h1 h2 c hc powerful
  obtain ⟨A,hA⟩ := h1 c hc powerful
  obtain ⟨B,hB⟩ := h2 c hc powerful
  refine ⟨0,A+B+c.primeFactorsList.length+1,?_⟩
  intro a S
  dsimp only
  intro ha size box hp balance
  have account := fork_account (by omega : 0 < a) hc
    (S := S) (fun hm => ⟨(hp _ hm).1,(mem_Icc.mp (box hm)).1⟩) balance
  have pure := hA a S ha size box hp balance
  have mixed := hB a S ha size box hp balance
  have sub := card_le_card (Finset.monotone_filter_right S
    (fun r _ (h : (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
      (∃ g ∈ S, g ∣ 1+r) ∧
      ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → 0 < g ∧ g ∈ S) =>
        And.intro h.1 h.2.1))
  dsimp only at account pure mixed
  have finish {x y s u v e A B : ℕ} (h : x ≤ y) (k : y+s ≤ u+v+e+1)
      (i : u ≤ s+A) (j : v ≤ B) : x ≤ A+B+e+1 := by omega
  exact finish sub account pure mixed

/-- Neither of the two new uniform estimates imposes an extra uniformity assumption. -/
theorem converse (original : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H2) :
    H1 ∧ H2 := by
  classical
  constructor
  · intro c hc powerful
    obtain ⟨T,K,limit⟩ := original c hc powerful
    let σ := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
    let J := ∑ g ∈ range (max c T+1), (c.factorization g+1)
    refine ⟨σ.primeFactors.card+K+J,?_⟩
    intro a S
    dsimp only
    intro ha size box hp balance
    have upper := (reverse_account (T := T) (by omega : 0 < a) hc hp balance).1
    exact upper.trans (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_left (limit a S ha size box hp balance) _) _) _)
  · intro c hc powerful
    obtain ⟨T,K,limit⟩ := original c hc powerful
    let J := ∑ g ∈ range (max c T+1), (c.factorization g+1)
    refine ⟨K+2*J,?_⟩
    intro a S
    dsimp only
    intro ha size box hp balance
    exact (reverse_account (T := T) (by omega : 0 < a) hc hp balance).2.trans
      (Nat.add_le_add_right (limit a S ha size box hp balance) _)
/-- A locally balanced mixed branch: 61 has the larger Mersenne sibling 127,
and its own simple child is 31. The four shifts use no odd factor outside
the four primes. Full unitary balance also requires the other prime slots and the dyadic equation. -/
theorem mixed_component :
    Nat.Prime 15493 ∧ Nat.Prime 61 ∧ Nat.Prime 127 ∧ Nat.Prime 31 ∧
    1+15493 = 2*61*127 ∧ 1+61 = 2*31 ∧ 1+127 = 2^7 ∧ 1+31 = 2^5 ∧
    (1+15493)*(1+61)*(1+127)*(1+31) = 2^14*(61*127*31) := by
  norm_num

/-- Infinitely often the binary source supplies the root exactly once and
none of the three children. The modulus includes the square of the root. -/
theorem mixed_seed (t : ℕ) :
    let m := 15493^2*61*127*31
    Nat.gcd (2^(2582+t*Nat.totient m)+1) m = 15493 := by
  intro m
  have cop : Nat.Coprime 2 m := by decide
  have period : Nat.ModEq m (2^(t*Nat.totient m)) 1 := by
    rw [Nat.mul_comm t, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow t
  have same : Nat.ModEq m (2^(2582+t*Nat.totient m)+1) (2^2582+1) := by
    rw [pow_add]
    simpa only [mul_one] using (period.mul_left (2^2582)).add_right 1
  apply same.gcd_eq.trans
  change Nat.gcd (2^2582+1) (15493^2*61*127*31) = 15493
  rw [show (2582:ℕ) = 128*20+22 by decide,pow_add,pow_mul]
  decide

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2
