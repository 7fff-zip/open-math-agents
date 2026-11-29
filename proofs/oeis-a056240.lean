import OMAStatements.S_oeis_a056240
import Mathlib

/-!
# The Sycamore–Marcus recurrence for A056240

Represent an integer by its multiset of prime factors. If a minimizing
partition of n has a prime q at least P, removing q gives the recursive
candidate. Otherwise every factor is smaller than P.

For an even n, a list of factors between 2 and P has product at least
P(sum − P) whenever P ≥ 4 and the sum exceeds P. For odd n remove one
odd prime p. The remaining prime factors have even sum r ≥ 8. Their
product is at least 3(r−3): either they are all twos or another odd
prime separates them into two pieces of sums at least three.
When r ≤ P+3 this last estimate suffices. For r > P+3 use the capped
product bound on the remainder. These two comparisons give the candidate
coming from the partition P + 3 + (n−3−P).

Source: David James Sycamore and Michel Marcus, 2017 comment in
https://oeis.org/A056240.
-/

namespace PrimePartition
open OMA.S_oeis_a056240

private lemma sum_le_product (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ tl, 2 ≤ x := fun x hx => h x (by simp [hx])
    cases tl with
    | nil => simp
    | cons b t =>
      have hb := ht b (by simp)
      have hs : 2 ≤ (b::t).sum := by simp; omega
      have hi := ih ht
      simp only [List.sum_cons,List.prod_cons]
      change a + (b::t).sum ≤ a*(b::t).prod
      nlinarith [Nat.mul_le_mul_left a hi, Nat.mul_le_mul (show 1 ≤ a-1 by omega) (show 1 ≤ (b::t).sum-1 by omega),
        Nat.succ_pred_eq_of_pos (show 0<a by omega),Nat.succ_pred_eq_of_pos (show 0<(b::t).sum by omega)]

private lemma pair_est (u v c : ℕ) (hu : c ≤ u) (hv : c ≤ v) :
    c*(u+v) ≤ u*v+c*c := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  nlinarith

private lemma split_bound (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) (hlen : 2 ≤ l.length) :
    2*l.sum ≤ l.prod+4 := by
  match l with
  | a::b::tl =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hs : 2 ≤ (b::tl).sum := by simp; omega
    have ht := sum_le_product (b::tl) (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact (pair_est _ _ 2 ha hs).trans (by simpa only [List.prod_cons] using Nat.add_le_add_right (Nat.mul_le_mul_left a ht) 4)

/-- Capping each factor gives a quadratic lower bound on their product. -/
private theorem capped (P : ℕ) (hP : 4 ≤ P) (l : List ℕ)
    (h : ∀ x ∈ l, 2 ≤ x ∧ x ≤ P) : P*l.sum ≤ l.prod+P*P := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ⟨ha,hap⟩ := h a (by simp)
    have ht : ∀ x ∈ tl, 2 ≤ x ∧ x ≤ P := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hs := sum_le_product tl (fun x hx => (ht x hx).1)
    simp only [List.prod_cons,List.sum_cons]
    by_cases hsmall : tl.sum ≤ P
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hap
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hsmall
      nlinarith [Nat.mul_le_mul_left a hs,show 0 ≤ u*v by omega]
    by_cases hedge : tl.sum = P+1
    · have hlen : 2 ≤ tl.length := by
        match tl with
        | [] => simp at hedge
        | [b] => have := (ht b (by simp)).2; simp at hedge; omega
        | _::_::_ => simp
      have he := split_bound tl (fun x hx => (ht x hx).1) hlen
      rw [hedge] at he ⊢
      have hpa := pair_est P a 2 (by omega) ha
      nlinarith [Nat.mul_le_mul_left a he, Nat.mul_le_mul_left (a-1) hP,
        Nat.sub_add_cancel (show 1 ≤ a by omega)]
    have hi := ih ht
    have hd : P+2 ≤ tl.sum := by omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ha
    nlinarith [Nat.mul_le_mul_left a hi, Nat.zero_le (P*u*v), Nat.zero_le (P*v), Nat.zero_le (P*u)]

private lemma sum_ne_one (l : List ℕ) (h : ∀ x ∈ l, x.Prime) : l.sum ≠ 1 := by
  cases l with
  | nil => simp
  | cons x xs =>
    have := (h x (by simp)).two_le
    simp; omega

private lemma twos (t : ℕ) (ht : 4 ≤ t) : 3*(2*t) ≤ 2^t+9 := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    have hp : 2^4 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
    norm_num at hp; omega

private lemma even_remainder (l : List ℕ) (h : ∀ p ∈ l, p.Prime)
    (he : Even l.sum) (hs : 8 ≤ l.sum) : 3*l.sum ≤ l.prod+9 := by
  by_cases hx : ∃ p ∈ l, p ≠ 2
  · obtain ⟨p,hp,h2⟩ := hx
    have hh := (h p hp).eq_two_or_odd.resolve_left h2
    have hp3 : 3 ≤ p := by have := (h p hp).two_le; omega
    let t := l.erase p
    have hs' : l.sum = p+t.sum := (List.perm_cons_erase hp).sum_eq
    have hp' : l.prod = p*t.prod := (List.perm_cons_erase hp).prod_eq
    have ht : ∀ q ∈ t, q.Prime := fun _ hq => h _ (List.mem_of_mem_erase hq)
    have hn := sum_ne_one t ht
    rw [Nat.even_iff] at he
    have h3 : 3 ≤ t.sum := by omega
    rw [hs',hp']
    exact (pair_est p t.sum 3 hp3 h3).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left p (sum_le_product t (fun q hq => (ht q hq).two_le))) 9)
  · have eq := List.eq_replicate_of_mem (l:=l) (a:=2) (fun p hp => by_contra fun hd => hx ⟨p,hp,hd⟩)
    have hS : l.sum = l.length*2 := by
      calc l.sum = (List.replicate l.length 2).sum := congrArg List.sum eq
           _ = _ := by simp
    have hM : l.prod = 2^l.length := by
      calc l.prod = (List.replicate l.length 2).prod := congrArg List.prod eq
           _ = _ := by simp
    rw [hS,hM,mul_comm l.length 2]
    exact twos _ (by omega)

private lemma odd_numeric (P p r b : ℕ) (hp : 3 ≤ p) (hb : p < P)
    (ht : P+3 ≤ p+r) (he : 3*r ≤ b+9) (hc : P*r ≤ b+P*P) :
    3*P*(p+r-3-P) ≤ p*b := by
  have h1 : 3 ≤ p+r := by omega
  have h2 : P ≤ p+r-3 := by omega
  by_cases hr : r ≤ P+3
  · zify [h1,h2] at *
    nlinarith [mul_nonneg (show (0:ℤ) ≤ (P:ℤ)-p by omega)
      (show (0:ℤ) ≤ (P:ℤ)+3-r by omega), mul_le_mul_of_nonneg_left he (show 0 ≤ (p:ℤ) by positivity)]
  · zify [h1,h2] at *
    have h := mul_nonneg (show (0:ℤ) ≤ (p:ℤ)-3 by omega) (show (0:ℤ) ≤ (r:ℤ)-P-3 by omega)
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (p:ℤ) by positivity),
      mul_nonneg (show 0 ≤ (P:ℤ) by positivity) h]

private lemma odd_lower (P n : ℕ) (hP : 4 ≤ P) (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) (hcap : ∀ p ∈ l, p < P) (hs : l.sum=n)
    (ho : ¬Even n) (hgap : P+6 ≤ n) : 3*P*(n-3-P) ≤ l.prod := by
  have oddprime : ∃ p ∈ l, p ≠ 2 := by
    by_contra! hn
    have hl := List.eq_replicate_of_mem hn
    have eq := congrArg List.sum hl
    simp only [List.sum_replicate,smul_eq_mul] at eq
    rw [Nat.even_iff] at ho
    omega
  obtain ⟨p,hm,hne⟩ := oddprime
  let t := l.erase p
  have hsum : l.sum = p+t.sum := (List.perm_cons_erase hm).sum_eq
  have hprod : l.prod = p*t.prod := (List.perm_cons_erase hm).prod_eq
  have hpl := hcap p hm
  have hp3 : 3 ≤ p := by have := (hp p hm).two_le; omega
  have hodd := (hp p hm).eq_two_or_odd.resolve_left hne
  have htp : ∀ q ∈ t, q.Prime := fun q hq => hp q (List.mem_of_mem_erase hq)
  have htc : ∀ q ∈ t, 2 ≤ q ∧ q ≤ P := fun q hq =>
    ⟨(htp q hq).two_le,(hcap q (List.mem_of_mem_erase hq)).le⟩
  rw [Nat.even_iff] at ho
  have he : Even t.sum := Nat.even_iff.mpr (by omega)
  have ht8 : 8 ≤ t.sum := by have := Nat.even_iff.mp he; omega
  rw [←hs,hsum,hprod]
  exact odd_numeric P p t.sum t.prod hp3 hpl (by omega)
    (even_remainder t htp he ht8) (capped P hP t htc)

private theorem fromList (l : List ℕ) (h : ∀ q ∈ l, q.Prime) : sopfr l.prod = l.sum :=
  (Nat.primeFactorsList_unique rfl h).sum_eq.symm

private lemma witnesses (n : ℕ) (hn : 2 ≤ n) : ∃ l : List ℕ, (∀ q ∈ l, q.Prime) ∧ l.sum=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ≤ n
    · obtain ⟨l,hp,hs⟩ := ih (n-2) (by omega) (by omega)
      exact ⟨2::l,fun q h => by rcases List.mem_cons.mp h with rfl|h; exact Nat.prime_two; exact hp _ h,
        by simp [hs]; omega⟩
    · have hp : n.Prime := by interval_cases n <;> decide
      exact ⟨[n],by simpa,by simp⟩

private lemma a_spec (n : ℕ) (hn : 2 ≤ n) : sopfr (a n) = n := by
  obtain ⟨l,h,hs⟩ := witnesses n hn
  exact Nat.sInf_mem (s:={m : ℕ | sopfr m = n}) ⟨l.prod,(fromList l h).trans hs⟩

private lemma a_le_list (l : List ℕ) (hp : ∀ q ∈ l, q.Prime) :
    a l.sum ≤ l.prod := Nat.sInf_le (fromList l hp)

/-- Prefixing a prime to a minimizing partition supplies a competitor for the full sum. -/
private lemma a_le_split (n q : ℕ) (hq : q.Prime) (hqn : q<n-1) : a n ≤ q*a (n-q) := by
  have hc := a_spec (n-q) (by omega)
  have hn0 : a (n-q) ≠ 0 := by
    intro hz; rw [hz] at hc; simp [sopfr] at hc; omega
  let rest := (a (n-q)).primeFactorsList
  have hs : (q::rest).sum = n := by change q+sopfr (a (n-q))=n; omega
  have h := a_le_list (q::rest) (fun p hp => by
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hq
    · exact Nat.prime_of_mem_primeFactorsList hp)
  rw [hs] at h
  simpa [rest,Nat.prod_primeFactorsList hn0] using h

private lemma isolate {l : List ℕ} (hp : ∀ r ∈ l, r.Prime) {q : ℕ} (hq : q ∈ l)
    {n : ℕ} (hs : l.sum=n) (hn : ¬n.Prime) :
    q < n-1 ∧ q*a (n-q) ≤ l.prod := by
  let rest := l.erase q
  have eqs : l.sum = q+rest.sum := (List.perm_cons_erase hq).sum_eq
  have eqp : l.prod = q*rest.prod := (List.perm_cons_erase hq).prod_eq
  have hh : ∀ p ∈ rest, p.Prime := fun _ h => hp _ (List.mem_of_mem_erase h)
  have h1 := sum_ne_one rest hh
  have hqpr := hp q hq
  have h2 : 2 ≤ rest.sum := by
    by_contra! h
    have : n=q := by omega
    exact hn (this ▸ hqpr)
  exact ⟨by omega, by rw [show n-q=rest.sum by omega,eqp]; exact Nat.mul_le_mul_left q (a_le_list rest hh)⟩

theorem result : type_of% @OMA.S_oeis_a056240.main := by
  intro n hn hcomp h6 P hP
  obtain ⟨hmem, hmax⟩ := hP
  change PCandidate n P at hmem
  obtain ⟨hp,hpn,hpar⟩ := hmem
  let S : Set ℕ := {x | ∃ q : ℕ, q.Prime ∧ P ≤ q ∧ q < n-1 ∧ x=q*a (n-q)}
  have hS : P*a (n-P) ∈ S := ⟨P,hp,le_rfl,hpn,rfl⟩
  change a n = sInf S
  apply le_antisymm
  · obtain ⟨q,hq,_,hqn,eq⟩ := (Nat.sInf_mem (s:=S) ⟨_,hS⟩)
    rw [eq]; exact a_le_split n q hq hqn
  let l := (a n).primeFactorsList
  have ha := a_spec n hn
  have ha0 : a n ≠ 0 := by rintro h; rw [h] at ha; simp [sopfr] at ha; omega
  have hsum : l.sum=n := ha
  have hprod : l.prod=a n := Nat.prod_primeFactorsList ha0
  have hpr : ∀ q ∈ l, q.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  by_cases hbig : ∃ q ∈ l, P ≤ q
  · obtain ⟨q,hm,hq⟩ := hbig
    have hh := isolate hpr hm hsum hcomp
    exact (Nat.sInf_le (s:=S) (show q*a (n-q) ∈ S from ⟨q,hpr q hm,hq,hh.1,rfl⟩)).trans (hh.2.trans hprod.le)
  push Not at hbig
  have hlne : l ≠ [] := by intro h; rw [h] at hsum; simp at hsum; omega
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil l hlne
  have hb2 := (hpr b hb).two_le
  have hbP := hbig b hb
  apply (Nat.sInf_le hS).trans
  by_cases he : Even n
  · rw [if_pos he] at hpar
    let s := n-P
    have hs : s.Prime := hpar
    have hs2 := hs.two_le
    have hsum' : P+s=n := by dsimp [s]; omega
    have hP2 := hp.two_le
    have hsP : s ≤ P := by
      apply hmax
      change PCandidate n s
      exact ⟨hs,by omega,by rw [if_pos he,show n-s=P by omega]; exact hp⟩
    have hP4 : 4 ≤ P := by rw [Nat.even_iff] at he; omega
    have bound := capped P hP4 l (fun q h => ⟨(hpr q h).two_le,(hbig q h).le⟩)
    rw [hsum,hprod,←hsum',Nat.mul_add] at bound
    have hmin : a (n-P) ≤ s := by
      simpa using a_le_list [s] (by simpa using hs)
    apply (Nat.mul_le_mul_left P hmin).trans
    calc P*s ≤ a (P+s) := by omega
         _ = a n := by rw [hsum']
  · rw [if_neg he] at hpar
    let s := n-3-P
    have hs : s.Prime := hpar
    have hs2 := hs.two_le
    have eqs : P+s+3=n := by dsimp [s] at *; omega
    have hPod := hp.eq_two_or_odd.resolve_left (by omega)
    have he' := he
    rw [Nat.even_iff] at he'
    have hs3 : 3 ≤ s := by
      have h2 := hs.eq_two_or_odd
      omega
    have hP4 : 4 ≤ P := by
      by_contra! h
      have h2 : ∀ q ∈ l, q=2 := fun q hq => by have := (hpr q hq).two_le; have := hbig q hq; omega
      have hL := congrArg List.sum (List.eq_replicate_of_mem h2)
      simp only [List.sum_replicate,smul_eq_mul] at hL
      omega
    have bound := odd_lower P n hP4 l hpr hbig hsum he (by omega)
    have hm := a_le_list [3,s] (by simpa using (show Nat.Prime 3 ∧ s.Prime from ⟨by decide,hs⟩))
    simp only [List.sum_cons,List.sum_nil,add_zero,List.prod_cons,List.prod_nil,mul_one] at hm
    have hh : n-P = 3+s := by omega
    rw [hh]
    change 3*P*s ≤ l.prod at bound
    calc P*a (3+s) ≤ P*(3*s) := Nat.mul_le_mul_left _ hm
         _ = 3*P*s := by ring
         _ ≤ a n := bound.trans hprod.le

end PrimePartition

theorem OMA.solution : type_of% @OMA.S_oeis_a056240.main := PrimePartition.result
