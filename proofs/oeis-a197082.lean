import OMAStatements.S_oeis_a197082
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice

/-!
# Proper divisors recur in OEIS A197082

The greedy sequence is a divisibility antichain with strictly increasing
prime-factor count. If a prime power is never selected, then every term is
bounded by the power of that prime at its factor count. Earlier powers of
smaller primes bound their exponents; the resulting ratio bound leaves only
finitely many possible parts coprime to the chosen prime. This contradicts
the antichain condition. To prove recurrence for a proper divisor, introduce
a new large prime and use the earliest term obstructing the divisor multiplied
by a power of that prime. Greedy minimality forces this term to contain the
whole divisor.
-/

namespace OMA.S_oeis_a197082

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private def candidates (l : List ℕ) (w : ℕ) : Set ℕ :=
  {m | Ω m = w ∧ ∀ x ∈ l, ¬ x ∣ m}

private theorem candidates_nonempty (l : List ℕ) (w : ℕ)
    (hl : ∀ x ∈ l, 1<x) : (candidates l w).Nonempty := by
  obtain ⟨p,hp_ge,hp⟩ := Nat.exists_infinite_primes (l.sum+1)
  refine ⟨p^w, cardFactors_apply_prime_pow hp, fun x hx hd => ?_⟩
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hkpos : 0 < k := by
    by_contra! h0
    have hk0 : k = 0 := by omega
    have hx' := hl x hx
    rw [hk,hk0,pow_zero] at hx'
    omega
  have hp_le : p ≤ p^k := Nat.le_of_dvd (Nat.pow_pos hp.pos)
    (dvd_pow_self _ hkpos.ne')
  have hx_le : x ≤ l.sum := List.le_sum_of_mem hx
  rw [hk] at hx_le
  omega

@[simp] theorem a_zero : a 0 = 2 := rfl

theorem terms_succ_a (n : ℕ) : terms (n+1) = terms n ++ [a (n+1)] := by
  have hh : a (n+1) = sInf (candidates (terms n) (n+2)) := by
    simp [a,terms,candidates]
  rw [hh]
  rfl

private theorem a_succ_def (n : ℕ) : a (n+1) = sInf (candidates (terms n) (n+2)) := by
  simp [a,terms,candidates]

private theorem terms_nonunit (n : ℕ) : ∀ x ∈ terms n, 1<x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rw [terms_succ_a,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact ih x hx
    have hmem := Nat.sInf_mem (candidates_nonempty (terms n) (n+2) ih)
    have hw : Ω (a (n+1)) = n+2 := by
      rw [a_succ_def]
      exact hmem.1
    exact cardFactors_pos_iff_one_lt.mp (by omega)

theorem a_weight (n : ℕ) : Ω (a n) = n+1 := by
  cases n with
  | zero => exact cardFactors_apply_prime Nat.prime_two
  | succ n =>
    rw [a_succ_def]
    exact (Nat.sInf_mem (candidates_nonempty (terms n) (n+2) (terms_nonunit n))).1

theorem a_nonunit (n : ℕ) : 1 < a n :=
  cardFactors_pos_iff_one_lt.mp (by rw [a_weight]; omega)

theorem mem_terms_iff (n m : ℕ) : m ∈ terms n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [terms,eq_comm]
  | succ n ih =>
    rw [terms_succ_a,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,hi,rfl⟩|rfl)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨n+1,le_rfl,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases eq_or_lt_of_le hi with rfl|hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨i,by omega,rfl⟩

theorem a_nodvd {i j : ℕ} (h : i<j) : ¬ a i ∣ a j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hi : a i ∈ terms n := (mem_terms_iff n (a i)).mpr ⟨i,by omega,rfl⟩
  rw [show n.succ=n+1 from rfl, a_succ_def]
  exact (Nat.sInf_mem (candidates_nonempty (terms n) (n+2) (terms_nonunit n))).2 _ hi

theorem a_min (n m : ℕ) (hm : Ω m = n+1) (h : ∀ i<n, ¬ a i ∣ m) : a n ≤ m := by
  cases n with
  | zero =>
    have hp := cardFactors_eq_one_iff_prime.mp hm
    exact hp.two_le
  | succ n =>
    rw [a_succ_def]
    apply Nat.sInf_le (s := candidates (terms n) (n+2))
    refine ⟨hm,fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := (mem_terms_iff n x).mp hx
    exact h i (by omega)

end OMA.S_oeis_a197082

namespace A197082Bound

open Finset
open scoped ArithmeticFunction.Omega

theorem bern_nat (p s : ℕ) :
    (p+s)*p^s ≤ p*(p+1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
      simp only [pow_succ]
      calc
        (p+(s+1))*(p^s*p) ≤ ((p+s)*p^s)*(p+1) := by
          rw [show (p+(s+1))*(p^s*p) = ((p+(s+1))*p)*p^s by ring,
              show ((p+s)*p^s)*(p+1) = ((p+s)*(p+1))*p^s by ring]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ p*((p+1)^s*(p+1)) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ ih

theorem bounded {p L m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hl : ∀ q, q.Prime → q < p → m.factorization q ≤ L)
    (hb : m ≤ p ^ ArithmeticFunction.cardFactors m) :
    ∃ b k : ℕ, m = b * p^k ∧ b ≤ p^(p*L+p^(p*L+1)) := by
  classical
  let e := m.factorization
  let S := m.primeFactors
  let A := S.filter (· < p)
  let B := S.filter (p < ·)
  let v := ∑ q ∈ A, e q
  let s := ∑ q ∈ B, e q
  let k := e p
  let a := ∏ q ∈ A, q ^ (e q)
  let c := ∏ q ∈ B, q ^ (e q)
  have hhS : ∀ q ∈ S, q.Prime := fun q h => Nat.prime_of_mem_primeFactors h
  have hadd : (S.filter (fun q => ¬ q < p)).filter (· ≠ p) = B := by
    ext q
    simp only [B, mem_filter]
    constructor
    · rintro ⟨⟨hm, h1⟩,h2⟩
      exact ⟨hm,by omega⟩
    · rintro ⟨hm, h1⟩
      exact ⟨⟨hm,by omega⟩,by omega⟩
  have hsing : (S.filter (fun q => ¬ q < p)).filter (· = p) =
      if p ∈ S then {p} else ∅ := by
    split <;> rename_i hP <;> ext q <;> simp_all [Finset.mem_filter]
    · grind
  have hezero : p ∉ S → e p = 0 := by
    intro hh
    exact Finsupp.notMem_support_iff.mp hh
  have hsum_eq : ∑ q ∈ (S.filter (fun q => ¬ q < p)).filter (· = p), e q = k := by
    rw [hsing]
    split
    · simp [k]
    · rename_i h
      simp [k,hezero h]
  have hprod_eq : ∏ q ∈ (S.filter (fun q => ¬ q < p)).filter (· = p), q ^ (e q) = p^k := by
    rw [hsing]
    split
    · simp [k]
    · rename_i h
      simp [k,hezero h]
  have hg : Ω m = v + (k+s) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    change ∑ q ∈ S, e q = _
    rw [← Finset.sum_filter_add_sum_filter_not S (· < p),
        ← Finset.sum_filter_add_sum_filter_not (S.filter (fun q => ¬ q < p)) (· = p),
        hsum_eq, hadd]
  have hprod : m = a * (p^k*c) := by
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self hm.ne']
    change ∏ q ∈ S, q ^ (e q) = _
    rw [← Finset.prod_filter_mul_prod_filter_not S (· < p),
        ← Finset.prod_filter_mul_prod_filter_not (S.filter (fun q => ¬ q < p)) (· = p),
        hprod_eq, hadd]
  have ha : 1 ≤ a := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hhS q (mem_filter.mp hq).1).ne_zero)
  have hsprod : (p+1)^s ≤ c := by
    change (p+1)^(∑ q ∈ B, e q) ≤ c
    have H (s : Finset ℕ) : (p+1)^(∑ q ∈ s, e q) = ∏ q ∈ s, (p+1)^(e q) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
    rw [H]
    apply Finset.prod_le_prod'
    intro q hq
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (mem_filter.mp hq).2) _
  have hv : v ≤ p*L := by
    calc
      v ≤ ∑ q ∈ A, L := Finset.sum_le_sum fun q hq =>
        hl q (hhS q (mem_filter.mp hq).1) (mem_filter.mp hq).2
      _ = A.card * L := by simp
      _ ≤ p*L := by
        apply Nat.mul_le_mul_right
        rw [← Finset.card_range p]
        exact Finset.card_le_card fun q hq => mem_range.mpr (mem_filter.mp hq).2
  have hbc : a*c ≤ p^(v+s) := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hp.pos k)
    calc
      a*c*p^k = m := by rw [hprod]; ring
      _ ≤ p ^ Ω m := hb
      _ = p^(v+s)*p^k := by rw [hg, ← pow_add]; congr 1; omega
  have hb1 : (p+1)^s ≤ p^(v+s) := hsprod.trans (by
    calc
      c ≤ a*c := by nth_rw 1 [← one_mul c]; exact Nat.mul_le_mul_right _ ha
      _ ≤ _ := hbc)
  have hsize : s ≤ p^(p*L+1) := by
    have h := (bern_nat p s).trans (Nat.mul_le_mul_left p hb1)
    rw [pow_add p v s, ← Nat.mul_assoc, ← pow_succ' p v] at h
    have hh := Nat.le_of_mul_le_mul_right h (pow_pos hp.pos s)
    exact (Nat.le_add_left s p).trans (hh.trans (Nat.pow_le_pow_right hp.pos (by omega)))
  refine ⟨a*c,k,?_ , hbc.trans (Nat.pow_le_pow_right hp.pos (by omega))⟩
  rw [hprod]; ring


end A197082Bound

namespace A197082Pure
open ArithmeticFunction

/-- Any candidate no larger than p to its total prime-factor count, with bounded
exponents at smaller primes, has a bounded part away from p. -/
def BoundedAway (p : ℕ) : Prop :=
  ∀ L, ∃ B, ∀ m, 0 < m → m ≤ p^(cardFactors m) →
    (∀ q < p, q.Prime → m.factorization q ≤ L) →
    ∃ b k, m = b*p^k ∧ b ≤ B

private lemma uniform_witness (f : ℕ → ℕ) (p : ℕ)
    (H : ∀ q < p, q.Prime → ∃ k, f k = q^(k+1)) :
    ∃ N, ∀ q < p, q.Prime → ∃ k < N, f k = q^(k+1) := by
  induction p with
  | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ p ih =>
    obtain ⟨N,hN⟩ := ih (fun q hq => H q (by omega))
    by_cases hp : p.Prime
    · obtain ⟨k,hk⟩ := H p (by omega) hp
      refine ⟨max N (k+1), fun q hq hqp => ?_⟩
      by_cases he : q=p
      · subst q
        exact ⟨k, (Nat.lt_succ_self _).trans_le (le_max_right _ _), hk⟩
      · obtain ⟨j,hj,heq⟩ := hN q (by omega) hqp
        exact ⟨j,hj.trans_le (le_max_left _ _),heq⟩
    · refine ⟨N, fun q hq hqp => hN q ?_ hqp⟩
      by_contra! ht
      have he : q=p := by omega
      exact hp (he ▸ hqp)

/-- A finite menu for the p-free part prevents infinitely many strictly
increasing degrees while all terms form a divisibility antichain. -/
lemma pure_prime_power (f : ℕ → ℕ) (degree : ∀ n, cardFactors (f n) = n+1)
    (ban : ∀ i j, i < j → ¬ f i ∣ f j)
    (minimal : ∀ n m, cardFactors m = n+1 → (∀ i < n, ¬ f i ∣ m) → f n ≤ m)
    (bound : ∀ p, p.Prime → BoundedAway p) :
    ∀ p, p.Prime → ∃ k, f k = p^(k+1) := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_contra! hnone
    have hpos (n : ℕ) : 0 < f n :=
      ((cardFactors_pos_iff_one_lt).mp (by rw [degree]; omega)).pos
    have hupper (n : ℕ) : f n ≤ p^(cardFactors (f n)) := by
      rw [degree]
      refine minimal n _ (cardFactors_apply_prime_pow hp) ?_
      intro i _ hi
      obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow hp).mp hi
      have hei : i+1 = k := (degree i).symm.trans
        (he ▸ cardFactors_apply_prime_pow hp (k:=k))
      exact hnone i (by simpa only [hei] using he)
    obtain ⟨N,hN⟩ := uniform_witness f p ih
    obtain ⟨B,hB⟩ := bound p hp N
    have hparts (n : ℕ) : ∃ b, ∃ k, f (n+N) = b*p^k ∧ b ≤ B := by
      refine hB _ (hpos _) (hupper _) ?_
      intro q hq hqp
      obtain ⟨j,hj,he⟩ := hN q hq hqp
      have hforbid := ban j (n+N) (by omega)
      rw [he] at hforbid
      have hqn : q^(j+1) ∣ f (n+N) ↔ j+1 ≤ (f (n+N)).factorization q := hqp.pow_dvd_iff_le_factorization (hpos (n+N)).ne'
      have hne : ¬ j+1 ≤ (f (n+N)).factorization q := mt hqn.mpr hforbid
      omega
    choose b k hprod hbd using hparts
    let idx : ℕ → Fin (B+1) := fun n => ⟨b n, Nat.lt_succ_of_le (hbd n)⟩
    have hidx : Function.Injective idx := by
      refine Function.Injective.of_lt_imp_ne ?_
      intro i j hij he
      have heb : b i = b j := congrArg Fin.val he
      have hbpos : (b i) ≠ 0 := by
        intro hz
        have hz' := hprod i
        rw [hz, zero_mul] at hz'
        exact (hpos _).ne' hz'
      have hdegree (n : ℕ) (hbn : b n ≠ 0) : n+N+1 = cardFactors (b n) + k n := by
        rw [← degree (n+N), hprod n,
          cardFactors_mul hbn (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
      have hi := hdegree i hbpos
      have hj := hdegree j (heb ▸ hbpos)
      rw [heb] at hi
      have hk : k i ≤ k j := by omega
      apply ban (i+N) (j+N) (by omega)
      rw [hprod i, hprod j, heb]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hk)
    let : Finite ℕ := Finite.of_injective idx hidx
    exact not_finite ℕ

end A197082Pure

namespace A197082Obstruction
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private lemma omega_dvd_le {x y : ℕ} (hy : 0 < y) (h : x ∣ y) : Ω x ≤ Ω y := by
  obtain ⟨z,hz⟩ := h
  have hx : x ≠ 0 := by rintro rfl; simp at hz; omega
  have hzp : z ≠ 0 := by rintro rfl; simp at hz; omega
  rw [hz, cardFactors_mul hx hzp]
  omega

private lemma omega_dvd_lt {x y : ℕ} (hy : 0 < y) (h : x ∣ y) (hne : x ≠ y) :
    Ω x < Ω y := by
  obtain ⟨z,hz⟩ := h
  have hx : x ≠ 0 := by rintro rfl; simp at hz; omega
  have hzp : 1 < z := by
    by_contra! hh
    have h : z = 0 ∨ z = 1 := by omega
    rcases h with rfl|rfl
    · simp at hz; omega
    · simp at hz; exact hne hz.symm
  have hs := cardFactors_pos_iff_one_lt.mpr hzp
  rw [hz, cardFactors_mul hx (by omega)]
  omega

theorem recurring {f : ℕ → ℕ} (degree : ∀ n, Ω (f n) = n+1)
    (ban : ∀ i j, i < j → ¬ f i ∣ f j)
    (minimal : ∀ n m : ℕ, Ω m = n + 1 → (∀ i : ℕ, Nat.lt i n → ¬ (f i ∣ m)) → f n ≤ m)
    (pure : ∀ p, p.Prime → ∃ k, f k=p^(k+1)) :
    ∀ n d, d ∣ f n → d ≠ f n → {k : ℕ | d ∣ f k}.Infinite := by
  classical
  intro n d hd hne
  have hpos (i : ℕ) : 0 < f i := by
    have h0 : 0 < Ω (f i) := by rw [degree]; omega
    have := cardFactors_pos_iff_one_lt.mp h0
    omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (hpos n)
  have hdn := omega_dvd_lt (hpos n) hd hne
  rw [degree] at hdn
  have hno (i : ℕ) : ¬ f i ∣ d := by
    intro hi
    by_cases hlt : i < n
    · exact ban i n hlt (hi.trans hd)
    · have hh := omega_dvd_le hdpos hi
      rw [degree] at hh
      omega
  by_contra hfin
  obtain ⟨N,hN⟩ := (show {k : ℕ | d ∣ f k}.Finite from Classical.not_not.mp hfin).bddAbove
  let K := max (N+1) (Ω d)
  let P := (Finset.range K).sup f
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (max d P + 1)
  have hBig : max d P < p := by omega
  have hdp : d < p := (le_max_left d P).trans_lt hBig
  have hPp : P < p := (le_max_right d P).trans_lt hBig
  have hExists : ∃ t, ∃ j, f j ∣ d*p^t := by
    obtain ⟨k,hk⟩ := pure p hp
    exact ⟨k+1,k,hk ▸ dvd_mul_left _ _⟩
  let t := Nat.find hExists
  obtain ⟨j,hj⟩ := Nat.find_spec hExists
  change f j ∣ d*p^t at hj
  have hfirst (u : ℕ) (hu : u<t) : ∀ i, ¬ f i ∣ d*p^u := by
    intro i hi
    exact Nat.find_min hExists hu ⟨i,hi⟩
  have htpos : 0<t := by
    by_contra! h
    have h0 : t=0 := by omega
    rw [h0,pow_zero,mul_one] at hj
    exact hno j hj
  obtain ⟨e,q,he,hq,hf⟩ := exists_dvd_and_dvd_of_dvd_mul hj
  obtain ⟨u,hu,hqu⟩ := (Nat.dvd_prime_pow hp).mp hq
  rw [hqu] at hf
  have hut : u=t := by
    by_contra hne
    apply hfirst u (by omega) j
    rw [hf]
    exact mul_dvd_mul_right he _
  rw [hut] at hf
  have hpp : p ∣ f j := by
    rw [hf, show t = (t-1)+1 by omega,pow_succ]
    exact dvd_mul_left p (p^(t-1)) |>.trans (dvd_mul_left _ _)
  have hjK : K≤j := by
    by_contra! h
    have hb : f j ≤ P := Finset.le_sup (f := f) (Finset.mem_range.mpr h)
    have hh := Nat.le_of_dvd (hpos j) hpp
    omega
  have hjN : N < j := lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans hjK)
  have hjd : ¬ d ∣ f j := by
    intro hdj
    exact (not_lt_of_ge (hN (show j ∈ {k : ℕ | d ∣ f k} from hdj))) hjN
  have hed : e ≠ d := by
    rintro rfl
    exact hjd (hf ▸ dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := he
  have hepos : 0<e := Nat.pos_of_dvd_of_pos ⟨b,hb⟩ hdpos
  have hbpos : 1<b := by
    by_contra! ht
    have h : b=0 ∨ b=1 := by omega
    rcases h with rfl|rfl
    · simp at hb; omega
    · simp at hb; exact hed hb.symm
  have hub : 0 < Ω b := cardFactors_pos_iff_one_lt.mpr hbpos
  have hbd : b≤d := Nat.le_of_dvd hdpos ⟨e, by rw [hb,mul_comm]⟩
  have hdOmega : Ω d = Ω e + Ω b := by rw [hb,cardFactors_mul (by omega) (by omega)]
  have hjOmega : j+1 = Ω e+t := by
    rw [←degree j,hf,cardFactors_mul (by omega) (pow_ne_zero _ hp.ne_zero),
      cardFactors_apply_prime_pow hp]
  have htO : Ω b ≤ t := by
    have hk : Ω d ≤ j := (le_max_right _ _).trans hjK
    omega
  have hcdeg : Ω (d*p^(t-Ω b))=j+1 := by
    rw [cardFactors_mul (by omega) (pow_ne_zero _ hp.ne_zero),cardFactors_apply_prime_pow hp]
    omega
  have hcMin := minimal j (d*p^(t-Ω b)) hcdeg
    (fun i _ => hfirst _ (by omega) i)
  rw [hf,hb,mul_assoc] at hcMin
  have hprice : b < p ^ Ω b := lt_of_lt_of_le (lt_of_le_of_lt hbd hdp) (by
    calc
      p = p^1 := by simp
      _ ≤ p^Ω b := (Nat.pow_le_pow_iff_right hp.one_lt).mpr (by omega))
  have hlt := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right hprice (Nat.pow_pos hp.pos (n := t-Ω b))) hepos
  rw [← pow_add, show Ω b+(t-Ω b)=t by omega] at hlt
  exact (not_lt_of_ge hcMin) hlt

end A197082Obstruction

open OMA.S_oeis_a197082 in
theorem OMA.solution : type_of% @OMA.S_oeis_a197082.main := by
  apply A197082Obstruction.recurring a_weight (fun _ _ h => a_nodvd h) a_min
  apply A197082Pure.pure_prime_power a a_weight (fun _ _ h => a_nodvd h) a_min
  intro p hp L
  refine ⟨p^(p*L+p^(p*L+1)), fun m hm hb hl => ?_⟩
  exact A197082Bound.bounded hp hm (fun q hq hqp => hl q hqp hq) hb
