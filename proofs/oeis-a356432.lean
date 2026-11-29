import OMAStatements.S_oeis_a356432
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Divisors

/-!
# A356432 is a permutation of the positive integers

A prime factor recurring in the greedy controller forces all its multiples to
occur. If even controllers stopped, candidates of the form `2*p` would make
all sufficiently late terms prime, and the resulting next-prime-divides-previous-plus-two
dynamics cannot continue. Once all evens occur, Fermat's little theorem
produces powers of two making every odd prime recur in the controller.
-/

namespace OMA.S_oeis_a356432

def control (x : ℕ) := x + x.divisors.card
noncomputable def term (n : ℕ) := (terms n).headD 0

private def eligible (l : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (control (l.headD 0))}

private theorem control_ge_two {x : ℕ} (hx : 0 < x) : 2 ≤ control x := by
  have h : 0 < x.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩
  unfold control
  omega

private theorem eligible_exists (l : List ℕ) (h : 0 < l.headD 0) : (eligible l).Nonempty := by
  let v := control (l.headD 0)
  have hv : 2 ≤ v := control_ge_two h
  have hz : v ≤ (l.sum+1)*v := by
    simpa using Nat.mul_le_mul_right v (show 1 ≤ l.sum+1 by omega)
  refine ⟨(l.sum+1)*v, ?_⟩
  change 0 < (l.sum+1)*v ∧ (l.sum+1)*v ∉ l ∧ 1 < ((l.sum+1)*v).gcd v
  refine ⟨by omega, fun hh => ?_, ?_⟩
  · have hle : (l.sum+1)*v ≤ l.sum := List.le_sum_of_mem hh
    have : (l.sum+1)*1 ≤ (l.sum+1)*v := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [Nat.gcd_eq_right (dvd_mul_left v _)]
    omega

private theorem next_mem (l : List ℕ) (h : 0 < l.headD 0) : next l ∈ eligible l :=
  Nat.sInf_mem (eligible_exists l h)

@[simp] theorem term_zero : term 0 = 1 := rfl
@[simp] theorem term_succ (n : ℕ) : term (n+1) = next (terms n) := rfl

theorem term_pos (n : ℕ) : 0 < term n := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_mem (terms n) ih).1

theorem term_coprime (n : ℕ) : 1 < (term (n+1)).gcd (control (term n)) :=
  (next_mem (terms n) (term_pos n)).2.2

theorem term_le_candidate (n k : ℕ) (hk : 0 < k) (hmiss : k ∉ terms n)
    (hg : 1 < k.gcd (control (term n))) : term (n+1) ≤ k :=
  Nat.sInf_le (show k ∈ eligible (terms n) from ⟨hk,hmiss,hg⟩)

theorem terms_contains (n k : ℕ) (hk : k ≤ n) : term k ∈ terms n := by
  induction n with
  | zero =>
    have h0 : k = 0 := by omega
    subst k
    simp [terms]
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hk'
    · simp [terms]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem mem_terms_iff (n k : ℕ) : k ∈ terms n ↔ ∃ i ≤ n, term i = k := by
  induction n with
  | zero =>
    simp [terms, eq_comm]
  | succ n ih =>
    change k ∈ next (terms n) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h|⟨i,hi,rfl⟩)
      · exact ⟨n+1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases eq_or_lt_of_le hi with rfl|hh
      · exact Or.inl rfl
      · exact Or.inr ⟨i,by omega,rfl⟩

theorem term_injective : Function.Injective term := by
  refine Function.Injective.of_lt_imp_ne ?_
  intro i j hlt he
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hi := terms_contains n i (by omega)
  rw [he,term_succ] at hi
  exact (next_mem (terms n) (term_pos n)).2.1 hi

theorem term_eventually_gt (B : ℕ) : ∃ N, ∀ n ≥ N, B < term n := by
  have hfin : ({n : ℕ | term n ≤ B}).Finite :=
    (Set.finite_le_nat B).preimage term_injective.injOn
  obtain ⟨N,hN⟩ := hfin.bddAbove
  refine ⟨N+1, fun n hn => ?_⟩
  by_contra! hh
  have : n ≤ N := hN hh
  omega

theorem one_based (n : ℕ) : a (n+1) = term n := by
  simp [a,term]

/-- Infinite eligibility of a common divisor saturates all its positive multiples. -/
theorem saturate (p : ℕ) (hp : 1 < p) (h : ∀ N, ∃ n ≥ N, p ∣ control (term n))
    (m : ℕ) (hm : 0 < m) (hpm : p ∣ m) : ∃ n, term n = m := by
  by_contra! hmiss
  obtain ⟨N,hN⟩ := term_eventually_gt m
  obtain ⟨n,hn,hpctl⟩ := h N
  have hg : 1 < m.gcd (control (term n)) :=
    hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hpctl))
  have hle := term_le_candidate n m hm
    (fun hh => let ⟨i,_,hi⟩ := (mem_terms_iff n m).mp hh; hmiss i hi) hg
  exact (not_lt_of_ge hle) (hN _ (by omega))

end OMA.S_oeis_a356432

namespace OMA.S_oeis_a356432

open ArithmeticFunction

theorem card_divisors_pow_of_prime {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q ^ e).divisors.card = e + 1 := by
  rw [← sigma_zero_apply]
  exact sigma_zero_apply_prime_pow hq

theorem control_prime {q : ℕ} (hq : q.Prime) : control q = q+2 := by
  unfold control
  have := card_divisors_pow_of_prime hq 1
  simpa using congrArg (q + ·) this

theorem even_control_pow_two_mul {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (e : ℕ) (he : 0 < e) : 2 ∣ control (2^e*q) := by
  have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm)
  have hcop' : Nat.Coprime (2^e) q := hcop.pow_left e
  have hcard := hcop'.card_divisors_mul
  have hqcard : q.divisors.card = 2 := by
    simpa using card_divisors_pow_of_prime hq 1
  rw [card_divisors_pow_of_prime Nat.prime_two, hqcard] at hcard
  have hpow : 2 ∣ 2^e := dvd_pow_self _ he.ne'
  unfold control
  rw [hcard]
  exact Nat.dvd_add (dvd_mul_of_dvd_left hpow _) (dvd_mul_left _ _)

private theorem no_small_controllers (B : ℕ)
    (h : ∀ q, q.Prime → ∃ N, ∀ n ≥ N, ¬ q ∣ control (term n)) :
    ∃ N, ∀ n ≥ N, ∀ q ≤ B, q.Prime → ¬ q ∣ control (term n) := by
  induction B with
  | zero => exact ⟨0,fun n hn q hq hqp => by have := hqp.two_le; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hp : (B+1).Prime
    · obtain ⟨N',hN'⟩ := h _ hp
      refine ⟨max N N', fun n hn q hq hqp => ?_⟩
      by_cases he : q = B+1
      · simpa [he] using hN' n (le_trans (le_max_right _ _) hn)
      · exact hN n (le_trans (le_max_left _ _) hn) q (by omega) hqp
    · exact ⟨N, fun n hn q hq hqp => hN n hn q
        (by by_contra! hh; exact hp (show (B+1).Prime from (show q = B+1 by omega) ▸ hqp)) hqp⟩

theorem eventually_prime_of_no_even
    (h : ∃ N, ∀ n ≥ N, ¬ 2 ∣ control (term n)) :
    ∃ N, ∀ n ≥ N, (term n).Prime := by
  obtain ⟨N,hN⟩ := h
  let B := ((terms N).sum + 2)
  have hpbound : ∀ q, q.Prime → ∃ M, ∀ n ≥ M, ¬ q ∣ control (term n) := by
    intro q hq
    by_cases hq2 : q = 2
    · exact ⟨N,by simpa [hq2] using hN⟩
    by_contra! hh
    have hbpow : B < 2^(B+1) := by
      exact (Nat.lt_two_pow_self (n:=B+1)).trans' (by omega)
    have hpos : 0 < 2^(B+1)*q := Nat.mul_pos (Nat.pow_pos (by omega)) hq.pos
    obtain ⟨n,hn⟩ := saturate q hq.one_lt hh _ hpos (dvd_mul_left _ _)
    have hc := even_control_pow_two_mul hq hq2 (B+1) (by omega)
    have hnlt : n < N := by
      by_contra! hge
      exact hN n hge (hn ▸ hc)
    have hle : 2^(B+1)*q ≤ (terms N).sum := by
      rw [← hn]
      exact List.le_sum_of_mem (terms_contains N n (by omega))
    have hpowle : 2^(B+1) ≤ 2^(B+1)*q := by
      simpa using Nat.mul_le_mul_left (2^(B+1)) hq.one_lt.le
    have hsB : (terms N).sum < B := by dsimp [B]; omega
    exact (not_lt_of_ge hle) (hsB.trans (hbpow.trans_le hpowle))
  obtain ⟨M,hM⟩ := no_small_controllers B hpbound
  refine ⟨M+1, fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (term_coprime i))
  have hqterm := hqd.trans (Nat.gcd_dvd_left _ _)
  have hqcontrol := hqd.trans (Nat.gcd_dvd_right _ _)
  have hqB : B < q := by
    by_contra! hh
    exact hM i (by omega) q hh hq hqcontrol
  have hq2 : q ≠ 2 := by dsimp [B] at hqB; omega
  have hmiss : ∀ j, term j ≠ 2*q := by
    intro j hj
    by_cases hjN : N ≤ j
    · have hc : 2 ∣ control (2*q) := by
        simpa using even_control_pow_two_mul hq hq2 1 (by omega)
      exact hN j hjN (hj ▸ hc)
    · have hs : 2*q ≤ (terms N).sum := by
        rw [←hj]
        exact List.le_sum_of_mem (terms_contains N j (by omega))
      dsimp [B] at hqB
      omega
  have hgc : 1 < (2*q).gcd (control (term i)) :=
    hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (dvd_mul_left q 2) hqcontrol))
  have hle := term_le_candidate i (2*q) (by omega)
    (fun hh => let ⟨j,_,hj⟩ := (mem_terms_iff i _).mp hh; hmiss j hj) hgc
  obtain ⟨k,hk⟩ := hqterm
  have hkpos : 0 < k := by
    by_contra! hle0
    have h := term_pos (i+1)
    have hk0 : k = 0 := by omega
    rw [hk,hk0,Nat.mul_zero] at h
    omega
  have hk2 : k ≤ 2 := by
    by_contra! hgt
    have hh : q*2 < q*k := Nat.mul_lt_mul_of_pos_left hgt hq.pos
    rw [hk,Nat.mul_comm 2 q] at hle
    omega
  have hk1 : k = 1 := by
    by_contra! hne
    have he : k = 2 := by omega
    exact hmiss (i+1) (by simpa [he,Nat.mul_comm] using hk)
  rw [hk,hk1,Nat.mul_one]
  exact hq

end OMA.S_oeis_a356432

namespace TauPrimeDescent

private lemma proper_dvd_two_mul_le {d n : ℕ} (hn : 0 < n) (hh : d ∣ n) (hne : d ≠ n) :
    2*d ≤ n := by
  obtain ⟨c,hc⟩ := hh
  have hp : 2 ≤ c := by
    by_contra! h
    have h' : c = 0 ∨ c = 1 := by omega
    rcases h' with rfl|rfl
    · simp at hc; omega
    · simp at hc; exact hne hc.symm
  rw [hc, mul_comm 2]
  exact Nat.mul_le_mul_left d hp

lemma primes_dividing_next (a b c : ℕ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ha6 : 6 < a)
    (hab : b ∣ a+2) (hbc : c ∣ b+2) : c < a := by
  have hb' : b ≤ a+2 := Nat.le_of_dvd (by omega) hab
  have hc' : c ≤ b+2 := Nat.le_of_dvd (by omega) hbc
  by_cases h₁ : b = a+2
  · by_cases h₂ : c = b+2
    · have hmore : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c := by omega
      rcases hmore with h|h|h
      · rcases ha.eq_one_or_self_of_dvd _ h with he|he <;> omega
      · rcases hb.eq_one_or_self_of_dvd _ h with he|he <;> omega
      · rcases hc.eq_one_or_self_of_dvd _ h with he|he <;> omega
    · have h := proper_dvd_two_mul_le (by omega) hbc h₂
      omega
  · have h := proper_dvd_two_mul_le (by omega) hab h₁
    omega

lemma not_eventually_prime (a : ℕ → ℕ)
    (hlarge : ∃ N : ℕ, ∀ n ≥ N, 6 < a n)
    (hdiv : ∀ n, (a n).Prime → (a (n+1)).Prime → a (n+1) ∣ a n+2) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, (a n).Prime := by
  rintro ⟨N,hN⟩
  obtain ⟨K,hK⟩ := hlarge
  let L := max K N
  let T : Set ℕ := {x | ∃ n ≥ L, a n = x}
  have hT : T.Nonempty := ⟨a L,L,le_rfl,rfl⟩
  obtain ⟨n,hn,he⟩ := Nat.sInf_mem hT
  have hnp : N ≤ n := (le_max_right _ _).trans hn
  have hnk : K ≤ n := (le_max_left _ _).trans hn
  have hp0 := hN n hnp
  have hp1 := hN (n+1) (by omega)
  have hp2 := hN (n+2) (by omega)
  have hdrop := primes_dividing_next (a n) (a (n+1)) (a (n+2)) hp0 hp1 hp2
    (hK n hnk) (hdiv n hp0 hp1) (hdiv (n+1) hp1 hp2)
  have hh : sInf T ≤ a (n+2) := Nat.sInf_le (show a (n+2) ∈ T from ⟨n+2,by omega,rfl⟩)
  exact not_lt_of_ge (he.trans_le hh) hdrop

lemma exists_nonprime_ge (a : ℕ → ℕ)
    (hlarge : ∃ N : ℕ, ∀ n ≥ N, 6 < a n)
    (hdiv : ∀ n, (a n).Prime → (a (n+1)).Prime → a (n+1) ∣ a n+2)
    (N : ℕ) : ∃ n ≥ N, ¬ (a n).Prime := by
  by_contra! h
  exact not_eventually_prime a hlarge hdiv ⟨N,h⟩

end TauPrimeDescent

namespace OMA.S_oeis_a356432

theorem term_prime_divides_control {n : ℕ} (hp : (term (n+1)).Prime) :
    term (n+1) ∣ control (term n) := by
  have hg := term_coprime n
  have hd : (term (n+1)).gcd (control (term n)) ∣ term (n+1) := Nat.gcd_dvd_left _ _
  rcases hp.eq_one_or_self_of_dvd _ hd with h|h
  · omega
  · rw [← h]
    exact Nat.gcd_dvd_right _ _

theorem term_not_eventually_prime : ¬ ∃ N : ℕ, ∀ n ≥ N, (term n).Prime :=
  TauPrimeDescent.not_eventually_prime term (term_eventually_gt 6) (by
    intro n hp hq
    simpa only [control_prime hp] using term_prime_divides_control hq)

theorem term_exists_nonprime_ge (N : ℕ) : ∃ n ≥ N, ¬ (term n).Prime := by
  by_contra! h
  exact term_not_eventually_prime ⟨N,h⟩

end OMA.S_oeis_a356432

namespace OMA.S_oeis_a356432

/-- For each odd prime, arbitrarily large powers of two make that prime
divide the next-step control value. -/
theorem even_controls_prime_above {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ Even x ∧ p ∣ control x := by
  let e : ℕ := (p-1) * (2+p*B)
  have he : B < e := by
    have h₁ : B ≤ p*B := by
      simpa using Nat.mul_le_mul_right B (show 1≤p by omega)
    have h₂ : 2+p*B ≤ e := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2+p*B) (show 1≤p-1 by omega)
    omega
  have hc : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (Nat.le_of_dvd (by decide : 0<2) hd).not_gt hp₂
  have : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime 2 hc
  have hcard : Fintype.card (ZMod p)ˣ = p-1 :=
    (ZMod.card_units_eq_totient p).trans (Nat.totient_prime hp)
  have hu := pow_card_eq_one (x := u)
  rw [hcard] at hu
  have hU := congrArg (fun v : (ZMod p)ˣ ↦ (v : ZMod p)) hu
  have hflt : (2:ℕ)^(p-1) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [u] using hU
  have hm : 2^e ≡ 1 [MOD p] := by
    unfold e
    rw [pow_mul]
    simpa using hflt.pow (2+p*B)
  have he₂ : p ∣ e+2 := by
    refine ⟨2+(p-1)*B,?_⟩
    unfold e
    have h' : (p - 1) * (2 + p * B) + 2 =
        (p - 1) * 2 + p * ((p-1)*B) + 2 := by ring
    rw [h']
    have h'' : (p-1)*2+2=p*2 := by omega
    calc
      _ = (p-1)*2+2 + p*((p-1)*B) := by ring
      _ = _ := by rw [h'']; ring
  have hg : p ∣ control (2^e) := by
    unfold control
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
    have h := hm.add_right (e+1)
    have h' : 1+(e+1)=e+2 := by omega
    rw [h'] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr he₂))
  have hbig : e < 2^e := Nat.lt_two_pow_self
  have hEven : Even (2^e) := by
    rw [even_iff_two_dvd]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [hn,pow_succ]
    exact dvd_mul_left _ _
  exact ⟨2^e,he.trans hbig,hEven,hg⟩

theorem prime_eligible_of_even_coverage
    (hE : ∀ m : ℕ, 0 < m → Even m → ∃ n, term n=m)
    {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    ∀ N, ∃ n ≥ N, p ∣ control (term n) := by
  intro N
  obtain ⟨x,hx,hxe,hxc⟩ := even_controls_prime_above hp hp₂ (terms N).sum
  obtain ⟨n,hn⟩ := hE x (by omega) hxe
  have hN : N ≤ n := by
    by_contra! hn'
    have hmem := terms_contains N n hn'.le
    rw [hn] at hmem
    exact hx.not_ge (List.le_sum_of_mem hmem)
  exact ⟨n,hN,by simpa only [hn] using hxc⟩

theorem all_of_even_coverage
    (hE : ∀ m : ℕ, 0 < m → Even m → ∃ n, term n=m) :
    ∀ m : ℕ, 0 < m → ∃ n, term n=m := by
  intro m hm
  by_cases hm₁ : m=1
  · exact ⟨0,by simpa [hm₁] using term_zero⟩
  by_cases hm₂ : Even m
  · exact hE m hm hm₂
  let p := m.minFac
  have hP : p.Prime := Nat.minFac_prime hm₁
  have hD : p ∣ m := Nat.minFac_dvd _
  have hp₀ : 2<p := by
    have h := hP.two_le
    by_contra! h₂
    have h₂' : p=2 := by omega
    rw [h₂'] at hD
    exact hm₂ (even_iff_two_dvd.mpr hD)
  exact saturate p (by omega) (prime_eligible_of_even_coverage hE hP hp₀) m hm hD


end OMA.S_oeis_a356432

namespace OMA.S_oeis_a356432

theorem exact_of_surjective (hs : ∀ m : ℕ, Nat.lt 0 m → ∃ n : ℕ, term n = m) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 1 ≤ a (i+1)
    rw [one_based]
    exact term_pos i
  · intro x hx y hy hxy
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    rw [one_based,one_based] at hxy
    rw [term_injective hxy]
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨n,hn⟩ := hs m hm
    exact ⟨n+1,by simp,by simpa [one_based] using hn⟩

end OMA.S_oeis_a356432

namespace OMA.S_oeis_a356432

theorem even_control_recurs : ∀ N, ∃ n ≥ N, 2 ∣ control (term n) := by
  intro N
  by_contra! h
  exact term_not_eventually_prime (eventually_prime_of_no_even ⟨N,h⟩)

theorem all_even_terms (m : ℕ) (hm : 0 < m) (he : Even m) :
    ∃ n, term n = m :=
  saturate 2 (by decide) even_control_recurs m hm (even_iff_two_dvd.mp he)

end OMA.S_oeis_a356432

open OMA.S_oeis_a356432 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356432.main := by
  exact exact_of_surjective (all_of_even_coverage all_even_terms)
