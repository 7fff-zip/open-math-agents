import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3

/-!
Write P for the simple odd prime divisors of n and z for its repeated odd prime.
Join q to each r in P dividing q+1. Every r has at most one incoming edge,
and r occurs to the first power. Vertices with no such divisor satisfy
q+1 = 2^i z^j. A vertex with just one divisor r satisfies q+1 = 2^i z^j r.
Double counting bounds the number of branching vertices by the number of
vertices without children. At most two simple primes are outside the class
1 modulo 3, and each can be the child of at most one vertex.

Compress the links q+1 = 2r into chains. Their abundancy factors telescope,
and Fermat's little theorem bounds each chain length in terms of its initial
prime. Include the two prime powers 2^m and z^e as singleton factors in the
exact product of value 2. A rational gap then bounds every base recursively
in terms of the chain count. H1 and H2 ask only for counts of the two remaining
specified prime forms at each fixed z. The chain compression and rational gap
argument adapt the author's earlier proof for the exponent-eleven balance.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R4

open Finset
open scoped BigOperators

private def tip (s e : ℕ) := 2^e*(s-1)+1
private def num (c : ℕ × ℕ) := 2^c.2*(c.1+1)
private def ratio (c : ℕ × ℕ) : ℚ := (num c : ℚ) / (tip c.1 c.2 : ℚ)
private def gain (q : ℕ) : ℚ := ((q : ℚ)+1)/q
private def value (cs : List (ℕ × ℕ)) : ℚ := (cs.map ratio).prod
private def good (c : ℕ × ℕ) := 2 < c.1 ∧ ∀ j ≤ c.2, (tip c.1 j).Prime
private def starts (Q : Finset ℕ) := Q.filter fun q => (q+1)/2 ∉ Q

private lemma tip_zero {s : ℕ} (h : 0 < s) : tip s 0 = s := by simp [tip]; omega
private lemma tip_succ (s e : ℕ) : tip s (e+1)+1 = 2*tip s e := by
  simp [tip, pow_succ]; ring
private lemma ratio_zero {s : ℕ} (h : 0 < s) : ratio (s,0) = gain s := by
  simp [ratio, gain, num, tip_zero h]
private lemma extend_ratio {s e q : ℕ} (hq : tip s (e+1) = q) :
    ratio (s,e+1) = gain q * ratio (s,e) := by
  have ht := tip_succ s e
  rw [hq] at ht
  have ht' : (q:ℚ)+1=2*(tip s e : ℚ) := by exact_mod_cast ht
  have hn : (tip s e : ℚ) ≠ 0 := by unfold tip; positivity
  have hqn : (q : ℚ) ≠ 0 := by rw [← hq]; unfold tip; positivity
  simp only [ratio, num, hq, gain, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [ht']
  field_simp

-- Add primes from smallest to largest. An extension replaces the unique previous
-- endpoint it meets. Each insertion without a predecessor starts a new chain.
private theorem compress (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 < q ∧ q.Prime) :
    ∃ cs : List (ℕ × ℕ), cs.length = (starts Q).card ∧
      (∀ c ∈ cs, good c) ∧ value cs = ∏ q ∈ Q, gain q ∧
      ∀ t ∈ Q, 2*t-1 ∉ Q → ∃ c ∈ cs, tip c.1 c.2 = t := by
  classical
  induction Q using Finset.induction_on_max with
  | empty => exact ⟨[], by simp [starts], by simp, by simp [value], by simp⟩
  | insert q Q hm ih =>
    have qn : q ∉ Q := fun h => (hm q h).false
    have ⟨ql, qp⟩ := hQ q (by simp)
    have qo := qp.eq_two_or_odd
    let t := (q+1)/2
    have ht : q+1=2*t := by dsimp [t]; omega
    have tl : t < q := by omega
    obtain ⟨cs,hl,hg,hv,he⟩ := ih (fun a ha => hQ a (mem_insert_of_mem ha))
    have keep {x : ℕ} (hx : x ∈ Q) : (x+1)/2 ≠ q := by have := hm x hx; omega
    have old : (Q.filter (fun x => (x+1)/2 ∉ insert q Q)) = starts Q := by
      ext x; simp only [starts, mem_filter, mem_insert]
      constructor
      · rintro ⟨h,n⟩; exact ⟨h,fun z => n (.inr z)⟩
      · rintro ⟨h,n⟩; exact ⟨h,fun z => z.elim (keep h) n⟩
    have base : q ∉ starts Q := fun h => qn (mem_filter.mp h).1
    by_cases tm : t ∈ Q
    · have hn : 2*t-1 ∉ Q := by simpa [show 2*t-1=q by omega] using qn
      obtain ⟨c,cm,hc⟩ := he t tm hn
      obtain ⟨l,r,rfl⟩ := List.append_of_mem cm
      let d : ℕ × ℕ := (c.1,c.2+1)
      have hd : tip d.1 d.2=q := by
        have h := tip_succ c.1 c.2; rw [hc] at h; dsimp [d]; omega
      have dg : good d := by
        obtain ⟨cl,cg⟩ := hg c (by simp)
        refine ⟨cl,fun j hj => ?_⟩
        by_cases h : j ≤ c.2
        · exact cg j h
        · have jv : j=d.2 := by dsimp [d] at *; omega
          simpa [jv,hd] using qp
      have st : starts (insert q Q) = starts Q := by
        simp only [starts,filter_insert]; rw [old]
        simp [show (q+1)/2 ∈ insert q Q from mem_insert_of_mem tm]; rfl
      refine ⟨l ++ d :: r, by simpa [st] using hl, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact hg a (by simp [h])
        · rcases List.mem_cons.mp h with rfl|h
          · exact dg
          · exact hg a (by simp [h])
      · rw [prod_insert qn, ← hv]
        simp only [value, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [show ratio d = gain q * ratio c from extend_ratio hd]; ring
      · intro x hx stop
        rcases mem_insert.mp hx with rfl|xm
        · exact ⟨d,by simp,hd⟩
        · obtain ⟨b,bm,hb⟩ := he x xm (fun h => stop (mem_insert_of_mem h))
          have bc : b ≠ c := by rintro rfl; have : x=t := hb.symm.trans hc; exact stop (by simp [this,show 2*t-1=q by omega])
          exact ⟨b,by simp [bc] at bm; simp; tauto,hb⟩
    · let d : ℕ × ℕ := (q,0)
      have st : starts (insert q Q) = insert q (starts Q) := by
        simp only [starts,filter_insert]; rw [old]
        simp [mem_insert,show (q+1)/2 ≠ q from ne_of_lt tl,show (q+1)/2 ∉ Q from tm]; rfl
      refine ⟨d::cs,by simp [st,base,hl],?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · refine ⟨ql,?_⟩
          intro j hj
          have : j=0 := by change j≤0 at hj; omega
          simpa [d,this,tip_zero (by omega : 0<q)] using qp
        · exact hg a h
      · simp [value, d, ratio_zero (by omega : 0<q),prod_insert qn,← hv]
      · intro x hx stop
        rcases mem_insert.mp hx with rfl|xm
        · exact ⟨d,by simp,tip_zero (by dsimp [d]; omega)⟩
        · obtain ⟨b,bm,hb⟩ := he x xm (fun h => stop (mem_insert_of_mem h))
          exact ⟨b,by simp [bm],hb⟩

-- Fermat obstruction from the chain_stop lemma of the Erdős 1052 reductions.
private lemma chain_stop {r k : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hc : ∀ i ≤ k, (2 ^ i * (r - 1) + 1).Prime) : k < r - 1 := by
  by_contra! hk
  have ht := hc (r-1) hk
  have hcop : Nat.Coprime 2 r := (hr.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  have hm := ((Nat.ModEq.pow_card_sub_one_eq_one hr hcop).mul_right (r-1)).add_right 1
  have hdiv : r ∣ 2^(r-1)*(r-1)+1 := (hm.dvd_iff (dvd_refl r)).mpr (by
    simp [Nat.sub_add_cancel (by omega : 1 ≤ r)])
  have heq := (Nat.dvd_prime ht).mp hdiv
  have hlarge : 2 ≤ (2:ℕ)^(r-1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r-1))
  have hprod := Nat.mul_le_mul_right (r-1) hlarge
  omega



private lemma ratio_gt {c : ℕ × ℕ} (hc : 2 ≤ c.1) : 1 < ratio c := by
  have ht : 0 < tip c.1 c.2 := by unfold tip; positivity
  apply (lt_div_iff₀ (by exact_mod_cast ht : (0:ℚ)<tip c.1 c.2)).mpr
  simp only [one_mul]
  exact_mod_cast (show tip c.1 c.2 < num c by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hc
    have hp := Nat.one_le_pow c.2 2 (by decide)
    simp [num,tip,ha]; nlinarith [show 2+a-1=a+1 by omega])

private lemma far_ratio {c : ℕ × ℕ} {D : ℕ} (hd : 0 < D) (hs : D+1 ≤ c.1) :
    ratio c ≤ 1+2/(D : ℚ) := by
  have ht : 0 < tip c.1 c.2 := by unfold tip; positivity
  have dn : (0:ℚ)<D := by exact_mod_cast hd
  apply (div_le_iff₀ (by exact_mod_cast ht : (0:ℚ)<tip c.1 c.2)).mpr
  field_simp
  norm_cast
  have sb : c.1-1+1=c.1 := Nat.sub_add_cancel (by omega)
  have dle : D ≤ c.1-1 := by omega
  have hmul := Nat.mul_le_mul_left (2^c.2) dle
  unfold num tip
  nlinarith only [sb,hmul,show D*(2^c.2)*(c.1-1+1)=D*(2^c.2)*c.1 by rw [sb]]

private lemma product_estimate (cs : List (ℕ × ℕ)) (u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (near : ∀ c ∈ cs, ratio c ≤ 1+2*u) : value cs ≤ 1+(3^cs.length-1)*u := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    have hr : 0 ≤ ratio c := by unfold ratio; positivity
    have ht := ih (fun b hb => near b (List.mem_cons_of_mem _ hb))
    have hc := near c (by simp)
    have p : (1:ℚ) ≤ 3^cs.length := one_le_pow₀ (by norm_num)
    have v : 0 ≤ 1+(3^cs.length-1)*u := by nlinarith [mul_nonneg (sub_nonneg.mpr p) hu]
    change ratio c * value cs ≤ _
    rw [List.length_cons,pow_succ]
    calc
      _ ≤ (1+2*u)*(1+(3^cs.length-1)*u) :=
        (mul_le_mul_of_nonneg_left ht hr).trans (mul_le_mul_of_nonneg_right hc v)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr p) (mul_nonneg hu (sub_nonneg.mpr hu'))]

private def cap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, M =>
    let K := M*3^(r+1)+2
    max K (cap r (M*(2^K*(K+1)+1)))

-- A positive rational gap forces a small base. Peeling its entire chain
-- leaves another exact rational equation with bounded integer coefficients.
private theorem bounded (r M : ℕ) (cs : List (ℕ × ℕ)) (A B : ℕ)
    (len : cs.length ≤ r) (ap : 0 < A) (am : A ≤ M) (bm : B ≤ M)
    (ok : ∀ c ∈ cs, 2 ≤ c.1 ∧ c.2 ≤ c.1)
    (bal : (A:ℚ)*value cs=B) : ∀ c ∈ cs, c.1 ≤ cap r M := by
  induction r generalizing M A B cs with
  | zero => have := List.length_eq_zero_iff.mp (by omega : cs.length=0); simp [this]
  | succ r ih =>
    intro b hb
    let D := M*3^(r+1)+1
    let K := M*3^(r+1)+2
    have dp : 0<D := by dsimp [D]; omega
    have dq : (0:ℚ)<D := by exact_mod_cast dp
    have gain_gt : 1 < value cs := by
      rcases cs with _|⟨a,as⟩
      · simp at hb
      · have htail : ∀ xs : List (ℕ × ℕ), (∀ c ∈ xs, 2 ≤ c.1) → 1 ≤ value xs := by
          intro xs; induction xs with
          | nil => simp [value]
          | cons x xs hi =>
            intro h
            exact one_le_mul_of_one_le_of_one_le (ratio_gt (h x (by simp))).le
              (hi fun y hy => h y (by simp [hy]))
        exact one_lt_mul_of_lt_of_le (ratio_gt (ok a (by simp)).1)
          (htail as fun y hy => (ok y (by simp [hy])).1)
    have ab : A < B := by
      exact_mod_cast (show (A:ℚ)<B by nlinarith [mul_pos (show (0:ℚ)<A by exact_mod_cast ap) (sub_pos.mpr gain_gt)])
    have small : ∃ c ∈ cs, c.1 ≤ K := by
      by_contra! h
      have du : (1:ℚ)/D ≤ 1 := (div_le_one dq).mpr (by exact_mod_cast dp)
      have he := product_estimate cs (1/(D:ℚ)) (by positivity) du (fun c hc => by
        have := far_ratio (c:=c) dp (by have := h c hc; dsimp [D,K] at *; omega)
        simpa [div_eq_mul_inv] using this)
      have ple : (3:ℚ)^cs.length ≤ 3^(r+1) := pow_le_pow_right₀ (by norm_num) len
      have hu := mul_le_mul_of_nonneg_right (sub_le_sub_right ple 1) (show (0:ℚ) ≤ 1/D by positivity)
      have top : value cs ≤ 1+(3^(r+1)-1)*(1/(D:ℚ)) := he.trans (by linarith)
      have top' : value cs * (D:ℚ) ≤ D+(3^(r+1)-1) := by
        calc
          _ ≤ (1+(3^(r+1)-1)*(1/(D:ℚ)))*D := mul_le_mul_of_nonneg_right top dq.le
          _ = _ := by field_simp
      have amq : (A:ℚ) ≤ M := by exact_mod_cast am
      have abq : (A:ℚ)+1 ≤ B := by exact_mod_cast ab
      have dform : (D:ℚ)=M*(3:ℚ)^(r+1)+1 := by simp [D]
      have h₁ := mul_le_mul_of_nonneg_left top' (show (0:ℚ) ≤ A by positivity)
      have h₂ := mul_le_mul_of_nonneg_right abq dq.le
      have h₃ := mul_le_mul_of_nonneg_right amq (show (0:ℚ) ≤ 3^(r+1) by positivity)
      nlinarith only [h₁,h₂,h₃,dform,congrArg (fun z : ℚ => z*(D:ℚ)) bal,show (0:ℚ) ≤ A by positivity]
    obtain ⟨c,cm,ck⟩ := small
    obtain ⟨l,t,rfl⟩ := List.append_of_mem cm
    by_cases eq : b=c
    · exact le_trans (eq ▸ ck) (le_max_left _ _)
    · have remaining : b ∈ l++t := by simpa [eq] using hb
      have len' : (l++t).length ≤ r := by simp at len ⊢; omega
      obtain ⟨cl,ce⟩ := ok c cm
      have ep := Nat.pow_le_pow_right (by decide : 0<2) (ce.trans ck)
      let U := 2^K*(K+1)+1
      have nu : num c ≤ U := by
        exact (Nat.mul_le_mul ep (Nat.add_le_add_right ck 1)).trans (by dsimp [U]; omega)
      have ti : tip c.1 c.2 ≤ U := by
        exact Nat.add_le_add_right (Nat.mul_le_mul ep (by omega : c.1-1 ≤ K+1)) 1
      have posn : 0<num c := by unfold num; positivity
      have post : (tip c.1 c.2 : ℚ) ≠ 0 := by unfold tip; positivity
      have v' : ((A*num c : ℕ):ℚ)*value (l++t) = (B*tip c.1 c.2 : ℕ) := by
        simp only [value,List.map_append,List.map_cons,List.prod_append,List.prod_cons,ratio] at bal ⊢
        push_cast
        field_simp at bal
        linear_combination bal
      exact (ih (M*U) (l++t) (A*num c) (B*tip c.1 c.2) len' (Nat.mul_pos ap posn)
        (Nat.mul_le_mul am nu) (Nat.mul_le_mul bm ti)
        (fun x hx => ok x (by simp at hx ⊢; tauto)) v' b remaining).trans (le_max_right _ _)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def simples (n z : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun r => ¬r ∈ ({z} : Finset ℕ)

/-- Simple primes whose successor has no odd prime divisor outside the core. -/
private noncomputable def smoothEnds (P : Finset ℕ) (z : ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => ∃ i j : ℕ, q+1 = 2^i*z^j

/-- The single simple divisor r is counted once, and the multiplier exceeds two. -/
private noncomputable def longLinks (P : Finset ℕ) (z : ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => q % 3 = 1 ∧ ∃ r ∈ P, r % 3 = 1 ∧
    ∃ i j : ℕ, 2 < 2^i*z^j ∧ q+1 = 2^i*z^j*r

private theorem chain_budget {P : Finset ℕ} {z : ℕ} (h7 : 7 ≤ z)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hz : z ∉ P)
    (closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z}:Finset ℕ) → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z}:Finset ℕ) → ∀ q ∈ P, ∀ q' ∈ P,
      c ∣ q+1 → c ∣ q'+1 → q=q')
    (square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z}:Finset ℕ) → ∀ q ∈ P, ¬ c*c ∣ q+1) :
    (starts P).card ≤ 2*(smoothEnds P z).card + (longLinks P z).card + 4 := by
  classical
  let C (q : ℕ) := P.filter fun r => r∣q+1
  let D (r : ℕ) := P.filter fun q => r∣q+1
  have off {r : ℕ} (hr : r∈P) : r ∉ ({z}:Finset ℕ) := by
    intro h; exact hz (Finset.mem_singleton.mp h ▸ hr)
  have one {r : ℕ} (hr : r∈P) : (D r).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact unique r (hp r hr).1 (hp r hr).2 (off hr) a (mem_filter.mp ha).1 b
      (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have three : (D 3).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact unique 3 Nat.prime_three (by decide) (by simp; omega) a (mem_filter.mp ha).1
      b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  let B := P.filter fun q => q % 3 ≠ 1
  have bc : B.card ≤ 2 := by
    have sub : B ⊆ insert 3 (D 3) := by
      intro q h
      obtain ⟨qm,b⟩ := mem_filter.mp h
      by_cases hq : q=3
      · simp [hq]
      · have nd : ¬3∣q := fun d => hq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q qm).1).mp d).symm
        exact mem_insert_of_mem (mem_filter.mpr ⟨qm,by omega⟩)
    have := card_le_card sub
    have := card_insert_le 3 (D 3)
    omega
  have edges : (∑ q ∈ P, (C q).card) ≤ P.card := by
    calc
      _ = ∑ q ∈ P, ∑ r ∈ P, if r∣q+1 then 1 else 0 := by simp [C]
      _ = ∑ r ∈ P, (D r).card := by rw [sum_comm]; simp [D]
      _ ≤ ∑ _r ∈ P, 1 := sum_le_sum fun r h => one h
      _ = _ := by simp
  have badEdges : (∑ q ∈ P, ((C q) ∩ B).card) ≤ 2 := by
    have eq (q : ℕ) : C q ∩ B = B.filter fun r => r∣q+1 := by
      ext r; simp [C,B]; tauto
    calc
      _ = ∑ q ∈ P, ∑ r ∈ B, if r∣q+1 then 1 else 0 := by simp [eq]
      _ = ∑ r ∈ B, (D r).card := by rw [sum_comm]; simp [D]
      _ ≤ ∑ _r ∈ B, 1 := sum_le_sum fun r h => one (mem_filter.mp h).1
      _ = B.card := by simp
      _ ≤ 2 := bc
  have leaf (q : ℕ) (qm : q∈P) (hc : (C q).card=0) : q∈smoothEnds P z := by
    apply mem_filter.mpr
    refine ⟨qm,two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro p pp p2 pd
    by_contra h
    have pm := closed p pp p2 (by simpa using h) q qm pd
    have : p∈C q := mem_filter.mpr ⟨pm,pd⟩
    simp [card_eq_zero.mp hc] at this
  have link {q r : ℕ} (qm : q∈P) (hc : C q = {r}) (st : (q+1)/2 ∉ P)
      (q1 : q%3=1) (r1 : r%3=1) : q ∈ longLinks P z := by
    have mem : r∈C q := by simp [hc]
    obtain ⟨rm,rd⟩ := mem_filter.mp mem
    obtain ⟨a,ha⟩ := rd
    have ap : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨i,j,hij⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=z) ap (by
      intro p pp p2 pd
      by_contra ne
      have d : p∣q+1 := ha ▸ pd.trans (dvd_mul_left a r)
      have inC : p∈C q := mem_filter.mpr ⟨closed p pp p2 (by simpa using ne) q qm d,d⟩
      have pr : p=r := mem_singleton.mp (hc ▸ inC)
      subst p
      exact square r (hp r rm).1 (hp r rm).2 (off rm) q qm (ha ▸ mul_dvd_mul_left r pd))
    have big : 2<a := by
      have ro := Nat.odd_iff.mp ((hp r rm).1.odd_of_ne_two (hp r rm).2)
      have qo := Nat.odd_iff.mp ((hp q qm).1.odd_of_ne_two (hp q qm).2)
      by_contra! h
      interval_cases a
      · contradiction
      · simp at ha; omega
      · exact st (by simpa only [ha,Nat.mul_div_cancel _ (by decide : 0<2)] using rm)
    exact mem_filter.mpr ⟨qm,q1,r,rm,r1,i,j,hij ▸ big,by rw [← hij,ha,mul_comm]⟩
  have point (q : ℕ) (qm : q∈P) :
      (if (q+1)/2 ∉ P then 1 else 0) + 1 ≤ (C q).card +
        ((if q∈smoothEnds P z then 1 else 0) + (if q∈smoothEnds P z then 1 else 0)) +
        (if q∈longLinks P z then 1 else 0) + (if q∈B then 1 else 0) + (C q ∩ B).card := by
    by_cases zero : (C q).card=0
    · simp only [if_pos (leaf q qm zero)]; split_ifs <;> omega
    by_cases single : (C q).card=1
    · obtain ⟨r,hr⟩ := card_eq_one.mp single
      have rm : r∈P := (mem_filter.mp (show r∈C q by simp [hr])).1
      by_cases st : (q+1)/2 ∉ P
      · by_cases qb : q∈B
        · simp only [if_pos qb]; split_ifs <;> omega
        by_cases rb : r∈B
        · have pos := card_pos.mpr (⟨r,mem_inter.mpr ⟨by simp [hr],rb⟩⟩ : (C q ∩ B).Nonempty)
          split_ifs <;> omega
        have q1 : q%3=1 := by simpa [B,qm] using qb
        have r1 : r%3=1 := by simpa [B,rm] using rb
        simp only [if_pos (link qm hr st q1 r1)]; split_ifs <;> omega
      · simp only [if_neg st]; omega
    · split_ifs <;> omega
  have sum := sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at sum
  have ss : P.filter (fun q => q ∈ smoothEnds P z) = smoothEnds P z := by ext q; simp [smoothEnds]
  have ls : P.filter (fun q => q ∈ longLinks P z) = longLinks P z := by ext q; simp [longLinks]
  have bs : P.filter (fun q => q ∈ B) = B := by ext q; simp [B]
  rw [ss,ls,bs] at sum
  unfold starts
  omega

private def Eligible (n z : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ z.Prime ∧ 7 ≤ z ∧ z < 2100 ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) ∧
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) ∧
    padicValNat 2 n % 6 ≠ 3 ∧ (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) ∧ (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) ∧
    padicValNat 2 n % 20 ≠ 10 ∧ (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) ∧
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) ∧ (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) ∧
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) ∧
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧
    (¬ 5 ∣ n) ∧ (∃ t u p k : ℕ, 2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1))

private theorem exponent_bound {n z L T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zp : z.Prime) (z7 : 7 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (mp : 0 < n.factorization 2)
    (leafBound : (smoothEnds (simples n z) z).card ≤ L)
    (linkBound : (longLinks (simples n z) z).card ≤ T) :
    n.factorization 2 ≤ cap (2*L+T+6) 2 := by
  classical
  let P := simples n z
  obtain ⟨zd,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hp,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨close,_,uniq,_,_,square,_,_⟩ := facts hp (prime_dvd_prime_pow zp) E
  have zoff : z ∉ P := by simp [P,simples]
  have budget := chain_budget z7 hp zoff close uniq square
  let m := n.factorization 2
  let x := 2^m
  let y := z^n.factorization z
  have en := zp.factorization_pos_of_dvd hn.2.ne' zd
  have xp : 2 ≤ x := Nat.pow_le_pow_right (by decide : 0<2) mp
  have yp : 2 ≤ y := by
    have h := Nat.pow_le_pow_right zp.pos (show 1≤n.factorization z from en)
    simpa using le_trans (show 2 ≤ z^1 by simp; omega) h
  have pos (q : ℕ) (qm : q∈P) : 0<q := (hp q qm).1.pos
  obtain ⟨cs,cl,cg,cv,_⟩ := compress P (fun q h =>
    ⟨lt_of_le_of_ne (hp q h).1.two_le (hp q h).2.symm,(hp q h).1⟩)
  let all := (x,0)::(y,0)::cs
  have ok : ∀ c ∈ all, 2 ≤ c.1 ∧ c.2 ≤ c.1 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨xp,Nat.zero_le _⟩
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨yp,Nat.zero_le _⟩
    obtain ⟨sl,cc⟩ := cg c hc
    have sp := cc 0 (Nat.zero_le _)
    rw [tip_zero (by omega)] at sp
    have stop := chain_stop sp sl cc
    exact ⟨by omega,by omega⟩
  have eqn : (x+1)*(y+1)*(∏ q ∈ P,(q+1)) = (x*2)*y*(∏ q ∈ P,q) := by
    simpa only [x,y,m,P,simples,pow_succ,add_comm 1] using E
  have rat := congrArg (fun a : ℕ => (a:ℚ)) eqn
  push_cast at rat
  have exactProduct : (1:ℚ)*value all=2 := by
    change 1*(ratio (x,0)*(ratio (y,0)*value cs))=2
    rw [ratio_zero (by omega),ratio_zero (by omega),cv]
    simp only [gain,prod_div_distrib]
    have xn : (x:ℚ) ≠ 0 := by exact_mod_cast (by omega : x≠0)
    have yn : (y:ℚ) ≠ 0 := by exact_mod_cast (by omega : y≠0)
    have qn : (∏ q ∈ P,(q:ℚ)) ≠ 0 := (prod_pos (fun q h => by exact_mod_cast pos q h)).ne'
    field_simp
    linear_combination rat
  have len : all.length ≤ 2*L+T+6 := by
    change (starts P).card ≤ 2*(smoothEnds P z).card+(longLinks P z).card+4 at budget
    change (smoothEnds P z).card ≤ L at leafBound
    change (longLinks P z).card ≤ T at linkBound
    simp only [all,List.length_cons,cl]
    omega
  have bound := bounded _ 2 all 1 2 len (by decide) (by decide) le_rfl ok exactProduct
    (x,0) (List.mem_cons_self ..)
  exact (Nat.le_of_lt (Nat.lt_two_pow_self : m < 2^m)).trans bound

open Classical in
/-- Successors supported on 2 and z. -/
def H1 : Prop :=
  ∀ z : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧ z.Prime ∧ 7 ≤ z ∧ z < 2100 ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) ∧
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) ∧
    padicValNat 2 n % 6 ≠ 3 ∧ (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) ∧ (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) ∧
    padicValNat 2 n % 20 ≠ 10 ∧ (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) ∧
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) ∧ (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) ∧
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) ∧
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧
    (¬ 5 ∣ n) ∧ (∃ t u p k : ℕ, 2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1))) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({z} : Finset ℕ))
    (P.filter fun q => ∃ i j : ℕ, q+1 = 2^i*z^j).card ≤ B

open Classical in
/-- Successors with one simple prime and a multiplier greater than two. -/
def H2 : Prop :=
  ∀ z : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧ z.Prime ∧ 7 ≤ z ∧ z < 2100 ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) ∧
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) ∧
    padicValNat 2 n % 6 ≠ 3 ∧ (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) ∧ (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) ∧
    padicValNat 2 n % 20 ≠ 10 ∧ (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) ∧
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) ∧ (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) ∧
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) ∧
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧
    (¬ 5 ∣ n) ∧ (∃ t u p k : ℕ, 2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1))) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({z} : Finset ℕ))
    (P.filter fun q => q % 3 = 1 ∧ ∃ r ∈ P, r % 3 = 1 ∧
          ∃ i j : ℕ, 2 < 2^i*z^j ∧ q+1 = 2^i*z^j*r).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3.H3 := by
  classical
  intro h1 h2
  choose L hl using h1
  choose T ht using h2
  refine ⟨∑ z ∈ range 2100, cap (2*L z+T z+6) 2, ?_⟩
  intro n hn z zp z7 zlt hs hodd hseven h6 h10 h14 h6' h20 h28 h8 h16 h4096 hset h5 hw
  have eligible : Eligible n z := ⟨hn,zp,z7,zlt,hs,hodd,hseven,h6,h10,h14,h6',h20,h28,h8,h16,h4096,hset,h5,hw⟩
  obtain ⟨t,u,p,k,_,uo,he,_⟩ := hw
  have up : 0<u := by obtain ⟨v,hv⟩ := uo; omega
  have mp : 0<padicValNat 2 n := he ▸ Nat.mul_pos (by positivity) up
  rw [← Nat.factorization_def n Nat.prime_two] at mp ⊢
  exact (exponent_bound hn zp z7 hs mp (hl z n eligible) (ht z n eligible)).trans
    (single_le_sum (f:=fun z => cap (2*L z+T z+6) 2) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr zlt))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R4
