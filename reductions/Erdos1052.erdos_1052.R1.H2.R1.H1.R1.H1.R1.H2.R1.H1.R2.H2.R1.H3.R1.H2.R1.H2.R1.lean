import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Pixelstorm44

/-!
Compress each maximal chain with next prime 2q-1 into a single abundancy fraction.
Fermat's little theorem bounds its length in terms of its first prime. A positive
rational gap then bounds every component when the number of chains is bounded.
Counting odd prime factors in the balance bounds the number of chain starts by
two exceptional prime counts, leaving the two bounds below open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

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

/-- Number of odd prime factors counted with multiplicity. -/
private def oddWeight (n : ℕ) := (n.primeFactorsList.filter fun p => p != 2).length

private lemma weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddWeight (a*b)=oddWeight a+oddWeight b := by
  have h := ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => p != 2)).length_eq
  simpa [oddWeight] using h

private lemma weight_prod (Q : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ q ∈ Q, 0<f q) :
    oddWeight (∏ q ∈ Q, f q) = ∑ q ∈ Q, oddWeight (f q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [oddWeight]
  | insert q Q h ih =>
    have h' := fun a (ha : a ∈ Q) => hp a (mem_insert_of_mem ha)
    rw [prod_insert h,sum_insert h,weight_mul (hp q (by simp)).ne' (prod_pos h').ne',ih h']

private lemma weight_two_pow (n : ℕ) : oddWeight (2^n)=0 := by
  simp [oddWeight,Nat.prime_two.primeFactorsList_pow]

private lemma prime_of_odd_weight_one {t : ℕ} (ht : 0<t) (ht2 : ¬2∣t) (hw : oddWeight t=1) :
    t.Prime := by
  have eq : t.primeFactorsList.filter (fun p => p != 2) = t.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro a ha
    have h : a ≠ 2 := fun h => ht2 (h ▸ Nat.dvd_of_mem_primeFactorsList ha)
    simpa using h
  unfold oddWeight at hw
  rw [eq] at hw
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hw
  have prod := Nat.prod_primeFactorsList ht.ne'
  rw [hp] at prod
  simp at prod
  exact prod ▸ Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp : p ∈ t.primeFactorsList)

private theorem count_starts (n : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661} : Finset ℕ))
    (bal : (2^n+1)*8192*(∏ q ∈ Q,(q+1))=2^n*10935*(∏ q ∈ Q,q)) :
    (starts Q).card + oddWeight (2^n+1) ≤
      2*(Q.filter fun q => oddWeight (q+1)=0).card +
      (Q.filter fun q => oddWeight (q+1)=1 ∧ 4∣q+1).card + 8 := by
  classical
  have pq : ∀ q ∈ Q, 0<q := fun q h => (hQ q h).1.pos
  have hprod : 0 < ∏ q ∈ Q,q := prod_pos pq
  have pc : 0 < ∏ q ∈ Q,(q+1) := prod_pos (fun _ _ => by omega)
  have wp : (∑ q ∈ Q, oddWeight q) = Q.card := by
    calc
      _ = ∑ _q ∈ Q, 1 := sum_congr rfl (fun q h => by
        have h2 : q ≠ 2 := by rintro rfl; exact (hQ 2 h).2 (by simp)
        simp [oddWeight,Nat.primeFactorsList_prime (hQ q h).1,h2])
      _ = _ := by simp
  have total := congrArg oddWeight bal
  simp only [weight_mul (by positivity : (2^n+1)*8192 ≠ 0) pc.ne',
    weight_mul (by positivity : 2^n+1 ≠ 0) (by decide : 8192 ≠ 0),
    weight_mul (by positivity : 2^n*10935 ≠ 0) hprod.ne',
    weight_mul (by positivity : 2^n ≠ 0) (by decide : 10935 ≠ 0),
    weight_prod Q _ (fun _ _ => Nat.succ_pos _),weight_prod Q _ pq,wp,weight_two_pow,
    show oddWeight 8192=0 from weight_two_pow 13,show oddWeight 10935=8 by
      rw [show (10935:ℕ)=3^7*5 by decide,weight_mul (by decide) (by decide)]
      simp [oddWeight,Nat.primeFactorsList_prime (by decide : Nat.Prime 5)]] at total
  have forced (q : ℕ) (qm : q ∈ Q) (hw : oddWeight (q+1)=1) (hf : ¬4∣q+1) :
      (q+1)/2 ∈ Q := by
    have qp := (hQ q qm).1
    have ql : 10 < q := by
      by_contra! h
      have hnot := (hQ q qm).2
      interval_cases q <;> norm_num at *
    have qo := qp.eq_two_or_odd
    let t := (q+1)/2
    have ht : q+1=2*t := by dsimp [t]; omega
    have t2 : ¬2∣t := by omega
    have tp : t.Prime := prime_of_odd_weight_one (by omega) t2 (by
      rw [ht,weight_mul (by decide) (by omega),show oddWeight 2=0 by simp [oddWeight],zero_add] at hw
      exact hw)
    have td : t ∣ 2^n*10935*(∏ q ∈ Q,q) := by
      rw [← bal]
      exact dvd_mul_of_dvd_right ((ht ▸ dvd_mul_left t 2).trans
        (dvd_prod_of_mem (fun a : ℕ => a+1) qm)) _
    rcases tp.dvd_mul.mp td with h|h
    · rcases tp.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0<2) (tp.dvd_of_dvd_pow h); omega
      · rw [show (10935:ℕ)=3^7*5 by decide] at h
        rcases tp.dvd_mul.mp h with h|h
        · have := Nat.le_of_dvd (by decide : 0<3) (tp.dvd_of_dvd_pow h); omega
        · have := Nat.le_of_dvd (by decide : 0<5) h; omega
    · obtain ⟨p,pm,pd⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp h
      change t ∈ Q
      rwa [(Nat.prime_dvd_prime_iff_eq tp (hQ p pm).1).mp pd]
  have point (q : ℕ) (qm : q ∈ Q) :
      (if (q+1)/2 ∉ Q then 1 else 0) + 1 ≤ oddWeight (q+1) +
      ((if oddWeight (q+1)=0 then 1 else 0) + (if oddWeight (q+1)=0 then 1 else 0)) +
      (if oddWeight (q+1)=1 ∧ 4∣q+1 then 1 else 0) := by
    by_cases hw : oddWeight (q+1)=1
    · by_cases hf : 4∣q+1
      · simp [hw,hf]; split <;> omega
      · simp [hw,hf,forced q qm hw hf]
    · split_ifs <;> omega
  have hs := sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at hs
  unfold starts
  change oddWeight (2^n+1) + 0 + (∑ q ∈ Q, oddWeight (q+1)) = 0 + 8 + Q.card at total
  omega

/-- Odd part of the successor of a prime. -/
private def oddPart (q : ℕ) := (q+1) / 2^((q+1).factorization 2)

private theorem supplier_count {n : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (bal : (2^n+1)*8192*(∏ q ∈ Q,(q+1))=2^n*10935*(∏ q ∈ Q,q))
    (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) :
    (Q.filter fun q => p∣q+1).card ≤ (10935:ℕ).factorization p + (if p∈Q then 1 else 0) := by
  classical
  have hnq : ∀ q ∈ Q, q ≠ 0 := fun q h => (hQ q h).ne_zero
  have hn := prod_ne_zero_iff.mpr hnq
  have hd : ∀ q ∈ Q, q+1 ≠ 0 := fun _ _ => by omega
  have dv : (∏ q ∈ Q,(q+1)) ∣ 2^n*10935*(∏ q ∈ Q,q) := bal ▸ dvd_mul_left _ _
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dv p
  have zero : (2^n).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (fun h =>
    p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
  have unit : (∑ q ∈ Q, q.factorization p) = if p∈Q then 1 else 0 := by
    calc
      _ = ∑ q ∈ Q, if q=p then 1 else 0 := by
        apply sum_congr rfl
        intro q qm
        rw [(hQ q qm).factorization]
        simp [Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hn,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply hnq,zero,zero_add,unit] at v
  have lower (q : ℕ) (qm : q ∈ Q) : (if p∣q+1 then 1 else 0) ≤ (q+1).factorization p := by
    split_ifs with h
    · exact hp.factorization_pos_of_dvd (by omega) h
    · omega
  exact (by simpa using sum_le_sum lower : (Q.filter fun q => p∣q+1).card ≤ _).trans v

private lemma small_odd_kernels (p : ℕ) (pp : p.Prime) (p3 : p ≠ 3) (p5 : p ≠ 5) :
    (10935:ℕ).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [show (10935:ℕ)=3^7*5 by decide]
  intro h
  rcases pp.dvd_mul.mp h with h|h
  · exact p3 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp (pp.dvd_of_dvd_pow h))
  · exact p5 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp h)

-- A prime odd part congruent to one modulo three forces an odd dyadic exponent.
private lemma exponent_odd {q : ℕ} (qp : q.Prime) (q3 : q ≠ 3)
    (r1 : oddPart q % 3 = 1) (four : 4∣q+1) :
    3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) := by
  let j := (q+1).factorization 2
  have lo : 2 ≤ j := (Nat.prime_two.pow_dvd_iff_le_factorization (show q+1 ≠ 0 by omega)).mp four
  have eq : 2^j * oddPart q = q+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hodd : Odd j := by
    rcases Nat.even_or_odd j with ⟨d,hd⟩|ho
    · have hp : 2^j ≡ 1 [MOD 3] := by
        rw [hd,← two_mul,pow_mul]
        simpa using (show (4:ℕ) ≡ 1 [MOD 3] by decide).pow d
      have hh := hp.mul (show oddPart q ≡ 1 [MOD 3] from r1)
      rw [eq] at hh
      change (q+1)%3=1 at hh
      have nd : ¬3∣q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
      omega
    · exact ho
  exact ⟨by obtain ⟨d,hd⟩ := hodd; omega,hodd⟩

private theorem thin_singles {n : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661}:Finset ℕ))
    (bal : (2^n+1)*8192*(∏ q ∈ Q,(q+1))=2^n*10935*(∏ q ∈ Q,q)) :
    (Q.filter fun q => oddWeight (q+1)=1 ∧ 4∣q+1).card ≤
      (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
        oddPart q ∈ Q ∧ oddPart q % 3=1).card + 15 := by
  classical
  let F (p : ℕ) := Q.filter fun q => p∣q+1
  have supply := supplier_count (fun q h => (hQ q h).1) bal
  have n3 : 3 ∉ Q := fun h => (hQ 3 h).2 (by simp)
  have n5 : 5 ∉ Q := fun h => (hQ 5 h).2 (by simp)
  have three : (F 3).card ≤ 7 := by
    simpa [F,n3,show (10935:ℕ).factorization 3=7 by decide +kernel] using supply 3 (by decide) (by decide)
  have five : (F 5).card ≤ 1 := by
    simpa [F,n5,show (10935:ℕ).factorization 5=1 by decide +kernel] using supply 5 (by decide) (by decide)
  let P := Q.filter fun q => oddWeight (q+1)=1 ∧ 4∣q+1
  let B := P.filter fun q => ¬3∣q+1 ∧ ¬5∣q+1 ∧ oddPart q % 3 ≠ 1
  let T := Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
    oddPart q ∈ Q ∧ oddPart q % 3=1
  have kernel (q : ℕ) (qm : q∈P) (q3 : ¬3∣q+1) (q5 : ¬5∣q+1) :
      oddPart q ∈ Q ∧ (F (oddPart q)).card ≤ 1 := by
    have w := (mem_filter.mp qm).2.1
    let p := oddPart q
    have po : ¬2∣p := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1 ≠ 0)
    have pos : 0<p := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    have dv : p∣q+1 := Nat.ordCompl_dvd (q+1) 2
    have eq : 2^((q+1).factorization 2)*p=q+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    have wp : oddWeight p=1 := by
      rw [← eq,weight_mul (by positivity) pos.ne',weight_two_pow,zero_add] at w
      exact w
    have pp := prime_of_odd_weight_one pos po wp
    have p2 : p ≠ 2 := by rintro h; exact po (h ▸ dvd_refl _)
    have p3 : p ≠ 3 := by rintro h; exact q3 (h ▸ dv)
    have p5 : p ≠ 5 := by rintro h; exact q5 (h ▸ dv)
    have bd := supply p pp p2
    rw [small_odd_kernels p pp p3 p5,zero_add] at bd
    have hnon : 0<(F p).card := card_pos.mpr ⟨q,mem_filter.mpr ⟨(mem_filter.mp qm).1,dv⟩⟩
    change (F p).card ≤ _ at bd
    by_cases pm : p∈Q
    · exact ⟨pm,by simpa [pm] using bd⟩
    · rw [if_neg pm] at bd; omega
  have bmap (q : ℕ) (h : q∈B) : oddPart q ∈ F 3 := by
    obtain ⟨qm,h3,h5,hr⟩ := mem_filter.mp h
    obtain ⟨rm,_⟩ := kernel q qm h3 h5
    refine mem_filter.mpr ⟨rm,?_⟩
    have rp := (hQ _ rm).1
    have nd : ¬3∣oddPart q := fun h => n3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h).symm ▸ rm)
    omega
  have bc : B.card ≤ (F 3).card := by
    apply card_le_card_of_injOn oddPart (fun q h => bmap q h)
    intro a ha b hb eq
    obtain ⟨ap,a3,a5,_⟩ := mem_filter.mp ha
    obtain ⟨bp,_,_,_⟩ := mem_filter.mp hb
    have lim := (kernel a ap a3 a5).2
    apply (Finset.card_le_one.mp lim)
    · exact mem_filter.mpr ⟨(mem_filter.mp ap).1,Nat.ordCompl_dvd (a+1) 2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp bp).1,eq ▸ Nat.ordCompl_dvd (b+1) 2⟩
  have subset : P ⊆ ((T ∪ F 3) ∪ F 5) ∪ B := by
    intro q qm
    have qQ := (mem_filter.mp qm).1
    by_cases h3 : 3∣q+1
    · simp [F,qQ,h3]
    by_cases h5 : 5∣q+1
    · simp [F,qQ,h5]
    have kr := (kernel q qm h3 h5).1
    by_cases hr : oddPart q % 3=1
    · have h := exponent_odd (hQ q qQ).1 (fun e => n3 (e ▸ qQ)) hr (mem_filter.mp qm).2.2
      simp [T,qQ,h.1,h.2,kr,hr]
    · simp [B,qm,h3,h5,hr]
  have sub := card_le_card subset
  have a := card_union_le T (F 3)
  have b := card_union_le (T ∪ F 3) (F 5)
  have c := card_union_le ((T ∪ F 3) ∪ F 5) B
  change P.card ≤ T.card+15
  omega

/-- The number of Mersenne primes in the stripped set at each fixed level. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    (Q.filter fun q => ((q+1).primeFactorsList.filter fun p => p != 2).length=0).card ≤ B

/-- The number of primes q = 2^j r - 1 with odd j ≥ 3 and r in Q congruent to one modulo three. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
      (q+1)/2^((q+1).factorization 2) ∈ Q ∧ ((q+1)/2^((q+1).factorization 2)) % 3=1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro hM hS k
  obtain ⟨M,hm⟩ := hM k
  obtain ⟨S,hs⟩ := hS k
  refine ⟨cap (2*M+S+24) 10935, ?_⟩
  intro m Q hk mo hQ heq
  let n := 2^k*m
  let x := 2^n
  have np : 0<n := Nat.mul_pos (by positivity) (by obtain ⟨j,hj⟩ := mo; omega)
  have xp : 2 ≤ x := by
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n))
  have hpos (q : ℕ) (h : q ∈ Q) := (hQ q h).1.pos
  have hgt (q : ℕ) (h : q ∈ Q) : 2<q ∧ q.Prime := by
    have hp := (hQ q h).1
    have h2 : q ≠ 2 := by rintro rfl; exact (hQ 2 h).2 (by simp)
    exact ⟨lt_of_le_of_ne hp.two_le h2.symm,hp⟩
  obtain ⟨cs,cl,cg,cv,_⟩ := compress Q hgt
  have budget := count_starts n Q hQ heq
  have thin := thin_singles (n:=n) hQ heq
  have hmc := hm m Q hk mo hQ heq
  have hsc := hs m Q hk mo hQ heq
  change (Q.filter fun q => oddWeight (q+1)=0).card ≤ M at hmc
  change (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
    oddPart q ∈ Q ∧ oddPart q % 3=1).card ≤ S at hsc
  let L := (x,0)::cs
  have goodL : ∀ c ∈ L, 2 ≤ c.1 ∧ c.2 ≤ c.1 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl|h
    · exact ⟨xp,Nat.zero_le _⟩
    · obtain ⟨sl,cc⟩ := cg c h
      have sp := cc 0 (Nat.zero_le _)
      rw [tip_zero (by omega)] at sp
      have stop := chain_stop sp sl cc
      exact ⟨by omega,by omega⟩
  have bal : (8192:ℚ)*value L=10935 := by
    change (8192:ℚ)*(ratio (x,0)*value cs)=10935
    rw [ratio_zero (by omega),cv]
    simp only [gain,prod_div_distrib]
    have qn : (∏ q ∈ Q,(q : ℚ)) ≠ 0 :=
      (prod_pos (fun q h => by exact_mod_cast hpos q h)).ne'
    have xn : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have eq' : ((x:ℚ)+1)*8192*(∏ q ∈ Q,((q:ℚ)+1))=x*10935*(∏ q ∈ Q,(q:ℚ)) := by
      change (x+1)*8192*(∏ q ∈ Q,(q+1))=x*10935*(∏ q ∈ Q,q) at heq
      have h := congrArg (fun a : ℕ => (a:ℚ)) heq
      push_cast at h
      exact h
    field_simp
    linear_combination eq'
  have len : L.length ≤ 2*M+S+24 := by dsimp [L]; rw [cl]; omega
  have bound := bounded _ 10935 L 8192 10935 len (by decide) (by decide) le_rfl goodL bal
    (x,0) (List.mem_cons_self ..)
  have mn : m ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  exact (mn.trans (Nat.le_of_lt (Nat.lt_two_pow_self : n < 2^n))).trans bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
