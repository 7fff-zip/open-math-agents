import OMAStatements.S_oeis_a156552

/-! Karttunen’s two A156552 questions. The series is constructed from its low-bit recursions and verified against the original cubic. The second solution is proved from a divisor-box sum. -/

namespace Karttunen
open OMA.S_oeis_a156552
/-- Reading from the right, discard zero bits and pairs of ones. A final
single one immediately before a zero prevents acceptance. -/
def good (n : ℕ) : Bool :=
  if n=0 then true else if n%2=0 then good (n/2)
  else if n%4=3 then good (n/4) else false
termination_by n
decreasing_by all_goals omega

lemma good0 : good 0=true := by rw [good];decide
lemma goodEven (n : ℕ) : good (2*n)=good n := by
  by_cases hn:n=0
  · simp [hn]
  rw [good,if_neg (by omega),if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
lemma goodOne (n : ℕ) : good (4*n+1)=false := by
  rw [good,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
lemma goodThree (n : ℕ) : good (4*n+3)=good n := by
  rw [good,if_neg (by omega),if_neg (by omega),if_pos (by omega),show (4*n+3)/4=n by omega]
lemma goodOnes (e x : ℕ) : good (ones e (2*x))=true ↔ Even e ∧ good x=true := by
  induction e using Nat.twoStepInduction with
  | zero => simp [ones,goodEven]
  | one => simp only [ones,show 2*(2*x)+1=4*x+1 by omega,goodOne];simp
  | more k ih _ =>
    rw [ones,ones,show 2*(2*ones k (2*x)+1)+1=4*ones k (2*x)+3 by omega,goodThree,ih]
    simp [even_iff_two_dvd]
lemma goodPack (n : ℕ) (ps : List ℕ) :
    good (pack n ps)=true ↔ ∀ p∈ps, Even (n.factorization p) := by
  induction ps with
  | nil => simp [pack,good0]
  | cons p ps ih => simp [pack,goodOnes,ih]

lemma evenFactor (n : ℕ) (hn : 0<n) : IsSquare n ↔ ∀ p∈n.primeFactors, Even (n.factorization p) := by
  constructor
  · rintro ⟨m,hm⟩ p _
    rw [hm,←sq,Nat.factorization_pow]
    simp [even_iff_two_dvd]
  intro h
  let m:=∏ p∈n.primeFactors,p^(n.factorization p/2)
  refine ⟨m,?_⟩
  calc
    n = ∏ p∈n.primeFactors,p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = m*m := by
      dsimp [m];rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [←pow_add]
      have := (even_iff_two_dvd.mp (h p hp));congr 1;omega
lemma goodCode (n : ℕ) (hn : 0<n) : good (code n)=true ↔ IsSquare n := by
  rw [code,goodPack,evenFactor n hn]
  constructor
  · intro h p hp
    apply h p
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by have:=Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp);omega,Nat.prime_of_mem_primeFactors hp⟩
  intro h p hp
  by_cases hm:p∈n.primeFactors
  · exact h p hm
  rw [←Nat.support_factorization] at hm
  rw [Finsupp.notMem_support_iff.mp hm]
  simp

end Karttunen

namespace Karttunen
noncomputable section
open PowerSeries OMA.S_oeis_a156552
abbrev K := ZMod 2
def F : PowerSeries K := PowerSeries.mk (fun n => if good n then 1 else 0)

lemma powTwo (f : PowerSeries K) : f^2=PowerSeries.expand 2 (by decide) f := by
  have eq:=MvPowerSeries.map_frobenius_expand (f:=f) 2 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at eq
  exact eq.symm
lemma powFour (f : PowerSeries K) : f^4=PowerSeries.expand 4 (by decide) f := by
  rw [show f^4=(f^2)^2 by ring,powTwo,powTwo,←PowerSeries.expand_mul]

lemma functional : F=F^2+X^3*F^4 := by
  rw [powTwo,powFour]
  ext n
  rw [map_add,PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_expand]
  by_cases he:2∣n
  · have gg : good n=good (n/2) := by rw [show n=2*(n/2) by omega] at ⊢;rw [goodEven];congr 1;omega
    simp only [if_pos he,F,PowerSeries.coeff_mk]
    by_cases hn:3≤n
    · simp [hn,show ¬4∣n-3 by omega,gg]
    · simp [hn,gg]
  rw [if_neg he,zero_add]
  by_cases ht:n%4=3
  · have hn:3≤n := by omega
    have gg:good n=good ((n-3)/4) := by conv_lhs => rw [show n=4*((n-3)/4)+3 by omega,goodThree]
    simp [hn,show 4∣n-3 by omega,F,gg]
  have gg:good n=false := by obtain ⟨m,hm⟩:∃ m,n=4*m+1:=⟨n/4,by omega⟩;rw [hm,goodOne]
  by_cases hn:3≤n
  · simp [hn,show ¬4∣n-3 by omega,F,gg]
  · simp [hn,F,gg]

lemma nonzeroF : F≠0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  simp [F,good0] at this
def S : PowerSeries K := X*F

lemma cubicS : Cubic S := by
  have ff:=functional
  have zer : F*(1-F-X^3*F^3)=0 := by
    linear_combination ff
  have h:= (mul_eq_zero.mp zer).resolve_left nonzeroF
  unfold OMA.S_oeis_a156552.Cubic S
  have two : (2:PowerSeries K)=0 := by
    calc
      _ = PowerSeries.C (R:=K) 2 := (map_ofNat (PowerSeries.C (R:=K)) 2).symm
      _ = 0 := by rw [show (2:K)=0 by decide,map_zero]
  linear_combination (norm := (ring_nf; simp [two])) (X : PowerSeries K)*h

lemma unique {T : PowerSeries K} (ht : Cubic T) : T=S := by
  have hs:=cubicS
  unfold OMA.S_oeis_a156552.Cubic at hs ht
  have prod : (T-S)*(1-X*(T^2+T*S+S^2))=0 := by linear_combination ht-hs
  have nz : 1-X*(T^2+T*S+S^2) ≠ (0:PowerSeries K) := by
    intro eq
    have := congrArg (PowerSeries.constantCoeff (R:=K)) eq
    simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nz)

lemma coeffS (n : ℕ) : coeff (n+1) S = if good n then 1 else 0 := by
  rw [S,←pow_one (X : PowerSeries K),coeff_X_pow_mul,F,coeff_mk]

theorem square_claim : SquareClaim := by
  refine ⟨⟨S,cubicS,fun _ h=>unique h⟩,?_⟩
  intro T h
  rw [unique h]
  constructor
  · intro n hn
    rw [coeffS,←goodCode n hn]
    cases good (code n) <;> simp
  · have primes : (List.range 3).filter Nat.Prime = [2] := by decide
    have cc : code 2=1 := by simp [code,primes,pack,Nat.Prime.factorization_self Nat.prime_two,ones]
    rw [cc,show 1=0+1 by rfl,coeffS,good0]
    refine ⟨rfl,?_⟩
    rintro ⟨m,hm⟩
    by_cases hh:m≤1
    · interval_cases m <;> simp at hm
    have mm : 2 ≤ m := by omega
    nlinarith [Nat.mul_le_mul mm mm]
end
end Karttunen

namespace Karttunen
open OMA.S_oeis_a156552 Finset

def wt (n : ℕ) := if n=0 then 0 else 2^rises n
lemma rises_zero : rises 0=0 := by rw [rises,if_pos (by omega)]
lemma rises_one : rises 1=0 := by rw [rises,if_pos (by omega)]
lemma rises_even {x : ℕ} (h : 0<x) : rises (2*x)=rises x+1 := by
  rw [rises,if_neg (by omega),if_neg (by omega),show 2*x/2=x by omega]
lemma rises_odd (x : ℕ) : rises (2*x+1)=rises x+x%2 := by
  by_cases h:x=0
  · subst x;norm_num [rises_zero,rises_one]
  rw [rises,if_neg (by omega),show (2*x+1)/2=x by omega]
  split_ifs <;> omega
lemma wt_even (x : ℕ) : wt (2*x)=2*wt x := by
  by_cases h:x=0
  · simp [wt,h]
  simp only [wt,if_neg h,if_neg (show 2*x≠0 by omega),rises_even (by omega : 0<x),pow_succ];ring
lemma wt_ones_succ (e x : ℕ) : wt (ones (e+1) (2*x))=
    2^e*(if x=0 then 1 else 2*wt x) := by
  induction e with
  | zero =>
    rw [ones,ones,pow_zero,one_mul]
    by_cases hx:x=0
    · subst x;norm_num [wt,rises_zero,rises_one]
    simp only [wt,if_neg hx,if_neg (show 2*(2*x)+1≠0 by omega),rises_odd,rises_even (by omega : 0<x),show 2*x%2=0 by omega,add_zero,pow_succ];ring
  | succ e ih =>
    have odd : ones (e+1) (2*x)%2=1 := by rw [ones];omega
    have pos : ones (e+1) (2*x)≠0 := by omega
    have h : wt (ones ((e+1)+1) (2*x))=2*wt (ones (e+1) (2*x)) := by
      rw [ones];unfold wt
      rw [if_neg (by omega),if_neg pos,rises_odd,odd,pow_succ,mul_comm]
    rw [h,ih,pow_succ];ring
lemma rowSum (e x : ℕ) :
    (∑ j∈range (e+1),wt (ones j (2*x))) =
    (if x=0 then 2^e-1 else 0) + 2^(e+1)*wt x := by
  induction e with
  | zero => simp [ones,wt_even]
  | succ e ih =>
    rw [sum_range_succ,ih,wt_ones_succ]
    by_cases hx:x=0
    · simp [hx,wt,pow_succ]
      have hp:=Nat.two_pow_pos e;omega
    · simp [hx,pow_succ];ring
lemma onesVal (e x : ℕ) : ones e (2*x)=(2^e-1)+2^(e+1)*x := by
  induction e with
  | zero => simp [ones]
  | succ e ih =>
    rw [ones,ih];simp only [pow_succ]
    have hp:=Nat.two_pow_pos e
    have hsub : 2^e-1+1=2^e := by omega
    have hsub₂ : 2^e*2-1+1=2^e*2 := by omega
    nlinarith only [hsub,hsub₂]
end Karttunen

namespace Karttunen
noncomputable section
open Finset OMA.S_oeis_a156552
abbrev V := ℕ →₀ ℕ
def enc (f : V) : List ℕ → ℕ
  | [] => 0
  | p::ps => ones (f p) (2*enc f ps)
lemma enc_congr {f g : V} (ps : List ℕ) (h : ∀ p∈ps, f p=g p) : enc f ps=enc g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [enc];rw [h p (by simp),ih (fun q hq=>h q (by simp [hq]))]
lemma enc_zero_iff (f : V) (ps : List ℕ) : enc f ps=0 ↔ ∀ p∈ps, f p=0 := by
  induction ps with
  | nil => simp [enc]
  | cons p ps ih =>
    rw [enc,onesVal]
    simp only [List.forall_mem_cons]
    by_cases h:f p=0
    · simp [h,ih]
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h
    have hp:=Nat.two_pow_pos k
    rw [hk,pow_succ]
    simp only [Nat.succ_ne_zero,false_and,iff_false]
    omega

lemma splitBox (f : V) (p : ℕ) (G : V→ℕ) :
    (∑ g∈Iic f,G g)=
      ∑ u∈Iic (f.erase p), ∑ i∈range (f p+1),G (u.update p i) := by
  rw [←Finset.sum_product']
  apply Finset.sum_nbij' (fun g:V=>(g.erase p,g p)) (fun z:V×ℕ=>z.1.update p z.2)
  · intro g hg
    have gle:=mem_Iic.mp hg
    apply mem_product.mpr
    refine ⟨mem_Iic.mpr ?_,mem_range.mpr (by have:=gle p;omega)⟩
    intro q
    by_cases h:q=p <;> simp [Finsupp.erase_apply,h,gle q]
  · rintro ⟨u,i⟩ hz
    obtain ⟨hu,hi⟩:=mem_product.mp hz
    have ulo:=mem_Iic.mp hu;have ilo:=mem_range.mp hi
    apply mem_Iic.mpr
    intro q
    by_cases h:q=p
    · subst q;simp [Finsupp.update_apply];omega
    · simpa [Finsupp.update_apply,Finsupp.erase_apply,h] using ulo q
  · intro g _;simp
  · rintro ⟨u,i⟩ hz
    have h: u p=0 := by
      have sp:=(mem_Iic.mp (mem_product.mp hz).1) p
      simpa using sp
    apply Prod.ext
    · ext q
      by_cases eq:q=p <;> simp [Finsupp.erase_apply,Finsupp.update_apply,eq,h]
    · simp [Finsupp.update_apply]
  · intro g _;simp

lemma boxSum (ps : List ℕ) (hd : ps.Nodup) (f : V) (hs : ∀ p∈f.support,p∈ps) :
    (∑ g∈Iic f,wt (enc g ps))=enc f ps := by
  induction ps generalizing f with
  | nil =>
    have hf : f=0 := by ext p;by_contra h;simpa using hs p (Finsupp.mem_support_iff.mpr h)
    subst f;simp [enc,wt]
  | cons p ps ih =>
    have hp:= (List.nodup_cons.mp hd).1
    have hps:=(List.nodup_cons.mp hd).2
    have es : ∀ q∈(f.erase p).support,q∈ps := by
      intro q hq
      rw [Finsupp.support_erase,Finset.mem_erase] at hq
      exact (List.mem_cons.mp (hs q hq.2)).resolve_left hq.1
    have zero (u : V) (hu:u∈Iic (f.erase p)) : enc u ps=0 ↔ u=0 := by
      rw [enc_zero_iff]
      constructor
      · intro h;ext q;by_contra hq
        apply hq
        exact h q (es q (Finsupp.support_mono (mem_Iic.mp hu) (Finsupp.mem_support_iff.mpr hq)))
      · rintro rfl;simp
    rw [splitBox f p]
    have row (u:V) (hu:u∈Iic (f.erase p)) :
      (∑ j∈range (f p+1),wt (enc (u.update p j) (p::ps)))=
      (if u=0 then 2^(f p)-1 else 0) + 2^(f p+1)*wt (enc u ps) := by
      have ee (j:ℕ) : enc (u.update p j) ps=enc u ps := by
        apply enc_congr;intro q hq
        have ne:q≠p := by rintro rfl;exact hp hq
        simp [Finsupp.update_apply,ne]
      simp only [enc,ee,Finsupp.update_apply,ite_true]
      rw [rowSum];simp only [zero u hu]
    rw [sum_congr rfl row,sum_add_distrib,sum_ite_eq',if_pos (by simp),←mul_sum,
      ih hps (f.erase p) es,enc,onesVal]
    congr 2
    apply enc_congr;intro q hq
    apply Finsupp.erase_ne
    rintro rfl;exact hp hq
end
end Karttunen

namespace Karttunen
noncomputable section
open OMA.S_oeis_a156552 Finset

/-- Give prime p the bit rank p. Composite positions can be left unused. -/
def other (n : ℕ) := enc n.factorization (List.range (n+1))

lemma enc_append {f : V} (ps qs : List ℕ) (hz : enc f qs=0) :
    enc f (ps++qs)=enc f ps := by
  induction ps with
  | nil => simp [enc,hz]
  | cons p ps ih => simp [enc,ih]
lemma extended {d n : ℕ} (h : d≤n) : enc d.factorization (List.range (n+1))=other d := by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h
  have rr : n+1=(d+1)+k := by omega
  rw [rr,List.range_add,other,enc_append]
  apply (enc_zero_iff _ _).mpr
  intro p hp
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hp
  apply Finsupp.notMem_support_iff.mp
  intro hh
  have := Nat.le_of_mem_primeFactors hh
  omega
lemma other_zero_iff {n : ℕ} (hn : n≠0) : other n=0 ↔ n=1 := by
  rw [other,enc_zero_iff]
  constructor
  · intro h
    have hf : n.factorization=0 := by
      ext p
      by_contra hp
      have hm:=Finsupp.mem_support_iff.mpr hp
      exact hp (h p (List.mem_range.mpr (by have:=Nat.le_of_mem_primeFactors hm;omega)))
    rw [←Nat.prod_factorization_pow_eq_self hn,hf];simp
  · rintro rfl;simp

lemma divisor_sum {n : ℕ} (hn : 0<n) :
    (∑ d∈n.divisors,if d=1 then 0 else 2^(rises (other d)))=other n := by
  let ps:=List.range (n+1)
  have hs:∀ q∈n.factorization.support,q∈ps := by
    intro q hq;apply List.mem_range.mpr;have:=Nat.le_of_mem_primeFactors hq;omega
  calc
    _ = ∑ d∈n.divisors,wt (enc d.factorization ps) := by
      apply sum_congr rfl
      intro d hd
      have dn:=Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
      have d0:=ne_zero_of_dvd_ne_zero hn.ne' (Nat.dvd_of_mem_divisors hd)
      rw [show enc d.factorization ps=other d from extended dn,wt];simp only [other_zero_iff d0]
    _ = ∑ f∈Iic n.factorization,wt (enc f ps) := by
      rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow hn.ne',Finset.sum_map]
      rw [←Finset.sum_attach (Iic n.factorization) (fun f=>wt (enc f ps))]
      apply sum_congr rfl
      intro u _
      change wt (enc (u.val.prod (· ^ ·)).factorization ps)=_
      rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (mem_Iic.mp u.property)]
    _ = other n := boxSum ps List.nodup_range n.factorization hs

lemma values : other 2=4 ∧ other 5=32 ∧ code 2=1 ∧ code 5=4 := by
  have r₃ : List.range 3=[0,1,2] := by decide
  have r₆ : List.range 6=[0,1,2,3,4,5] := by decide
  have p₃ : (List.range 3).filter Nat.Prime = [2] := by decide
  have p₆ : (List.range 6).filter Nat.Prime = [2,3,5] := by decide
  have f₂:=Nat.Prime.factorization Nat.prime_two
  have f₅:=Nat.Prime.factorization (show Nat.Prime 5 by decide)
  norm_num [other,code,pack,enc,ones,p₃,p₆,r₃,r₆,f₂,f₅,Finsupp.single_apply]

lemma other_solution : ∃ r : ℕ → ℕ, DivisorRule r ∧ ¬ ∃ k : ℕ, ∀ n, 0<n → r n=2^k*code n := by
  refine ⟨other,⟨(other_zero_iff (by decide)).mpr rfl, fun n hn=>(divisor_sum (by omega)).symm⟩,?_⟩
  rintro ⟨k,h⟩
  obtain ⟨a,b,c,d⟩:=values
  have h2:=h 2 (by decide);have h5:=h 5 (by decide)
  rw [a,c,mul_one] at h2
  rw [b,d,←h2] at h5
  contradiction
theorem result : Statement := ⟨square_claim,other_solution⟩
end
end Karttunen

theorem OMA.solution : type_of% @OMA.S_oeis_a156552.main := Karttunen.result
