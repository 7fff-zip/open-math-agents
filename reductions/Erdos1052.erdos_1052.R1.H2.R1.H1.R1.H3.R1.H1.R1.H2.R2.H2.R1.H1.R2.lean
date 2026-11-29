import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1
-- Credit: @witeg4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2

open Finset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem numerical_local :
    (∑ p ∈ range 30000, if 41≤p ∧ p.gcd 6469693230=1 then
      1000000000000/(p^(if p%5=1 ∨ p%5=4 then 2 else 3 : ℕ))+1 else 0)=2555259041 := by
  let weight (p : ℕ) : ℕ := if 41≤p ∧ p.gcd 6469693230=1 then
    1000000000000/(p^(if p%5=1 ∨ p%5=4 then 2 else 3 : ℕ))+1 else 0
  let intervalMass (lo n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+weight (lo+k)) n
  let blocks (n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+intervalMass (250*k) 250) n
  have interval_sum (lo n : ℕ) : intervalMass lo n=∑ i∈range n,weight (lo+i) := by
    induction n with
    | zero => simp [intervalMass]
    | succ n ih =>
      change intervalMass lo n + weight (lo+n)=_
      rw [sum_range_succ,ih]
  have blocks_sum (n : ℕ) : blocks n=∑ i∈range (250*n),weight i := by
    induction n with
    | zero => simp [blocks]
    | succ n ih =>
      change blocks n+intervalMass (250*n) 250=_
      rw [Nat.mul_succ,sum_range_add,ih,interval_sum]
  have num : blocks 120=2555259041 := by decide +kernel
  exact (blocks_sum 120).symm.trans num

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem packing_numerical :
    (∑ p ∈ range 30000, if 41≤p ∧ p.gcd 6469693230=1 then
    1000000000000/(p^(if (p%5=1 ∨ p%5=4) ∧ p≠41 ∧ p≠59 ∧ p≠61 ∧
        (1+p^2)%13≠0 ∧ (1+p^2)%17≠0 ∧ (1+p^2)%37≠0 then 2
      else if (1+p^3)%7=0 then 4 else 3 : ℕ))+1 else 0)=895941911 := by
  let weight (p : ℕ) : ℕ := if 41≤p ∧ p.gcd 6469693230=1 then
    1000000000000/(p^(if (p%5=1 ∨ p%5=4) ∧ p≠41 ∧ p≠59 ∧ p≠61 ∧
        (1+p^2)%13≠0 ∧ (1+p^2)%17≠0 ∧ (1+p^2)%37≠0 then 2
      else if (1+p^3)%7=0 then 4 else 3 : ℕ))+1 else 0
  let intervalMass (lo n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+weight (lo+k)) n
  let blocks (n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+intervalMass (250*k) 250) n
  have interval_sum (lo n : ℕ) : intervalMass lo n=∑ i∈range n,weight (lo+i) := by
    induction n with
    | zero => simp [intervalMass]
    | succ n ih =>
      change intervalMass lo n + weight (lo+n)=_
      rw [sum_range_succ,ih]
  have blocks_sum (n : ℕ) : blocks n=∑ i∈range (250*n),weight i := by
    induction n with
    | zero => simp [blocks]
    | succ n ih =>
      change blocks n+intervalMass (250*n) 250=_
      rw [Nat.mul_succ,sum_range_add,ih,interval_sum]
  have num : blocks 120=895941911 := by decide +kernel
  exact (blocks_sum 120).symm.trans num

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem product_mass {α : Type*} (s : Finset α) (f : α → ℚ) (nonnegative : ∀ x∈s,0≤f x) :
    (1-∑ x∈s,f x)*(∏ x∈s,(1+f x)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hp := nonnegative x (mem_insert_self ..)
    have hs (p) (m : p∈s) := nonnegative p (mem_insert_of_mem m)
    have sumpos:=Finset.sum_nonneg hs
    have prodpos : 0≤∏ p∈s,(1+f p) := Finset.prod_nonneg fun p m => by linarith [hs p m]
    rw [Finset.sum_insert hx,Finset.prod_insert hx]
    calc
      _ = ((1-(f x+∑ p∈s,f p))*(1+f x))*(∏ p∈s,(1+f p)) := by ring
      _ ≤ (1-∑ p∈s,f p)*(∏ p∈s,(1+f p)) := by
        apply mul_le_mul_of_nonneg_right _ prodpos
        nlinarith [mul_nonneg hp sumpos,sq_nonneg (f x)]
      _ ≤ 1 := ih hs

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem odd_square_tail (s : Finset ℕ) : ∀ B : ℕ, 0<B → Odd B → (∀ p∈s,B<p ∧ Odd p) →
    (∑ p∈s,(1 : ℚ)/(p : ℚ)^2) ≤ 1/(2*(B : ℚ)) := by
  induction s using Finset.induction_on_min with
  | empty => intro B bp _ _; simp
  | insert p s large ih =>
    intro B bp ob lower
    obtain ⟨bLt,op⟩:=lower p (mem_insert_self ..)
    have pp : 0<p := by omega
    have pn : p∉s := fun h => (Nat.lt_irrefl _) (large _ h)
    have h := ih p pp op (fun q m => ⟨large q m,(lower q (mem_insert_of_mem m)).2⟩)
    rw [sum_insert pn]
    refine (add_le_add_right h ((1:ℚ)/(p:ℚ)^2)).trans ?_
    have rb : (0:ℚ)<B := by exact_mod_cast bp
    have rp : (0:ℚ)<p := by exact_mod_cast pp
    have ng : B+2≤p := by obtain ⟨k,hk⟩:=op; obtain ⟨j,hj⟩:=ob; omega
    have gap : (B:ℚ)+2≤p := by exact_mod_cast ng
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr gap) (show 0≤(p:ℚ)+2 by positivity)]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem simple_value :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p : ℕ} (hs : support n) (ph : p∈simples), n.factorization p=1 := by
  intro simples support n p hs ph
  exact ((hs p).mpr ph).2.2

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem simple_mem :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p : ℕ} (hs : support n) (ph : p∈simples), p∈n.primeFactors := by
  intro simples support n p hs ph
  have nz : n.factorization p ≠ 0 := by rw [simple_value hs ph]; decide
  simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr nz)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem total_product :
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n), (∏ p∈n.primeFactors,(1+tag n p))=2 := by
  intro tag n h
  have prod:=OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have f : (∏ p∈n.primeFactors,p^n.factorization p)=n := Nat.prod_factorization_pow_eq_self h.2.ne'
  have ratio (p) (m : p∈n.primeFactors) :
      1+tag n p=((1+p^n.factorization p : ℕ):ℚ)/((p^n.factorization p : ℕ):ℚ) := by
    have zp : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors m).ne_zero
    simp only [tag,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    field_simp
    ring
  rw [Finset.prod_congr rfl ratio,Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,prod,f]
  have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
  push_cast
  field_simp

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem fixed_product :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n : ℕ} (hs : support n) (three : n.factorization 3=5), (∏ p∈fixed,(1+tag n p)) =
        (1+1/(2:ℚ)^(padicValNat 2 n))*(127926272/64132211) := by
  intro simples fixed tag support n hs three
  have simpProd : (∏ p∈simples,(1+tag n p))=∏ p∈simples,(1+1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p ph
    simp [tag,simple_value hs ph]
  have nums : (1+1/(3:ℚ)^5)*(∏ p∈simples,(1+1/(p:ℚ)))=127926272/64132211 := by
    norm_num [simples,Finset.prod_insert]
  simp only [fixed]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),simpProd]
  rw [←nums]
  simp [tag,three,Nat.factorization_def _ Nat.prime_two]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem separate :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hi : 24≤padicValNat 2 n) (hs : support n) (three : n.factorization 3=5), ((1+1/(2:ℚ)^(padicValNat 2 n))*(127926272/64132211))*
        (∏ p∈remaining n,(1+tag n p))=2 := by
  intro simples fixed remaining tag support n h hi hs three
  have m2 : 2∈n.primeFactors := by
    have nz : n.factorization 2≠0 := by rw [Nat.factorization_def _ Nat.prime_two]; omega
    simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr nz)
  have m3 : 3∈n.primeFactors := by
    have nz : n.factorization 3≠0 := by rw [three]; decide
    simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr nz)
  have sub : fixed⊆n.primeFactors := by
    intro p mp
    rcases mem_insert.mp mp with rfl|mp
    · exact m2
    rcases mem_insert.mp mp with rfl|sp
    · exact m3
    exact simple_mem hs sp
  rw [←fixed_product hs three,mul_comm]
  simp only [remaining]
  rw [Finset.prod_sdiff sub,total_product h]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem residual_class :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    ∀ {n p : ℕ} (m : p∈remaining n), p=29 ∨ 41≤p := by
  intro simples fixed remaining n p m
  obtain ⟨mn,notFixed⟩:=mem_sdiff.mp m
  by_cases b : p<41
  · have finite : ∀ x : Fin 41, x.val.Prime → x.val∉fixed → x.val=29 := by decide
    exact Or.inl (finite ⟨p,b⟩ (Nat.prime_of_mem_primeFactors mn) notFixed)
  · exact Or.inr (by omega)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem residual_exponent :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p : ℕ} (hs : support n) (m : p∈remaining n), 2≤n.factorization p := by
  intro simples fixed remaining support n p hs m
  obtain ⟨mn,nf⟩:=mem_sdiff.mp m
  have nz : n.factorization p≠0 := by
    apply Finsupp.mem_support_iff.mp
    simpa [Nat.support_factorization] using mn
  have sz:=residual_class m
  by_contra! lt
  have simple := (hs p).mp ⟨Nat.prime_of_mem_primeFactors mn,by omega,by omega⟩
  exact nf (mem_insert_of_mem (mem_insert_of_mem simple))

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem five_spent :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (m : p∈remaining n), ¬5∣1+p^n.factorization p := by
  intro simples fixed remaining support n p h hs m
  intro extra
  have nn:=Finset.mem_sdiff.mp m
  have pn : p≠19 := fun eq => nn.2 (eq ▸ (by decide : 19∈fixed))
  have m19 : 19∈n.primeFactors := simple_mem hs (by decide)
  have sub : ({19,p} : Finset ℕ)⊆n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact m19
    · exact (mem_singleton.mp hx) ▸ nn.1
  have pair:=Finset.prod_dvd_prod_of_subset _ _ (fun v : ℕ => 1+v^n.factorization v) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at pair
  simp only [Finset.prod_insert (by simpa using pn.symm : 19∉({p}:Finset ℕ)),Finset.prod_singleton,
    simple_value hs (by decide : 19∈simples),pow_one] at pair
  have sq : 5^2∣2*n := (show 5^2∣(1+19)*(1+p^n.factorization p) from
    mul_dvd_mul (by decide : 5∣1+19) extra).trans pair
  have div : 5^2∣n := (by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left sq
  have ff := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mp div
  rw [simple_value hs (by decide : 5∈simples)] at ff
  omega

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem square_mod_five :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (m : p∈remaining n) (e : n.factorization p=2), p%5=1 ∨ p%5=4 := by
  intro simples fixed remaining support n p h hs m e
  have zp : p%5≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5)
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp m).1)).mp (Nat.dvd_iff_mod_eq_zero.mpr z)
    have:=residual_class m
    omega
  have forbidden:=five_spent h hs m
  rw [e] at forbidden
  have small:=Nat.mod_lt p (by decide : 0<5)
  by_contra! bad
  have possibilities : p%5=2 ∨ p%5=3 := by omega
  apply forbidden
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod,Nat.pow_mod]
  rcases possibilities with h|h <;> rw [h] <;> decide

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem force_421 :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (e : n.factorization 29=2), 421^2∣n := by
  intro simples support n h hs e
  let fixed : Finset ℕ := insert 2 (insert 3 simples)
  let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
  have nz : n.factorization 29≠0 := by omega
  have m29 : 29∈n.primeFactors := by
    simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr nz)
  have shift:=Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) m29
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,e] at shift
  have divides:= (by decide : 421∣1+29^2).trans shift
  have dn := (by decide : Nat.Coprime 421 2).dvd_of_dvd_mul_left divides
  have prime : Nat.Prime 421 := by norm_num
  have mem : 421∈remaining n:=mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dn,h.2.ne'⟩,by decide⟩
  exact (prime.pow_dvd_iff_le_factorization h.2.ne').mpr (residual_exponent hs mem)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem wheel_coprime :
    let wheel : ℕ := 6469693230
    ∀ {p : ℕ} (pp : p.Prime) (lo : 41≤p), p.gcd wheel=1 := by
  intro wheel p pp lo
  apply pp.coprime_iff_not_dvd.mpr
  intro div
  have m:=Nat.mem_primeFactors.mpr ⟨pp,div,(by decide : wheel≠0)⟩
  have factors : wheel.primeFactors=({2,3,5,7,11,13,17,19,23,29} : Finset ℕ) := by decide +kernel
  rw [factors] at m
  simp only [mem_insert,mem_singleton] at m
  omega

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem point_weight :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    let scale : ℕ := 1000000000000
    let wheel : ℕ := 6469693230
    let power (p : ℕ) : ℕ := if p%5=1 ∨ p%5=4 then 2 else 3
    let weight (p : ℕ) : ℕ :=
      if 41≤p ∧ p.gcd wheel=1 then scale/(p^(power p))+1 else 0
    ∀ {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (m : p∈remaining n) (lo : 41≤p), tag n p ≤ (weight p : ℚ)/(scale:ℚ) := by
  intro simples fixed remaining tag support scale wheel power weight n p h hs m lo
  have pp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp m).1
  have low:=residual_exponent hs m
  have ep : power p ≤ n.factorization p := by
    unfold power
    split
    · exact low
    · rename_i bad
      have ne : n.factorization p≠2 := fun e => bad (square_mod_five h hs m e)
      omega
  have pos : 0<p^(power p) := pow_pos pp.pos _
  have scalePos : (0:ℚ)<scale := by norm_num [scale]
  have denomPos : (0:ℚ)<(p : ℚ)^(power p) := by exact_mod_cast pos
  have mono : (p : ℚ)^(power p) ≤ (p : ℚ)^n.factorization p := by
    exact_mod_cast Nat.pow_le_pow_right pp.pos ep
  have major := Nat.lt_mul_div_succ scale pos
  simp only [tag,weight]
  rw [if_pos ⟨lo,wheel_coprime pp lo⟩]
  calc
    _ ≤ 1/(p:ℚ)^(power p) := one_div_le_one_div_of_le denomPos mono
    _ ≤ _ := by
      apply (div_le_div_iff₀ denomPos scalePos).mpr
      push_cast
      have cross : (scale:ℚ) ≤ (p:ℚ)^(power p)*((scale/(p^(power p)) : ℕ)+1 : ℚ) := by
        exact_mod_cast major.le
      linarith only [cross, mul_comm ((p:ℚ)^(power p)) ((scale/(p^(power p)) : ℕ)+1 : ℚ)]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem reciprocal_lower :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (hi : 24≤padicValNat 2 n) (three : n.factorization 3=5), 1-(1+1/(2:ℚ)^24)*(127926272/64132211)/2 ≤ ∑ p∈remaining n,tag n p := by
  intro simples fixed remaining tag support n h hs hi three
  let Q : ℚ := (1+1/(2:ℚ)^padicValNat 2 n)*(127926272/64132211)
  have sep:=separate h hi hs three
  change Q*(∏ p∈remaining n,(1+tag n p))=2 at sep
  have pos : 0≤Q := by dsimp [Q]; positivity
  have mass := product_mass (remaining n) (tag n) (fun p _ => by unfold tag; positivity)
  have mult:=mul_le_mul_of_nonneg_left mass pos
  have bound : (1-(∑ p∈remaining n,tag n p))*2 ≤ Q := by
    rw [←sep]
    calc
      _ = Q*((1-∑ p∈remaining n,tag n p)*(∏ p∈remaining n,(1+tag n p))) := by ring
      _ ≤ Q := by simpa using mult
  have exp : (2:ℚ)^24 ≤ (2:ℚ)^(padicValNat 2 n) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hi
  have inv:=one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^24) exp
  dsimp [Q] at bound
  linarith

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem upper :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    let scale : ℕ := 1000000000000
    ∀ {n : ℕ} (hs : support n) (w : ℕ → ℕ) (v : ℚ) (vpos : 0≤v) (small : 29∈remaining n → tag n 29≤v) (finite : ∀ p∈remaining n, 41≤p → p<30000 → tag n p≤(w p:ℚ)/(scale:ℚ)), (∑ p∈remaining n,tag n p) ≤
        v+((∑ p∈range 30000,w p : ℕ):ℚ)/(scale:ℚ)+1/(2*29999) := by
  intro simples fixed remaining tag support scale n hs w v vpos small finite
  classical
  let T:=(remaining n).erase 29
  let L:=T.filter (fun p => p<30000)
  let H:=T.filter (fun p => ¬p<30000)
  have eraseBound : (∑ p∈remaining n,tag n p) ≤ v+∑ p∈T,tag n p := by
    by_cases hm : 29∈remaining n
    · rw [←Finset.add_sum_erase (remaining n) (tag n) hm]
      exact add_le_add (small hm) le_rfl
    · simp [T,Finset.erase_eq_of_notMem hm,vpos]
  have finBound : (∑ p∈L,tag n p) ≤ ((∑ p∈range 30000,w p : ℕ):ℚ)/(scale:ℚ) := by
    have sub : L ⊆ range 30000 := fun p m => mem_range.mpr (mem_filter.mp m).2
    calc
      _ ≤ ∑ p∈L,(w p:ℚ)/(scale:ℚ) := by
        refine sum_le_sum fun p m => ?_
        obtain ⟨mt,lt⟩:=mem_filter.mp m
        obtain ⟨ne,mr⟩:=mem_erase.mp mt
        exact finite p mr ((residual_class mr).resolve_left ne) lt
      _ ≤ ∑ p∈range 30000,(w p:ℚ)/(scale:ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = _ := by rw [←Finset.sum_div, Nat.cast_sum]
  have tailBound : (∑ p∈H,tag n p) ≤ 1/(2*29999) := by
    calc
      _ ≤ ∑ p∈H,(1:ℚ)/(p:ℚ)^2 := by
        refine Finset.sum_le_sum fun p m => ?_
        have mr:=(mem_erase.mp (mem_filter.mp m).1).2
        have pp:=Nat.prime_of_mem_primeFactors (mem_sdiff.mp mr).1
        have pos : (0:ℚ)<(p:ℚ)^2 := by exact_mod_cast pow_pos pp.pos 2
        exact one_div_le_one_div_of_le pos (by exact_mod_cast Nat.pow_le_pow_right pp.pos (residual_exponent hs mr))
      _ ≤ _ := by
        apply odd_square_tail H 29999 (by decide) (by decide)
        intro p m
        obtain ⟨mt,large⟩:=mem_filter.mp m
        have mr:=(mem_erase.mp mt).2
        have pp:=Nat.prime_of_mem_primeFactors (mem_sdiff.mp mr).1
        exact ⟨by omega,pp.odd_of_ne_two (by omega)⟩
  have parts:=Finset.sum_filter_add_sum_filter_not T (fun p => p<30000) (tag n)
  change (∑ p∈L,tag n p)+(∑ p∈H,tag n p)=∑ p∈T,tag n p at parts
  linarith

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem reciprocal_exp :
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    ∀ {n p k : ℕ} (qp : p.Prime) (le : k≤n.factorization p), tag n p ≤ 1/(p:ℚ)^k := by
  intro tag n p k qp le
  apply one_div_le_one_div_of_le
  · exact_mod_cast pow_pos qp.pos k
  · exact_mod_cast Nat.pow_le_pow_right qp.pos le

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem forced29 :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (hi : 24≤padicValNat 2 n) (three : n.factorization 3=5), n.factorization 29=2 := by
  intro simples support n h hs hi three
  let fixed : Finset ℕ := insert 2 (insert 3 simples)
  let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
  let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
  let scale : ℕ := 1000000000000
  let wheel : ℕ := 6469693230
  let power (p : ℕ) : ℕ := if p%5=1 ∨ p%5=4 then 2 else 3
  let weight (p : ℕ) : ℕ :=
    if 41≤p ∧ p.gcd wheel=1 then scale/(p^(power p))+1 else 0
  by_contra bad
  have sm (m : 29∈remaining n) : tag n 29≤1/(29:ℚ)^3 := by
    have low:=residual_exponent hs m
    exact reciprocal_exp (by decide) (by omega)
  have up:=upper hs weight (1/(29:ℚ)^3) (by positivity) sm (fun p m lo _ => point_weight h hs m lo)
  have total : (∑ p∈range 30000,weight p)=2555259041 := numerical_local
  rw [total] at up
  have need:=reciprocal_lower h hs hi three
  norm_num [scale] at up need
  linarith

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem forced_shift :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (e : n.factorization p=2) (pq : q.Prime) (notFixed : q∉fixed) (q2 : Nat.Coprime q 2) (qdiv : q∣1+p^2), q^2∣n := by
  intro simples fixed support n p q h hs e pq notFixed q2 qdiv
  let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
  have nz : n.factorization p≠0 := by omega
  have mem : p∈n.primeFactors := by simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr nz)
  have dv:=Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) mem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,e] at dv
  have qn:=q2.dvd_of_dvd_mul_left (qdiv.trans dv)
  have rem : q∈remaining n:=mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,qn,h.2.ne'⟩,notFixed⟩
  exact (pq.pow_dvd_iff_le_factorization h.2.ne').mpr (residual_exponent hs rem)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem no_double_charge {n p q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (cop : Nat.Coprime (r^2) 2) (vr : n.factorization r=1)
    (mp : p∈n.primeFactors) (mq : q∈n.primeFactors)
    (dp : r∣1+p^n.factorization p) (dq : r∣1+q^n.factorization q) : p=q := by
  by_contra ne
  have sub : ({p,q} : Finset ℕ)⊆n.primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have pair:=Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1+t^n.factorization t) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at pair
  simp only [prod_insert (by simpa using ne : p∉({q}:Finset ℕ)),prod_singleton] at pair
  have div : r^2∣2*n := (show r^2∣(1+p^n.factorization p)*(1+q^n.factorization q) by
    simpa [pow_two] using mul_dvd_mul dp dq).trans pair
  have le := (pr.pow_dvd_iff_le_factorization h.2.ne').mp (cop.dvd_of_dvd_mul_left div)
  omega

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem seven_spent :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (m : p∈remaining n), ¬7∣1+p^n.factorization p := by
  intro simples fixed remaining support n p h hs m
  intro extra
  have h13 : 13∈n.primeFactors := simple_mem hs (by decide)
  have d13 : 7∣1+13^n.factorization 13 := by rw [simple_value hs (by decide : 13∈simples)]; decide
  have eq:=no_double_charge h (by decide : Nat.Prime 7) (by decide) (simple_value hs (by decide))
    (mem_sdiff.mp m).1 h13 extra d13
  exact (mem_sdiff.mp m).2 (eq ▸ (by decide : 13∈fixed))

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem credit_total (s : Finset ℕ) (P : ℕ→Prop) [DecidablePred P] (cap : ℕ)
    (unique : ∀ p q, P p → P q → p=q) : (∑ p∈s,if P p then cap else 0) ≤ cap := by
  classical
  by_cases existsP : ∃ p∈s,P p
  · obtain ⟨p,mp,yes⟩:=existsP
    have z : (∑ q∈s.erase p,if P q then cap else 0)=0 := by
      apply Finset.sum_eq_zero
      intro q mq
      exact if_neg (fun good => (mem_erase.mp mq).1 (unique q p good yes))
    rw [←Finset.add_sum_erase s (fun q => if P q then cap else 0) mp]
    simp [yes,z]
  · have z : (∑ p∈s,if P p then cap else 0)=0 := by
      apply Finset.sum_eq_zero
      intro p mp
      exact if_neg (fun good => existsP ⟨p,mp,good⟩)
    simp [z]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem packing_sum :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    let scale : ℕ := 1000000000000
    let wheel : ℕ := 6469693230
    let packPow (p : ℕ) : ℕ := if (p%5=1 ∨ p%5=4) ∧ p≠41 ∧ p≠59 ∧ p≠61 ∧
        (1+p^2)%13≠0 ∧ (1+p^2)%17≠0 ∧ (1+p^2)%37≠0 then 2
      else if (1+p^3)%7=0 then 4 else 3
    let packBase (p : ℕ) := if 41≤p ∧ p.gcd wheel=1 then scale/p^(packPow p)+1 else 0
    let duo (n p : ℕ) := if n.factorization p=2 ∧ (p=59 ∨ p=61) then 287273772 else 0
    let credit (n r c p : ℕ) := if n.factorization p=2 ∧ r∣1+p^2 then c else 0
    let budgetWeight (n p : ℕ) := packBase p + duo n p + credit n 13 84168000 p +
      credit n 17 126246687 p + credit n 37 31210013 p
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (one : ¬(n.factorization 59=2 ∧ n.factorization 61=2)), (∑ p∈range 30000,budgetWeight n p) ≤ 1424840383 := by
  intro simples support scale wheel packPow packBase duo credit budgetWeight n h hs one
  have baseline : (∑ p∈range 30000,packBase p)=895941911 := packing_numerical
  have cap (r c : ℕ) (prime : r.Prime) (cop : Nat.Coprime (r^2) 2) (simple : r∈simples) :
      (∑ p∈range 30000,credit n r c p) ≤ c := by
    apply credit_total
    intro p q hp hq
    change n.factorization p=2 ∧ r∣1+p^2 at hp
    change n.factorization q=2 ∧ r∣1+q^2 at hq
    have primeMem (t : ℕ) (e : n.factorization t=2) : t∈n.primeFactors := by
      have nz : n.factorization t≠0 := by omega
      simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr nz)
    exact no_double_charge h prime cop (simple_value hs simple) (primeMem p hp.1) (primeMem q hq.1)
      (by rw [hp.1]; exact hp.2) (by rw [hq.1]; exact hq.2)
  have pair : (∑ p∈range 30000,duo n p) ≤ 287273772 := by
    apply credit_total
    intro p q hp hq
    change n.factorization p=2 ∧ (p=59 ∨ p=61) at hp
    change n.factorization q=2 ∧ (q=59 ∨ q=61) at hq
    obtain ⟨ep,x|x⟩:=hp <;> obtain ⟨eq,y|y⟩:=hq
    · exact x.trans y.symm
    · exact False.elim (one ⟨x ▸ ep,y ▸ eq⟩)
    · exact False.elim (one ⟨y ▸ eq,x ▸ ep⟩)
    · exact x.trans y.symm
  have c13:=cap 13 84168000 (by decide) (by decide) (by decide)
  have c17:=cap 17 126246687 (by decide) (by decide) (by decide)
  have c37:=cap 37 31210013 (by decide) (by decide) (by decide)
  simp only [budgetWeight,Finset.sum_add_distrib]
  omega

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem credit_min :
    let wheel : ℕ := 6469693230
    ∀ {p : ℕ} (lo : 41≤p) (wheelOK : p.gcd wheel=1) (mod5 : p%5=1 ∨ p%5=4), (13∣1+p^2 → 109≤p) ∧ (17∣1+p^2 → 89≤p) ∧ (37∣1+p^2 → 179≤p) := by
  intro wheel p lo wheelOK mod5
  by_cases sm : p<179
  · have check : ∀ x : Fin 179, 41 ≤ x.val → x.val.gcd wheel=1 → (x.val%5=1 ∨ x.val%5=4) →
        (13∣1+x.val^2 → 109 ≤ x.val) ∧ (17∣1+x.val^2 → 89 ≤ x.val) ∧
        (37∣1+x.val^2 → 179 ≤ x.val) := by decide +kernel
    exact check ⟨p,sm⟩ lo wheelOK mod5
  · omega

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem packing_point :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let fixed : Finset ℕ := insert 2 (insert 3 simples)
    let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
    let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    let scale : ℕ := 1000000000000
    let wheel : ℕ := 6469693230
    let packPow (p : ℕ) : ℕ := if (p%5=1 ∨ p%5=4) ∧ p≠41 ∧ p≠59 ∧ p≠61 ∧
        (1+p^2)%13≠0 ∧ (1+p^2)%17≠0 ∧ (1+p^2)%37≠0 then 2
      else if (1+p^3)%7=0 then 4 else 3
    let packBase (p : ℕ) := if 41≤p ∧ p.gcd wheel=1 then scale/p^(packPow p)+1 else 0
    let duo (n p : ℕ) := if n.factorization p=2 ∧ (p=59 ∨ p=61) then 287273772 else 0
    let credit (n r c p : ℕ) := if n.factorization p=2 ∧ r∣1+p^2 then c else 0
    let budgetWeight (n p : ℕ) := packBase p + duo n p + credit n 13 84168000 p +
      credit n 17 126246687 p + credit n 37 31210013 p
    ∀ {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (m : p∈remaining n) (lo : 41≤p) (no41 : n.factorization 41≠2), tag n p ≤ (budgetWeight n p:ℚ)/(scale:ℚ) := by
  intro simples fixed remaining tag support scale wheel packPow packBase duo credit budgetWeight n p h hs m lo no41
  have pp:=Nat.prime_of_mem_primeFactors (mem_sdiff.mp m).1
  have wheelOK : p.gcd wheel=1 := by
    apply pp.coprime_iff_not_dvd.mpr
    intro div
    have m:=Nat.mem_primeFactors.mpr ⟨pp,div,(by decide : wheel≠0)⟩
    have factors : wheel.primeFactors=({2,3,5,7,11,13,17,19,23,29} : Finset ℕ) := by decide +kernel
    rw [factors] at m
    simp only [mem_insert,mem_singleton] at m
    omega
  have scalePos : (0:ℚ)<scale := by norm_num [scale]
  have enlarge (c : ℕ) (hc : c≤budgetWeight n p) :
      (c:ℚ)/(scale:ℚ)≤(budgetWeight n p:ℚ)/(scale:ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc) scalePos.le
  have ordinary (ep : packPow p≤n.factorization p) :
      tag n p ≤ (budgetWeight n p:ℚ)/(scale:ℚ) := by
    have pos := pow_pos pp.pos (packPow p)
    have ppos : (0:ℚ)<(p:ℚ)^packPow p := by exact_mod_cast pos
    have div := Nat.lt_mul_div_succ scale pos
    have ub : (1:ℚ)/(p:ℚ)^packPow p ≤ (packBase p:ℚ)/(scale:ℚ) := by
      simp only [packBase]
      rw [if_pos ⟨lo,wheelOK⟩]
      apply (div_le_div_iff₀ ppos scalePos).mpr
      push_cast
      rw [one_mul,mul_comm]
      exact_mod_cast div.le
    exact (reciprocal_exp pp ep).trans (ub.trans (enlarge _ (by unfold budgetWeight; omega)))
  have low:=residual_exponent hs m
  by_cases e : n.factorization p=2
  · have mod5:=square_mod_five h hs m e
    have mins:=credit_min lo wheelOK mod5
    have cover (l c : ℕ) (lp : 0<l) (le : l≤p)
        (cap : 1/(l:ℚ)^2≤(c:ℚ)/(scale:ℚ)) (contains : c≤budgetWeight n p) :
        tag n p≤(budgetWeight n p:ℚ)/(scale:ℚ) := by
      have pos : (0:ℚ)<(l:ℚ)^2 := by exact_mod_cast pow_pos lp 2
      have mono : (l:ℚ)^2≤(p:ℚ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
      simp only [tag,e]
      exact (one_div_le_one_div_of_le pos mono).trans (cap.trans (enlarge c contains))
    by_cases pair : p=59 ∨ p=61
    · apply cover 59 287273772 (by decide) (by omega) (by norm_num [scale])
      unfold budgetWeight duo
      rw [if_pos ⟨e,pair⟩]
      omega
    by_cases d13 : 13∣1+p^2
    · apply cover 109 84168000 (by decide) (mins.1 d13) (by norm_num [scale])
      unfold budgetWeight credit
      rw [if_pos (show n.factorization p = 2 ∧ 13 ∣ 1+p^2 from ⟨e,d13⟩)]
      omega
    by_cases d17 : 17∣1+p^2
    · apply cover 89 126246687 (by decide) (mins.2.1 d17) (by norm_num [scale])
      unfold budgetWeight credit
      rw [if_pos (show n.factorization p = 2 ∧ 17 ∣ 1+p^2 from ⟨e,d17⟩)]
      omega
    by_cases d37 : 37∣1+p^2
    · apply cover 179 31210013 (by decide) (mins.2.2 d37) (by norm_num [scale])
      unfold budgetWeight credit
      rw [if_pos (show n.factorization p = 2 ∧ 37 ∣ 1+p^2 from ⟨e,d37⟩)]
      omega
    have no : p≠41 := fun eq => no41 (eq ▸ e)
    apply ordinary
    simp only [packPow]
    rw [if_pos ⟨mod5,no,by tauto,by tauto,fun z => d13 (Nat.dvd_iff_mod_eq_zero.mpr z),
      fun z => d17 (Nat.dvd_iff_mod_eq_zero.mpr z),fun z => d37 (Nat.dvd_iff_mod_eq_zero.mpr z)⟩,e]
  · apply ordinary
    unfold packPow
    split
    · exact low
    split
    · rename_i z
      have ne : n.factorization p≠3 := by
        intro eq
        have f:=seven_spent h hs m
        rw [eq] at f
        exact f (Nat.dvd_iff_mod_eq_zero.mpr z)
      omega
    · omega

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem forced_pair :
    let simples : Finset ℕ := {5,7,11,13,17,19,23,31,37}
    let support (n : ℕ) : Prop := ∀ p : ℕ,
      (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p ∈ simples
    ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : support n) (hi : 24≤padicValNat 2 n) (three : n.factorization 3=5) (no41 : n.factorization 41≠2), n.factorization 59=2 ∧ n.factorization 61=2 := by
  intro simples support n h hs hi three no41
  let fixed : Finset ℕ := insert 2 (insert 3 simples)
  let remaining (n : ℕ) : Finset ℕ := n.primeFactors \ fixed
  let tag (n p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
  let scale : ℕ := 1000000000000
  let wheel : ℕ := 6469693230
  let packPow (p : ℕ) : ℕ := if (p%5=1 ∨ p%5=4) ∧ p≠41 ∧ p≠59 ∧ p≠61 ∧
      (1+p^2)%13≠0 ∧ (1+p^2)%17≠0 ∧ (1+p^2)%37≠0 then 2
    else if (1+p^3)%7=0 then 4 else 3
  let packBase (p : ℕ) := if 41≤p ∧ p.gcd wheel=1 then scale/p^(packPow p)+1 else 0
  let duo (n p : ℕ) := if n.factorization p=2 ∧ (p=59 ∨ p=61) then 287273772 else 0
  let credit (n r c p : ℕ) := if n.factorization p=2 ∧ r∣1+p^2 then c else 0
  let budgetWeight (n p : ℕ) := packBase p + duo n p + credit n 13 84168000 p +
    credit n 17 126246687 p + credit n 37 31210013 p
  by_contra bad
  have small (m : 29∈remaining n) : tag n 29≤1/(29:ℚ)^2 :=
    reciprocal_exp (by decide) (residual_exponent hs m)
  have high:=upper hs (budgetWeight n) (1/(29:ℚ)^2) (by positivity) small
    (fun p m lo _ => packing_point h hs m lo no41)
  have coef : ((∑ p∈range 30000,budgetWeight n p : ℕ):ℚ)≤1424840383 := by
    exact_mod_cast packing_sum h hs bad
  have need:=reciprocal_lower h hs hi three
  have frac := div_le_div_of_nonneg_right coef (by norm_num [scale] : (0 : ℚ) ≤ scale)
  have top := add_le_add (le_refl (1/(29:ℚ)^2)) frac
  have upperBound := add_le_add top (le_refl (1/(2*29999):ℚ))
  have fail : (1/(29:ℚ)^2 + 1424840383/(scale:ℚ) + 1/(2*29999)) <
      1-(1+1/(2:ℚ)^24)*(127926272/64132211)/2 := by norm_num [scale]
  exact (not_lt_of_ge (need.trans (high.trans upperBound))) fail

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem nine_facts {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (high : 24 ≤ padicValNat 2 n) (threeExp : n.factorization 3 = 5)
    (simplePrimes : (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ))) :
    n.factorization 29 = 2 ∧ 421^2 ∣ n ∧
    (n.factorization 41 ≠ 2 → n.factorization 59 = 2 ∧ n.factorization 61 = 2 ∧
        1741^2 ∣ n ∧ 1861^2 ∣ n) := by
  have f29 := forced29 hyp simplePrimes high threeExp
  refine ⟨f29,force_421 hyp simplePrimes f29,?_⟩
  intro no41
  obtain ⟨e59,e61⟩:=forced_pair hyp simplePrimes high threeExp no41
  refine ⟨e59,e61,?_,?_⟩
  · exact forced_shift hyp simplePrimes e59 (by norm_num) (by decide) (by decide) (by decide)
  · exact forced_shift hyp simplePrimes e61 (by norm_num) (by decide) (by decide) (by decide)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    n.factorization 29 = 2 → 421^2 ∣ n →
    n.factorization 41 = 2 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    n.factorization 29 = 2 → 421^2 ∣ n →
    n.factorization 41 ≠ 2 → n.factorization 59 = 2 → n.factorization 61 = 2 → 1741^2 ∣ n → 1861^2 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max a b,?_⟩
  intro n hyp high threeExp seed div simplePrimes
  obtain ⟨e29,d421,alternative⟩ := nine_facts hyp high threeExp simplePrimes
  by_cases h41 : n.factorization 41 = 2
  · exact (ha n hyp high threeExp seed div simplePrimes e29 d421 h41).trans (le_max_left ..)
  obtain ⟨e59,e61,d1741,d1861⟩ := alternative h41
  exact (hb n hyp high threeExp seed div simplePrimes e29 d421 h41 e59 e61 d1741 d1861).trans
    (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2
