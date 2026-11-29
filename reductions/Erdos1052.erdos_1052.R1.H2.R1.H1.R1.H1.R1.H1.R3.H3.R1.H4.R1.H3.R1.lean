import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1

-- Credit: @intellicoins1
/-!
For exponent seven and a multiple of four, only the two dyadic valuations
2 and 3 survive the sieve. In these cases remove the fixed 17 or 257 chain.
Truncating at 2^128 leaves a rational gap smaller than 2^-90. Counting
odd prime factors over both the small shifts and the large terminals bounds
the number of non-Mersenne terminals by 132. The two hypotheses are finite
tests on sets of primes up to the stated cutoff.
The stripped 547 balance is from futurum-dev. The Graham path bound, component
gap and Mersenne tail come from drdedge and the earlier reduction authors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 4096 in
theorem strip {a : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (eq : (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p)) :
    (a%8=4 → ∃ F : ℕ, ∃ T : Finset ℕ, 17*F=2^a+1 ∧
      (∀p∈T,p.Prime ∧ 3<p ∧ p∉({17,23,137,547}:Finset ℕ)) ∧
      F*256*(∏p∈T,(p+1))=2^a*27*(∏p∈T,p)) ∧
    (a%16=8 → ∃ F : ℕ, ∃ T : Finset ℕ, 257*F=2^a+1 ∧
      (∀p∈T,p.Prime ∧ 3<p ∧ p∉({11,23,43,137,257,547}:Finset ℕ)) ∧
      F*4096*(∏p∈T,(p+1))=2^a*27*(∏p∈T,p)) := by
  classical
  have get {q : ℕ} (prime : q.Prime) (gt : 3<q)
      (dvd : q ∣ (2^a+1)*256*(∏p∈P,(p+1))) : q∈P := by
    rw [eq] at dvd
    have exclude : ¬q ∣ 2^(a+1)*243 := by
      intro d
      rcases prime.dvd_mul.mp d with d|d
      · have := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow d)
        omega
      · change q ∣ 3^5 at d
        have := Nat.le_of_dvd (by decide : 0<3) (prime.dvd_of_dvd_pow d)
        omega
    obtain ⟨p,hp,d⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp ((prime.dvd_mul.mp dvd).resolve_left exclude)
    exact (Nat.prime_dvd_prime_iff_eq prime (pr p hp).1).mp d ▸ hp
  have src {q : ℕ} (prime : q.Prime) (gt : 3<q) (d : q∣2^a+1) : q∈P :=
    get prime gt ((d.mul_right _).mul_right _)
  have shifted {p q : ℕ} (prime : q.Prime) (gt : 3<q) (pm : p∈P) (d : q∣p+1) : q∈P :=
    get prime gt ((d.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) pm)).mul_left _)
  constructor
  · intro res
    have dv : 17 ∣ 2^a+1 := by simpa only [Nat.add_comm] using
      (dvd_trans (by decide : 17∣1+2^4) (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=4) res))
    have mem := src (by decide : Nat.Prime 17) (by decide) dv
    obtain ⟨F,hF⟩ := dv
    refine ⟨F,P.erase 17,hF.symm,?_,?_⟩
    · intro p hp
      have ⟨prime,gt,ex⟩ := pr p (mem_of_mem_erase hp)
      exact ⟨prime,gt,fun h=>(mem_insert.mp h).elim (ne_of_mem_erase hp) ex⟩
    · rw [←mul_prod_erase P (fun p : ℕ => p+1) mem,←mul_prod_erase P (fun p : ℕ => p) mem,hF,pow_succ] at eq
      nlinarith only [eq]
  · intro res
    have dv : 257∣2^a+1 := by simpa only [Nat.add_comm] using
      (dvd_trans (by decide : 257∣1+2^8) (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=8) res))
    have h257 := src (by decide : Nat.Prime 257) (by decide) dv
    have h43 := shifted (by decide : Nat.Prime 43) (by decide) h257 (by decide)
    have h11 := shifted (by decide : Nat.Prime 11) (by decide) h43 (by decide)
    have sub : ({11,43,257}:Finset ℕ)⊆P := by simp [insert_subset_iff,h11,h43,h257]
    obtain ⟨F,hF⟩ := dv
    refine ⟨F,P \ {11,43,257},hF.symm,?_,?_⟩
    · intro p hp
      obtain ⟨pm,excluded⟩ := mem_sdiff.mp hp
      obtain ⟨prime,gt,ex⟩ := pr p pm
      refine ⟨prime,gt,?_⟩
      simp only [mem_insert,mem_singleton] at ex excluded ⊢
      tauto
    · rw [←prod_sdiff sub (f:=fun p : ℕ => p+1),←prod_sdiff sub (f:=fun p : ℕ => p),hF,pow_succ] at eq
      have l : (∏p∈({11,43,257}:Finset ℕ),(p+1)) = 136224 := by decide
      have r : (∏p∈({11,43,257}:Finset ℕ),p) = 121561 := by decide
      rw [l,r] at eq
      nlinarith only [eq]


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1


theorem odd_dvd (p : ℕ) : ((p+1)/2^((p+1).factorization 2)) ∣ p+1 := Nat.ordCompl_dvd (p+1) 2
theorem positive (p : ℕ) : 0 < ((p+1)/2^((p+1).factorization 2)) := Nat.pos_of_dvd_of_pos (odd_dvd p) (Nat.succ_pos p)
theorem pure (p : ℕ) (h : ((p+1)/2^((p+1).factorization 2))=1) : p+1=2^((p+1).factorization 2) := by
  have mul := Nat.mul_div_cancel' (Nat.ordProj_dvd (p+1) 2)
  change 2^((p+1).factorization 2)*((p+1)/2^((p+1).factorization 2))=p+1 at mul
  simpa [h] using mul.symm

theorem ledger {P U V : Finset ℕ} {a F D : ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (balance : F*D*(∏p∈P,(p+1))=2^a*27*(∏p∈P,p))
    (us : U⊆P) (vs : V⊆P) (closed : ∀p∈U∪V,∀q∈P \ U,¬q∣p+1) :
    (∏p∈U∪V,((p+1)/2^((p+1).factorization 2))) ∣ 27*∏p∈U,p := by
  let v := ∏p∈U∪V,((p+1)/2^((p+1).factorization 2))
  have div : v ∣ ∏p∈P,(p+1) :=
    (prod_dvd_prod_of_dvd (fun p : ℕ=>(p+1)/2^((p+1).factorization 2)) (fun p=>p+1) (fun p _=>odd_dvd p)).trans
      (prod_dvd_prod_of_subset _ _ (fun p=>p+1) (union_subset us vs))
  have d := div.mul_left (F*D)
  rw [balance,←prod_sdiff us (f:=fun p : ℕ=>p)] at d
  have c2 : v.Coprime 2 := Nat.coprime_prod_left_iff.mpr (fun p _ =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p))).symm)
  have ct : v.Coprime (∏q∈P \ U,q) := Nat.coprime_prod_right_iff.mpr (by
    intro q hq
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact ((pr q (mem_sdiff.mp hq).1).1.coprime_iff_not_dvd.mpr
      (fun dd=>closed p hp q hq (dd.trans (odd_dvd p)))).symm)
  have take : v ∣ 2^a*((27*(∏p∈U,p))*(∏q∈P \ U,q)) := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using d
  exact ct.dvd_of_dvd_mul_right ((c2.pow_right _).dvd_of_dvd_mul_left take)

theorem count {U V : Finset ℕ} (dis : Disjoint U V) (pr : ∀p∈U,p.Prime)
    (sm : ∀p∈U,p ≤ 2^128) (np : ∀p∈V,((p+1)/2^((p+1).factorization 2)) ≠ 1)
    (dv : (∏p∈U∪V,((p+1)/2^((p+1).factorization 2))) ∣ 27*∏p∈U,p) : V.card ≤ 132 := by
  classical
  let w (x : ℕ) := x.primeFactorsList.length
  have mul {x y : ℕ} (hx : x≠0) (hy : y≠0) : w (x*y)=w x+w y := by
    simpa only [w,List.length_append] using (Nat.perm_primeFactorsList_mul hx hy).length_eq
  have prodW (S : Finset ℕ) (f : ℕ→ℕ) (h : ∀p∈S,f p≠0) : w (∏p∈S,f p)=∑p∈S,w (f p) := by
    induction S using Finset.induction_on with
    | empty => simp [w]
    | @insert p S hp ih =>
      have nz : ∀q∈S,f q≠0 := fun q hq=>h q (by simp [hq])
      rw [prod_insert hp,sum_insert hp,mul (h p (by simp)) (prod_ne_zero_iff.mpr nz),ih nz]
  have nn : (27*(∏p∈U,p))≠0 := mul_ne_zero (by decide) (prod_ne_zero_iff.mpr fun p hp=>(pr p hp).ne_zero)
  obtain ⟨z,ze⟩ := dv
  have zz := mul (left_ne_zero_of_mul (ze ▸ nn)) (right_ne_zero_of_mul (ze ▸ nn))
  have bounds : w (∏p∈U∪V,((p+1)/2^((p+1).factorization 2))) ≤ w (27*(∏p∈U,p)) := by rw [ze,zz]; omega
  have sum1 : (∑p∈U,w p)=U.card := by
    calc _ = ∑_p∈U,1 := sum_congr rfl fun p hp=>by simp [w,Nat.primeFactorsList_prime (pr p hp)]
         _ = _ := by simp
  rw [prodW _ _ (fun p _=>(positive p).ne'),sum_union dis,mul (by decide)
    (prod_ne_zero_iff.mpr fun p hp=>(pr p hp).ne_zero),prodW _ _ (fun p hp=>(pr p hp).ne_zero),sum1] at bounds
  have wc : w 27=3 := by change ((3^3 : ℕ).primeFactorsList).length=3; rw [Nat.prime_three.primeFactorsList_pow]; simp
  rw [wc] at bounds
  have cost {S : Finset ℕ} (one : ∀p∈S,((p+1)/2^((p+1).factorization 2))≠1) : S.card ≤ ∑p∈S,w (((p+1)/2^((p+1).factorization 2))) := by
    calc S.card = ∑_p∈S,1 := by simp
         _ ≤ _ := sum_le_sum (fun p hp=>by
           have gt : 1<((p+1)/2^((p+1).factorization 2)) := by have := positive p; have := one p hp; omega
           exact List.length_pos_iff.mpr (by
             intro e; have prod := Nat.prod_primeFactorsList (positive p).ne'
             rw [e] at prod; simp at prod; omega))
  let Z := U.filter fun p=>((p+1)/2^((p+1).factorization 2))=1
  let N := U.filter fun p=>((p+1)/2^((p+1).factorization 2))≠1
  have cap : Z.card ≤ 129 := by
    apply card_le_card_of_injOn (s:=Z) (t:=range 129) (fun p=>(p+1).factorization 2)
    · intro p hp
      obtain ⟨pm,one⟩ := mem_filter.mp hp
      have e := pure p one
      have b := sm p pm
      apply mem_range.mpr
      by_contra! no
      have := Nat.pow_le_pow_right (by decide : 0<2) no
      norm_num at b this
      omega
    · intro p hp q hq same
      have pe := pure p (mem_filter.mp hp).2
      have qe := pure q (mem_filter.mp hq).2
      change (p+1).factorization 2=(q+1).factorization 2 at same
      rw [same] at pe
      omega
  have split : Z.card+N.card=U.card := card_filter_add_card_filter_not _
  have ncost := cost (S:=N) (fun p hp=>(mem_filter.mp hp).2)
  have vcost := cost np
  have inc : (∑p∈N,w (((p+1)/2^((p+1).factorization 2)))) ≤ ∑p∈U,w (((p+1)/2^((p+1).factorization 2))) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  omega


open SevenFrontier
theorem component_gap {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith


theorem truncate {P : Finset ℕ} {M D a F : ℕ}
    (mp : M.Prime) (dm : 0<D) (mf : M*F=2^a+1) (large : 100 ≤ a)
    (pr : ∀p∈P,p.Prime ∧ 3<p ∧ p≠M)
    (bal : F*D*(∏p∈P,(p+1))=2^a*27*(∏p∈P,p)) :
    let U := P.filter fun p => p ≤ 2^128
    (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*∏p∈U,p ∧
    (D*(∏p∈U,(p+1)) : ℕ) < 27*M*(∏p∈U,p) ∧
    (1:ℚ)-1/2^90 ≤ (D*(∏p∈U,(p+1)) : ℕ)/(27*M*(∏p∈U,p) : ℕ) := by
  classical
  let U := P.filter fun p=>p ≤ 2^128
  let T := P \ U
  have us : U⊆P := filter_subset _ _
  have ts : T⊆P := sdiff_subset
  have um (p) (hp:p∈U) : p ≤ 2^128 := (mem_filter.mp hp).2
  have tm (p) (hp:p∈T) : 2^128 < p := by
    obtain ⟨pm,nm⟩ := mem_sdiff.mp hp
    by_contra! bad
    exact nm (mem_filter.mpr ⟨pm,bad⟩)
  have no (p) (hp:p∈U) (q) (hq:q∈T) : ¬q∣p+1 := by
    intro dvd
    have div := Nat.le_of_dvd (Nat.succ_pos p) dvd
    have pm := um p hp
    have qm := tm q hq
    have eq : q=p+1 := by omega
    have po := Nat.odd_iff.mp ((pr p (us hp)).1.odd_of_ne_two (by have := (pr p (us hp)).2.1; omega))
    have qo := Nat.odd_iff.mp ((pr q (ts hq)).1.odd_of_ne_two (by have := (pr q (ts hq)).2.1; omega))
    omega
  have prime (p) (hp:p∈P) := And.intro (pr p hp).1 (pr p hp).2.1
  have ledger0 := ledger (V:=∅) prime bal us (empty_subset _) (fun p hp q hq=>no p (by simpa using hp) q hq)
  refine ⟨by simpa [U] using ledger0,?_,?_⟩
  all_goals
    let X := insert M U
    let d := D*∏p∈U,(p+1)
    let K := 27*M*∏p∈U,p
    have ppos : 0 < ∏p∈P,p := prod_pos (fun p hp=>(pr p hp).1.pos)
    have tn : 0 < ∏p∈T,p := prod_pos (fun p hp=>(pr p (ts hp)).1.pos)
    have un : 0 < ∏p∈U,p := prod_pos (fun p hp=>(pr p (us hp)).1.pos)
    have dp : 0 < d := Nat.mul_pos dm (prod_pos (fun p _=>Nat.succ_pos p))
    have kp : 0 < K := Nat.mul_pos (Nat.mul_pos (by decide) mp.pos) un
    have xx : M∉U := fun h=>(pr M (us h)).2.2 rfl
    have ux : 3^3*(∏p∈X,p)=K := by dsimp [K,X]; rw [prod_insert xx]; ring
    have base : (2^a+1)*d*(∏p∈T,(p+1))=2^a*K*(∏p∈T,p) := by
      have eq := bal
      rw [←prod_sdiff us (f:=fun p : ℕ=>p+1),←prod_sdiff us (f:=fun p : ℕ=>p)] at eq
      rw [←mf]; dsimp [K,d,T]
      linear_combination M*eq
    have factors : (∏p∈T,p) ≤ ∏p∈T,(p+1) := prod_le_prod' fun p _=>Nat.le_succ p
    have less : d < K := by
      have v : (2^a+1)*d ≤ 2^a*K :=
        Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ factors).trans_eq base) tn
      by_contra! fail
      have v' := Nat.mul_le_mul_left (2^a) fail
      nlinarith only [v,v',dp]
  · exact less
  · have xp (p) (h:p∈X) : p.Prime := by
      rcases mem_insert.mp h with eq|h
      · exact eq ▸ mp
      · exact (pr p (us h)).1
    have apart (q) (hq:q∈T) : q∉X := by
      intro h
      exact (mem_insert.mp h).elim (pr q (ts hq)).2.2 (mem_sdiff.mp hq).2
    have close : ((2^a+1:ℕ):ℚ) ≤ (1+2/(2:ℚ)^100)*2^a := by
      have p : (2:ℚ)^100 ≤ 2^a := pow_le_pow_right₀ (by norm_num) large
      push_cast; norm_num at p ⊢; linarith
    rw [←ux] at base
    have den : (d:ℚ)/(3^3*(∏p∈X,p):ℕ) ≤ 1 := by rw [ux]; exact (div_le_one (by exact_mod_cast kp)).mpr (by exact_mod_cast less.le)
    obtain ⟨L,ls,term,gap⟩ := component_gap (fun p hp=>prime p (ts hp)) xp apart base close den
    let A := L.filter fun p=>((p+1)/2^((p+1).factorization 2))=1
    let V := L.filter fun p=>((p+1)/2^((p+1).factorization 2))≠1
    have vs : V⊆P := fun p hp=>ts (ls (mem_filter.mp hp).1)
    have dis : Disjoint U V := disjoint_left.mpr (fun p hp hv=>(mem_sdiff.mp (ls (mem_filter.mp hv).1)).2 hp)
    have dv := ledger prime bal us vs (fun p hp q hq=>(mem_union.mp hp).elim
      (fun h=>no p h q hq) (fun h=>term p (mem_filter.mp h).1 q hq))
    have card := count dis (fun p hp=>(pr p (us hp)).1) um (fun p hp=>(mem_filter.mp hp).2) dv
    have dyadic : (∑q∈A,2/((q:ℚ)-1)) ≤ 8/(3*((2:ℚ)^128-2)) := by
      apply SevenFrontier.mersenne_excess_sum (by decide)
      intro p hp
      obtain ⟨pl,one⟩ := mem_filter.mp hp
      have e := pure p one
      let k := (p+1).factorization 2
      have wide := tm p (ls pl)
      have low : 128 ≤ k := by
        by_contra! bad
        have b := Nat.pow_le_pow_right (by decide : 0<2) (show k≤128 by omega)
        change p+1=2^k at e
        omega
      have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k) (by omega)
        (by convert (pr p (ts (ls pl))).1 using 1; change 2^k-1=p; change p+1=2^k at e; omega)).2
      exact ⟨k,low,pk.mod_two_eq_one_iff_ne_two.mpr (by omega),e⟩
    have rest : (∑q∈V,2/((q:ℚ)-1)) ≤ (132:ℚ)*2/((2:ℚ)^128-1) := by
      calc _ ≤ ∑_q∈V,(2:ℚ)/(2^128-1) := sum_le_sum fun q hq=> by
                have g : (2:ℚ)^128 < q := by exact_mod_cast tm q (ls (mem_filter.mp hq).1)
                exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
           _ = (V.card:ℚ)*(2/(2^128-1)) := by simp
           _ ≤ 132*(2/(2^128-1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by norm_num)
           _ = _ := by ring
    have split : (∑q∈A,2/((q:ℚ)-1))+(∑q∈V,2/((q:ℚ)-1))=∑q∈L,2/((q:ℚ)-1) :=
      sum_filter_add_sum_filter_not _ _ _
    rw [ux,←split] at gap
    change (1:ℚ)-1/2^90 ≤ (d:ℚ)/(K:ℚ)
    norm_num at dyadic rest gap ⊢
    linarith



-- A completely finite separation test for the seed 17.
def H1 : Prop := ∀ U : Finset ℕ,
    U ⊆ range (2^128+1) →
    (∀p∈U,p.Prime ∧ 3<p ∧ p∉({17,23,137,547}:Finset ℕ)) →
    (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p) →
    256*(∏p∈U,(p+1)) < 27*17*(∏p∈U,p) →
    ((256*(∏p∈U,(p+1)):ℕ):ℚ)/(27*17*(∏p∈U,p):ℕ) < 1-1/(2:ℚ)^90

-- A completely finite separation test for the seed 257.
def H2 : Prop := ∀ U : Finset ℕ,
    U ⊆ range (2^128+1) →
    (∀p∈U,p.Prime ∧ 3<p ∧ p∉({11,23,43,137,257,547}:Finset ℕ)) →
    (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p) →
    4096*(∏p∈U,(p+1)) < 27*257*(∏p∈U,p) →
    ((4096*(∏p∈U,(p+1)):ℕ):ℚ)/(27*257*(∏p∈U,p):ℕ) < 1-1/(2:ℚ)^90

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1.H3 := by
  intro h1 h2
  refine ⟨100,?_⟩
  intro n perf rep seven sieve extra four
  by_contra! huge
  let a := padicValNat 2 n
  have large : 100 ≤ a := by dsimp [a]; omega
  obtain ⟨P,pr,eq⟩ := SevenComponents.stripped perf rep seven
  have states := strip pr eq
  have e16 := sieve 16 (by decide)
  have e32 := sieve 32 (by decide)
  have e64 := sieve 64 (by decide)
  have h128 := extra.1
  have cases : a%8=4 ∨ a%16=8 := by dsimp [a]; omega
  rcases cases with res|res
  · obtain ⟨F,T,mf,pt,bal⟩ := states.1 res
    let U := T.filter fun p=>p ≤ 2^128
    have there (p) (hp:p∈U) : p∈T := (mem_filter.mp hp).1
    have trunc := truncate (M:=17) (D:=256) (by decide) (by decide) mf large
      (fun p hp=>⟨(pt p hp).1,(pt p hp).2.1,fun e=>(pt p hp).2.2 (by simp [e])⟩) bal
    have bounded : U ⊆ range (2^128+1) := fun p hp=>mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    exact (not_lt_of_ge trunc.2.2) (h1 U bounded (fun p hp=>pt p (there p hp)) trunc.1 trunc.2.1)
  · obtain ⟨F,T,mf,pt,bal⟩ := states.2 res
    let U := T.filter fun p=>p ≤ 2^128
    have there (p) (hp:p∈U) : p∈T := (mem_filter.mp hp).1
    have trunc := truncate (M:=257) (D:=4096) (by decide) (by decide) mf large
      (fun p hp=>⟨(pt p hp).1,(pt p hp).2.1,fun e=>(pt p hp).2.2 (by simp [e])⟩) bal
    have bounded : U ⊆ range (2^128+1) := fun p hp=>mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    exact (not_lt_of_ge trunc.2.2) (h2 U bounded (fun p hp=>pt p (there p hp)) trunc.1 trunc.2.1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1
