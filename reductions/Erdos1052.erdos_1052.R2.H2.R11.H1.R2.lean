import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11

/-! Binary exponents at the exact odd powerful core 3¹³. The group decomposition is due to @ubuwaits. The R11 parent supplies the prime-or-square conclusion. The residue-specific path estimates at the mixed core 3⁷·139² apply to the same neutral group here. The constants 95/96 and 383/384 and the underlying path argument are due to @ubuwaits, section 13 of Erdős1052-large-prime-branches.txt (commit 3956165ebdbbe5920bf147a1d571025cce305579, lines 657–789). The published argument treats 16 ∣ t. Its congruences also hold at the two residues 28 and 52 modulo 60 with 4 ∣ t. Here Lean checks these specializations and their application to this exact core. -/

open Core1594323Support

namespace HeightTwoNeutralCost

/- The root-product telescope, the dyadic separation estimate and its loss
form are imported mathematically from the accepted R10 EvenNeutral proof.
The preceding original private lemmas are reproduced so that this fragment
can be appended to the official parent import. -/
private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring

/-- Assign each summand to one member of a finite budget. The assignment
may depend on the member whose cost is being bounded. -/
theorem charge_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (D : Finset β) (cost : α → ℚ) (budget : β → ℚ)
    (uses : α → β → Prop) (nonneg : ∀p∈D,0≤budget p)
    (unique : ∀i∈I,∀j∈I,∀p∈D,uses i p → uses j p → i=j)
    (charge : ∀i∈I,∃p∈D,uses i p ∧ cost i≤budget p) :
    ∑i∈I,cost i ≤ ∑p∈D,budget p := by
  classical
  induction I using Finset.induction_on generalizing D with
  | empty => simpa using Finset.sum_nonneg nonneg
  | @insert i I mem ih =>
    obtain ⟨p,hp,hi,hc⟩ := charge i (Finset.mem_insert_self _ _)
    have others (j : α) (hj : j∈I) : ∃q∈D.erase p,uses j q ∧ cost j≤budget q := by
      obtain ⟨q,hq,hj',hb⟩ := charge j (Finset.mem_insert_of_mem hj)
      have hn : q≠p := by
        rintro rfl
        have eq := unique i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) q hq hi hj'
        exact mem (eq.symm ▸ hj)
      exact ⟨q,Finset.mem_erase.mpr ⟨hn,hq⟩,hj',hb⟩
    have rest := ih (D.erase p) (fun q h => nonneg q (Finset.mem_of_mem_erase h))
      (fun j hj k hk q hq => unique j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
        q (Finset.mem_of_mem_erase hq)) others
    rw [Finset.sum_insert mem,←Finset.add_sum_erase D budget hp]
    exact add_le_add hc rest

/-- Splitting a prefix need only account for its reciprocal losses and the
remaining roots. Prefix and donor weights carry their own finite witnesses. -/
theorem total_loss {T P : Finset ℕ} (pref donors : Finset (ℕ×ℚ)) {y : ℕ}
    (hp : ∀p∈T,p.Prime ∧ p≠2) (sub : P⊆T)
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (hpre : ∀p∈P,∃v∈pref,v.1=p ∧ 1/((p:ℚ)+1)≤v.2)
    (hprepos : ∀v∈pref,0≤v.2) (hpos : ∀v∈donors,0≤v.2)
    (hdon : ∀v∈donors,v.1∈T) (hy : 0<y)
    (shape : ∀q∈T\P,(∀r∈T\P,¬r∣q+1) →
      (y≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k) ∨
      ∃v∈donors,v.1∣q+1 ∧ 2/((q:ℚ)+1)≤v.2) :
    1 - 1/(∏q∈T,(1+1/(q:ℚ))) ≤ (∑v∈pref,v.2)+(∑v∈donors,v.2)+8/(3*(y:ℚ)) := by
  classical
  let R := T\P
  let L := R.filter fun q => ∀r∈R,¬r∣q+1
  let pure (q : ℕ) := y≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k
  have actual {p : ℕ} (m : p∈R) : p∈T := (Finset.mem_sdiff.mp m).1
  have sparse := pure_tail (L.filter pure) y hy
    (fun _ m => (Finset.mem_filter.mp m).2.1) (fun _ m => (Finset.mem_filter.mp m).2.2)
  have mixed : ∑q∈L.filter (fun q => ¬pure q),2/((q:ℚ)+1) ≤ ∑v∈donors,v.2 := by
    apply charge_sum _ _ _ _ (fun q v => v.1∣q+1) hpos
    · intro i hi j hj v hv
      exact uniq v.1 (hdon v hv) i (actual (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
        j (actual (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
    · intro i hi
      obtain ⟨m,hnot⟩ := Finset.mem_filter.mp hi
      obtain ⟨mi,hr⟩ := Finset.mem_filter.mp m
      exact (shape i mi hr).resolve_left hnot
  have rootloss : ∑q∈L,2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) + ∑v∈donors,v.2 := by
    rw [←Finset.sum_filter_add_sum_filter_not L pure]
    exact add_le_add sparse mixed
  have rem := reciprocal_bound R (fun p h => hp p (actual h))
    (fun r hr p hs q hq => uniq r (actual hr) p (actual hs) q (actual hq))
  change 1-(∑q∈L,2/((q:ℚ)+1)) ≤ 1/(∏q∈R,(1+1/(q:ℚ))) at rem
  have pc : ∑p∈P,1/((p:ℚ)+1) ≤ ∑v∈pref,v.2 := by
    apply charge_sum _ _ _ _ (fun p v => v.1=p) hprepos _ hpre
    intro i _ j _ v _ h1 h2
    exact h1.symm.trans h2
  have invpre := loss_product P (fun p => 1/((p:ℚ)+1)) (fun _ _ => by positivity)
    (fun q _ => (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg q)))
  have ie (p : ℕ) (h : p∈T) : (1-1/((p:ℚ)+1))=(1+1/(p:ℚ))⁻¹ := by
    have lo : 0<(p:ℚ) := by exact_mod_cast (hp p h).1.pos
    field_simp [show (p:ℚ)≠0 by positivity,show (p:ℚ)+1≠0 by positivity]
    <;> ring
  have ip : (∏q∈P,(1-1/((q:ℚ)+1))) = 1/(∏q∈P,(1+1/(q:ℚ))) := by
    rw [one_div,←Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun q m => ie q (sub m))
  rw [ip] at invpre
  have low (U : Finset ℕ) : 1 ≤ ∏q∈U,(1+1/(q:ℚ)) :=
    Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have de : (∏q∈P,(1+1/(q:ℚ)))*(∏q∈R,(1+1/(q:ℚ))) = ∏q∈T,(1+1/(q:ℚ)) := by
    rw [mul_comm]
    exact Finset.prod_sdiff sub
  have a0 := low P
  have b0 := low R
  have ia := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) a0
  have ib := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) b0
  rw [div_one] at ia ib
  rw [←de,←one_div_mul_one_div]
  nlinarith [mul_nonneg (sub_nonneg.mpr ia) (sub_nonneg.mpr ib)]

private theorem neutral_capacity {T : Finset ℕ} {K : ℕ}
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) :
    (∏q∈T,ordCompl[2](q+1)) ∣ 1*∏q∈T,q :=
  ⟨K,by simpa only [one_mul,mul_comm] using cap.symm⟩

theorem neutral_unique {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) :
    ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q :=
  Sparse139.unique_consumers (fun r h => ⟨(hp r h).1,(hp r h).2,(hp r h).1.not_dvd_one⟩)
    (neutral_capacity cap)

theorem neutral_pure {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) (q : ℕ) (hq : q∈T)
    (hroot : ∀r∈T,¬r∣q+1) : ∃k:ℕ,k.Prime ∧ q+1=2^k := by
  obtain ⟨_,dvd,eq⟩ := Core19181Capacity.root_form (neutral_capacity cap) hp hq hroot
  have one := Nat.eq_one_of_dvd_one dvd
  rw [one,mul_one] at eq
  have mq : mersenne ((q+1).factorization 2)=q := by unfold mersenne; omega
  exact ⟨_,Nat.Prime.of_mersenne (by rw [mq]; exact (hp q hq).1),eq⟩

theorem shift_member {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) {q p : ℕ} (hq : q∈T)
    (pp : p.Prime) (p2 : p≠2) (h : p∣q+1) : p∈T := by
  have dn : ¬2∣p := fun hd => p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd).symm
  have od := Nat.dvd_ordCompl_of_dvd_not_dvd h dn
  have all := dvd_mul_of_dvd_right (od.trans (Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) hq)) K
  rw [cap] at all
  obtain ⟨r,hr,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp all
  rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr).1).mp hd]

theorem root_alternative {T P : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) (q : ℕ) (hq : q∈T\P)
    (hroot : ∀r∈T\P,¬r∣q+1) : (∃k:ℕ,k.Prime ∧ q+1=2^k) ∨ ∃p∈P,p∣q+1 := by
  classical
  by_cases bare : ∀r∈T,¬r∣q+1
  · exact Or.inl (neutral_pure hp cap q (Finset.mem_sdiff.mp hq).1 bare)
  · push_neg at bare
    obtain ⟨p,pt,pd⟩ := bare
    exact Or.inr ⟨p,by by_contra h; exact hroot p (Finset.mem_sdiff.mpr ⟨pt,h⟩) pd,pd⟩

/-- Loss forced by the near-unit neutral quotient, uniformly in its exponent. -/
theorem loss_floor {m x : ℕ} {G : ℚ} (hx : 2 ≤ x) (hm : 3 ≤ m)
    (gain : G=(1+1/(x:ℚ))/(1+1/(x:ℚ)^m)) : ((x:ℚ)-1)/(x:ℚ)^2 ≤ 1-1/G := by
  have xx : (1:ℚ)≤x := by exact_mod_cast (by omega : 1 ≤ x)
  have xp : 0<(x:ℚ) := by linarith
  have ppos : 0<(x:ℚ)^m := by positivity
  have p3 : (x:ℚ)^3 ≤ (x:ℚ)^m := pow_le_pow_right₀ xx hm
  rw [gain,one_div_div]
  field_simp [show (x:ℚ)≠0 by positivity,show (x:ℚ)^m≠0 by positivity,
    show 1+1/(x:ℚ)≠0 by positivity,show 1+1/(x:ℚ)^m≠0 by positivity]
  <;> nlinarith [mul_nonneg (sub_nonneg.mpr p3) xp.le]

end HeightTwoNeutralCost



namespace HeightTwoNeutral28
open HeightTwoNeutralCost

/- The elementary finite-product inequality is also used in the accepted
R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1 source. -/
private theorem one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    nlinarith

private theorem residue {t p : ℕ} (h : t%60=28) (cyc : (2:ℕ)^60 ≡ 1 [MOD p]) :
    2^t%p=2^28%p := by
  have e : t=60*(t/60)+28 := by omega
  rw [e,pow_add,pow_mul]
  simpa only [Nat.ModEq,one_pow,one_mul] using (cyc.pow (t/60)).mul_right (2^28)

private theorem donor_floor {T : Finset ℕ} {K x q u m : ℕ}
    (hp : ∀q∈T,q.Prime ∧ q≠2) (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (xlarge : 768 ≤ x) (floor : ∀q∈T,x<q) (mq : q∈T) (mu : u∈T) (hd : u∣q+1) (hm : m≤32)
    (bad : ∀n∈({2,4,8,16}:Finset ℕ),n < m → q+1≠n*u) : m*u≤q+1 := by
  obtain ⟨n,h⟩ := hd
  rw [mul_comm] at h
  by_contra! small
  have nless : n < m := by
    by_contra! v
    exact (not_le_of_gt small) (h ▸ Nat.mul_le_mul_right u v)
  have npos : n≠0 := by rintro rfl; simp at h
  have nd : n∣q+1 := ⟨u,h⟩
  have evq : 2∣q+1 := by have := Nat.odd_iff.mp ((hp q mq).1.odd_of_ne_two (hp q mq).2); omega
  rw [h] at evq
  have ev := (Nat.prime_two.dvd_mul.mp evq).resolve_right ((hp u mu).1.odd_of_ne_two (hp u mu).2).not_two_dvd_nat
  have no (d : ℕ) (pd : d.Prime) (dn : d≠2) (sm : d≤32) : ¬d∣n := by
    intro div
    have mem := shift_member hp cap mq pd dn (div.trans nd)
    have := floor d mem
    omega
  have n3 := no 3 (by decide) (by decide) (by decide)
  have n5 := no 5 (by decide) (by decide) (by decide)
  have n7 := no 7 (by decide) (by decide) (by decide)
  have n11 := no 11 (by decide) (by decide) (by decide)
  have n13 := no 13 (by decide) (by decide) (by decide)
  have tab : ∀z:Fin 32, z.val≠0 → 2∣z.val → ¬3∣z.val → ¬5∣z.val → ¬7∣z.val → ¬11∣z.val → ¬13∣z.val →
      z.val=2 ∨ z.val=4 ∨ z.val=8 ∨ z.val=16 := by decide +kernel
  have choices := tab ⟨n,by omega⟩ npos ev n3 n5 n7 n11 n13
  apply bad n _ nless h
  simpa only [Finset.mem_insert,Finset.mem_singleton] using choices

private theorem normalized {x q k : ℕ} (w : ℕ) (hx : 2 ≤ x) (hk : 0<k)
    (bound : k*(x-1)≤q+1) : (w:ℚ)/((q:ℚ)+1) ≤ ((w:ℚ)/k)/((x:ℚ)-1) := by
  have hi : (k:ℚ)*((x:ℚ)-1)≤q+1 := by
    have z : (k:ℚ)*((x-1:ℕ):ℚ)≤q+1 := by exact_mod_cast bound
    rwa [Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one] at z
  have x1 : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
  have kp : (0:ℚ)<k := by exact_mod_cast hk
  rw [div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hi

private theorem compare_loss {G x : ℚ} (hx : 768 ≤ x)
    (h : 1-1/G ≤ (383/384)/(x-1)) (lo : (x-1)/x^2≤1-1/G) : False := by
  have xs : 0<x-1 := by linarith
  have xx : 0<x^2 := by positivity
  have ineq := (div_le_div_iff₀ xx xs).mp (lo.trans h)
  nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x-768 by linarith)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
/-- The neutral unitary group cannot have t congruent to 28 modulo 60. -/
theorem excluded {t x m K : ℕ} {T : Finset ℕ} (ht : t%60=28) (hx : x=2^t)
    (xlarge : 768 ≤ x) (hm : 3 ≤ m) (hp : ∀q∈T,q.Prime ∧ q≠2) (floor : ∀q∈T,x<q)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (∏q∈T,(1+1/(q:ℚ)))=((1+1/(x:ℚ))/(1+1/(x:ℚ)^m))) : False := by
  classical
  let A := 2*x-1
  let B := 4*x-3
  let C := 8*x-7
  let D := 8*x-1
  let E := 16*x-3
  let F := 32*x-25
  let den : ℚ := (x:ℚ)-1
  have hden : 0<den := by dsimp [den]; exact sub_pos.mpr (by exact_mod_cast (by omega : 1<x))
  have xp : (0:ℚ)<x := by exact_mod_cast (by omega : 0<x)
  have eA : A+1=2*x := by dsimp [A]; omega
  have eB : B+1=2*A := by dsimp [A,B]; omega
  have eC : C+1=2*B := by dsimp [B,C]; omega
  have eD : D+1=8*x := by dsimp [D]; omega
  have eE : E+1=2*D := by dsimp [E,D]; omega
  have eF : F+1=8*B := by dsimp [F,B]; omega
  have x3 : x%3=1 := hx ▸ (residue (p:=3) ht (by decide)).trans (by decide)
  have x5 : x%5=1 := hx ▸ (residue (p:=5) ht (by decide)).trans (by decide)
  have x7 : x%7=2 := hx ▸ (residue (p:=7) ht (by decide)).trans (by decide)
  have x11 : x%11=3 := hx ▸ (residue (p:=11) ht (by decide)).trans (by decide)
  have once := neutral_unique hp cap
  have low := loss_floor (by omega : 2 ≤ x) hm gain
  have wrong {q p : ℕ} (mq : q∈T) (pp : p.Prime) (pl : p≤13) (hd : p∣q) : False := by
    have := (Nat.prime_dvd_prime_iff_eq pp (hp q mq).1).mp hd
    have := floor q mq
    omega
  have pure_shape {q k : ℕ} (mq : q∈T) (pk : k.Prime) (eq : q+1=2^k)
      (noA : q≠A) : 8*x≤q+1 ∧ Odd k := by
    have tk : t<k := by
      by_contra! sm
      have lc := Nat.pow_le_pow_right (by decide : 0<2) sm
      have := floor q mq
      omega
    have big : 2<k := by omega
    have od := pk.odd_of_ne_two (by omega)
    have off : k≠t+1 := by
      rintro rfl
      rw [pow_succ,←hx] at eq
      omega
    have z := Nat.odd_iff.mp od
    have k3 : t+3 ≤ k := by omega
    have le := Nat.pow_le_pow_right (by decide : 0<2) k3
    rw [pow_add,←hx] at le
    exact ⟨by omega,od⟩
  have pure_far {q k : ℕ} (mq : q∈T) (pk : k.Prime) (eq : q+1=2^k)
      (noA : q≠A) (noD : q≠D) : 512*x≤q+1 ∧ Odd k := by
    obtain ⟨_,ho⟩ := pure_shape mq pk eq noA
    have tk : t<k := by
      by_contra! sm
      have lc := Nat.pow_le_pow_right (by decide : 0<2) sm
      have := floor q mq
      omega
    have not1 : k≠t+1 := by rintro rfl; rw [pow_succ,←hx] at eq; omega
    have not3 : k≠t+3 := by rintro rfl; rw [pow_add,←hx] at eq; omega
    have not5 : k≠t+5 := by
      rintro rfl
      have div : 3∣t+5 := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pk).mp div
      omega
    have not7 : k≠t+7 := by
      rintro rfl
      have div : 5∣t+7 := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pk).mp div
      omega
    have z := Nat.odd_iff.mp ho
    have k9 : t+9 ≤ k := by omega
    have le := Nat.pow_le_pow_right (by decide : 0<2) k9
    rw [pow_add,←hx] at le
    exact ⟨by omega,ho⟩
  have approxA : 2*(x-1) ≤ A := by
    dsimp [A]
    rw [Nat.mul_sub_left_distrib]
    omega
  have approxB : 4*(x-1) ≤ B := by
    dsimp [B]
    rw [Nat.mul_sub_left_distrib]
    omega
  have approxC : 8*(x-1) ≤ C := by
    dsimp [C]
    rw [Nat.mul_sub_left_distrib]
    omega
  have approxD : 8*(x-1) ≤ D := by
    dsimp [D]
    rw [Nat.mul_sub_left_distrib]
    omega
  have approxE : 16*(x-1) ≤ E := by
    dsimp [E]
    rw [Nat.mul_sub_left_distrib]
    omega
  have approxF : 32*(x-1) ≤ F := by
    dsimp [F]
    rw [Nat.mul_sub_left_distrib]
    omega
  have neAB : A≠B := by omega
  have neAC : A≠C := by omega
  have neAD : A≠D := by omega
  have neAE : A≠E := by omega
  have neAF : A≠F := by omega
  have neBC : B≠C := by omega
  have neBD : B≠D := by omega
  have neBE : B≠E := by omega
  have neBF : B≠F := by omega
  have neCD : C≠D := by omega
  have neCE : C≠E := by omega
  have neCF : C≠F := by omega
  have neDE : D≠E := by omega
  have neDF : D≠F := by omega
  have neEF : E≠F := by omega
  have row0 (nA : A∉T) : False := by
    let P : Finset ℕ := (∅ : Finset ℕ)
    let W : Finset (ℕ×ℚ) := (∅ : Finset (ℕ×ℚ))
    let V : Finset (ℕ×ℚ) := (∅ : Finset (ℕ×ℚ))
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp at h
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp at h
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp at mv
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp at mv
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp at mv
    have cost := total_loss (T:=T) (P:=P) (y:=8*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact nA qt
        obtain ⟨bound,oddK⟩ := pure_shape qt pk eq badA
        exact ⟨bound,k,oddK,eq⟩
      · simp [P] at mp)
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((8*x:ℕ):ℚ)) ≤ (8/(3*8):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*8):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert]
        all_goals field_simp [hden.ne'] <;> linarith
  have row1 (hA : A∈T) (nB : B∉T) : False := by
    let P : Finset ℕ := {A}
    let W : Finset (ℕ×ℚ) := {(A,(1/2:ℚ)/den)}
    let V : Finset (ℕ×ℚ) := {(A,(2/16:ℚ)/den)}
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl
      exact hA
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl
      exact ⟨(A,(1/2:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=A) 1 (by omega) (by decide : 0<2) (Nat.le_succ_of_le approxA)⟩
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      all_goals dsimp only <;> positivity
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      all_goals dsimp only <;> positivity
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      exact hA
    have cost := total_loss (T:=T) (P:=P) (y:=8*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact qout (by simp [P])
        obtain ⟨bound,oddK⟩ := pure_shape qt pk eq badA
        exact ⟨bound,k,oddK,eq⟩
      · right
        dsimp only [P] at mp
        simp only [Finset.mem_insert,Finset.mem_singleton] at mp
        rcases mp with rfl
        refine ⟨(A,(2/16:ℚ)/den),by simp [V],pd,?_⟩
        have bound : 8*A≤q+1 := donor_floor hp cap xlarge floor qt hA pd (by decide) (by
          intro z hz small
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · intro eq; have same : q=B := by omega
            exact nB (same ▸ qt)
          · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
          · omega
          · omega)
        exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<16) (by
          calc 16*(x-1) = 8*(2*(x-1)) := by ring
               _ ≤ 8*A := Nat.mul_le_mul_left 8 approxA
               _ ≤ q+1 := bound))
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((8*x:ℕ):ℚ)) ≤ (8/(3*8):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*8):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert]
        all_goals field_simp [hden.ne'] <;> linarith
  have row2 (hA : A∈T) (hB : B∈T) (nC : C∉T) (nD : D∉T) : False := by
    let P : Finset ℕ := {A,B}
    let W : Finset (ℕ×ℚ) := {(A,(1/2:ℚ)/den),(B,(1/4:ℚ)/den)}
    let V : Finset (ℕ×ℚ) := {(B,(2/32:ℚ)/den)}
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hA
      · exact hB
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨(A,(1/2:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=A) 1 (by omega) (by decide : 0<2) (Nat.le_succ_of_le approxA)⟩
      · exact ⟨(B,(1/4:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=B) 1 (by omega) (by decide : 0<4) (Nat.le_succ_of_le approxB)⟩
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      all_goals dsimp only <;> positivity
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      all_goals dsimp only <;> positivity
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      exact hB
    have cost := total_loss (T:=T) (P:=P) (y:=512*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact qout (by simp [P])
        have badD : q≠D := by rintro rfl; exact nD qt
        obtain ⟨bound,oddK⟩ := pure_far qt pk eq badA badD
        exact ⟨bound,k,oddK,eq⟩
      · right
        dsimp only [P] at mp
        simp only [Finset.mem_insert,Finset.mem_singleton] at mp
        rcases mp with rfl | rfl
        · have eq : q=B := once A hA q qt B hB pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : B∈P)))
        · refine ⟨(B,(2/32:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*B≤q+1 := donor_floor hp cap xlarge floor qt hB pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; have same : q=C := by omega
              exact nC (same ▸ qt)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<32) (by
            calc 32*(x-1) = 8*(4*(x-1)) := by ring
                 _ ≤ 8*B := Nat.mul_le_mul_left 8 approxB
                 _ ≤ q+1 := bound))
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((512*x:ℕ):ℚ)) ≤ (8/(3*512):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*512):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert,neAB,Ne.symm neAB]
        all_goals field_simp [hden.ne'] <;> linarith
  have row3 (hA : A∈T) (hB : B∈T) (hC : C∈T) (nD : D∉T) : False := by
    let P : Finset ℕ := {A,B,C}
    let W : Finset (ℕ×ℚ) := {(A,(1/2:ℚ)/den),(B,(1/4:ℚ)/den),(C,(1/8:ℚ)/den)}
    let V : Finset (ℕ×ℚ) := {(C,(2/64:ℚ)/den)}
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨(A,(1/2:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=A) 1 (by omega) (by decide : 0<2) (Nat.le_succ_of_le approxA)⟩
      · exact ⟨(B,(1/4:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=B) 1 (by omega) (by decide : 0<4) (Nat.le_succ_of_le approxB)⟩
      · exact ⟨(C,(1/8:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=C) 1 (by omega) (by decide : 0<8) (Nat.le_succ_of_le approxC)⟩
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl | rfl
      all_goals dsimp only <;> positivity
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      all_goals dsimp only <;> positivity
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl
      exact hC
    have cost := total_loss (T:=T) (P:=P) (y:=512*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact qout (by simp [P])
        have badD : q≠D := by rintro rfl; exact nD qt
        obtain ⟨bound,oddK⟩ := pure_far qt pk eq badA badD
        exact ⟨bound,k,oddK,eq⟩
      · right
        dsimp only [P] at mp
        simp only [Finset.mem_insert,Finset.mem_singleton] at mp
        rcases mp with rfl | rfl | rfl
        · have eq : q=B := once A hA q qt B hB pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : B∈P)))
        · have eq : q=C := once B hB q qt C hC pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : C∈P)))
        · refine ⟨(C,(2/64:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*C≤q+1 := donor_floor hp cap xlarge floor qt hC pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; exact wrong qt (p:=11) (by decide) (by decide) (by omega)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<64) (by
            calc 64*(x-1) = 8*(8*(x-1)) := by ring
                 _ ≤ 8*C := Nat.mul_le_mul_left 8 approxC
                 _ ≤ q+1 := bound))
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((512*x:ℕ):ℚ)) ≤ (8/(3*512):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*512):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert,neAB,Ne.symm neAB,neAC,Ne.symm neAC,neBC,Ne.symm neBC]
        all_goals field_simp [hden.ne'] <;> linarith
  have row4 (hA : A∈T) (hB : B∈T) (hD : D∈T) (nC : C∉T) (nE : E∉T) : False := by
    let P : Finset ℕ := {A,B,D}
    let W : Finset (ℕ×ℚ) := {(A,(1/2:ℚ)/den),(B,(1/4:ℚ)/den),(D,(1/8:ℚ)/den)}
    let V : Finset (ℕ×ℚ) := {(B,(2/32:ℚ)/den),(D,(2/64:ℚ)/den)}
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hD
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨(A,(1/2:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=A) 1 (by omega) (by decide : 0<2) (Nat.le_succ_of_le approxA)⟩
      · exact ⟨(B,(1/4:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=B) 1 (by omega) (by decide : 0<4) (Nat.le_succ_of_le approxB)⟩
      · exact ⟨(D,(1/8:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=D) 1 (by omega) (by decide : 0<8) (Nat.le_succ_of_le approxD)⟩
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl | rfl
      all_goals dsimp only <;> positivity
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      all_goals dsimp only <;> positivity
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      · exact hB
      · exact hD
    have cost := total_loss (T:=T) (P:=P) (y:=512*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact qout (by simp [P])
        have badD : q≠D := by rintro rfl; exact qout (by simp [P])
        obtain ⟨bound,oddK⟩ := pure_far qt pk eq badA badD
        exact ⟨bound,k,oddK,eq⟩
      · right
        dsimp only [P] at mp
        simp only [Finset.mem_insert,Finset.mem_singleton] at mp
        rcases mp with rfl | rfl | rfl
        · have eq : q=B := once A hA q qt B hB pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : B∈P)))
        · refine ⟨(B,(2/32:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*B≤q+1 := donor_floor hp cap xlarge floor qt hB pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; have same : q=C := by omega
              exact nC (same ▸ qt)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<32) (by
            calc 32*(x-1) = 8*(4*(x-1)) := by ring
                 _ ≤ 8*B := Nat.mul_le_mul_left 8 approxB
                 _ ≤ q+1 := bound)
        · refine ⟨(D,(2/64:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*D≤q+1 := donor_floor hp cap xlarge floor qt hD pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; have same : q=E := by omega
              exact nE (same ▸ qt)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<64) (by
            calc 64*(x-1) = 8*(8*(x-1)) := by ring
                 _ ≤ 8*D := Nat.mul_le_mul_left 8 approxD
                 _ ≤ q+1 := bound))
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((512*x:ℕ):ℚ)) ≤ (8/(3*512):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*512):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert,neAB,Ne.symm neAB,neAD,Ne.symm neAD,neBD,Ne.symm neBD]
        all_goals field_simp [hden.ne'] <;> linarith
  have row5 (hA : A∈T) (hB : B∈T) (hD : D∈T) (hE : E∈T) (nC : C∉T) (nF : F∉T) : False := by
    let P : Finset ℕ := {A,B,D,E}
    let W : Finset (ℕ×ℚ) := {(A,(1/2:ℚ)/den),(B,(1/4:ℚ)/den),(D,(1/8:ℚ)/den),(E,(1/16:ℚ)/den)}
    let V : Finset (ℕ×ℚ) := {(B,(2/128:ℚ)/den),(E,(2/128:ℚ)/den)}
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hD
      · exact hE
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨(A,(1/2:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=A) 1 (by omega) (by decide : 0<2) (Nat.le_succ_of_le approxA)⟩
      · exact ⟨(B,(1/4:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=B) 1 (by omega) (by decide : 0<4) (Nat.le_succ_of_le approxB)⟩
      · exact ⟨(D,(1/8:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=D) 1 (by omega) (by decide : 0<8) (Nat.le_succ_of_le approxD)⟩
      · exact ⟨(E,(1/16:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=E) 1 (by omega) (by decide : 0<16) (Nat.le_succ_of_le approxE)⟩
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl | rfl | rfl
      all_goals dsimp only <;> positivity
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      all_goals dsimp only <;> positivity
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      · exact hB
      · exact hE
    have cost := total_loss (T:=T) (P:=P) (y:=512*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact qout (by simp [P])
        have badD : q≠D := by rintro rfl; exact qout (by simp [P])
        obtain ⟨bound,oddK⟩ := pure_far qt pk eq badA badD
        exact ⟨bound,k,oddK,eq⟩
      · right
        dsimp only [P] at mp
        simp only [Finset.mem_insert,Finset.mem_singleton] at mp
        rcases mp with rfl | rfl | rfl | rfl
        · have eq : q=B := once A hA q qt B hB pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : B∈P)))
        · refine ⟨(B,(2/128:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 32*B≤q+1 := donor_floor hp cap xlarge floor qt hB pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; have same : q=C := by omega
              exact nC (same ▸ qt)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · intro eq; have same : q=F := by omega
              exact nF (same ▸ qt)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega))
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<128) (by
            calc 128*(x-1) = 32*(4*(x-1)) := by ring
                 _ ≤ 32*B := Nat.mul_le_mul_left 32 approxB
                 _ ≤ q+1 := bound)
        · have eq : q=E := once D hD q qt E hE pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : E∈P)))
        · refine ⟨(E,(2/128:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*E≤q+1 := donor_floor hp cap xlarge floor qt hE pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; exact wrong qt (p:=5) (by decide) (by decide) (by omega)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<128) (by
            calc 128*(x-1) = 8*(16*(x-1)) := by ring
                 _ ≤ 8*E := Nat.mul_le_mul_left 8 approxE
                 _ ≤ q+1 := bound))
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((512*x:ℕ):ℚ)) ≤ (8/(3*512):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*512):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert,neAB,Ne.symm neAB,neAD,Ne.symm neAD,neAE,Ne.symm neAE,neBD,Ne.symm neBD,neBE,Ne.symm neBE,neDE,Ne.symm neDE]
        all_goals field_simp [hden.ne'] <;> linarith
  have row6 (hA : A∈T) (hB : B∈T) (hD : D∈T) (hE : E∈T) (hF : F∈T) (nC : C∉T) : False := by
    let P : Finset ℕ := {A,B,D,E,F}
    let W : Finset (ℕ×ℚ) := {(A,(1/2:ℚ)/den),(B,(1/4:ℚ)/den),(D,(1/8:ℚ)/den),(E,(1/16:ℚ)/den),(F,(1/32:ℚ)/den)}
    let V : Finset (ℕ×ℚ) := {(E,(2/128:ℚ)/den),(F,(2/256:ℚ)/den)}
    have sub : P⊆T := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hD
      · exact hE
      · exact hF
    have hpre : ∀p∈P,∃v∈W,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
      intro p h
      dsimp only [P] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(A,(1/2:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=A) 1 (by omega) (by decide : 0<2) (Nat.le_succ_of_le approxA)⟩
      · exact ⟨(B,(1/4:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=B) 1 (by omega) (by decide : 0<4) (Nat.le_succ_of_le approxB)⟩
      · exact ⟨(D,(1/8:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=D) 1 (by omega) (by decide : 0<8) (Nat.le_succ_of_le approxD)⟩
      · exact ⟨(E,(1/16:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=E) 1 (by omega) (by decide : 0<16) (Nat.le_succ_of_le approxE)⟩
      · exact ⟨(F,(1/32:ℚ)/den),by simp [W],rfl,normalized (x:=x) (q:=F) 1 (by omega) (by decide : 0<32) (Nat.le_succ_of_le approxF)⟩
    have posW : ∀v∈W,0≤v.2 := by
      intro v mv
      dsimp only [W] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only <;> positivity
    have posV : ∀v∈V,0≤v.2 := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      all_goals dsimp only <;> positivity
    have vd : ∀v∈V,v.1∈T := by
      intro v mv
      dsimp only [V] at mv
      simp only [Finset.mem_insert,Finset.mem_singleton] at mv
      rcases mv with rfl | rfl
      · exact hE
      · exact hF
    have cost := total_loss (T:=T) (P:=P) (y:=512*x) W V hp sub once hpre posW posV vd (by omega) (by
      intro q mq root
      have qt := (Finset.mem_sdiff.mp mq).1
      have qout := (Finset.mem_sdiff.mp mq).2
      rcases root_alternative hp cap q mq root with ⟨k,pk,eq⟩ | ⟨p,mp,pd⟩
      · left
        have badA : q≠A := by rintro rfl; exact qout (by simp [P])
        have badD : q≠D := by rintro rfl; exact qout (by simp [P])
        obtain ⟨bound,oddK⟩ := pure_far qt pk eq badA badD
        exact ⟨bound,k,oddK,eq⟩
      · right
        dsimp only [P] at mp
        simp only [Finset.mem_insert,Finset.mem_singleton] at mp
        rcases mp with rfl | rfl | rfl | rfl | rfl
        · have eq : q=B := once A hA q qt B hB pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : B∈P)))
        · have eq : q=F := once B hB q qt F hF pd ⟨8,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : F∈P)))
        · have eq : q=E := once D hD q qt E hE pd ⟨2,by omega⟩
          exact False.elim (qout (eq ▸ (by simp [P] : E∈P)))
        · refine ⟨(E,(2/128:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*E≤q+1 := donor_floor hp cap xlarge floor qt hE pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; exact wrong qt (p:=5) (by decide) (by decide) (by omega)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<128) (by
            calc 128*(x-1) = 8*(16*(x-1)) := by ring
                 _ ≤ 8*E := Nat.mul_le_mul_left 8 approxE
                 _ ≤ q+1 := bound)
        · refine ⟨(F,(2/256:ℚ)/den),by simp [V],pd,?_⟩
          have bound : 8*F≤q+1 := donor_floor hp cap xlarge floor qt hF pd (by decide) (by
            intro z hz small
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · intro eq; exact wrong qt (p:=7) (by decide) (by decide) (by omega)
            · intro eq; exact wrong qt (p:=3) (by decide) (by decide) (by omega)
            · omega
            · omega)
          exact normalized (x:=x) (q:=q) 2 (by omega) (by decide : 0<256) (by
            calc 256*(x-1) = 8*(32*(x-1)) := by ring
                 _ ≤ 8*F := Nat.mul_le_mul_left 8 approxF
                 _ ≤ q+1 := bound))
    apply compare_loss (by exact_mod_cast xlarge) (cost.trans ?_) low
    have tail : 8/(3*((512*x:ℕ):ℚ)) ≤ (8/(3*512):ℚ)/den := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hden]
      dsimp [den]
      linarith
    calc
      _ ≤ (∑v∈W,v.2)+(∑v∈V,v.2)+(8/(3*512):ℚ)/den := add_le_add le_rfl tail
      _ ≤ (383/384)/den := by
        norm_num [W,V,Finset.sum_insert,neAB,Ne.symm neAB,neAD,Ne.symm neAD,neAE,Ne.symm neAE,neAF,Ne.symm neAF,neBD,Ne.symm neBD,neBE,Ne.symm neBE,neBF,Ne.symm neBF,neDE,Ne.symm neDE,neDF,Ne.symm neDF,neEF,Ne.symm neEF]
        all_goals field_simp [hden.ne'] <;> linarith
  have aboveWindow (ha : A∈T) (hb : B∈T) (hc : C∈T) (hd : D∈T) : False := by
    let cut : Finset ℕ := {A,B,C,D}
    have sub : cut⊆T := by intro p m; simp only [cut,Finset.mem_insert,Finset.mem_singleton] at m; rcases m with rfl|rfl|rfl|rfl <;> assumption
    have inc : (∑p∈cut,1/(p:ℚ)) ≤ ∑p∈T,1/(p:ℚ) := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    have prodLower := one_add_sum_le_prod T (fun q => 1/(q:ℚ)) (by intros; positivity)
    have cval : 1/(x:ℚ)<∑p∈cut,1/(p:ℚ) := by
      have posA : 0<(A:ℚ) := by exact_mod_cast (by omega : 0<A)
      have posB : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
      have posC : 0<(C:ℚ) := by exact_mod_cast (by omega : 0<C)
      have posD : 0<(D:ℚ) := by exact_mod_cast (by omega : 0<D)
      have step {q multiplier : ℕ} (h : q < multiplier*x) (qp : 0<(q:ℚ)) : 1/((multiplier:ℚ)*x) < 1/(q:ℚ) :=
        one_div_lt_one_div_of_lt qp (by exact_mod_cast h)
      have zA := step (by omega : A<2*x) posA
      have zB := step (by omega : B<4*x) posB
      have zC := step (by omega : C<8*x) posC
      have zD := step (by omega : D<8*x) posD
      have rhs : (∑p∈cut,1/(p:ℚ)) = 1/(A:ℚ)+(1/(B:ℚ)+(1/(C:ℚ)+1/(D:ℚ))) := by
        simp [cut,Finset.sum_insert,neAB,neAC,neAD,neBC,neBD,neCD]
      have lhs : 1/(x:ℚ) = 1/(2*(x:ℚ))+(1/(4*(x:ℚ))+(1/(8*(x:ℚ))+1/(8*(x:ℚ)))) := by
        field_simp [xp.ne'] <;> ring
      rw [rhs,lhs]
      exact add_lt_add zA (add_lt_add zB (add_lt_add zC zD))
    have upper : (∏p∈T,(1+1/(p:ℚ))) < 1+1/(x:ℚ) := by
      rw [gain]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [mul_pos (show 0<1+1/(x:ℚ) by positivity) (show 0<1/(x:ℚ)^m by positivity)]
    linarith
  by_cases a : A∈T
  · by_cases b : B∈T
    · by_cases c : C∈T
      · by_cases d : D∈T
        · exact aboveWindow a b c d
        · exact row3 a b c d
      · by_cases d : D∈T
        · by_cases e : E∈T
          · by_cases f : F∈T
            · exact row6 a b d e f c
            · exact row5 a b d e c f
          · exact row4 a b d c e
        · exact row2 a b c d
    · exact row1 a b
  · exact row0 a

end HeightTwoNeutral28



/- The four-link chain at t congruent to 52 modulo 60. -/
namespace HeightTwoNeutral52
open HeightTwoNeutralCost

private theorem power_floor {t x q k : ℕ} (ht : t%60=52) (hx : x=2^t)
    (large : x<q) (ne : q≠2*x-1) (pk : k.Prime) (eqn : q+1=2^k) :
    128*x ≤ q+1 ∧ Odd k := by
  have tk : t<k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have ok := pk.odd_of_ne_two (by omega)
  have nk1 : k≠t+1 := by
    intro e
    rw [e,pow_succ,← hx] at eqn
    omega
  have nk3 : k≠t+3 := by
    intro e
    have h := (Nat.dvd_prime pk).mp (show 5∣k by omega)
    omega
  have nk5 : k≠t+5 := by
    intro e
    have h := (Nat.dvd_prime pk).mp (show 3∣k by omega)
    omega
  have oddk := Nat.odd_iff.mp ok
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show t+7≤k by omega)
  rw [pow_add,← hx,← eqn] at h
  exact ⟨by omega,ok⟩

private theorem final_composite {t x z : ℕ} (ht : t%60=52) (hx : x=2^t)
    (large : 768≤x) (hz : z+31=32*x) : ¬z.Prime := by
  have et : t = 12*(t/12)+4 := by omega
  have v := ((show (2:ℕ)^12 ≡ 1 [MOD 13] by decide).pow (t/12)).mul_right (2^4)
  change ((2^12)^(t/12)*2^4)%13=(1^(t/12)*2^4)%13 at v
  have mod13 : x%13=3 := by
    rw [hx,et,pow_add,pow_mul]
    simpa only [one_pow,one_mul,show (2:ℕ)^4%13=3 by decide] using v
  intro pr
  have : 13∣z := by omega
  rcases (Nat.dvd_prime pr).mp this with h|h <;> omega

private theorem four_shift {d q n : ℕ} (pd : d.Prime ∧ d≠2) (pq : q.Prime ∧ q≠2)
    (edge : n+1=2*d) (absent : q≠n) (hd : d∣q+1) : 4*d≤q+1 := by
  have even := pq.1.odd_of_ne_two pq.2
  have cop := (Nat.coprime_primes Nat.prime_two pd.1).mpr pd.2.symm
  obtain ⟨j,hj⟩ := cop.mul_dvd_of_dvd_of_dvd (show 2∣q+1 by obtain ⟨l,hl⟩:=even; omega) hd
  by_cases big : 2≤j
  · have := Nat.mul_le_mul_left (2*d) big
    omega
  · interval_cases j <;> simp at hj; omega

private def tags (N : ℕ) (L : List (ℕ×ℕ)) : Finset (ℕ×ℚ) :=
  (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset

private theorem tag_sum (N : ℕ) (L : List (ℕ×ℕ)) :
    (∑v∈tags N L,v.2) ≤ (((L.map Prod.snd).sum:ℕ):ℚ)/N := by
  classical
  induction L with
  | nil => simp [tags]
  | cons v L ih =>
    rw [show tags N (v::L)=insert (v.1,(v.2:ℚ)/N) (tags N L) by simp [tags]]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    by_cases h : (v.1,(v.2:ℚ)/N)∈tags N L
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (by positivity))
    · rw [Finset.sum_insert h]; exact add_le_add le_rfl ih

private theorem row {t x m K : ℕ} {T : Finset ℕ} (ht : t%60=52) (hx : x=2^t)
    (xl : 768≤x) (hm : 3≤ m) (hp : ∀q∈T,q.Prime ∧ q≠2) (floor : ∀q∈T,x<q)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (∏q∈T,(1+1/(q:ℚ)))=(1+1/(x:ℚ))/(1+1/(x:ℚ)^m))
    (P : Finset ℕ) (pre donor : List (ℕ×ℕ)) (sub : P⊆T) (n0 : 2*x-1∉T\P)
    (pre_fit : ∀p∈P,∃c:ℕ,(p,c)∈pre ∧ 96*(x-1)≤c*(p+1))
    (inT : ∀v∈donor,v.1∈T)
    (mix : ∀q∈T\P,∀r∈P,r∣q+1 → ∃v∈donor,v.1∣q+1 ∧ 2*(96*(x-1))≤v.2*(q+1))
    (cost : (pre.map Prod.snd).sum+(donor.map Prod.snd).sum≤93) : False := by
  classical
  let N := 96*(x-1)
  have npos : (0:ℚ)<N := by exact_mod_cast (by dsimp [N]; omega : 0<N)
  have tagmem (L : List (ℕ×ℕ)) (v : ℕ×ℕ) (h : v∈L) : (v.1,(v.2:ℚ)/N)∈tags N L :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,h,rfl⟩)
  have pos (L : List (ℕ×ℕ)) : ∀v∈tags N L, 0≤v.2 := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); positivity
  have pbound (p : ℕ) (h : p∈P) : ∃v∈tags N pre,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
    obtain ⟨c,hc,le⟩ := pre_fit p h
    refine ⟨_,tagmem pre (p,c) hc,rfl,(div_le_div_iff₀ (by positivity) npos).mpr ?_⟩
    simp only [one_mul]
    exact_mod_cast le
  have dbound : ∀v∈tags N donor,v.1∈T := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); exact inT w hw
  have shape (q : ℕ) (hq : q∈T\P) (hroot : ∀r∈T\P,¬r∣q+1) :
      (128*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k) ∨ ∃v∈tags N donor,v.1∣q+1 ∧ 2/((q:ℚ)+1)≤v.2 := by
    rcases root_alternative hp cap q hq hroot with ⟨k,pk,eqn⟩|⟨r,hr,hd⟩
    · have h := power_floor ht hx (floor q (Finset.mem_sdiff.mp hq).1) (by rintro rfl; exact n0 hq) pk eqn
      exact Or.inl ⟨h.1,k,h.2,eqn⟩
    · obtain ⟨v,hv,vd,le⟩ := mix q hq r hr hd
      exact Or.inr ⟨_,tagmem donor v hv,vd,(div_le_div_iff₀ (by positivity) npos).mpr (by exact_mod_cast le)⟩
  have up := total_loss (tags N pre) (tags N donor) hp sub (neutral_unique hp cap)
    pbound (pos pre) (pos donor) dbound (y:=128*x) (by omega) shape
  have lo := loss_floor (by omega : 2≤x) hm gain
  have charge : ((∑v∈tags N pre,v.2)+(∑v∈tags N donor,v.2)) ≤ 93/(N:ℚ) := by
    refine (add_le_add (tag_sum N pre) (tag_sum N donor)).trans ?_
    rw [←add_div]; apply div_le_div_of_nonneg_right _ npos.le
    exact_mod_cast cost
  have nval : (N:ℚ)=96*((x:ℚ)-1) := by dsimp [N]; push_cast [Nat.cast_sub (show 1≤x by omega)]; ring
  have xq : (768:ℚ)≤x := by exact_mod_cast xl
  have bound := lo.trans (up.trans (add_le_add charge le_rfl))
  rw [nval] at bound
  push_cast at bound
  have xp : 0<(x:ℚ) := by linarith
  have xm : 0<(x:ℚ)-1 := by linarith
  have pure : 8/(3*(128*(x:ℚ))) ≤ 2/(96*((x:ℚ)-1)) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have b : ((x:ℚ)-1)/(x:ℚ)^2 ≤ 95/(96*((x:ℚ)-1)) := by
    calc
      _ ≤ _ := bound
      _ ≤ 93/(96*((x:ℚ)-1))+2/(96*((x:ℚ)-1)) := add_le_add le_rfl pure
      _ = _ := by rw [←add_div]; norm_num
  have c := (div_le_div_iff₀ (by positivity) (by positivity)).mp b
  nlinarith only [c,xq,mul_nonneg (show (0:ℚ)≤x-768 by linarith) xm.le]
-- Finite four-link application

/-- A prime neutral group above x cannot realize the required gain at residue 52. -/
theorem excluded {t x m K : ℕ} {T : Finset ℕ} (ht : t%60=52) (hx : x=2^t)
    (xlarge : 768≤x) (hm : 3≤ m) (hp : ∀q∈T,q.Prime ∧ q≠2) (floor : ∀q∈T,x<q)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (∏q∈T,(1+1/(q:ℚ)))=(1+1/(x:ℚ))/(1+1/(x:ℚ)^m)) : False := by
  classical
  let A := 2*x-1
  let B := 4*x-3
  let C := 8*x-7
  let D := 16*x-15
  let E := 32*x-31
  have eA : A+1=2*x := by dsimp [A]; omega
  have eB : B+1=2*A := by dsimp [A,B]; omega
  have eC : C+1=2*B := by dsimp [B,C]; omega
  have eD : D+1=2*C := by dsimp [C,D]; omega
  have eE : E+1=2*D := by dsimp [D,E]; omega
  have nE : E∉T := fun h => final_composite ht hx xlarge (by dsimp [E]; omega) (hp E h).1
  have uniq := neutral_unique hp cap
  have spend {q r z : ℕ} (hq:q∈T) (hr:r∈T) (hz:z∈T) (edge:z+1=2*r) (hd:r∣q+1) : q=z :=
    uniq r hr q hq z hz hd (by rw [edge]; exact dvd_mul_left r 2)

  by_cases hA : A∈T
  ·
    by_cases hB : B∈T
    ·
      by_cases hC : C∈T
      ·
        by_cases hD : D∈T
        ·
          apply row ht hx xlarge hm hp floor cap gain ({A,B,C,D} : Finset ℕ) [(A,48),(B,24),(C,12),(D,6)] [(D,3)]
          · intro r hr; simp only [Finset.mem_insert,Finset.mem_singleton] at hr; rcases hr with rfl|rfl|rfl|rfl <;> assumption
          · intro h; exact (Finset.mem_sdiff.mp h).2 (by simp [A])
          · intro p hpP; simp only [Finset.mem_insert,Finset.mem_singleton] at hpP; rcases hpP with rfl|rfl|rfl|rfl
            · exact ⟨48,by simp,by omega⟩
            · exact ⟨24,by simp,by omega⟩
            · exact ⟨12,by simp,by omega⟩
            · exact ⟨6,by simp,by omega⟩
          · intro v hv; simp only [List.mem_singleton] at hv; subst v; exact hD
          · intro q hq r hr hd
            obtain ⟨hqt,hout⟩ := Finset.mem_sdiff.mp hq
            simp only [Finset.mem_insert,Finset.mem_singleton] at hr; rcases hr with rfl|rfl|rfl|rfl
            · have e := spend hqt hA hB eB hd; exact (hout (e ▸ (by simp))).elim
            · have e := spend hqt hB hC eC hd; exact (hout (e ▸ (by simp))).elim
            · have e := spend hqt hC hD eD hd; exact (hout (e ▸ (by simp))).elim
            · have large := four_shift (hp D hD) (hp q hqt) eE (fun e => nE (e ▸ hqt)) hd
              exact ⟨(D,3),by simp,hd,by change 2*(96*(x-1))≤3*(q+1); omega⟩
          · norm_num
        ·
          have nD := hD
          apply row ht hx xlarge hm hp floor cap gain ({A,B,C} : Finset ℕ) [(A,48),(B,24),(C,12)] [(C,6)]
          · intro r hr; simp only [Finset.mem_insert,Finset.mem_singleton] at hr; rcases hr with rfl|rfl|rfl <;> assumption
          · intro h; exact (Finset.mem_sdiff.mp h).2 (by simp [A])
          · intro p hpP; simp only [Finset.mem_insert,Finset.mem_singleton] at hpP; rcases hpP with rfl|rfl|rfl
            · exact ⟨48,by simp,by omega⟩
            · exact ⟨24,by simp,by omega⟩
            · exact ⟨12,by simp,by omega⟩
          · intro v hv; simp only [List.mem_singleton] at hv; subst v; exact hC
          · intro q hq r hr hd
            obtain ⟨hqt,hout⟩ := Finset.mem_sdiff.mp hq
            simp only [Finset.mem_insert,Finset.mem_singleton] at hr; rcases hr with rfl|rfl|rfl
            · have e := spend hqt hA hB eB hd; exact (hout (e ▸ (by simp))).elim
            · have e := spend hqt hB hC eC hd; exact (hout (e ▸ (by simp))).elim
            · have large := four_shift (hp C hC) (hp q hqt) eD (fun e => nD (e ▸ hqt)) hd
              exact ⟨(C,6),by simp,hd,by change 2*(96*(x-1))≤6*(q+1); omega⟩
          · norm_num
      ·
        have nC := hC
        apply row ht hx xlarge hm hp floor cap gain ({A,B} : Finset ℕ) [(A,48),(B,24)] [(B,12)]
        · intro r hr; simp only [Finset.mem_insert,Finset.mem_singleton] at hr; rcases hr with rfl|rfl <;> assumption
        · intro h; exact (Finset.mem_sdiff.mp h).2 (by simp [A])
        · intro p hpP; simp only [Finset.mem_insert,Finset.mem_singleton] at hpP; rcases hpP with rfl|rfl
          · exact ⟨48,by simp,by omega⟩
          · exact ⟨24,by simp,by omega⟩
        · intro v hv; simp only [List.mem_singleton] at hv; subst v; exact hB
        · intro q hq r hr hd
          obtain ⟨hqt,hout⟩ := Finset.mem_sdiff.mp hq
          simp only [Finset.mem_insert,Finset.mem_singleton] at hr; rcases hr with rfl|rfl
          · have e := spend hqt hA hB eB hd; exact (hout (e ▸ (by simp))).elim
          · have large := four_shift (hp B hB) (hp q hqt) eC (fun e => nC (e ▸ hqt)) hd
            exact ⟨(B,12),by simp,hd,by change 2*(96*(x-1))≤12*(q+1); omega⟩
        · norm_num
    ·
      have nB := hB
      apply row ht hx xlarge hm hp floor cap gain ({A} : Finset ℕ) [(A,48)] [(A,24)]
      · intro r hr; simp only [Finset.mem_singleton] at hr; rcases hr with rfl; assumption
      · intro h; exact (Finset.mem_sdiff.mp h).2 (by simp [A])
      · intro p hpP; simp only [Finset.mem_singleton] at hpP; rcases hpP with rfl
        · exact ⟨48,by simp,by omega⟩
      · intro v hv; simp only [List.mem_singleton] at hv; subst v; exact hA
      · intro q hq r hr hd
        obtain ⟨hqt,hout⟩ := Finset.mem_sdiff.mp hq
        simp only [Finset.mem_singleton] at hr; rcases hr with rfl
        · have large := four_shift (hp A hA) (hp q hqt) eB (fun e => nB (e ▸ hqt)) hd
          exact ⟨(A,24),by simp,hd,by change 2*(96*(x-1))≤24*(q+1); omega⟩
      · norm_num
  ·
    have nA := hA
    apply row ht hx xlarge hm hp floor cap gain (∅ : Finset ℕ) [] []
    · simp
    · simpa [A] using nA
    · simp
    · simp
    · simp
    · decide

end HeightTwoNeutral52

namespace Core313Neutral
theorem neutral_data {m t B : ℕ} {U : Finset ℕ}
    (res : t % 60 = 28 ∨ t % 60 = 52) (hm : 3 ≤ m)
    (hp : ∀ q ∈ U, q.Prime ∧ q ≠ 2)
    (seed : 2^(m*t)+1=(2^t+1)*B) (bal : B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q)
    (gain : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) :
    (∀ q ∈ U, 2^t < q) ∧
    (∏ q ∈ U, (1 + 1 / (q : ℚ))) = (1+1/(2^t : ℚ))/(1+1/((2^t : ℚ)^m)) := by
  have even : 2 ∣ t := by omega
  refine ⟨(Core1594323Support.EvenNeutral.restrictions even (by omega) hm hp seed bal gain).1, ?_⟩
  let x : ℚ := 2^t
  have xpos : 0 < x := by dsimp [x]; positivity
  have xmp : 0 < x^m := pow_pos xpos _
  have power : (2:ℚ)^(m*t) = x^m := by dsimp [x]; rw [←pow_mul,Nat.mul_comm t m]
  have succ : (m-1)*t+t=m*t := by
    have := Nat.sub_add_cancel (show 1 ≤ m by omega)
    calc
      (m-1)*t+t = (m-1+1)*t := by ring
      _ = m*t := by rw [this]
  have mult : (2:ℚ)^((m-1)*t)*x=x^m := by
    dsimp [x]; rw [← pow_add,succ,power]
  have castseed : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
  rw [power] at castseed
  change x^m+1=(x+1)*B at castseed
  change (∏ q ∈ U, (1+1/(q:ℚ))) = (1+1/x)/(1+1/x^m)
  rw [←gain] at mult
  field_simp [xpos.ne', xmp.ne', show x^m+1≠0 by linarith]
  linear_combination (∏ q ∈ U, (1+1/(q:ℚ)))*x*castseed + (x+1)*mult


private theorem eliminate : ∀ {t m B : ℕ} {U : Finset ℕ},
    (t%60=28 ∨ t%60=52) → (3 ≤ m) → Odd m → (∀q∈U,q.Prime ∧ q≠2) →
    2^(m*t)+1=(2^t+1)*B → (B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q) →
    (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False := by
  intro t m B U residue hm _ hp seed bal gain
  obtain ⟨floor,ratio⟩ := neutral_data residue hm hp seed bal gain
  have lower : 768 ≤ 2^t := calc
    768 ≤ 2^10 := by decide
    _ ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  rcases residue with r | r
  · exact HeightTwoNeutral28.excluded r rfl lower hm hp floor bal (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ratio)
  · exact HeightTwoNeutral52.excluded r rfl lower hm hp floor bal (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ratio)

/-- At any such split divisible by four, at least one of 3 and 5 divides t. -/
theorem three_or_five {m t B : ℕ} {U : Finset ℕ}
    (ht : 16 ≤ t) (four : 4 ∣ t) (hm : 3 ≤ m) (om : Odd m)
    (hp : ∀ q ∈ U, q.Prime ∧ q ≠ 2)
    (seed : 2^(m*t)+1=(2^t+1)*B) (bal : B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q)
    (gain : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : 3 ∣ t ∨ 5 ∣ t := by
  obtain ⟨_,pt,test⟩ := Core1594323Support.EvenNeutral.restrictions ((by decide : 2∣4).trans four) ht hm hp seed bal gain
  have no3 : ¬3 ∣ t+1 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pt).mp h
    omega
  have no5 : ¬5 ∣ t+1 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pt).mp h
    omega
  by_contra! no
  let u := t%60
  have u4 : 4 ∣ u := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.of_dvd (by decide : 4∣60) (Nat.mod_modEq t 60)).trans (Nat.modEq_zero_iff_dvd.mpr four))
  have c3 : u ≡ t [MOD 3] := Nat.ModEq.of_dvd (by decide : 3∣60) (Nat.mod_modEq t 60)
  have c5 : u ≡ t [MOD 5] := Nat.ModEq.of_dvd (by decide : 5∣60) (Nat.mod_modEq t 60)
  have nu3 : ¬ 3 ∣ u := fun h => no.1 (Nat.modEq_zero_iff_dvd.mp (c3.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have nu5 : ¬ 5 ∣ u := fun h => no.2 (Nat.modEq_zero_iff_dvd.mp (c5.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have ns3 : ¬ 3 ∣ u+1 := fun h => no3 (Nat.modEq_zero_iff_dvd.mp ((c3.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have ns5 : ¬ 5 ∣ u+1 := fun h => no5 (Nat.modEq_zero_iff_dvd.mp ((c5.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have n1 : u%5≠1 := fun h => test ((show t%5=u%5 from c5.symm).trans h)
  have bound : u<60 := Nat.mod_lt _ (by decide)
  have table : ∀ v : Fin 60, 4 ∣ v.val → ¬3 ∣ v.val → ¬5 ∣ v.val →
      ¬3 ∣ v.val+1 → ¬5 ∣ v.val+1 → v.val%5≠1 → v.val=28 ∨ v.val=52 := by decide +kernel
  have remain : u=28 ∨ u=52 := table ⟨u,bound⟩ u4 nu3 nu5 ns3 ns5 n1
  exact eliminate remain hm om hp seed bal gain


end Core313Neutral

namespace Core313PrimeEight

private theorem exceptional {a : ℕ} {P : Finset ℕ}
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (E : (2^a+1)*(∏p∈P,ordCompl[2](p+1))=19683*(∏p∈P,p)) :
    a ≠ 72 ∧ a ≠ 200 := by
  have mem {p : ℕ} (pp : p.Prime) (pd : ¬p∣19683)
      (dd : p∣(2^a+1)*(∏q∈P,ordCompl[2](q+1))) : p∈P := by
    rw [E] at dd
    obtain ⟨r,hr,dv⟩ := (pp.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp ((pp.dvd_mul.mp dd).resolve_left pd)
    rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr).1).mp dv]
  have seed {p : ℕ} (pp : p.Prime) (pd : ¬p∣19683) (dv : p∣2^a+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_left dv _)
  have shift {p q : ℕ} (pp : p.Prime) (pd : ¬p∣19683) (oddp : ¬2∣p)
      (hq : q∈P) (dv : p∣q+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_right ((Nat.dvd_ordCompl_of_dvd_not_dvd dv oddp).trans
      (Finset.dvd_prod_of_mem (fun r:ℕ => ordCompl[2](r+1)) hq)) _)
  constructor
  · rintro rfl
    have h := seed (p:=97) (by norm_num1) (by decide) (by decide)
    exact (hp 7 (shift (p:=7) (by decide) (by decide) (by decide) h (by decide))).2.2 (by decide)
  · rintro rfl
    have h := seed (p:=1601) (by norm_num1) (by decide) (by decide)
    have j := shift (p:=89) (by norm_num1) (by decide) (by decide) h (by decide)
    exact (hp 5 (shift (p:=5) (by decide) (by decide) (by decide) j (by decide))).2.2 (by decide)

/-- At the full odd powerful core 3¹³, a binary exponent of height three
has prime odd part. The neutral group is the one extracted by the parent. -/
theorem residual {b : ℕ} {P : Finset ℕ} (low : 14≤8*b) (bo : Odd b)
    (good : ∀q∈P,q.Prime ∧ q≠2 ∧ q∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^(8*b)+1)*(∏q∈P,ordCompl[2](q+1))=19683*(∏q∈P,q))
    (mass : (∏q∈P,(1+1/(q:ℚ))) < 19683/16384) : b.Prime := by
  rcases Core1594323LowEight.residual low bo good bal mass with pr | ⟨r,pr,heq⟩
  · exact pr
  · subst b
    have ro : Odd r := (Nat.odd_mul.mp (by simpa [sq] using bo : Odd (r*r))).1
    have lower : 3≤r := by have := pr.two_le; have := Nat.odd_iff.mp ro; omega
    have eq : r*(8*r)=8*r^2 := by ring
    have exc := exceptional good bal
    apply False.elim
    apply Core1594323Groups.incompatible (t:=8*r) lower ro (by omega)
      (fun q h => ⟨(good q h).1,(good q h).2.1⟩) (fun q h => (good q h).2.2)
      (eq ▸ bal) (mass.trans_le (by norm_num))
    · intro T d sub dv hb
      exact Core1594323Groups.first_spends (fun q h => ⟨(good q (sub h)).1,(good q (sub h)).2.1⟩)
        (fun h => (good 3 (sub h)).2.2 (by decide)) dv hb
    · intro U B pp seed hb gain
      rcases Core313Neutral.three_or_five (by omega : 16≤8*r)
        (dvd_mul_of_dvd_left (by decide : 4∣8) r) lower ro pp seed hb gain with three | five
      · have dr := ((by decide : Nat.Prime 3).dvd_mul.mp three).resolve_left (by decide)
        have er := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp dr
        subst r
        exact exc.1 (by decide)
      · have dr := ((by decide : Nat.Prime 5).dvd_mul.mp five).resolve_left (by decide)
        have er := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dr
        subst r
        exact exc.2 (by decide)

theorem unitary_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^13 : ℕ))
    (bo : Odd b) (ex : n.factorization 2=8*b) : b.Prime := by
  obtain ⟨_,low,good,_,bal,mass⟩ := Core1594323Seed.of_unitary_perfect hn hc
  exact residual (ex ▸ low) bo good (ex ▸ bal) mass

end Core313PrimeEight

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2

def H1 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^13)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (a.Prime ∧ 269≤a) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite


def H2 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^13)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (a%16=8 ∧ (a/8).Prime) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite


def H3 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^13)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (a=2^(a.factorization 2) ∧ 20≤a.factorization 2) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite


/-- Separate the odd-prime, eight-times-prime and high pure-power cases. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11.H1 := by
  intro oddprime eight high
  apply ((oddprime.union eight).union high).subset
  intro a hw
  obtain ⟨shape,rest⟩ := hw
  rcases shape with p | m | z
  · exact Or.inl (Or.inl ⟨p,rest⟩)
  · have saved := rest
    obtain ⟨low,S,_,_,hp,E⟩ := rest
    obtain ⟨_,bound,good,_,bal,mass⟩ := Core1594323Seed.of_test (by omega : 0<a) hp E
    have eq : a=8*(a/8) := by omega
    have odd : Odd (a/8) := Nat.odd_iff.mpr (by omega)
    have prime := Core313PrimeEight.residual (eq ▸ bound) odd good (eq ▸ bal) mass
    exact Or.inl (Or.inr ⟨⟨m.1,prime⟩,saved⟩)
  · exact Or.inr ⟨z,rest⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2
