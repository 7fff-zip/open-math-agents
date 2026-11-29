import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-! At the fixed odd powerful core 3⁷·139², the odd part of a binary exponent of height two or three must be prime. The group partition and neutral path estimates originate in @ubuwaits’s fixed-core work and the project R10 reduction. The constants 95/96 and 383/384 and the underlying path argument are due to @ubuwaits, section 13 of Erdős1052-large-prime-branches.txt (commit 3956165ebdbbe5920bf147a1d571025cce305579, lines 657–789). The published argument treats 16 ∣ t. Its congruences also hold at the two residues 28 and 52 modulo 60 with 4 ∣ t. Here Lean checks these specializations and their application to this exact core. -/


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



/- The two neutral group exclusions imply prime odd parts at both low
binary heights of the core 3⁷·139². -/

namespace SquareWrapperPrior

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

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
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

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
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

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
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

private theorem cutoff_mod {h : ℕ} (hh : 4≤h) (hp : Nat.Prime (2^h+1)) :
    2^h%10=6 := by
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : h≠0) hp
  have kn : 2≤k := by
    by_contra! u
    interval_cases k <;> simp_all
  have hd : 4∣h := hk ▸ (show (2:ℕ)^2∣2^k from pow_dvd_pow _ kn)
  obtain ⟨j,ej⟩ := hd
  have mod5 : 2^h %5=1 := by
    have v := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j
    rw [ej,pow_mul]
    exact (show ((2^4)^j:ℕ)%5=1%5 from by simpa only [Nat.ModEq,one_pow] using v)
  have ev : 2∣2^h := dvd_pow_self _ (by omega)
  omega

private theorem residue11 {t : ℕ} (ht : t%10=6) : 2^t%11=9 := by
  have et : t=10*(t/10)+6 := by omega
  have v := ((show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (t/10)).mul_right (2^6)
  change ((2^10)^(t/10)*2^6)%11=(1^(t/10)*2^6)%11 at v
  conv_lhs => rw [et,pow_add,pow_mul]
  exact (show _=(2^6)%11 from by simpa only [one_pow,one_mul] using v).trans (by decide)

private theorem residue3 {t : ℕ} (ht : 2∣t) : 2^t%3=1 := by
  obtain ⟨j,rfl⟩ := ht
  have v := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
  rw [pow_mul]
  exact (show ((2^2)^j:ℕ)%3=1%3 from by simpa only [Nat.ModEq,one_pow] using v)


private theorem no_three {T : Finset ℕ} {B : ℕ} (hp : ∀r∈T,r.Prime ∧ r≠2)
    (h3 : 3∉T) (hb : B*(∏ q ∈ T,ordCompl[2](q+1))=∏ q ∈ T,q) {r : ℕ}
    (hr : r∈T) : ¬3∣r+1 := by
  intro hd
  have ho : 3∣ordCompl[2](r+1) := Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide)
  have hv := dvd_mul_of_dvd_right (ho.trans (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) hr)) B
  rw [hb] at hv
  obtain ⟨s,hs,hd⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp s hs).1).mp hd
  exact h3 (eq ▸ hs)

private theorem next_large {h t x Q r : ℕ} (hh : 4≤h) (tval : t=2^h)
    (xval : x=2^t) (qval : Q+1=2*x) (hq : Q.Prime ∧ Q≠2)
    (hr : r.Prime ∧ r≠2) (_lr : 11<r) (hd : Q∣r+1) (no3 : ¬3∣r+1) : 8*Q≤r+1 := by
  have mq : mersenne (t+1)=Q := by unfold mersenne; rw [pow_succ,←xval]; omega
  have pt := Nat.Prime.of_mersenne (mq ▸ hq.1)
  have m10 := cutoff_mod hh (tval ▸ pt)
  have m11 : x%11=9 := xval ▸ residue11 (tval ▸ m10)
  have tv : 2∣t := tval ▸ dvd_pow_self 2 (by omega)
  have m3 : x%3=1 := xval ▸ residue3 tv
  have he := Nat.odd_iff.mp (hr.1.odd_of_ne_two hr.2)
  have ec : Nat.Coprime 2 Q := (Nat.coprime_primes Nat.prime_two hq.1).mpr hq.2.symm
  obtain ⟨j,eq⟩ := ec.mul_dvd_of_dvd_of_dvd (show 2∣r+1 by omega) hd
  by_cases large : 4≤j
  · exact (show 8*Q=(2*Q)*4 by ring) ▸ (eq ▸ Nat.mul_le_mul_left (2*Q) large)
  · interval_cases j
    · simp at eq
    · simp at eq
      have k : 11∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr.1).mp k
      omega
    · have k : 3∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr.1).mp k
      omega
    · exact False.elim (no3 (by omega))

private theorem root_shape {t x Q q : ℕ} (et : 2∣t) (ht : 16≤t)
    (xval : x=2^t) (qval : Q+1=2*x) (pp : q.Prime) (floor : x<q) (ne : q≠Q)
    (power : ∃k:ℕ,q+1=2^k) : 8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
  obtain ⟨k,hk⟩ := power
  have prior : t<k := by
    by_contra! h
    have sm := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have mq : mersenne k=q := by unfold mersenne; omega
  have pk := Nat.Prime.of_mersenne (mq ▸ pp)
  have ok := pk.odd_of_ne_two (by omega)
  have ne1 : k≠t+1 := by
    intro e
    rw [e,pow_succ,← xval] at hk
    omega
  have ok' := Nat.odd_iff.mp ok
  have hle : t+3≤k := by omega
  have hv := Nat.pow_le_pow_right (by decide : 0<2) hle
  rw [pow_add,←xval,←hk] at hv
  exact ⟨by omega,⟨k,ok,hk⟩⟩

private theorem roots_after_erase {h t x Q : ℕ} {T : Finset ℕ} (hh : 4≤h)
    (tval : t=2^h) (xval : x=2^t) (qval : Q+1=2*x)
    (ht : 16≤t) (hx : 48≤x) (hp : ∀r∈T,r.Prime ∧ r≠2) (floor : ∀r∈T,x<r)
    (cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏q∈T,q))
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (n3 : ∀r∈T,¬3∣r+1) :
    ∑ q ∈ (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1), 2/((q:ℚ)+1) ≤
      1/(3*(x:ℚ))+1/(4*(Q:ℚ)) := by
  classical
  let L := (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1)
  let original := fun (q : ℕ) => ∀r∈T, ¬r∣q+1
  let P := L.filter original
  let Z := L.filter fun q => ¬original q
  have actual {q} (hq : q∈L) : q∈T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have shape (q : ℕ) (hq : q∈P) :
      8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
    obtain ⟨l,orig⟩ := Finset.mem_filter.mp hq
    have ne := Finset.ne_of_mem_erase (Finset.mem_filter.mp l).1
    have qr := actual l
    obtain ⟨_,ho,form⟩ := Core19181Capacity.root_form cap hp qr orig
    exact root_shape (tval ▸ dvd_pow_self 2 (by omega)) ht xval qval (hp q qr).1
      (floor q qr) ne ⟨_,by simpa only [Nat.dvd_one.mp ho,mul_one] using form⟩
  have psmall := pure_tail P (8*x) (by omega) (fun q v => (shape q v).1) (fun q v => (shape q v).2)
  have ps : ∑q∈P,2/((q:ℚ)+1) ≤ 1/(3*(x:ℚ)) := by
    push_cast at psmall
    convert psmall using 1
    field_simp
  have donor (q : ℕ) (hq : q∈Z) : Q∈T ∧ Q∣q+1 := by
    obtain ⟨l,bad⟩ := Finset.mem_filter.mp hq
    change ¬∀r∈T,¬r∣q+1 at bad
    push Not at bad
    obtain ⟨r,hr,hd⟩ := bad
    by_cases eq : r=Q
    · exact eq ▸ ⟨hr,hd⟩
    · exact False.elim ((Finset.mem_filter.mp l).2 r (Finset.mem_erase.mpr ⟨eq,hr⟩) hd)
  have zsmall : ∑q∈Z,2/((q:ℚ)+1) ≤ 1/(4*(Q:ℚ)) := by
    by_cases ze : Z.Nonempty
    · obtain ⟨q,hq⟩ := ze
      have d := donor q hq
      have qt := actual (Finset.mem_filter.mp hq).1
      have eq : Z={q} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hq,fun r hr => ?_⟩
        exact uniq Q d.1 r (actual (Finset.mem_filter.mp hr).1) q qt (donor r hr).2 d.2
      rw [eq,Finset.sum_singleton]
      have bound := next_large hh tval xval qval (hp Q d.1) (hp q qt)
        (by have := floor q qt; omega) d.2 (n3 q qt)
      have bq : 8*(Q:ℚ) ≤ q+1 := by exact_mod_cast bound
      have Qp : 0<(Q:ℚ) := by exact_mod_cast (hp Q d.1).1.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ze,Finset.sum_empty]
      positivity
  change ∑q∈L,2/((q:ℚ)+1) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not L original]
  exact add_le_add ps zsmall

private theorem loss_window {x y b : ℚ} (hx : 48≤x) (hy : x≤y)
    (hb : (x+1)*b=x*y+1) :
    0<b ∧ y/b < 1+1/x ∧ b/y<1-23/(24*x) := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hb0 : 0<b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x+1) h
    linarith [mul_pos hx0 hy0]
  refine ⟨hb0,?_,?_⟩
  · have result := (div_lt_div_iff₀ hb0 hx0).mpr (show y*x < (x+1)*b by linarith)
    rwa [add_div,div_self hx0.ne'] at result
  · have hv : 24*x*b < (24*x-23)*y := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<x+1)).mp
      calc
        (x+1)*(24*x*b) = 24*x*((x+1)*b) := by ring
        _ = 24*x*(x*y+1) := by rw [hb]
        _ < (x+1)*((24*x-23)*y) := by nlinarith [mul_nonneg (show 0≤x-48 by linarith) hy0.le]
    have res : b/y < (24*x-23)/(24*x) := (div_lt_div_iff₀ hy0 (by positivity)).mpr (by linarith)
    rwa [sub_div,div_self (show 24*x≠0 by positivity)] at res

private theorem erased_reciprocal {T : Finset ℕ} {Q : ℕ}
    (hp : ∀r∈T,r.Prime ∧ r≠2)
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    {x : ℚ} (hx : 48≤x) (eq : (Q:ℚ)+1=2*x)
    (cost : ∑q∈(T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(3*x)+1/(4*(Q:ℚ))) :
    1-23/(24*x) ≤ 1/(∏ q∈T, (1+1/(q:ℚ))) := by
  let R := T.erase Q
  have rb := reciprocal_bound R (fun p hp' => hp p (Finset.mem_of_mem_erase hp'))
    (fun r hr p hp q hq => uniq r (Finset.mem_of_mem_erase hr) p (Finset.mem_of_mem_erase hp)
      q (Finset.mem_of_mem_erase hq))
  have tpos : 0<∏q∈T,(1+1/(q:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have full : ∏q∈T,(1+1/(q:ℚ)) ≤ (1+1/(Q:ℚ))*(∏q∈R,(1+1/(q:ℚ))) := by
    by_cases hQ : Q∈T
    · exact (Finset.mul_prod_erase T (fun q : ℕ => (1+1/(q:ℚ))) hQ).symm.le
    · simp only [R,Finset.erase_eq_of_notMem hQ]
      exact le_mul_of_one_le_left tpos.le (NinthRouting.gain_one_le Q)
  have Qp : 0<(Q:ℚ) := by linarith
  have factor : 0<1+1/(Q:ℚ) := by positivity
  have ls : 1-(1/(3*x)+1/(4*(Q:ℚ))) ≤ 1/(∏q∈R,(1+1/(q:ℚ))) := by
    exact (sub_le_sub_left cost 1).trans rb
  have num : (1-23/(24*x))*(1+1/(Q:ℚ)) ≤ 1-(1/(3*x)+1/(4*(Q:ℚ))) := by
    field_simp [Qp,show 0<x by linarith]
    nlinarith
  calc
    _ ≤ (1/(∏q∈R,(1+1/(q:ℚ))))/(1+1/(Q:ℚ)) := (le_div_iff₀ factor).mpr (num.trans ls)
    _ = 1/((1+1/(Q:ℚ))*(∏q∈R,(1+1/(q:ℚ)))) := by rw [div_div,mul_comm]
    _ ≤ _ := one_div_le_one_div_of_le tpos full

/-- The quotient (2^(m*t)+1)/(2^t+1) has no neutral group for t=2^h and h≥4.
The exceptional Mersenne-root estimate follows @ubuwaits, fixed-core note §6. -/
private theorem next_large_of_residue {t x Q r : ℕ} (tv : 2∣t) (cond : (t+1).Prime → t%10=6)
    (xval : x=2^t) (qval : Q+1=2*x) (hq : Q.Prime ∧ Q≠2)
    (hr : r.Prime ∧ r≠2) (_lr : 11<r) (hd : Q∣r+1) (no3 : ¬3∣r+1) : 8*Q≤r+1 := by
  have mq : mersenne (t+1)=Q := by unfold mersenne; rw [pow_succ,←xval]; omega
  have pt := Nat.Prime.of_mersenne (mq ▸ hq.1)
  have m10 := cond pt
  have m11 : x%11=9 := xval ▸ residue11 m10
  have m3 : x%3=1 := xval ▸ residue3 tv
  have he := Nat.odd_iff.mp (hr.1.odd_of_ne_two hr.2)
  have ec : Nat.Coprime 2 Q := (Nat.coprime_primes Nat.prime_two hq.1).mpr hq.2.symm
  obtain ⟨j,eq⟩ := ec.mul_dvd_of_dvd_of_dvd (show 2∣r+1 by omega) hd
  by_cases large : 4≤j
  · exact (show 8*Q=(2*Q)*4 by ring) ▸ (eq ▸ Nat.mul_le_mul_left (2*Q) large)
  · interval_cases j
    · simp at eq
    · simp at eq
      have k : 11∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr.1).mp k
      omega
    · have k : 3∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr.1).mp k
      omega
    · exact False.elim (no3 (by omega))

private theorem roots_after_erase_of_residue {t x Q : ℕ} {T : Finset ℕ} (tv : 2∣t)
    (cond : (t+1).Prime → t%10=6) (xval : x=2^t) (qval : Q+1=2*x)
    (ht : 16≤t) (hx : 48≤x) (hp : ∀r∈T,r.Prime ∧ r≠2) (floor : ∀r∈T,x<r)
    (cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏q∈T,q))
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (n3 : ∀r∈T,¬3∣r+1) :
    ∑ q ∈ (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1), 2/((q:ℚ)+1) ≤
      1/(3*(x:ℚ))+1/(4*(Q:ℚ)) := by
  classical
  let L := (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1)
  let original := fun (q : ℕ) => ∀r∈T, ¬r∣q+1
  let P := L.filter original
  let Z := L.filter fun q => ¬original q
  have actual {q} (hq : q∈L) : q∈T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have shape (q : ℕ) (hq : q∈P) :
      8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
    obtain ⟨l,orig⟩ := Finset.mem_filter.mp hq
    have ne := Finset.ne_of_mem_erase (Finset.mem_filter.mp l).1
    have qr := actual l
    obtain ⟨_,ho,form⟩ := Core19181Capacity.root_form cap hp qr orig
    exact root_shape tv ht xval qval (hp q qr).1
      (floor q qr) ne ⟨_,by simpa only [Nat.dvd_one.mp ho,mul_one] using form⟩
  have psmall := pure_tail P (8*x) (by omega) (fun q v => (shape q v).1) (fun q v => (shape q v).2)
  have ps : ∑q∈P,2/((q:ℚ)+1) ≤ 1/(3*(x:ℚ)) := by
    push_cast at psmall
    convert psmall using 1
    field_simp
  have donor (q : ℕ) (hq : q∈Z) : Q∈T ∧ Q∣q+1 := by
    obtain ⟨l,bad⟩ := Finset.mem_filter.mp hq
    change ¬∀r∈T,¬r∣q+1 at bad
    push Not at bad
    obtain ⟨r,hr,hd⟩ := bad
    by_cases eq : r=Q
    · exact eq ▸ ⟨hr,hd⟩
    · exact False.elim ((Finset.mem_filter.mp l).2 r (Finset.mem_erase.mpr ⟨eq,hr⟩) hd)
  have zsmall : ∑q∈Z,2/((q:ℚ)+1) ≤ 1/(4*(Q:ℚ)) := by
    by_cases ze : Z.Nonempty
    · obtain ⟨q,hq⟩ := ze
      have d := donor q hq
      have qt := actual (Finset.mem_filter.mp hq).1
      have eq : Z={q} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hq,fun r hr => ?_⟩
        exact uniq Q d.1 r (actual (Finset.mem_filter.mp hr).1) q qt (donor r hr).2 d.2
      rw [eq,Finset.sum_singleton]
      have bound := next_large_of_residue tv cond xval qval (hp Q d.1) (hp q qt)
        (by have := floor q qt; omega) d.2 (n3 q qt)
      have bq : 8*(Q:ℚ) ≤ q+1 := by exact_mod_cast bound
      have Qp : 0<(Q:ℚ) := by exact_mod_cast (hp Q d.1).1.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ze,Finset.sum_empty]
      positivity
  change ∑q∈L,2/((q:ℚ)+1) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not L original]
  exact add_le_add ps zsmall

theorem restrictions {m t B : ℕ} {T : Finset ℕ} (tv : 2∣t) (ht : 16≤t) (hm : 3 ≤ m)
    (hp : ∀q∈T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (B:ℚ)*(∏q∈T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) :
    (∀q∈T,2^t<q) ∧ (t+1).Prime ∧ t%5≠1 := by
  let X : ℕ := 2^t
  let Q := 2*X-1
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have hX : 48≤X := calc
    48 ≤ 2^6 := by decide
    _ ≤ X := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have castX : (X:ℚ)=x := by simp [X,x]
  have eq : Q+1=2*X := by dsimp only [Q]; omega
  have eqrat : (Q:ℚ)+1=2*x := by rw [←castX]; exact_mod_cast eq
  have hx : 48≤x := by rw [←castX]; exact_mod_cast hX
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have g : (∏ q∈T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : X<q := by
    have rest : 1≤∏ r∈T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏r∈T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (X:ℚ)<q := by rw [castX]; linarith
    exact_mod_cast yy
  refine ⟨floor,?_⟩
  by_contra bad
  have cond : (t+1).Prime → t%10=6 := by
    intro pt
    have m5 : t%5=1 := by
      by_contra ne
      exact bad ⟨pt,ne⟩
    omega
  have n3 : 3∉T := by intro e; have := floor 3 e; omega
  have cost := roots_after_erase_of_residue tv cond (show X=2^t from rfl) eq ht hX hp floor cap un
    (fun _ hq => no_three hp n3 hb hq)
  rw [castX] at cost
  have lower := erased_reciprocal hp un hx eqrat cost
  rw [g,one_div_div] at lower
  exact (not_lt_of_ge lower) checked

end SquareWrapperPrior

namespace LowHeightDivisors

/-- A neutral group with all support above the cutoff has no small seed divisor. -/
theorem neutral_large {U : Finset ℕ} {B N : ℕ}
    (hp : ∀q∈U, q.Prime) (hf : ∀q∈U, N<q)
    (hb : B * (∏q∈U,ordCompl[2](q+1)) = ∏q∈U,q)
    {p : ℕ} (pp : p.Prime) (pd : p∣B) : N<p := by
  have dd := dvd_mul_of_dvd_left pd (∏q∈U,ordCompl[2](q+1))
  rw [hb] at dd
  obtain ⟨q,hq,hh⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp dd
  exact ((Nat.prime_dvd_prime_iff_eq pp (hp q hq)).mp hh) ▸ hf q hq

private theorem divides_square_minus {u : ℕ} : 2^u+1 ∣ (2:ℕ)^(2*u)-1 := by
  have pos : 0 < (2:ℕ)^u := by positivity
  have h₁ : 2^u-1+1 = (2:ℕ)^u := by omega
  have h₂ : 0<(2:ℕ)^(2*u) := by positivity
  have h₃ : (2:ℕ)^(2*u)-1+1 = 2^(2*u) := by omega
  refine ⟨2^u-1,?_⟩
  rw [two_mul,pow_add] at h₃ ⊢
  nlinarith only [h₁, h₃, congrArg (fun x:ℕ => x*2^u) h₁]

/-- Divisibility of binary plus seeds entails divisibility of the exponents. -/
theorem exponent_dvd {u t : ℕ} (hu : 0<u) (h : 2^u+1 ∣ (2:ℕ)^t+1) : u∣t := by
  have hg := Nat.dvd_gcd (divides_square_minus (u:=u)) (h.trans (divides_square_minus (u:=t)))
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hg
  by_contra bad
  have gu := Nat.gcd_dvd_left u t
  have ne : u.gcd t ≠ u := fun eq => bad (eq ▸ Nat.gcd_dvd_right u t)
  have less : u.gcd t < u := lt_of_le_of_ne (Nat.le_of_dvd hu gu) ne
  obtain ⟨k,hk⟩ := gu
  have k2 : 2 ≤ k := by
    by_contra! kn
    interval_cases k
    · simp only [Nat.mul_zero] at hk
      omega
    · simp only [Nat.mul_one] at hk
      omega
  have twice : 2*u.gcd t ≤ u := by
    calc
      2*u.gcd t ≤ k*u.gcd t := Nat.mul_le_mul_right _ k2
      _ = u := by simpa only [Nat.mul_comm k] using hk.symm
  have bound : (2:ℕ)^(2*u.gcd t) ≤ 2^u := Nat.pow_le_pow_right (by decide) twice
  have pos : 0 < (2:ℕ)^(2*u.gcd t)-1 := by
    have gg := Nat.gcd_pos_of_pos_left t hu
    have := Nat.one_lt_pow (by omega : 2*u.gcd t≠0) (by decide : 1<2)
    omega
  have := Nat.le_of_dvd pos hg
  omega

/-- If the quotient of the larger seed split has no small prime, every
smaller divisor of that form divides its left exponent. -/
theorem nested_exponents {a u t B : ℕ} (hu : 0<u) (hut : u<t)
    (hs : (2:ℕ)^a+1=(2^t+1)*B) (hd : 2^u+1 ∣ (2:ℕ)^a+1)
    (hb : ∀p:ℕ,p.Prime → p∣B → 2^t<p) : u∣t := by
  have cop : Nat.Coprime (2^u+1) B := by
    by_contra hf
    obtain ⟨p,pp,hp,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
    have := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^u+1) hp
    have := Nat.pow_lt_pow_right (by decide : 1<2) hut
    have := hb p pp pb
    omega
  rw [hs] at hd
  exact exponent_dvd hu (cop.dvd_of_dvd_mul_right hd)

private theorem sq_impossible {d p : ℕ} (dd : d=4 ∨ d=8) (hp : p.Prime)
    (h1 : 15≤d*p → (d*p+1).Prime)
    (h2 : (d*p^2+1).Prime ∧ d*p^2%5≠1) (pp : 3≤p) : False := by
  rcases dd with rfl|rfl
  · by_cases five : 5∣p
    · have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp five
      subst p
      exact (by decide : ¬Nat.Prime 21) (h1 (by decide))
    · have pn : p%5≠0 := fun z => five (Nat.dvd_of_mod_eq_zero z)
      have hc : (4*p^2)%5=4 ∨ (4*p^2)%5=1 := by
        rw [pow_two, Nat.mul_mod, Nat.mul_mod p p]
        have pp' := Nat.mod_lt p (by decide : 0<5)
        interval_cases p%5 <;> simp_all
      rcases hc with hc|hc
      · have dv : 5∣4*p^2+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have ee := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) h2.1).mp dv
        nlinarith
      · exact h2.2 hc
  · by_cases three : 3∣p
    · have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp three
      subst p
      exact (by decide : ¬Nat.Prime 25) (h1 (by decide))
    · have pn : p%3≠0 := fun z => three (Nat.dvd_of_mod_eq_zero z)
      have hc : (8*p^2)%3=2 := by
        rw [pow_two, Nat.mul_mod, Nat.mul_mod p p]
        have pp' := Nat.mod_lt p (by decide : 0<3)
        interval_cases p%3 <;> simp_all
      have dv : 3∣8*p^2+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ee := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h2.1).mp dv
      nlinarith

/-- The nested-seed condition and the two neutral congruence conditions force
the odd part to be one, prime, or a prime square at the two low binary heights. -/
theorem prime_or_square {d b : ℕ} (dd : d=4 ∨ d=8) (bo : Odd b)
    (nested : ∀r s:ℕ,r.Prime → s.Prime → r∣b → s∣b → r<s → 15≤d*s → r∣s)
    (admit_layer : ∀j:ℕ,j∣b → j<b → 15≤d*j → (d*j+1).Prime ∧ d*j%5≠1) :
    b=1 ∨ b.Prime ∨ ∃p:ℕ,p.Prime ∧ b=p^2 := by
  by_cases unit : b=1
  · exact Or.inl unit
  right
  have bo' := Nat.odd_iff.mp bo
  have oddprime {p:ℕ} (hp:p.Prime) (hd:p∣b) : 3≤p := by
    have := hp.two_le
    by_contra! hn
    have pe : p=2 := by omega
    subst p
    exact (by omega : ¬ 2∣b) hd
  have unique {r s:ℕ} (pr:r.Prime) (ps:s.Prime) (rd:r∣b) (sd:s∣b) (rs:r<s) : False := by
    have := oddprime pr rd
    have hh : 15≤d*s := by rcases dd with rfl|rfl <;> omega
    exact (Nat.ne_of_lt rs) ((Nat.prime_dvd_prime_iff_eq pr ps).mp (nested r s pr ps rd sd rs hh))
  obtain ⟨r,pr,rd⟩ := Nat.exists_prime_and_dvd unit
  have ip : IsPrimePow b := by
    refine isPrimePow_iff_unique_prime_dvd.mpr ⟨r,⟨pr,rd⟩,?_⟩
    intro s hs
    rcases lt_trichotomy s r with lt|eq|gt
    · exact (unique hs.1 pr hs.2 rd lt).elim
    · exact eq
    · exact (unique pr hs.1 rd hs.2 gt).elim
  obtain ⟨p,k,hp,kn,rfl⟩ := (isPrimePow_nat_iff b).mp ip
  have pp := oddprime hp (dvd_pow_self p kn.ne')
  have k2 : k≤2 := by
    by_contra! hk
    have dv (i : ℕ) (hi:i≤2) : p^i∣p^k := pow_dvd_pow _ (by omega)
    have lt (i : ℕ) (hi:i≤2) : p^i<p^k := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 (hh : 15≤d*p) : (d*p+1).Prime :=
      (admit_layer p (by simpa using dv 1 (by decide)) (by simpa using lt 1 (by decide)) hh).1
    have hh : 15≤d*p^2 := by rcases dd with rfl|rfl <;> nlinarith
    exact sq_impossible dd hp h1 (admit_layer (p^2) (dv _ (by decide)) (lt _ (by decide)) hh) pp
  interval_cases k <;> simp_all

/-- A convenient interface for the core-specific neutral group theorem. Its
only outputs needed here are the roughness of B and the two congruence tests. -/
theorem of_neutral_layers {d b : ℕ} (dd : d=4 ∨ d=8) (bo : Odd b)
    (layers : ∀ n j : ℕ, 3≤n → Odd n → b=n*j → 15≤d*j →
      ∃B:ℕ, (2:ℕ)^(d*b)+1=(2^(d*j)+1)*B ∧
        (∀p:ℕ,p.Prime → p∣B → 2^(d*j)<p) ∧ (d*j+1).Prime ∧ d*j%5≠1) :
    b=1 ∨ b.Prime ∨ ∃p:ℕ,p.Prime ∧ b=p^2 := by
  have dp : 0<d := by rcases dd with rfl|rfl <;> decide
  have layer (j:ℕ) (jd:j∣b) (jt:j<b) (cut:15≤d*j) :
      ∃B:ℕ, (2:ℕ)^(d*b)+1=(2^(d*j)+1)*B ∧
        (∀p:ℕ,p.Prime → p∣B → 2^(d*j)<p) ∧ (d*j+1).Prime ∧ d*j%5≠1 := by
    obtain ⟨n,eq⟩ := jd
    have oddn := (Nat.odd_mul.mp (eq ▸ bo)).2
    have nn : 3≤n := by
      have oddn' := Nat.odd_iff.mp oddn
      by_contra! small
      have one : n=1 := by omega
      simp only [one,mul_one] at eq
      omega
    exact layers n j nn oddn (eq.trans (Nat.mul_comm _ _)) cut
  refine prime_or_square dd bo ?_ (fun j jd jt cut => (layer j jd jt cut).choose_spec.2.2)
  intro r s pr ps rd sd rs cut
  have sl : s<b := by
    have bp : 0<b := Odd.pos bo
    refine lt_of_le_of_ne (Nat.le_of_dvd bp sd) ?_
    rintro rfl
    exact rs.ne ((Nat.prime_dvd_prime_iff_eq pr ps).mp rd)
  obtain ⟨B,hseed,rough,_,_⟩ := layer s sd sl cut
  obtain ⟨i,ei⟩ := rd
  have oddi := (Nat.odd_mul.mp (ei ▸ bo)).2
  have dv := oddi.nat_add_dvd_pow_add_pow (2^(d*r):ℕ) 1
  rw [one_pow,←pow_mul,Nat.mul_assoc,←ei] at dv
  have dn := nested_exponents (Nat.mul_pos dp pr.pos) (Nat.mul_lt_mul_of_pos_left rs dp)
    hseed dv rough
  exact Nat.dvd_of_mul_dvd_mul_left dp dn

end LowHeightDivisors
namespace LowHeightDivisors

/-- At either of the two low even heights, the residual balance and abundance
bound force the odd part of the exponent to be a prime or its square, or one. -/
theorem residual {d b : ℕ} {P : Finset ℕ} (dd : d=4 ∨ d=8) (bo : Odd b)
    (hp : ∀q∈P,q.Prime∧q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ))
    (hb : (2^(d*b)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) :
    b=1 ∨ b.Prime ∨ ∃p:ℕ,p.Prime ∧ b=p^2 := by
  apply of_neutral_layers dd bo
  intro n j hn oddn bj cut
  have meq : n*(d*j)=d*b := by rw [bj]; ring
  have ev : Even (d*j) := by rcases dd with rfl|rfl <;> exact Even.mul_right (by decide) _
  by_contra denied
  apply ExponentGroups.incompatible (t:=d*j) hn oddn cut hp he (meq ▸ hb) hmass
  · intro S e sub dv bal
    exact EvenCoreLeft.left_spends_three ev (fun q hq => (hp q (sub hq)).1)
      (fun h => he 3 (sub h) (by decide)) dv bal
  · intro U B primeU split bal gain
    have tv := even_iff_two_dvd.mp ev
    obtain ⟨floor,pr,cg⟩ := SquareWrapperPrior.restrictions tv (by omega) hn primeU split bal gain
    exact denied ⟨B,meq ▸ split,(fun p pp pB => neutral_large (fun q v => (primeU q v).1)
      floor bal pp pB),pr,cg⟩

/-- At the exact odd powerful core 3⁷·139², a binary exponent 4b or 8b
with odd b has b prime or the square of one prime. -/
theorem unitary_perfect {n d b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^7*139^2 : ℕ))
    (dd : d=4 ∨ d=8) (bo : Odd b) (ex : n.factorization 2=d*b) :
    b.Prime ∨ ∃p:ℕ,p.Prime ∧ b=p^2 := by
  have dp : 0<d := by rcases dd with rfl|rfl <;> decide
  have ha : 0<n.factorization 2 := ex ▸ Nat.mul_pos dp (Odd.pos bo)
  have de := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at de
  rw [hc] at de
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := de
  obtain ⟨hpr,hout,eq⟩ := Core42255027.balance_of_test ha hp E
  have hps (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 := by
    have o := hout q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    exact ⟨(hpr q h).1,(hpr q h).2,o⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,em⟩ := Core3139Seed.residual ha hps eq
  have pp (q : ℕ) (h : q∈P) : q.Prime∧q≠2 := ⟨(hr q h).1,(hr q h).2.1⟩
  have ban (q : ℕ) (h : q∈P) : q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hf⟩ := hr q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf ⊢
    tauto
  obtain h|h := residual dd bo pp ban (ex ▸ eo) em
  · have cop : Nat.Coprime 2 (1565001*(∏q∈P,q)) := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro dv
      rcases Nat.prime_two.dvd_mul.mp dv with du|dv
      · exact (by decide : ¬2∣1565001) du
      · obtain ⟨q,hq,hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp dv
        exact (pp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pp q hq).1).mp hd).symm
    have use : 2^21∣2^(n.factorization 2+1)*(1565001*(∏q∈P,q)) := by
      rw [← Nat.mul_assoc,←en]
      exact (dvd_mul_left _ _).mul_right _
    have bound := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp
      ((cop.pow_left 21).dvd_of_dvd_mul_right use)
    rw [h,mul_one] at ex
    rcases dd with rfl|rfl <;> omega
  · exact h

end LowHeightDivisors

namespace LowHeightDivisors

/-- Congruence and primality tests for the square alternative above, with
r≥5 so that its smaller neutral split exceeds the analytic cutoff. -/
theorem square_restrictions {d r : ℕ} {P : Finset ℕ} (dd : d=4 ∨ d=8)
    (pr : r.Prime) (rlo : 5≤r)
    (hp : ∀q∈P,q.Prime∧q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ))
    (hb : (2^(d*r^2)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) :
    (d*r+1).Prime ∧
      (d=4 → r%15=7 ∨ r%15=13) ∧ (d=8 → r=5 ∨ r%15=11 ∨ r%15=14) := by
  have ev : Even (d*r) := by rcases dd with rfl|rfl <;> exact Even.mul_right (by decide) _
  have et := even_iff_two_dvd.mp ev
  have cut : 16≤d*r := by rcases dd with rfl|rfl <;> omega
  have eq : r*(d*r)=d*r^2 := by ring
  have facts : (d*r+1).Prime ∧ d*r%5≠1 := by
    by_contra denied
    apply ExponentGroups.incompatible (t:=d*r) (by omega : 3≤r) (pr.odd_of_ne_two (by omega))
      (by omega) hp he (eq ▸ hb) hmass
    · intro S e sub dvd bal
      exact EvenCoreLeft.left_spends_three ev (fun q hq => (hp q (sub hq)).1)
        (fun h => he 3 (sub h) (by decide)) dvd bal
    · exact fun _ _ pp seed bal gain => denied (SquareWrapperPrior.restrictions et cut (by omega) pp seed bal gain).2
  have three : ¬3∣d*r+1 := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) facts.1).mp dv
    omega
  have five : ¬5∣d*r+1 := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) facts.1).mp dv
    omega
  have r3 : ¬3∣r := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp dv
    omega
  have r5 : 5∣r → r=5 := fun dv =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dv).symm
  obtain ⟨prime,mod5⟩ := facts
  let s := r%15
  have eq3 : s≡r [MOD 3] := Nat.ModEq.of_dvd (by decide : 3∣15) (Nat.mod_modEq r 15)
  have eq5 : s≡r [MOD 5] := Nat.ModEq.of_dvd (by decide : 5∣15) (Nat.mod_modEq r 15)
  have lift (m x y : ℕ) (mh : x≡y [MOD m]) (hd : m∣x) : m∣y := by
    exact Nat.modEq_zero_iff_dvd.mp (mh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have s3 : ¬3∣s := fun hd => r3 (lift _ _ _ eq3 hd)
  have s5 : 5∣s → r=5 := fun hd => r5 (lift _ _ _ eq5 hd)
  have d3 : ¬3∣d*s+1 := fun hd => three (lift _ _ _ ((eq3.mul_left d).add_right 1) hd)
  have d5 : ¬5∣d*s+1 := fun hd => five (lift _ _ _ ((eq5.mul_left d).add_right 1) hd)
  have er : d*s%5=d*r%5 := eq5.mul_left d
  have dm : d*s%5≠1 := fun h => mod5 (er.symm.trans h)
  have sb : s<15 := Nat.mod_lt _ (by decide)
  change _ ∧ (d=4 → s=7 ∨ s=13) ∧ (d=8 → r=5 ∨ s=11 ∨ s=14)
  refine ⟨prime,?_,?_⟩
  · rintro rfl
    have sn5 : ¬5∣s := by
      intro hd
      obtain rfl := s5 hd
      exact three (by decide)
    interval_cases s <;> first
      | exact (s3 (by decide)).elim
      | exact (sn5 (by decide)).elim
      | exact (d3 (by decide)).elim
      | exact (d5 (by decide)).elim
      | exact (dm (by decide)).elim
      | decide
  · rintro rfl
    interval_cases s <;> first
      | exact (s3 (by decide)).elim
      | exact Or.inl (s5 (by decide))
      | exact (d3 (by decide)).elim
      | exact (d5 (by decide)).elim
      | exact (dm (by decide)).elim
      | exact Or.inr (by decide)

end LowHeightDivisors

namespace NeutralSquareWrapper

private theorem member {a q : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (hq : q.Prime) (h2 : q ≠ 2) (hD : ¬q ∣ 1565001)
    (h : q ∣ (2^a+1)*2^21*(∏ p ∈ P,(p+1))) : q ∈ P := by
  rw [E] at h
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))).elim
    · exact (hD h).elim
  · obtain ⟨r,hr,hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hp r hr).1).mp hd]

private theorem square_excess {a p d L : ℕ} {P : Finset ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬p ∣ d) (hP : ∀ q ∈ P,q.Prime) (E : L=2^(a+1)*d*(∏ q ∈ P,q)) : ¬p*p ∣ L := by
  intro hd
  rw [E] at hd
  have hc : p.Coprime (2^(a+1)*d) :=
    (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _).mul_right (hp.coprime_iff_not_dvd.mpr hpd)
  have hs : p*p ∣ ∏ q ∈ P,q := (hc.mul_left hc).dvd_of_dvd_mul_left hd
  have hmem : p ∈ P := by
    obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((dvd_mul_right p p).trans hs)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hdq]
  rw [← Finset.mul_prod_erase P (fun q => q) hmem] at hs
  have hrem := Nat.dvd_of_mul_dvd_mul_left hp.pos hs
  obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrem
  exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hp (hP q (Finset.mem_of_mem_erase hq))).mp hdq).symm



/-- The neutral split gives the reciprocal interval used in both local estimates. -/
theorem neutral_data {m t B : ℕ} {U : Finset ℕ}
    (res : t % 60 = 28 ∨ t % 60 = 52) (hm : 3 ≤ m)
    (hp : ∀ q ∈ U, q.Prime ∧ q ≠ 2)
    (seed : 2^(m*t)+1=(2^t+1)*B) (bal : B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q)
    (gain : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) :
    (∀ q ∈ U, 2^t < q) ∧
    (∏ q ∈ U, (1 + 1 / (q : ℚ))) = (1+1/(2^t : ℚ))/(1+1/((2^t : ℚ)^m)) := by
  have even : 2 ∣ t := by omega
  refine ⟨(SquareWrapperPrior.restrictions even (by omega) hm hp seed bal gain).1, ?_⟩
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

/-- At any such split divisible by four, at least one of 3 and 5 divides t. -/
theorem three_or_five (eliminate : ∀ {t m B : ℕ} {U : Finset ℕ},
    (t%60=28 ∨ t%60=52) → (3 ≤ m) → Odd m → (∀q∈U,q.Prime ∧ q≠2) →
    2^(m*t)+1=(2^t+1)*B → (B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q) →
    (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False) {m t B : ℕ} {U : Finset ℕ}
    (ht : 16 ≤ t) (four : 4 ∣ t) (hm : 3 ≤ m) (om : Odd m)
    (hp : ∀ q ∈ U, q.Prime ∧ q ≠ 2)
    (seed : 2^(m*t)+1=(2^t+1)*B) (bal : B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q)
    (gain : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : 3 ∣ t ∨ 5 ∣ t := by
  obtain ⟨_,pt,test⟩ := SquareWrapperPrior.restrictions ((by decide : 2∣4).trans four) ht hm hp seed bal gain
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

theorem no_square {d r : ℕ} {P : Finset ℕ} (eliminate : ∀ {t m B : ℕ} {U : Finset ℕ},
    (t%60=28 ∨ t%60=52) → (3 ≤ m) → Odd m → (∀q∈U,q.Prime ∧ q≠2) →
    2^(m*t)+1=(2^t+1)*B → (B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q) →
    (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False)
    (dd : d=4 ∨ d=8) (pr : r.Prime) (ro : Odd r)
    (hp : ∀q∈P,q.Prime ∧ q≠2) (he : ∀q∈P,q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ))
    (E : (2^(d*r^2)+1)*2^21*(∏q∈P,(q+1))=2^(d*r^2+1)*1565001*(∏q∈P,q))
    (hb : (2^(d*r^2)+1)*(∏q∈P,ordCompl[2](q+1))=1565001*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(2097152/1565001)) : False := by
  have seed {p : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬p∣1565001)
      (dv : p∣2^(d*r^2)+1) : p∈P := member hp E pp p2 pd ((dv.mul_right _).mul_right _)
  have shift {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬p∣1565001)
      (mem : q∈P) (dv : p∣q+1) : p∈P :=
    member hp E pp p2 pd ((dv.trans (Finset.dvd_prod_of_mem (fun i=>i+1) mem)).mul_left _)
  have excess {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬p∣1565001)
      (mem : q∈P) (dv : p*p∣q+1) : False :=
    square_excess pp p2 pd (fun u h => (hp u h).1) E ((dv.trans (Finset.dvd_prod_of_mem (fun i=>i+1) mem)).mul_left _)
  by_cases tiny : r<5
  · have h2 := pr.two_le
    have parity := Nat.odd_iff.mp ro
    have eq : r=3 := by omega
    subst r
    rcases dd with rfl|rfl
    · exact excess (p:=11) (by decide) (by decide) (by decide)
        (seed (p:=241) (by norm_num1) (by decide) (by decide) (by decide)) (by decide)
    · exact excess (p:=7) (by decide) (by decide) (by decide)
        (seed (p:=97) (by norm_num1) (by decide) (by decide) (by decide)) (by decide)
  have facts := LowHeightDivisors.square_restrictions dd pr (by omega) hp he hb hmass
  have residue : (d*r)%60=28 ∨ (d*r)%60=52 := by
    rcases dd with rfl|rfl
    · have hr := facts.2.1 rfl
      omega
    · rcases facts.2.2 rfl with rfl | hr | hr
      · have z := seed (p:=1601) (by norm_num1) (by decide) (by decide) (by decide)
        have j := shift (p:=89) (by norm_num1) (by decide) (by decide) z (by decide)
        exact False.elim (he 5 (shift (p:=5) (by decide) (by decide) (by decide) j (by decide)) (by decide))
      · omega
      · omega
  have ev : Even (d*r) := by rcases dd with rfl|rfl <;> exact Even.mul_right (by decide) _
  have eq : r*(d*r)=d*r^2 := by ring
  apply ExponentGroups.incompatible (t:=d*r) (by omega : 3≤r) ro (by omega) hp he (eq ▸ hb) hmass
  · intro T z sub dv bal
    exact EvenCoreLeft.left_spends_three ev (fun q h => (hp q (sub h)).1)
      (fun h => he 3 (sub h) (by decide)) dv bal
  · exact fun _ _ pp seed bal gain => eliminate residue (by omega) ro pp seed bal gain

theorem prime_of_neutral
    (eliminate : ∀ {t m B : ℕ} {U : Finset ℕ},
    (t%60=28 ∨ t%60=52) → (3 ≤ m) → Odd m → (∀q∈U,q.Prime ∧ q≠2) →
    2^(m*t)+1=(2^t+1)*B → (B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q) →
    (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False) {n d b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^7*139^2 : ℕ))
    (dd : d=4 ∨ d=8) (bo : Odd b) (ex : n.factorization 2=d*b) : b.Prime := by
  have dp : 0<d := by rcases dd with rfl|rfl <;> decide
  have ha : 0<n.factorization 2 := ex ▸ Nat.mul_pos dp (Odd.pos bo)
  have de := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at de
  rw [hc] at de
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := de
  obtain ⟨hpr,hout,eq⟩ := Core42255027.balance_of_test ha hp E
  have hps (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 := by
    have o := hout q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    exact ⟨(hpr q h).1,(hpr q h).2,o⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,em⟩ := Core3139Seed.residual ha hps eq
  have pp (q : ℕ) (h : q∈P) : q.Prime∧q≠2 := ⟨(hr q h).1,(hr q h).2.1⟩
  have ban (q : ℕ) (h : q∈P) : q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hf⟩ := hr q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf ⊢
    tauto
  have shape := LowHeightDivisors.unitary_perfect hn hc dd bo ex
  rcases shape with prime | ⟨r,pr,eqr⟩
  · exact prime
  · subst b
    have rodd : Odd r := by simpa [sq] using (Nat.odd_mul.mp (by simpa [sq] using bo : Odd (r*r))).1
    exact False.elim (no_square eliminate dd pr rodd pp ban (ex ▸ en) (ex ▸ eo) em)

end NeutralSquareWrapper


namespace SquareFreeOddPart

theorem no_neutral : (∀ {t m B : ℕ} {U : Finset ℕ},
    (t%60=28 ∨ t%60=52) → (3 ≤ m) → Odd m → (∀q∈U,q.Prime ∧ q≠2) →
    2^(m*t)+1=(2^t+1)*B → (B*(∏q∈U,ordCompl[2](q+1))=∏q∈U,q) →
    (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False) := by
  intro t m B U residue hm _ hp seed bal gain
  obtain ⟨floor,ratio⟩ := NeutralSquareWrapper.neutral_data residue hm hp seed bal gain
  have lower : 768 ≤ 2^t := calc
    768 ≤ 2^10 := by decide
    _ ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  rcases residue with r | r
  · exact HeightTwoNeutral28.excluded r rfl lower hm hp floor bal (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ratio)
  · exact HeightTwoNeutral52.excluded r rfl lower hm hp floor bal (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ratio)

/-- At the exact odd powerful core 3⁷·139², the odd part of the exponent of
two is prime when the exponent has 2-adic valuation two or three. -/
theorem exponent {n d b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^7*139^2 : ℕ))
    (dd : d = 4 ∨ d = 8) (bo : Odd b) (ex : n.factorization 2=d*b) : b.Prime :=
  NeutralSquareWrapper.prime_of_neutral no_neutral hn hc dd bo ex

end SquareFreeOddPart
/- Binary exponent 4 modulo 8 at the core 3⁷·139². The fixed-block
balance is from R2.H2.R10. The square-capacity observation used by the
finite chains also appears in @andershfranzen's PR 40380. -/
namespace HeightTwoBridge

private theorem member {a q : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (hq : q.Prime) (h2 : q ≠ 2) (hD : ¬q ∣ 1565001)
    (h : q ∣ (2^a+1)*2^21*(∏ p ∈ P,(p+1))) : q ∈ P := by
  rw [E] at h
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))).elim
    · exact (hD h).elim
  · obtain ⟨r,hr,hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hp r hr).1).mp hd]

private theorem seventeen {a : ℕ} (hm : a%8=4) : 17 ∣ 2^a+1 := by
  have he : a=4*(2*(a/8)+1) := by omega
  rw [he, pow_mul,show (17:ℕ)=2^4+1 by decide]
  have ho : Odd (2*(a/8)+1) := ⟨a/8,by omega⟩
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2^4) 1

private theorem square_excess {a : ℕ} {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q≠2)
    (E : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)) :
    ¬11*11 ∣ (2^a+1)*2^21*(∏ p ∈ P,(p+1)) := by
  intro h
  rw [E] at h
  have h11 : Nat.Prime 11 := by decide
  have hc : Nat.Coprime 11 (2^(a+1)*1565001) :=
    (((Nat.coprime_primes h11 Nat.prime_two).mpr (by decide)).pow_right _).mul_right (by decide)
  have hs := (hc.mul_left hc).dvd_of_dvd_mul_left h
  have hm : 11 ∈ P := by
    obtain ⟨q,hq,hd⟩ := (h11.prime.dvd_finsetProd_iff _).mp ((dvd_mul_right 11 11).trans hs)
    rwa [(Nat.prime_dvd_prime_iff_eq h11 (hp q hq).1).mp hd]
  rw [← Finset.mul_prod_erase P (fun q => q) hm] at hs
  have hrem := Nat.dvd_of_mul_dvd_mul_left h11.pos hs
  obtain ⟨q,hq,hd⟩ := (h11.prime.dvd_finsetProd_iff _).mp hrem
  exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq h11 (hp q (Finset.mem_of_mem_erase hq)).1).mp hd).symm

/-- The fixed block plus 17 excludes a=4,12,20. The remaining four
exponents below 60 respectively overdraw 11,11,5,19. -/
theorem small {a : ℕ} {P : Finset ℕ} (hm : a%8=4)
    (hp : ∀ q ∈ P,q.Prime ∧ q≠2) (h5 : 5∉P) (h19 : 19∉P)
    (E : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)) :
    60≤a := by
  have seed {p : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬ p∣1565001)
      (h : p∣2^a+1) : p∈P := member hp E pp p2 pd ((h.mul_right _).mul_right _)
  have shift {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬ p∣1565001)
      (hq : q∈P) (h : p∣q+1) : p∈P :=
    member hp E pp p2 pd ((h.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  have sq {q : ℕ} (hq : q∈P) (h : 11*11∣q+1) : False :=
    square_excess hp E ((h.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  have h17 := seed (p:=17) (by decide) (by decide) (by decide) (seventeen hm)
  have hcop : Nat.Coprime 2 (1565001*(∏ q ∈ P,q)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hd|hd
    · exact (by decide : ¬2 ∣ (1565001:ℕ)) hd
    · obtain ⟨q,hq,ht⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
      exact (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hq).1).mp ht).symm
  have ht : 2 ∣ (∏ p ∈ P, (p+1)) :=
    (by decide : 2 ∣ 17+1).trans (Finset.dvd_prod_of_mem (fun q => q+1) h17)
  have hlen : 21≤a := by
    have hnum : (2:ℕ)^22 ∣ 2^(a+1)*(1565001*(∏ p ∈ P,p)) := by
      rw [←Nat.mul_assoc,←E,mul_assoc]
      exact (Nat.mul_dvd_mul (dvd_refl (2^21)) ht).mul_left _
    have hh := (hcop.pow_left 22).dvd_of_dvd_mul_right hnum
    have := (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hh)
    omega
  by_contra! hlt
  have ha : a=28 ∨ a=36 ∨ a=44 ∨ a=52 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have h := seed (p:=15790321) (by norm_num1) (by decide) (by decide) (by decide)
    have h' := shift (p:=5801) (by norm_num1) (by decide) (by decide) h (by decide)
    exact sq (shift (p:=967) (by norm_num1) (by decide) (by decide) h' (by decide)) (by decide)
  · exact sq (seed (p:=241) (by norm_num1) (by decide) (by decide) (by decide)) (by decide)
  · have h := seed (p:=353) (by norm_num1) (by decide) (by decide) (by decide)
    have h' := shift (p:=59) (by norm_num1) (by decide) (by decide) h (by decide)
    exact h5 (shift (by decide) (by decide) (by decide) h' (by decide))
  · have h := seed (p:=858001) (by norm_num1) (by decide) (by decide) (by decide)
    exact h19 (shift (by decide) (by decide) (by decide) h (by decide))


end HeightTwoBridge

namespace HeightTwoLower148

/- Lucas certificates use the binary exponentiation helper already employed
in the R10 Fermat-divisor certificates. The fixed-factor shift rule is the
same as in HeightTwoBridge. @adammcarter’s accepted R1.H2.R1.H1.R1.H1.R1
contains the paths at bases 20,28,76,116 and 124, respectively near lines
6174,6254,6591,6772,6858, for a different powerful core. The 92-chain through 97,591,777 and 48,795,889
also appears in @adammcarter’s accepted R1.H2.R1.H1.R1.H1.R1.H1.R1,
lines 6333–6345. For the present double core the last shift forces the
already spent prime 5. -/

private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply lucas_factors 2931542417 3 [2,2,2,2,11,1913,8707]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply lucas_factors 291280009243618888211558641 17 [2,2,2,2,3,5,23,89,353,397,683,2113,2931542417]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_2931542417
  · decide +kernel
  · decide +kernel

private theorem prime_1016581 : Nat.Prime 1016581 := by
  apply lucas_factors 1016581 2 [2,2,3,5,16943]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_97591777 : Nat.Prime 97591777 := by
  apply lucas_factors 97591777 7 [2,2,2,2,2,3,1016581]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1016581
  · decide +kernel
  · decide +kernel

private theorem prime_48795889 : Nat.Prime 48795889 := by
  apply lucas_factors 48795889 17 [2,2,2,2,3,1016581]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1016581
  · decide +kernel
  · decide +kernel

private theorem prime_59393 : Nat.Prime 59393 := by
  apply lucas_factors 59393 5 [2,2,2,2,2,2,2,2,2,2,2,29]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_290657 : Nat.Prime 290657 := by
  apply lucas_factors 290657 3 [2,2,2,2,2,31,293]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_61681 : Nat.Prime 61681 := by
  apply lucas_factors 61681 29 [2,2,2,2,3,5,257]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_30841 : Nat.Prime 30841 := by
  apply lucas_factors 30841 7 [2,2,2,3,5,257]
  · decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem member {a q : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (hq : q.Prime) (h2 : q ≠ 2) (hD : ¬q ∣ 1565001)
    (h : q ∣ (2^a+1)*2^21*(∏ p ∈ P,(p+1))) : q ∈ P := by
  rw [E] at h
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))).elim
    · exact (hD h).elim
  · obtain ⟨r,hr,hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hp r hr).1).mp hd]


private theorem square_excess {a p : ℕ} (pp : p.Prime) (p2 : p≠2) (pD : ¬p∣1565001) {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q≠2)
    (E : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)) :
    ¬p*p ∣ (2^a+1)*2^21*(∏ p ∈ P,(p+1)) := by
  intro h
  rw [E] at h
  have hc : Nat.Coprime p (2^(a+1)*1565001) :=
    (((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_right _).mul_right (pp.coprime_iff_not_dvd.mpr pD)
  have hs := (hc.mul_left hc).dvd_of_dvd_mul_left h
  have hm : p ∈ P := by
    obtain ⟨q,hq,hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp ((dvd_mul_right p p).trans hs)
    rwa [(Nat.prime_dvd_prime_iff_eq pp (hp q hq).1).mp hd]
  rw [← Finset.mul_prod_erase P (fun q => q) hm] at hs
  have hrem := Nat.dvd_of_mul_dvd_mul_left pp.pos hs
  obtain ⟨q,hq,hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp hrem
  exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq pp (hp q (Finset.mem_of_mem_erase hq)).1).mp hd).symm

/-- At height two, every one of the first ten odd primes is forbidden throughout the odd part of the exponent. -/
theorem rough_residual {a r : ℕ} {P : Finset ℕ} (hm : a%8=4)
    (hp : ∀q∈P,q.Prime ∧ q≠2)
    (h5 : 5∉P) (h19 : 19∉P)
    (E : (2^a+1)*2^21*(∏p∈P,(p+1))=2^(a+1)*1565001*(∏p∈P,p))
    (hr : r∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ)) : ¬r∣a/4 := by
  rintro ⟨k,hk⟩
  have oddPart : Odd (a/4) := ⟨a/8,by omega⟩
  rw [hk] at oddPart
  have hok : Odd k := (Nat.odd_mul.mp oddPart).2
  have he : a=(4*r)*k := by calc
    a=4*(a/4) := by omega
    _=4*(r*k) := congrArg (4*·) hk
    _=(4*r)*k := by ac_rfl
  have transfer : 2^(4*r)+1∣2^a+1 := by
    rw [he,pow_mul (2:ℕ) (4*r) k]
    simpa only [one_pow] using hok.nat_add_dvd_pow_add_pow (2^(4*r):ℕ) 1
  have seed {p : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬ p∣1565001)
      (h : p∣2^a+1) : p∈P := member hp E pp p2 pd ((h.mul_right _).mul_right _)
  have shift {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : ¬ p∣1565001)
      (hq : q∈P) (h : p∣q+1) : p∈P :=
    member hp E pp p2 pd ((h.trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)
  have square {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pD : ¬p∣1565001)
      (hq : q∈P) (h : p*p∣q+1) : False :=
    square_excess pp p2 pD hp E ((h.trans (Finset.dvd_prod_of_mem (fun x=>x+1) hq)).mul_left _)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have div : 241∣(2:ℕ)^(4*3)+1 := by decide
    have m0 := seed (p:=241) (by norm_num1) (by decide) (by decide) (div.trans transfer)
    exact square (p:=11) (by decide) (by decide) (by decide) m0 (by decide)
  · have div : 61681∣(2:ℕ)^(4*5)+1 := by decide
    have m0 := seed (p:=61681) (prime_61681) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=30841) (prime_30841) (by decide) (by decide) m0 (by decide)
    have m2 := shift (p:=2203) (by norm_num1) (by decide) (by decide) m1 (by decide)
    have m3 := shift (p:=19) (by norm_num1) (by decide) (by decide) m2 (by decide)
    exact h19 m3
  · have div : 15790321∣(2:ℕ)^(4*7)+1 := by decide
    have m0 := seed (p:=15790321) (by norm_num1) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=5801) (by norm_num1) (by decide) (by decide) m0 (by decide)
    have m2 := shift (p:=967) (by norm_num1) (by decide) (by decide) m1 (by decide)
    exact square (p:=11) (by decide) (by decide) (by decide) m2 (by decide)
  · have div : 353∣(2:ℕ)^(4*11)+1 := by decide
    have m0 := seed (p:=353) (by norm_num1) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=59) (by norm_num1) (by decide) (by decide) m0 (by decide)
    have m2 := shift (p:=5) (by norm_num1) (by decide) (by decide) m1 (by decide)
    exact h5 m2
  · have div : 858001∣(2:ℕ)^(4*13)+1 := by decide
    have m0 := seed (p:=858001) (by norm_num1) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=19) (by norm_num1) (by decide) (by decide) m0 (by decide)
    exact h19 m1
  · have div : 17*17∣(2:ℕ)^(4*17)+1 := by decide
    exact square_excess (p:=17) (by decide) (by decide) (by decide) hp E
      (((div.trans transfer).mul_right _).mul_right _)
  · have div : 1217∣(2:ℕ)^(4*19)+1 := by decide
    have m0 := seed (p:=1217) (by norm_num1) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=29) (by norm_num1) (by decide) (by decide) m0 (by decide)
    have m2 := shift (p:=5) (by norm_num1) (by decide) (by decide) m1 (by decide)
    exact h5 m2
  · have div : 291280009243618888211558641∣(2:ℕ)^(4*23)+1 := by decide
    have m0 := seed (p:=291280009243618888211558641) (prime_291280009243618888211558641) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=97591777) (prime_97591777) (by decide) (by decide) m0 (by decide)
    have m2 := shift (p:=48795889) (prime_48795889) (by decide) (by decide) m1 (by decide)
    have m3 := shift (p:=5) (by norm_num1) (by decide) (by decide) m2 (by decide)
    exact h5 m3
  · have div : 59393∣(2:ℕ)^(4*29)+1 := by decide
    have m0 := seed (p:=59393) (prime_59393) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=19) (by norm_num1) (by decide) (by decide) m0 (by decide)
    exact h19 m1
  · have div : 290657∣(2:ℕ)^(4*31)+1 := by decide
    have m0 := seed (p:=290657) (prime_290657) (by decide) (by decide) (div.trans transfer)
    have m1 := shift (p:=193) (by norm_num1) (by decide) (by decide) m0 (by decide)
    have m2 := shift (p:=97) (by norm_num1) (by decide) (by decide) m1 (by decide)
    exact square (p:=7) (by decide) (by decide) (by decide) m2 (by decide)

/-- An equivalent divisor formulation for candidate unitary-perfect integers. -/
theorem rough_unitary_perfect {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (∏p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p)
        =(3^7*139^2:ℕ)) (hm : n.factorization 2%8=4)
    (hr : r∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ)) : ¬r∣n.factorization 2/4 := by
  have ha : 0<n.factorization 2 := by omega
  have de := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at de
  rw [core] at de
  obtain ⟨_,_,S,_,hmem,E0,_,_⟩ := de
  obtain ⟨pr,other,E⟩ := Core42255027.balance_of_test ha hmem E0
  have hp (p : ℕ) (m : p∈S) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 := by
    have ne := other p m
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    exact ⟨(pr p m).1,(pr p m).2,ne⟩
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  obtain ⟨_,_,hrest,hnat,_,_⟩ := Core3139Seed.residual ha hp E
  have hb (q : ℕ) (hq : q∈P) : q∉({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hF⟩ := hrest q hq
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hF ⊢
    tauto
  exact rough_residual hm (fun q h => ⟨(hrest q h).1,(hrest q h).2.1⟩) (fun u => hb 5 u (by decide)) (fun u => hb 19 u (by decide)) hnat hr


private theorem smallest_prime_bound {k : ℕ} (hk : 1<k) (ho : Odd k)
    (ban : ∀r∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ), ¬r∣k) : 37≤k := by
  by_contra! h
  have hm : k.minFac < 37 := lt_of_le_of_lt (Nat.minFac_le (by omega)) h
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have table : ∀p : Fin 37, p.val.Prime →
      p.val=2 ∨ p.val∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ) := by decide +kernel
  rcases table ⟨k.minFac,hm⟩ hp with ht|hz
  · change k.minFac=2 at ht
    exact ho.not_two_dvd_nat (ht ▸ Nat.minFac_dvd k)
  · exact ban _ hz (Nat.minFac_dvd k)

/-- The roughness conclusion and the fixed initial exponent exclusion imply 148 ≤ a. -/
theorem lower_residual {a : ℕ} {P : Finset ℕ} (hm : a%8=4)
    (hp : ∀q∈P,q.Prime ∧ q≠2)
    (h5 : 5∉P) (h19 : 19∉P)
    (E : (2^a+1)*2^21*(∏p∈P,(p+1))=2^(a+1)*1565001*(∏p∈P,p)) : 148≤a := by
  have h60 := HeightTwoBridge.small hm hp h5 h19 E
  have odd : Odd (a/4) := ⟨a/8,by omega⟩
  have h := smallest_prime_bound (by omega : 1<a/4) odd
    (fun _ mem => rough_residual hm hp h5 h19 E mem)
  omega

/-- At the odd powerful core 3⁷·139² a binary exponent congruent to four
modulo eight is at least 148. -/
theorem unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (∏p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p)
        =(3^7*139^2:ℕ)) (hm : n.factorization 2%8=4) : 148≤n.factorization 2 := by
  have ha : 0<n.factorization 2 := by omega
  have de := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at de
  rw [core] at de
  obtain ⟨_,_,S,_,hmem,E0,_,_⟩ := de
  obtain ⟨pr,other,E⟩ := Core42255027.balance_of_test ha hmem E0
  have hp (p : ℕ) (m : p∈S) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 := by
    have ne := other p m
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    exact ⟨(pr p m).1,(pr p m).2,ne⟩
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  obtain ⟨_,_,hrest,hnat,_,_⟩ := Core3139Seed.residual ha hp E
  have hb (q : ℕ) (hq : q∈P) : q∉({3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hF⟩ := hrest q hq
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hF ⊢
    tauto
  exact lower_residual hm (fun q h => ⟨(hrest q h).1,(hrest q h).2.1⟩) (fun u => hb 5 u (by decide)) (fun u => hb 19 u (by decide)) hnat

end HeightTwoLower148

namespace LowPrimeReduction

/-- The support test in the project parent has the same low-height restriction
as an actual unitary-perfect number. At height two the smaller prime is ≥37. -/
theorem balance_prime {a d b : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hd : d=4 ∨ d=8) (odd : Odd b) (eq : a=d*b)
    (hp : ∀q∈S,q.Prime∧q≠2) (hout : ∀q∈S,q∉({3,139}:Finset ℕ))
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏q∈S,(q+1))=2^(a+1)*(3^7*139^2)*(∏q∈S,q)) :
    b.Prime ∧ (d=4 → 37≤b) := by
  have hps (q : ℕ) (h : q∈S) : q.Prime∧q≠2∧q≠3∧q≠139 := by
    have out := hout q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
    exact ⟨(hp q h).1,(hp q h).2,out⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,em⟩ := Core3139Seed.residual ha hps E
  have pp (q : ℕ) (h : q∈P) : q.Prime∧q≠2 := ⟨(hr q h).1,(hr q h).2.1⟩
  have ban (q : ℕ) (h : q∈P) : q∉({3,5,19,23,137,139,151,547,4831,9661}:Finset ℕ) := by
    obtain ⟨_,_,h3,h139,hf⟩ := hr q h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf ⊢
    tauto
  constructor
  · rcases LowHeightDivisors.residual hd odd pp ban (eq ▸ eo) em with tiny|done|⟨r,pr,rr⟩
    · have cop : Nat.Coprime 2 (1565001*(∏q∈P,q)) := (by decide : Nat.Coprime 2 1565001).mul_right
        (Nat.coprime_prod_right_iff.mpr fun q hq => (Nat.coprime_primes Nat.prime_two (pp q hq).1).mpr (pp q hq).2.symm)
      have use : 2^21∣2^(a+1)*(1565001*(∏q∈P,q)) := by
        rw [←Nat.mul_assoc,←en]
        exact (dvd_mul_left _ _).mul_right _
      have bound := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp
        ((cop.pow_left 21).dvd_of_dvd_mul_right use)
      rw [tiny,mul_one] at eq
      rcases hd with rfl|rfl <;> omega
    · exact done
    · subst b
      have ro := (Nat.odd_mul.mp (by simpa [sq] using odd : Odd (r*r))).1
      exact False.elim (NeutralSquareWrapper.no_square SquareFreeOddPart.no_neutral hd pr ro pp ban (eq ▸ en) (eq ▸ eo) em)
  · rintro rfl
    have ob := Nat.odd_iff.mp odd
    have lo := HeightTwoLower148.lower_residual (by omega : a%8=4) pp
      (fun h => ban 5 h (by decide)) (fun h => ban 19 h (by decide)) en
    omega

end LowPrimeReduction

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3

def H1 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (Odd a ∧ a.Prime) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

def H2 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (14≤a.factorization 2 ∧ a=2^(a.factorization 2)) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

def H3 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (∃ r : ℕ, Odd r ∧ r.Prime ∧ 37≤r ∧ a=4*r) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

def H4 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (∃ r : ℕ, Odd r ∧ r.Prime ∧ a=8*r) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

/-- Separate odd primes, high pure powers, and the two low heights with prime odd part. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H1 := by
  intro h1 h2 h3 h4
  apply (((h1.union h2).union h3).union h4).subset
  intro a hw
  obtain ⟨shape,rest⟩ := hw
  rcases shape with prime | htwo | hthree | high
  · exact Or.inl (Or.inl (Or.inl ⟨prime,rest⟩))
  · have original := rest
    obtain ⟨lower,S,_,_,hs,E⟩ := rest
    have hp : 0<a := by omega
    let b := ordCompl[2] a
    have odd : Odd b := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two hp.ne' (even_iff_two_dvd.mp ev))
    have eq : a=4*b := by
      have p := Nat.ordProj_mul_ordCompl_eq_self a 2
      change 2^a.factorization 2 * b=a at p
      simpa [htwo] using p.symm
    obtain ⟨pp,hout,E'⟩ := Core42255027.balance_of_test hp hs E
    have pr := LowPrimeReduction.balance_prime hp (Or.inl rfl) odd eq pp hout E'
    exact Or.inl (Or.inr ⟨⟨b,odd,pr.1,pr.2 rfl,eq⟩,original⟩)
  · have original := rest
    obtain ⟨lower,S,_,_,hs,E⟩ := rest
    have hp : 0<a := by omega
    let b := ordCompl[2] a
    have odd : Odd b := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two hp.ne' (even_iff_two_dvd.mp ev))
    have eq : a=8*b := by
      have p := Nat.ordProj_mul_ordCompl_eq_self a 2
      change 2^a.factorization 2 * b=a at p
      simpa [hthree] using p.symm
    obtain ⟨pp,hout,E'⟩ := Core42255027.balance_of_test hp hs E
    have pr := LowPrimeReduction.balance_prime hp (Or.inr rfl) odd eq pp hout E'
    exact Or.inr ⟨⟨b,odd,pr.1,eq⟩,original⟩
  · exact Or.inl (Or.inl (Or.inr ⟨high,rest⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3
