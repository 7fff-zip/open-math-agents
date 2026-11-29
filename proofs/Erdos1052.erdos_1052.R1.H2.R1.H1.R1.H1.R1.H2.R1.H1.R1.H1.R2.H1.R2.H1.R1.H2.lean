import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1

/-! A finite search on the least remaining prime in the eleven-anchor balance. -/

namespace ElevenBalance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1

private lemma terminal_bound {T : Finset ℕ} {F : List ℕ} {k B : ℕ}
    (positive : 2 ≤ B) (floor : ∀ p ∈ T, B ≤ p)
    (pr : ∀ p ∈ T, p.Prime ∧ 13 < p) (fpr : ∀ p ∈ F, Nat.Prime p)
    (unique : ∀ q ∈ T, ∀ i ∈ T, ∀ j ∈ T, q ∣ i+1 → q ∣ j+1 → i=j)
    (div : (∏ p∈T, (p+1)) ∣ 2^k * F.prod * ∏ p∈T, p) :
    (∑ p∈T, 1/((p:ℚ)+1)) ≤ (2*F.length+8:ℚ)/(B-1) := by
  classical
  let E := T.filter (fun p => ¬ ∃ q∈T, q ∣ p+1)
  have sub : E ⊆ T := Finset.filter_subset _ _
  have child : ∀ i∈T \ E, ∃ q∈T, q ∣ i+1 := by
    intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hi
    by_contra h
    exact he (Finset.mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨w,charge,pot,_,_⟩ := leaf_cap T E sub pr child unique
  let M := E.filter (fun p => ∃ e : ℕ, p+1=2^e)
  let P := E \ M
  have msub : M ⊆ E := Finset.filter_subset _ _
  have psub : P ⊆ E := Finset.sdiff_subset
  have W (p : ℕ) (hp : p∈P) : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q ∣ p+1 := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨psub hp,plain_leaf h⟩)
  choose! q hq using W
  let A := ∏ p∈P,q p
  have adiv : A ∣ F.prod := by
    have d₁ : A ∣ ∏ p∈T,(p+1) :=
      (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (hq p hp).2.2)).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (psub.trans sub))
    have c₂ : A.Coprime (2^k) := Nat.Coprime.pow_right _ (Nat.Coprime.prod_left (fun p hp =>
      (Nat.coprime_primes (hq p hp).1 Nat.prime_two).mpr (hq p hp).2.1))
    have ct : A.Coprime (∏ r∈T,r) := Nat.Coprime.prod_left (fun p hp =>
      Nat.Coprime.prod_right (fun r hr => (Nat.coprime_primes (hq p hp).1 (pr r hr).1).mpr (by
        rintro eq
        exact (Finset.mem_filter.mp (psub hp)).2 ⟨r,hr,eq ▸ (hq p hp).2.2⟩)))
    exact c₂.dvd_of_dvd_mul_left (ct.dvd_of_dvd_mul_right (d₁.trans div))
  have count : P.card ≤ F.length := by
    have hF := Nat.primeFactorsList_unique (l:=F) rfl fpr
    have nz : F.prod ≠ 0 := by
      intro z
      exact (fpr 0 (List.prod_eq_zero_iff.mp z)).ne_zero rfl
    have L := (Nat.primeFactorsList_sublist_of_dvd adiv nz).length_le
    have hP := Nat.primeFactorsList_unique (l:=P.toList.map q)
      (show (P.toList.map q).prod = A by simp [A]) (by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact (hq p (by simpa using hp)).1)
    simpa using hP.length_eq.le.trans (L.trans hF.length_eq.ge)
  have bq : (2:ℚ) ≤ B := by exact_mod_cast positive
  have paid : (∑ p∈P,w p) ≤ (P.card:ℚ)*(2/(B-1)) := by
    have each (p : ℕ) (hp : p∈P) : w p ≤ 2/(B-1) := by
      have f : (B:ℚ) ≤ p := by exact_mod_cast floor p (sub (psub hp))
      exact (pot p (psub hp)).trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
    simpa using Finset.sum_le_sum each
  have pure : (∑ p∈M,w p) ≤ 8/((B:ℚ)-1) := by
    have h := pure_tail M (B.log2+1) (by
      intro p hp
      obtain ⟨he,e,eq⟩ := Finset.mem_filter.mp hp
      refine ⟨e,?_,eq⟩
      by_contra! bad
      have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show e ≤ B.log2 by omega)
      have hlog := Nat.log2_self_le (show B ≠ 0 by omega)
      have := floor p (sub he)
      omega)
    have g : (B:ℚ) < 2^(B.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=B))
    exact (Finset.sum_le_sum (fun p hp => (pot p (msub hp)).trans (pot_four (pr p (sub (msub hp))).2))).trans
      (h.trans ((div_le_div_iff₀ (by positivity) (by linarith)).mpr (by linarith)))
  have cnt : (P.card:ℚ) ≤ F.length := by exact_mod_cast count
  have pay := paid.trans (mul_le_mul_of_nonneg_right cnt (div_nonneg (by norm_num) (by linarith : (0:ℚ) ≤ B-1)))
  have z := Finset.sum_sdiff msub (f:=w)
  change (∑ p∈P,w p) + (∑ p∈M,w p) = _ at z
  calc
    _ ≤ _ := charge
    _ = _ := z.symm
    _ ≤ _ := add_le_add pay pure
    _ = _ := by ring

/-- Assign each available prime factor either to the next successor or to the remainder. -/
private def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p :: F =>
    let rest := splits F
    rest.map (fun t => (p*t.1,t.2)) ++ rest.map (fun t => (t.1,p::t.2))

private lemma split_divisor {F : List ℕ} (pr : ∀ p ∈ F, Nat.Prime p) {u : ℕ}
    (du : u ∣ F.prod) : ∃ G, (u,G) ∈ splits F ∧ F.prod = u*G.prod ∧
      ∀ p ∈ G, Nat.Prime p := by
  induction F generalizing u with
  | nil =>
    have : u=1 := Nat.dvd_one.mp du
    subst u
    exact ⟨[],by decide,rfl,by simp⟩
  | cons p F ih =>
    have hp := pr p (by simp)
    have hf : ∀ q∈F,Nat.Prime q := fun q hq => pr q (by simp [hq])
    change u ∣ p*F.prod at du
    by_cases h : p ∣ u
    · obtain ⟨v,rfl⟩ := h
      have dv := (Nat.dvd_of_mul_dvd_mul_left hp.pos du)
      obtain ⟨G,mem,eq,pg⟩ := ih hf dv
      refine ⟨G,List.mem_append_left _ (List.mem_map.mpr ⟨(v,G),mem,rfl⟩),?_,pg⟩
      simp [eq,Nat.mul_assoc]
    · have dv := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left du
      obtain ⟨G,mem,eq,pg⟩ := ih hf dv
      refine ⟨p::G,List.mem_append_right _ (List.mem_map.mpr ⟨(u,G),mem,rfl⟩),?_,?_⟩
      · simp [eq]; ac_rfl
      · simpa [hp] using And.intro hp pg

private def scale : ℕ := 1099511627776

/-- The search removes primes in increasing order. The two inequalities enclose
the product of reciprocals on the remaining support. -/
private structure Profile (lo : ℕ) (F : List ℕ) (a b : ℕ) (T : Finset ℕ) (k : ℕ) : Prop where
  prime : ∀ p∈T, p.Prime ∧ 13<p
  floor : ∀ p∈T, lo≤p
  factors : ∀ p∈F, Nat.Prime p
  unique : ∀ q∈T, ∀ i∈T, ∀ j∈T, q∣i+1 → q∣j+1 → i=j
  dvd : (∏ p∈T,(p+1)) ∣ 2^k * F.prod * ∏ p∈T,p
  pos : 0<b
  lower : (a:ℚ) < b * ∏ p∈T,(p:ℚ)/(p+1)
  upper : (b:ℚ)*scale*(∏ p∈T,(p:ℚ)/(p+1)) ≤ a*(scale+1:ℚ)

private lemma find_next {lo F a b T k B} (h : Profile lo F a b T k) (hB : 2≤B)
    (gap : a*(scale+1)*(B-1)+(2*F.length+8)*b*scale < b*scale*(B-1)) :
    ∃ p∈T, p<B ∧ ∀ r∈T,p≤r := by
  classical
  have existsBelow : ∃ p∈T,p<B := by
    by_contra! large
    have bound := terminal_bound hB large h.prime h.factors h.unique h.dvd
    have cost := (loss_sum T).trans bound
    have bq : (0:ℚ)<b := by exact_mod_cast h.pos
    have Bq : (2:ℚ)≤B := by exact_mod_cast hB
    have gapQ : (a:ℚ)*(scale+1)*((B:ℚ)-1)+(2*(F.length:ℚ)+8)*b*scale < b*scale*((B:ℚ)-1) := by
      rw [←Nat.cast_one (R:=ℚ), ←Nat.cast_sub (show 1≤B by omega)]
      exact_mod_cast gap
    have S : (0:ℚ)<scale := by norm_num [scale]
    have hcost := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mp cost)
        (show 0≤(b:ℚ)*scale by positivity)
    have hu := mul_le_mul_of_nonneg_right h.upper (show (0:ℚ)≤B-1 by linarith)
    linarith
  obtain ⟨r,hr,rb⟩ := existsBelow
  have ne : T.Nonempty := ⟨r,hr⟩
  exact ⟨T.min' ne,T.min'_mem ne,lt_of_le_of_lt (T.min'_le _ hr) rb,fun _ x => T.min'_le _ x⟩

private lemma peel_min {lo F a b T k p} (h : Profile lo F a b T k)
    (hp : p∈T) (least : ∀ r∈T,p≤r) :
    ∃ e u G, p+1=2^e*u ∧ (u,G)∈splits F ∧
      Profile (p+1) (p::G) (a*(p+1)) (b*p) (T.erase p) k := by
  classical
  let u := ordCompl[2] (p+1)
  let e := (p+1).factorization 2
  have pow : 2^e*u=p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have ud : u ∣ p+1 := Nat.ordCompl_dvd _ _
  have ut : u.Coprime (∏ r∈T,r) := Nat.Coprime.prod_right (fun r hr =>
    ((h.prime r hr).1.coprime_iff_not_dvd.mpr (by
      intro dv
      have mul := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
        (h.prime r hr).1 (by have := (h.prime r hr).2; omega)
        (h.prime p hp).1 (by have := (h.prime p hp).2; omega) (dv.trans ud)
      have := least r hr
      have := (h.prime p hp).2
      omega)).symm)
  have u2 := (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm.pow_right k
  have uF : u ∣ F.prod := u2.dvd_of_dvd_mul_left (ut.dvd_of_dvd_mul_right
    ((ud.trans (Finset.dvd_prod_of_mem (fun r => r+1) hp)).trans h.dvd))
  obtain ⟨G,mem,eq,pr⟩ := split_divisor h.factors uF
  let R := T.erase p
  have sub : R⊆T := Finset.erase_subset _ _
  have d := h.dvd
  rw [←Finset.mul_prod_erase _ (fun r => r+1) hp,←Finset.mul_prod_erase _ (fun r : ℕ => r) hp] at d
  have d' : u*(∏ r∈R,(r+1)) ∣ u*(2^k*(p::G).prod*∏ r∈R,r) := by
    have v := (mul_dvd_mul_right ud (∏ r∈R,(r+1))).trans d
    simpa only [eq,id_eq,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using v
  have up : 0<u := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at pow; omega)
  refine ⟨e,u,G,pow.symm,mem,fun r hr => h.prime r (sub hr),?_,?_,?_,
    Nat.dvd_of_mul_dvd_mul_left up d',
    Nat.mul_pos h.pos (h.prime p hp).1.pos,?_,?_⟩
  · intro r hr
    have := least r (sub hr)
    have := (Finset.mem_erase.mp hr).1
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (h.prime _ hp).1
    · exact pr _ hr
  · exact fun q hq i hi j hj => h.unique q (sub hq) i (sub hi) j (sub hj)
  · have z := h.lower
    rw [←Finset.mul_prod_erase _ (fun r : ℕ => (r:ℚ)/(r+1)) hp] at z
    push_cast
    field_simp at z
    linarith
  · have z := h.upper
    rw [←Finset.mul_prod_erase _ (fun r : ℕ => (r:ℚ)/(r+1)) hp] at z
    push_cast
    field_simp at z
    linarith

private def cutoff (n a b : ℕ) : ℕ :=
  (2*n+8)*b*scale / (b*scale-a*(scale+1))+3

/-- Check successively doubled successors, stopping once the numerical cutoff is passed. -/
private def powersOK (B : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, u => Nat.blt B u || (test (u-1) && powersOK B test t (u+u))

private lemma powers_sound {B test t u e} (ok : powersOK B test t u = true)
    (he : e<t) (hb : 2^e*u ≤ B) : test (2^e*u-1) = true := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤B := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hb
    simp [powersOK,show ¬ B<u by omega] at ok
    rcases e with _|e
    · simpa using ok.1
    · rw [pow_succ,Nat.mul_assoc,two_mul] at hb ⊢
      exact ih ok.2 (by omega) hb

/-- Each composite encountered in the finite search has a proper divisor in this list. -/
private def trialFactors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,47,53,59,67,83,97,107,113,149,173,181,277,359,
   367,797,967,1103,2647]

private def passes (p : ℕ) : Bool :=
  trialFactors.all (fun j => Nat.ble p j || Nat.blt 0 (p%j))

private lemma prime_passes {p : ℕ} (hp : p.Prime) : passes p = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have lower : ∀ i ∈ trialFactors, 2 ≤ i := by decide
  have := lower j hj
  simp only [Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq]
  by_contra! bad
  have hd := Nat.dvd_of_mod_eq_zero (show p%j=0 by omega)
  rcases (Nat.dvd_prime hp).mp hd with he|he <;> omega

private def search : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, lo, F, a, b =>
    let B := cutoff F.length a b
    Nat.ble b a ||
      (Nat.ble 2 B && Nat.blt B (2^28) &&
       Nat.blt (a*(scale+1)*(B-1)+(2*F.length+8)*b*scale) (b*scale*(B-1)) &&
       (splits F).all (fun t => powersOK B (fun p =>
         Nat.blt p lo || Nat.ble (b*p) (a*(p+1)) || !passes p ||
           search fuel (p+1) (p::t.2) (a*(p+1)) (b*p)) 28 t.1))

private lemma search_sound {fuel lo F a b T k} (h : Profile lo F a b T k)
    (ok : search fuel lo F a b = true) : False := by
  induction fuel generalizing lo F a b T with
  | zero => simp [search] at ok
  | succ fuel ih =>
    have prod₁ : (∏ p∈T,(p:ℚ)/(p+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
      (fun _ _ => (div_le_one (by positivity)).mpr (by linarith))
    have ab : a<b := by
      have z := h.lower.trans_le (mul_le_mul_of_nonneg_left prod₁ (Nat.cast_nonneg b))
      exact_mod_cast (by simpa using z : (a:ℚ)<b)
    simp only [search,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨⟨⟨two,cap⟩,gap⟩,sieve⟩ := ok.resolve_left (by omega)
    obtain ⟨p,hp,small,least⟩ := find_next h two gap
    obtain ⟨e,u,G,eq,mem,child⟩ := peel_min h hp least
    have up : 0<u := Nat.pos_of_ne_zero (fun z => by simp [z] at eq)
    have eB : 2^e ≤ p+1 := eq ▸ Nat.le_mul_of_pos_right _ up
    have e28 : e<28 := by
      by_contra! bad
      have z := Nat.pow_le_pow_right (n:=2) (by decide) bad
      omega
    have one := powers_sound (List.all_eq_true.mp sieve (u,G) mem) e28 (show 2^e*u≤_ by omega)
    rw [←eq,Nat.add_sub_cancel] at one
    have smallProd : (∏ r∈T.erase p,(r:ℚ)/(r+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
      (fun _ _ => (div_le_one (by positivity)).mpr (by linarith))
    have fits : a*(p+1)<b*p := by
      have z := child.lower.trans_le (mul_le_mul_of_nonneg_left smallProd (Nat.cast_nonneg _))
      simpa only [mul_one,Nat.cast_lt] using z
    have floor := h.floor p hp
    exact ih child (by
      simpa [show ¬p<lo by omega,show ¬b*p≤a*(p+1) by omega,prime_passes (h.prime p hp).1] using one)

private lemma initial {d : ℕ} {R : Finset ℕ} (hd : 163≤d) (odd : Odd d)
    (prime : ∀ p∈R,p.Prime ∧ 23≤p)
    (eq : (2^d+1)*(∏ p∈R,(p+1))=2^(d-8)*297*∏ p∈R,p) :
    Profile 23 [3,3,11] 256 297 R (d-8) := by
  classical
  have n11 : 11∉R := by intro h; have := (prime 11 h).2; omega
  have extended : (2^d+1)*(∏ p∈insert 11 R,(p+1)) =
      2^(d-6)*3^4*(∏ p∈insert 11 R,p) := by
    simp only [Finset.prod_insert n11]
    rw [show d-6=(d-8)+2 by omega,pow_add]
    linear_combination 12*eq
  have pr : ∀ p∈insert 11 R,p.Prime ∧ 3<p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hr
    · decide
    · exact ⟨(prime p hr).1,by have := (prime p hr).2; omega⟩
  obtain ⟨_,_,unique,_⟩ := ledger_data (D:=2^d+1) (by positivity) pr extended
  obtain ⟨v,hv⟩ : 3 ∣ 2^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have bal : 3*(v*∏ p∈R,(p+1)) = 3*(2^(d-8)*99*∏ p∈R,p) := by
    rw [hv] at eq
    linear_combination eq
  have res := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) bal
  have big : (scale:ℚ) ≤ 2^d := by
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) (show 40≤d by omega))
  have shift : (2:ℚ)^d=2^(d-8)*256 := by
    calc (2:ℚ)^d = (2:ℚ)^((d-8)+8) := by rw [Nat.sub_add_cancel (show 8≤d by omega)]
         _ = _ := by rw [pow_add]; norm_num
  have E := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at E
  have sp : (0:ℚ)<∏ p∈R,((p:ℚ)+1) := Finset.prod_pos (fun p _ => by positivity)
  have ex : (2:ℚ)^d*(297*∏ p∈R,(p:ℚ)/(p+1)) = 256*(2^d+1) := by
    rw [Finset.prod_div_distrib]
    field_simp
    linear_combination (norm := ring_nf) -256*E + 297*(∏ p∈R,(p:ℚ))*shift
  refine ⟨fun p hp => ⟨(prime p hp).1,by have := (prime p hp).2; omega⟩,
    fun p hp => (prime p hp).2,(by simp; decide),fun q hq i hi j hj =>
      unique q (Finset.mem_insert_of_mem hq) i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj),?_,by decide,?_,?_⟩
  · change (∏ p∈R,(p+1)) ∣ 2^(d-8)*99*∏ p∈R,p
    rw [←res]
    exact dvd_mul_left _ _
  · norm_num only [Nat.cast_ofNat]
    exact lt_of_not_ge (fun bad => by
      have h := mul_le_mul_of_nonneg_left bad (by positivity : (0:ℚ)≤2^d)
      linarith)
  · norm_num only [Nat.cast_ofNat]
    apply le_of_mul_le_mul_left (a:=(2:ℚ)^d) _ (by positivity)
    linarith [congrArg (fun x : ℚ => x*scale) ex]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked : search 21 23 [3,3,11] 256 297 = true := by decide +kernel

theorem impossible {d : ℕ} {R : Finset ℕ} (hd : 163≤d) (odd : Odd d)
    (pr : ∀ p∈R,p.Prime ∧ 23≤p)
    (eq : (2^d+1)*(∏ p∈R,(p+1))=2^(d-8)*297*∏ p∈R,p) : False :=
  search_sound (initial hd odd pr eq) checked

end ElevenBalance

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1.H2 := by
  refine ⟨0,?_⟩
  intro d m hm shape odd _ R pr _ _ _ eq
  exact (ElevenBalance.impossible (by rcases shape with h|h <;> omega) odd
    (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) eq).elim
