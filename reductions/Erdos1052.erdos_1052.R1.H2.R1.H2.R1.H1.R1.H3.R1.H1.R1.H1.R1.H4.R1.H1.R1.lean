import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Exterior simple-prime trees at the seventh Fermat number

For n in the parent family remove two and the simple odd primes
3, 5, 7, 19, 31, 223, 607 and 3967. Write M for the product of the
remaining prime powers, U for the product after adding one to each
prime power and t for the exponent of two in U. Then v₂(n)=29+t and

  536977087 M = 2^29 U + U/2^t.

The converse reconstructs n from these data, including all prime
exponents and the seventh-Fermat-number witness. The repeated primes
form a set R with 2101 |R| + 6299 ≤ 4z for every z in R. If such a
prime z is two modulo three and divides the seventh Fermat number,
every further power of z in v₂(n)/128 forces a different prime in R.

Each exterior prime of exponent one has one supplier. It either divides
the binary factor, receives a factor from a repeated prime power, or
divides q+1 for a strictly larger exterior simple prime q. The four
children bound the two kinds of roots, the number of children of one
vertex and the length of a path. Their bounds control the full rank.
M. V. Subbarao and L. J. Warren proved finiteness at fixed rank.
The reverse bounds follow from the reconstruction and the rank estimate
in the imported reduction. Both the binary and the repeated suppliers
are allowed to vary with the exterior data.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
open Finset
open scoped BigOperators Classical
/-- A finite union of the fixed-rank families of Subbarao and Warren bounds the binary exponent. -/
theorem fseven_fixed_rank (K : ℕ) : ∃ A : ℕ, ∀n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card≤K → padicValNat 2 n≤A := by
  have finite := (Set.finite_Iic K).biUnion (fun i _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors i)
  obtain ⟨A,bound⟩ := (finite.image (padicValNat 2)).bddAbove
  exact ⟨A,fun n hn hk => bound ⟨n,Set.mem_biUnion (x:=n.primeFactors.card)
    (Set.mem_Iic.mpr hk) ⟨hn,rfl⟩,rfl⟩⟩

/-- Recover the missing binary exponent and its odd-part equation. -/
theorem fseven_coordinate {a M U : ℕ} (large : 29≤a) (m0 : 0<M) (mo : Odd M) (u0 : 0<U)
    (balance : (2^a+1)*U=536977087*2^(a-29)*M) :
    let t := U.factorization 2
    a=29+t ∧ 536977087*M=2^29*U+U/2^t := by
  let t := U.factorization 2
  change a=29+t ∧ 536977087*M=2^29*U+U/2^t
  have dd : ¬2∣2^a+1 := (Nat.odd_iff.mpr (show (2^a+1)%2=1 by
    have ev : 2∣2^a := dvd_pow_self 2 (by omega)
    omega)).not_two_dvd_nat
  have val := congrArg (fun x : ℕ => x.factorization 2) balance
  change ((2^a+1)*U).factorization 2=((536977087*2^(a-29))*M).factorization 2 at val
  simp only [Nat.factorization_mul (Nat.succ_ne_zero _) u0.ne',
    Nat.factorization_mul (show 536977087*2^(a-29)≠0 by positivity) m0.ne',
    Nat.factorization_mul (by decide : 536977087≠0) (pow_ne_zero _ (by decide : 2≠0)),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd dd,
    Nat.factorization_eq_zero_of_not_dvd mo.not_two_dvd_nat,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣536977087),
    Nat.factorization_pow_self Nat.prime_two,zero_add,add_zero] at val
  have eq : a=29+t := by dsimp [t]; omega
  refine ⟨eq,?_⟩
  have dv : 2^t∣U := (Nat.prime_two.pow_dvd_iff_le_factorization u0.ne').mpr le_rfl
  have part := Nat.div_mul_cancel dv
  have expo : 2^a=2^29*2^t := by rw [←pow_add,←eq]
  apply Nat.eq_of_mul_eq_mul_right (show 0<2^t by positivity)
  calc
    536977087*M*2^t = (2^a+1)*U := by rw [balance,show a-29=t by omega]; ring
    _ = (2^29*U+U/2^t)*2^t := by rw [expo,add_mul (2^29*U),part]; ring

/-- Splitting off two and the eight prescribed simple primes reduces the
ratio of their successor product to 2^30/(223·607·3967). -/
theorem fseven_remove {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a29 : 29≤a)
    (av : n.factorization 2=a)
    (small : ∀p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∈n.primeFactors ∧ n.factorization p=1) :
    let C := ({3,5,7,19,31,223,607,3967}:Finset ℕ)
    let F := n.primeFactors \ insert 2 C
    let M := ∏p∈F,p^n.factorization p
    let U := ∏p∈F,(1+p^n.factorization p)
    n=2^a*33209347945515*M ∧ 0<M ∧ Odd M ∧ 0<U ∧ (2^a+1)*U=536977087*2^(a-29)*M := by
  intro C F M U
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,av]; omega
  have sub : insert 2 C⊆n.primeFactors := insert_subset two (fun p hp => (small p hp).1)
  have no : 2∉C := by decide
  have split (f : ℕ→ℕ) : (∏p∈n.primeFactors,f p)=(∏p∈F,f p)*(f 2*(∏p∈C,f p)) := by
    dsimp only [F]
    rw [←prod_insert no,prod_sdiff sub]
  have bare := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  have bal := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne',split,av] at bal
  rw [split,av] at bare
  have v : (∏p∈C,p^n.factorization p)=33209347945515 := by
    calc _=∏p∈C,p := prod_congr rfl (fun p hp => by rw [(small p hp).2,pow_one])
         _=_ := by decide
  have w : (∏p∈C,(1+p^n.factorization p))=66405563105280 := by
    calc _=∏p∈C,(1+p) := prod_congr rfl (fun p hp => by rw [(small p hp).2,pow_one])
         _=_ := by decide
  rw [v] at bare
  rw [w] at bal
  change n=M*(2^a*33209347945515) at bare
  change U*((1+2^a)*66405563105280)=2*n at bal
  have mp : 0<M := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
  have oddM : Odd M := by
    apply Nat.odd_iff.mpr
    by_contra h
    have dv : 2∣M := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨p,hp,hit⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp dv
    obtain ⟨pf,out⟩ := mem_sdiff.mp hp
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors pf)).mp
      (Nat.prime_two.dvd_of_dvd_pow hit)
    exact out (eq ▸ mem_insert_self 2 C)
  have up : 0<U := prod_pos (fun p _ => Nat.add_pos_left (by decide : 0<1) _)
  refine ⟨bare.trans (by ring),mp,oddM,up,?_⟩
  rw [bare] at bal
  have expo : 2^a=2^29*2^(a-29) := by rw [←pow_add,show 29+(a-29)=a by omega]
  apply Nat.eq_of_mul_eq_mul_right (show 0<66405563105280 by decide)
  calc
    (2^a+1)*U*66405563105280 = 2*(M*(2^a*33209347945515)) := by
      convert bal using 1; ring
    _ = _ := by rw [expo]; ring

/-- Any individual repeated prime bounds the entire repeated support by
the given product inequality. -/
theorem fseven_repeated_cost {R : Finset ℕ} (size : ∀p∈R,R.card+3≤p)
    (weight : (∏p∈R,(((p:ℚ)+1)/((p:ℚ)-2-(R.card:ℚ))))≤2101/2097)
    {z : ℕ} (zr : z∈R) : 2101*R.card+6299≤4*z := by
  let f (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-2-(R.card:ℚ))
  have den (p : ℕ) (pr : p∈R) : (0:ℚ)<(p:ℚ)-2-(R.card:ℚ) := by
    have h : (R.card:ℚ)+3≤p := by exact_mod_cast size p pr
    linarith
  have one (p : ℕ) (pr : p∈R) : 1≤f p := by
    apply (le_div_iff₀ (den p pr)).mpr
    have non : (0:ℚ)≤R.card := Nat.cast_nonneg _
    linarith
  have lone : f z ≤ ∏p∈R,f p := by
    calc f z = ∏p∈({z}:Finset ℕ),f p := by simp
         _ ≤ _ := prod_le_prod_of_subset_of_one_le ((singleton_subset_iff).mpr zr)
           (fun p hp => (by simpa only [mem_singleton] using hp : p=z) ▸ (show 0≤f z from (by decide : (0:ℚ)≤1).trans (one z zr))) (fun p hp _ => one p hp)
  have cost := (div_le_iff₀ (den z zr)).mp (lone.trans weight)
  have claim : (2101:ℚ)*R.card+6299≤4*z := by linarith
  exact_mod_cast claim
/-- All the fixed odd prime factors have exponent one. -/
theorem fseven_small {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (lo : ∀z∈S,2100≤z ∧ S.card+3≤z)
    (actual : ∀p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n)
    (last : n.factorization 3967=1) :
    ∀p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∈n.primeFactors ∧ n.factorization p=1 := by
  have table : ∀p∈({3,5,7,19,31,223,607,3967}:Finset ℕ), p.Prime ∧ p≠2 ∧ (p=3967 ∨ p<2100) := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  intro p hp
  obtain ⟨pr,p2,alt⟩ := table p hp
  have dv := actual p hp
  refine ⟨pr.mem_primeFactors dv hn.2.ne',?_⟩
  rcases alt with rfl|lt
  · exact last
  · have pos := pr.factorization_pos_of_dvd hn.2.ne' dv
    by_contra ne
    have sq := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization p by omega)
    have := (lo p ((spec p).mpr ⟨pr,p2,sq⟩)).1
    omega

/-- The exterior primes account for every repeated odd prime. -/
theorem fseven_layout {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (lo : ∀z∈S,2100≤z ∧ S.card+3≤z) (last : n.factorization 3967=1)
    (small : ∀p : ℕ,p.Prime → p∣n → p<2100 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (gap : ∀p : ℕ,p.Prime → n.factorization p=1 →
      p∉({3,5,7,19,31,223,607,3967}:Finset ℕ) → 5057≤p)
    (neg : ∀p : ℕ,p.Prime → p≠2 → p≠5 → p%3=2 → p∣n → p∈S ∧ Even (n.factorization p)) :
    let C := ({3,5,7,19,31,223,607,3967}:Finset ℕ)
    let F := n.primeFactors \ insert 2 C
    (∀ p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<n.factorization p ∧
      (n.factorization p=1 → 5057≤p) ∧ (p%3=2 → Even (n.factorization p))) ∧
    S=F.filter (fun p => 2≤n.factorization p) ∧ n.primeFactors.card≤9+F.card := by
  intro C F
  have outside (p : ℕ) (hp : p∈F) : p∉insert 2 C := (mem_sdiff.mp hp).2
  have core : (insert 2 C).card=9 := by decide
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨pf,out⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have dv := Nat.dvd_of_mem_primeFactors pf
    have list := out
    simp only [C,mem_insert,mem_singleton] at list
    have pl : 2100≤p := by
      by_contra! lt
      have alt := small p pr dv lt
      omega
    exact ⟨pr,pl,by omega,pr.factorization_pos_of_dvd hn.2.ne' dv,
      fun v => gap p pr v (fun mem => out (mem_insert_of_mem mem)),
      fun res => (neg p pr (by omega) (by omega) res dv).2⟩
  · ext p
    constructor
    · intro ps
      obtain ⟨pr,p2,sq⟩ := (spec p).mp ps
      have ev := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      have dv := (dvd_pow_self p (by decide : 2≠0)).trans sq
      have pl := (lo p ps).1
      have px : p≠3967 := by rintro rfl; omega
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨pr.mem_primeFactors dv hn.2.ne',?_⟩,ev⟩
      simp only [C,mem_insert,mem_singleton]
      omega
    · intro hit
      obtain ⟨pf,ev⟩ := mem_filter.mp hit
      obtain ⟨inside,out⟩ := mem_sdiff.mp pf
      have pr := Nat.prime_of_mem_primeFactors inside
      exact (spec p).mpr ⟨pr,fun eq => out (eq ▸ mem_insert_self 2 C),
        (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr ev⟩
  · have sub : n.primeFactors ⊆ insert 2 C ∪ F := by
      intro p pf
      by_cases pc : p∈insert 2 C
      · exact mem_union_left _ pc
      · exact mem_union_right _ (mem_sdiff.mpr ⟨pf,pc⟩)
    exact (card_le_card sub).trans (core ▸ card_union_le (insert 2 C) F)
private theorem f7gap_lift {p b m : ℕ} (hp : p.Prime) (ho : Odd p)
    (hb : p ∣ b+1) (hm : Odd m) :
    (b^m+1).factorization p = (b+1).factorization p + m.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hcop : ¬p∣b := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hb)
  simpa only [one_pow,Nat.factorization_def _ hp] using padicValNat.pow_add_pow ho hb hcop hm

private theorem f7gap_away {r m : ℕ} (hm : m≠0) (h : r∣(2^128)^m+1) : r≠2 ∧ r≠5 := by
  constructor
  · rintro rfl
    have bad := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod,Nat.pow_mod (2^128),show (2^128:ℕ)%2=0 by decide,zero_pow hm] at bad
    norm_num at bad
  · rintro rfl
    have bad := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod,Nat.pow_mod (2^128),show (2^128:ℕ)%5=1 by decide,one_pow] at bad
    norm_num at bad

/-- Dividing out the single old prime in a layer forces another prime that is
    two modulo three. Its multiplicative order records the layer index. -/
theorem f7gap_layer {z : ℕ} (zp : z.Prime) (zm : z%3=2)
    (seed : z∣2^128+1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r≠z ∧ r≠2 ∧ r≠5 ∧ r∣(2^128)^(z^(j+1))+1 ∧
      orderOf ((2:ZMod r)^128) = 2*z^(j+1) := by
  let : Fact z.Prime := ⟨zp⟩
  have z2 : z≠2 := by
    rintro rfl
    exact (by decide : ¬2∣2^128+1) seed
  have zo := zp.odd_of_ne_two z2
  let x : ℕ := 2^128
  let y := x^(z^j)
  have old : z∣y+1 := by
    apply seed.trans
    simpa only [one_pow] using (zo.pow (n:=j)).nat_add_dvd_pow_add_pow x 1
  obtain ⟨c,eq⟩ : y+1∣y^z+1 := by simpa only [one_pow] using zo.nat_add_dvd_pow_add_pow y 1
  have c0 : c≠0 := by rintro rfl; simp at eq
  have lift := f7gap_lift zp zo old zo
  rw [eq,Nat.factorization_mul (Nat.succ_ne_zero y) c0,Finsupp.add_apply,zp.factorization_self] at lift
  change (y+1).factorization z + c.factorization z = (y+1).factorization z + 1 at lift
  have cv : c.factorization z = 1 := Nat.add_left_cancel lift
  have dc := (zp.dvd_iff_one_le_factorization c0).mpr cv.ge
  obtain ⟨b,ce⟩ := dc
  have y3 : y%3=1 := by
    change x^(z^j) ≡ 1 [MOD 3]
    have h := (show x≡1 [MOD 3] by decide).pow (z^j)
    simpa using h
  have yz3 : y^z%3=1 := by
    change y^z ≡ 1 [MOD 3]
    have h := (show y≡1 [MOD 3] from y3).pow z
    simpa using h
  have c3 : c%3=1 := by
    have htop : (y^z+1)%3=2 := by omega
    rw [eq,Nat.mul_mod,show (y+1)%3=2 by omega] at htop
    omega
  have b3 : b%3=2 := by rw [ce,Nat.mul_mod,zm] at c3; omega
  obtain ⟨r,rp,rb,rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b b3
  have rz : r≠z := by
    rintro rfl
    have two : r^2∣c := by rw [ce,pow_two]; exact Nat.mul_dvd_mul_left r rb
    have := (rp.pow_dvd_iff_le_factorization c0).mp two
    omega
  have rc : r∣c := by rw [ce]; exact rb.trans (dvd_mul_left _ _)
  have rt : r∣y^z+1 := by rw [eq]; exact rc.trans (dvd_mul_left _ _)
  have levels : y^z = (2^128)^(z^(j+1)) := by rw [pow_succ z j,pow_mul]
  have rt' := levels ▸ rt
  have ravoid := f7gap_away (pow_ne_zero _ zp.ne_zero) rt'
  have prev : ¬r∣y+1 := by
    intro hit
    have other := f7gap_lift rp (rp.odd_of_ne_two ravoid.1) hit zo
    have nop : ¬r∣z := fun h => rz ((Nat.prime_dvd_prime_iff_eq rp zp).mp h)
    rw [eq,Nat.factorization_mul (Nat.succ_ne_zero y) c0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nop] at other
    change (y+1).factorization r + c.factorization r = (y+1).factorization r + 0 at other
    have pos := rp.factorization_pos_of_dvd c0 rc
    omega
  let : Fact r.Prime := ⟨rp⟩
  have signed (m : ℕ) (odd : Odd m) :
      (-((x:ℕ):ZMod r))^m=1 ↔ r∣x^m+1 := by
    rw [odd.neg_pow, ←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      rw [←h,add_neg_cancel]
    · exact neg_eq_iff_add_eq_zero.mpr
  have hi := (signed (z^(j+1)) (zo.pow (n:=j+1))).mpr rt'
  have lo := mt (signed (z^j) (zo.pow (n:=j))).mp prev
  have rank := orderOf_eq_prime_pow lo hi
  have sg : orderOf (-1 : ZMod r)=2 := by simp [orderOf_neg_one,ZMod.ringChar_zmod_n,ravoid.1]
  have cop : (orderOf (-1 : ZMod r)).Coprime (orderOf (-(x:ZMod r))) := by
    rw [sg,rank]; exact Nat.coprime_two_left.mpr (zo.pow (n:=j+1))
  have ord := (Commute.all (-1 : ZMod r) (-(x:ZMod r))).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [sg,rank] at ord
  refine ⟨r,rp,rm,rz,ravoid.1,ravoid.2,rt',?_⟩
  simpa only [x,Nat.cast_pow,Nat.cast_ofNat,neg_mul_neg,one_mul] using ord

/-- The level primes cannot be shared: their orders recover the levels. -/
theorem f7gap_seed_tower {S : Finset ℕ} {z u : ℕ}
    (zp : z.Prime) (zm : z%3=2) (zS : z∈S) (seed : z∣2^128+1) (hu : Odd u)
    (capture : ∀ r : ℕ, r.Prime → r%3=2 → r≠2 → r≠5 → r∣2^(128*u)+1 → r∈S) :
    (∀ j : ℕ, j<u.factorization z → ∃ r∈S.erase z, r.Prime ∧ r%3=2 ∧
      r∣2^(128*u)+1 ∧ orderOf ((2:ZMod r)^128) = 2*z^(j+1)) ∧
    u.factorization z+1≤S.card ∧
    (2^(128*u)+1).factorization z = (2^128+1).factorization z + u.factorization z := by
  classical
  have zo : Odd z := zp.odd_of_ne_two (by rintro rfl; exact (by decide : ¬2∣2^128+1) seed)
  have layer (j : ℕ) (hj : j<u.factorization z) : ∃ r∈S.erase z, r.Prime ∧ r%3=2 ∧
      r∣2^(128*u)+1 ∧ orderOf ((2:ZMod r)^128) = 2*z^(j+1) := by
    obtain ⟨r,rp,rm,rz,r2,r5,rd,ord⟩ := f7gap_layer zp zm seed j
    have du := (zp.pow_dvd_iff_le_factorization hu.pos.ne').mpr hj
    obtain ⟨t,et⟩ := du
    have todo : Odd t := (Nat.odd_mul.mp (et ▸ hu)).2
    have full : r ∣ 2^(128*u)+1 := by
      rw [pow_mul,et,pow_mul]
      exact rd.trans (by simpa only [one_pow] using todo.nat_add_dvd_pow_add_pow ((2^128)^(z^(j+1))) 1)
    exact ⟨r,Finset.mem_erase.mpr ⟨rz,capture r rp rm r2 r5 full⟩,rp,rm,full,ord⟩
  refine ⟨layer,?_,?_⟩
  · let f (i : ℕ) := if hi : i<u.factorization z then (layer i hi).choose else z
    have props {i : ℕ} (hi : i<u.factorization z) := (layer i hi).choose_spec
    have bound : (Finset.range (u.factorization z)).card ≤ (S.erase z).card := by
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        change f i ∈ S.erase z
        have lt := Finset.mem_range.mp hi
        simpa only [f,dif_pos lt] using (props lt).1
      · intro i hi j hj eq
        have li := Finset.mem_range.mp hi
        have lj := Finset.mem_range.mp hj
        have oi := (props li).2.2.2.2
        have oj := (props lj).2.2.2.2
        simp only [f,dif_pos li,dif_pos lj] at eq
        rw [eq] at oi
        have e : 2*z^(i+1)=2*z^(j+1) := oi.symm.trans oj
        have := Nat.pow_right_injective zp.two_le (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e)
        omega
    rw [Finset.card_range] at bound
    have := Finset.card_erase_add_one zS
    omega
  · rw [pow_mul]
    exact f7gap_lift zp zo seed hu
theorem f7_flow_seed_residue {a r : ℕ} (rp : r.Prime) (r2 : 2<r)
    (stride : 128∣a) (seed : r∣2^a+1) : r%256=1 := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,hk⟩ := stride
  let x := (2:ZMod r)^k
  have two : (2:ZMod r)≠0 := by
    intro zero
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using zero)
    exact r2.not_ge (Nat.le_of_dvd (by decide) d)
  have negative : x^(2^7)= -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
    push_cast at h
    have same : x^(2^7)=(2:ZMod r)^a := by
      dsimp [x]
      rw [←pow_mul,hk]
      congr 1
      omega
    rw [same]
    linear_combination h
  have full : x^(2^(7+1))=1 := by
    rw [pow_succ 2 7,pow_mul,negative]
    norm_num
  have fail : x^(2^7)≠1 := by
    intro one
    exact two (by linear_combination negative-one)
  have rank : orderOf x=2^(7+1) := orderOf_eq_prime_pow fail full
  have d := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero k two)
  change orderOf x∣r-1 at d
  rw [rank] at d
  change 256∣r-1 at d
  omega

private theorem f7_flow_bad_factor {m h : ℕ} (ml : 1 < m) (hz : h≠0) (off : h%m≠1) :
    ∃ s∈h.primeFactors,s%m≠1 := by
  by_contra! every
  have row (s : ℕ) (hs : s∈h.primeFactors) : s^h.factorization s ≡ 1 [MOD m] := by
    have one : s ≡ 1 [MOD m] := by
      change s%m=1%m
      rw [every s hs,Nat.mod_eq_of_lt ml]
    simpa only [one_pow] using one.pow (h.factorization s)
  have product := Nat.ModEq.prod_one row
  rw [←Nat.prod_primeFactors_pow_factorization hz] at product
  change h%m=1%m at product
  exact off (Eq.trans product (Nat.mod_eq_of_lt ml))

private theorem f7_flow_endpoint_table : ∀ T∈({223,607,3967}:Finset ℕ).powerset,
    T.Nonempty → (∏q∈T,q)%128≠1 ∧ (Odd T.card → (∏q∈T,q)%4=3) := by decide

/-- When an exterior prime divides the binary seed, removing the terminal
prime factors from its successor leaves an odd prime with a different
residue modulo 128 from every binary seed prime. -/
theorem f7_flow_secondary {a p e h : ℕ} (T : Finset ℕ) (sub : T⊆{223,607,3967})
    (some : T.Nonempty) (pp : p.Prime) (p2 : 2<p) (stride : 128∣a) (seed : p∣2^a+1)
    (split : 1+p^e=2*(∏q∈T,q)*h) :
    ∃ s∈h.primeFactors, 2<s ∧ s%128≠1 ∧ ¬s∣2^a+1 ∧
      (Odd T.card → s%4=3) ∧ 2*(∏q∈T,q)*s≤1+p^e := by
  let Q := ∏q∈T,q
  have marks := f7_flow_endpoint_table T (mem_powerset.mpr sub) some
  change Q%128≠1 ∧ (Odd T.card → Q%4=3) at marks
  have base : p ≡ 1 [MOD 256] := f7_flow_seed_residue pp p2 stride seed
  have row : p^e ≡ 1 [MOD 256] := by simpa only [one_pow] using base.pow e
  change p^e%256=1 at row
  change 1+p^e=2*Q*h at split
  rw [Nat.mul_assoc] at split
  have residue : (Q*h)%128=1 := by omega
  have hz : h≠0 := by rintro rfl; simp at split
  have hodd : ¬2∣h := by
    intro dv
    have := dvd_mul_of_dvd_right dv Q
    omega
  have hbad : h%128≠1 := by
    intro one
    rw [Nat.mul_mod,one,mul_one,Nat.mod_mod] at residue
    exact marks.1 residue
  have chooseS : ∃ s∈h.primeFactors, s%128≠1 ∧ (Odd T.card → s%4=3) := by
    by_cases odd : Odd T.card
    · have mod4 : (Q*h)%4=1 := by omega
      rw [Nat.mul_mod,marks.2 odd] at mod4
      have hf : h%4=3 := by omega
      obtain ⟨s,sf,non⟩ := f7_flow_bad_factor (by decide : 1<4) hz (by omega : h%4≠1)
      have s2 : s≠2 := by rintro rfl; exact hodd (Nat.dvd_of_mem_primeFactors sf)
      have so := (Nat.prime_of_mem_primeFactors sf).eq_two_or_odd.resolve_left s2
      exact ⟨s,sf,by omega,fun _ => by omega⟩
    · obtain ⟨s,sf,non⟩ := f7_flow_bad_factor (by decide : 1<128) hz hbad
      exact ⟨s,sf,non,fun o => (odd o).elim⟩
  obtain ⟨s,sf,non,phase⟩ := chooseS
  have sp := Nat.prime_of_mem_primeFactors sf
  have sd := Nat.dvd_of_mem_primeFactors sf
  have sl : 2<s := by have := sp.two_le; have ne : s≠2 := fun eq => hodd (eq ▸ sd); omega
  refine ⟨s,sf,sl,non,fun hit => non (by have := f7_flow_seed_residue sp sl stride hit; omega),phase,?_⟩
  have size := Nat.mul_le_mul_left (2*Q) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) sd)
  simpa only [Nat.mul_assoc,←split] using size

private theorem f7_flow_targets {q : ℕ} (hq : q∈({223,607,3967}:Finset ℕ)) :
    q.Prime ∧ q≠2 ∧ ¬q^2∣223*607*3967 := by
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl <;> norm_num

private theorem f7_flow_targets_complete {q : ℕ} (qp : q.Prime) (d : q∣223*607*3967) :
    q∈({223,607,3967}:Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  rcases qp.dvd_mul.mp d with dd|d3967
  · rcases qp.dvd_mul.mp dd with d223|d607
    · exact .inl ((Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 223)).mp d223)
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 607)).mp d607))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 3967)).mp d3967))

/-- A marked binary supplier needs a second exterior prime factor, which
itself cannot be supplied by the binary shift. -/
theorem f7_flow_exterior {a t p : ℕ} (F : Finset ℕ) (e : ℕ→ℕ)
    (valid : ∀r∈F,r.Prime)
    (stride : 128∣a)
    (bal : (2^a+1)*(∏ r∈F, (1+r^(e r)))=223*607*3967*2^t*(∏ r∈F,r^(e r)))
    (pf : p∈F) (p2 : 2<p) (seed : p∣2^a+1)
    (mark : ∃q∈({223,607,3967}:Finset ℕ),q∣1+p^(e p)) :
    let T := ({223,607,3967}:Finset ℕ).filter (fun q => q∣1+p^(e p))
    ∃s∈F,2<s ∧ s%128≠1 ∧ ¬s∣2^a+1 ∧ s∣1+p^(e p) ∧
      (Odd T.card → s%4=3) ∧ 2*(∏q∈T,q)*s≤1+p^(e p) := by
  intro T
  let B : ℕ := 223*607*3967
  let M := ∏r∈F,r^(e r)
  let Q := ∏q∈T,q
  obtain ⟨q,hq,hit⟩ := mark
  have live : T.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hit⟩⟩
  have sub : T⊆({223,607,3967}:Finset ℕ) := filter_subset _ _
  have qd : Q∣1+p^(e p) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro r hr s hs different
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (f7_flow_targets (sub hr)).1 (f7_flow_targets (sub hs)).1).mpr different)
    · exact fun r hr => (mem_filter.mp hr).2
  have qodd : Nat.Coprime 2 Q := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro d
    obtain ⟨r,hr,dr⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun r:ℕ => r)).mp d
    have facts :=  f7_flow_targets (sub hr)
    exact facts.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two facts.1).mp dr).symm
  have binary : 2∣1+p^(e p) := by
    have := Nat.odd_iff.mp (((valid p pf).odd_of_ne_two (by omega)).pow (n:=e p))
    omega
  obtain ⟨h,split⟩ := qodd.mul_dvd_of_dvd_of_dvd binary qd
  obtain ⟨s,sf,sl,phase,notSeed,parity,price⟩ :=
    f7_flow_secondary T sub live (valid p pf) p2 stride seed split
  have sp := Nat.prime_of_mem_primeFactors sf
  have sd := Nat.dvd_of_mem_primeFactors sf
  have sr : s∣1+p^(e p) := split ▸ dvd_mul_of_dvd_right sd _
  have row : 1+p^(e p)∣B*(2^t*M) := by
    dsimp [B,M]
    rw [←Nat.mul_assoc,←bal]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => 1+r^(e r)) pf) _
  have cop (off : s∉F) : s.Coprime (2^t*M) := by
    have ca : s.Coprime (2^t) := ((Nat.coprime_primes sp Nat.prime_two).mpr (by omega)).pow_right t
    apply ca.mul_right
    apply sp.coprime_iff_not_dvd.mpr
    intro d
    obtain ⟨r,rf,div⟩ := (sp.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq sp (valid r rf)).mp (sp.dvd_of_dvd_pow div)
    exact off (eq ▸ rf)
  have outside : s∈F := by
    by_contra off
    have cb := cop off
    have tb := f7_flow_targets_complete sp (cb.dvd_of_dvd_mul_right (sr.trans row))
    have marked : s∈T := mem_filter.mpr ⟨tb,sr⟩
    have inQ : s∣Q := dvd_prod_of_mem (fun x:ℕ => x) marked
    have extra : s^2∣1+p^(e p) := by
      rw [split,pow_two]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right inQ 2) sd
    exact (f7_flow_targets tb).2.2 ((cb.pow_left 2).dvd_of_dvd_mul_right (extra.trans row))
  exact ⟨s,outside,sl,phase,notSeed,sr,parity,price⟩
/-- The residue of the upper vertex alone controls the minimum edge multiplier. -/
theorem f7_flow_simple_edge {p q : ℕ} (po : Odd p) (p3 : p%3=1)
    (q3 : q%3=1) (edge : p∣q+1) :
    2*p≤q+1 ∧ (q%4=3 → 8*p≤q+1) ∧ (q%8=3 → 20*p≤q+1) := by
  obtain ⟨c,hc⟩ := edge
  have mod3 := congrArg (fun x : ℕ => x%3) hc
  change (q+1)%3=(p*c)%3 at mod3
  rw [Nat.mul_mod,p3,one_mul,Nat.mod_mod] at mod3
  have c3 : c%3=2 := by omega
  have op := Nat.odd_iff.mp po
  have cop : (2:ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have four (h : q%4=3) : 4∣c := by
    have d : 2^2∣p*c := hc ▸ (by omega : 4∣q+1)
    exact (cop.pow_left 2).dvd_of_dvd_mul_left d
  have size {s : ℕ} (small : s≤c) : s*p≤q+1 := by
    rw [hc,mul_comm p c]
    exact Nat.mul_le_mul_right p small
  refine ⟨size (by omega),fun h => size (by have := four h; omega),?_⟩
  intro h
  have d := four (by omega)
  have no : ¬8∣c := by
    intro dc
    have := dvd_mul_of_dvd_right dc p
    rw [←hc] at this
    omega
  exact size (by omega)

/-- Iterating w_j c_j ≤ c_(j+1)+1 with w_j ≥ m+1 gives an integral
lower bound on the shifted endpoint m c_k - 1. -/
theorem f7_flow_edge_telescope {k m : ℕ} (c w : ℕ→ℕ)
    (low : ∀j<k,m+1≤w j) (edges : ∀j<k,w j*c j≤c (j+1)+1) :
    (∏j∈range k,w j)*(m*c 0-1) ≤ m*c k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have prev := ih (fun j hj => low j (by omega)) (fun j hj => edges j (by omega))
      have wl := low k (by omega)
      have up := Nat.mul_le_mul_left m (edges k (by omega))
      rw [Nat.mul_add,Nat.mul_one] at up
      calc
        (∏j∈range (k+1),w j)*(m*c 0-1)
            = w k*((∏j∈range k,w j)*(m*c 0-1)) := by rw [prod_range_succ]; ring
        _ ≤ w k*(m*c k-1) := Nat.mul_le_mul_left (w k) prev
        _ ≤ m*c (k+1)-1 := by
          rw [Nat.mul_sub,Nat.mul_one,show w k*(m*c k)=m*(w k*c k) by ring]
          omega

/-- An arbitrary path retains all local multipliers. If every upper endpoint
is three modulo four, the common shift of one seventh is sharp for factor eight. -/
theorem f7_flow_simple_chain {k : ℕ} (c : ℕ→ℕ)
    (vertices : ∀j≤k,Odd (c j) ∧ c j%3=1) (edges : ∀j<k,c j∣c (j+1)+1) :
    (∏j∈range k, if c (j+1)%8=3 then 20 else if c (j+1)%4=3 then 8 else 2)*
      (c 0-1) ≤ c k-1 ∧
    ((∀j<k,c (j+1)%4=3) → 8^k*(7*c 0-1)≤7*c k-1) := by
  let w := fun j => if c (j+1)%8=3 then 20 else if c (j+1)%4=3 then 8 else 2
  have bounds (j : ℕ) (hj : j<k) := f7_flow_simple_edge
    (vertices j (by omega)).1
    (vertices j (by omega)).2 (vertices (j+1) (by omega)).2 (edges j hj)
  have weight (j : ℕ) (hj : j<k) : 2≤w j ∧ w j*c j≤c (j+1)+1 := by
    dsimp [w]
    by_cases h8 : c (j+1)%8=3
    · simpa only [if_pos h8] using And.intro (by decide : 2≤20) ((bounds j hj).2.2 h8)
    · rw [if_neg h8]
      by_cases h4 : c (j+1)%4=3
      · simpa only [if_pos h4] using And.intro (by decide : 2≤8) ((bounds j hj).2.1 h4)
      · simpa only [if_neg h4] using And.intro (by decide : 2≤2) (bounds j hj).1
  refine ⟨?_,?_⟩
  · simpa only [one_mul,w] using f7_flow_edge_telescope (m:=1) c w
      (fun j hj => (weight j hj).1) (fun j hj => (weight j hj).2)
  · intro every
    simpa using f7_flow_edge_telescope (k:=k) (m:=7) c (fun _ => 8)
      (fun _ _ => by decide) (fun j hj => (bounds j hj).2.1 (every j hj))

private theorem f7_chain_negative_factor {h : ℕ} (h3 : h%3=2) :
    ∃r∈h.primeFactors,r%3=2 ∧ Odd (h.factorization r) := by
  by_contra! none
  have row (r : ℕ) (rf : r∈h.primeFactors) : r^h.factorization r ≡ 1 [MOD 3] := by
    have rn : ¬3∣r := fun d => (by omega : ¬3∣h) (d.trans (Nat.dvd_of_mem_primeFactors rf))
    by_cases one : r%3=1
    · have single : r ≡ 1 [MOD 3] := one
      simpa only [one_pow] using single.pow (h.factorization r)
    · have two : r%3=2 := by omega
      obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp (none r rf two)
      have square : r*r ≡ 1 [MOD 3] := by
        change (r*r)%3=1
        rw [Nat.mul_mod,two]
      rw [show h.factorization r=2*j by omega,pow_mul,pow_two]
      simpa only [one_pow] using square.pow j
  have eq := Nat.ModEq.prod_one row
  rw [←Nat.prod_primeFactors_pow_factorization (by omega : h≠0)] at eq
  change h%3=1 at eq
  omega

/-- An even dyadic valuation requires a second odd prime, of negative
residue modulo three and odd multiplicity. It survives removal of p. -/
theorem f7_flow_even_edge {p q : ℕ} (pp : p.Prime) (po : Odd p) (p3 : p%3=1) (q3 : q%3=1)
    (edge : p∣q+1) (evenV : Even ((q+1).factorization 2)) :
    ∃r : ℕ,r.Prime ∧ 2<r ∧ r%3=2 ∧ r≠p ∧ r∣q+1 ∧
      Odd ((ordCompl[2] (q+1)).factorization r) ∧
      2^((q+1).factorization 2)*p*r≤q+1 := by
  let h := ordCompl[2] (q+1)
  let w := (q+1).factorization 2
  have split : 2^w*h=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  obtain ⟨j,hj⟩ := evenV
  have power : (2^w:ℕ) ≡ 1 [MOD 3] := by
    rw [show w=2*j by dsimp [w]; omega,pow_mul]
    simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
  have prod := congrArg (fun x : ℕ => x%3) split
  change (2^w*h)%3=(q+1)%3 at prod
  change 2^w%3=1 at power
  rw [Nat.mul_mod,power,one_mul,Nat.mod_mod] at prod
  obtain ⟨r,rf,rr,mult⟩ := f7_chain_negative_factor (show h%3=2 by omega)
  have rp := Nat.prime_of_mem_primeFactors rf
  have rd := Nat.dvd_of_mem_primeFactors rf
  have rt : r≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0) rd
  have pd : p∣h := Nat.dvd_ordCompl_of_dvd_not_dvd edge (by have := Nat.odd_iff.mp po; omega)
  have no : ¬r∣p := by
    intro divides
    have eq := (Nat.prime_dvd_prime_iff_eq rp pp).mp divides
    omega
  have both : p*r∣h := (rp.coprime_iff_not_dvd.mpr no).symm.mul_dvd_of_dvd_of_dvd pd rd
  have size := Nat.mul_le_mul_left (2^w) (Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : q+1≠0)) both)
  rw [←mul_assoc,split] at size
  exact ⟨r,rp,by have := rp.two_le; omega,rr,by omega,rd.trans (Nat.ordCompl_dvd _ _),mult,size⟩

/-- In the exterior equation the negative factor must be a repeated prime.
Its size therefore enters the growth estimate for the same edge. -/
theorem f7_flow_even_kernel {D t p q : ℕ} (F : Finset ℕ) (e : ℕ→ℕ)
    (rows : ∀r∈F,r.Prime ∧ 2100≤r ∧ 0<e r ∧ (r%3=2 → Even (e r)))
    (bal : D*(∏r∈F,(1+r^(e r)))=223*607*3967*2^t*(∏r∈F,r^(e r)))
    (qf : q∈F) (simple : e q=1) (pp : p.Prime) (po : Odd p) (p3 : p%3=1)
    (q3 : q%3=1) (edge : p∣q+1) (evenV : Even ((q+1).factorization 2)) :
    ∃r∈F.filter (fun r => 2≤e r), r%3=2 ∧ r≠p ∧ r∣q+1 ∧
      Odd ((ordCompl[2] (q+1)).factorization r) ∧
      2^((q+1).factorization 2)*p*r≤q+1 ∧
      (2100*2^((q+1).factorization 2))*p≤q+1 := by
  obtain ⟨r,rp,large,modR,ne,hit,mult,size⟩ := f7_flow_even_edge pp po p3 q3 edge evenV
  have fixed (s : ℕ) (sp : s.Prime) (s3 : s%3=1) : r.Coprime s :=
    (Nat.coprime_primes rp sp).mpr (by intro eq; omega)
  have fixedC := ((fixed 223 (by norm_num) (by decide)).mul_right
    (fixed 607 (by norm_num) (by decide))).mul_right (fixed 3967 (by norm_num) (by decide))
  have twoC : r.Coprime 2 := (Nat.coprime_primes rp Nat.prime_two).mpr (by omega)
  have source := dvd_prod_of_mem (fun s => 1+s^(e s)) qf
  change 1+q^(e q) ∣ (∏s∈F,(1+s^(e s))) at source
  rw [simple,pow_one,Nat.add_comm 1 q] at source
  have total := dvd_mul_of_dvd_right (hit.trans source) D
  rw [bal] at total
  have exterior := (fixedC.mul_right (twoC.pow_right t)).dvd_of_dvd_mul_left total
  obtain ⟨s,sf,div⟩ := (rp.prime.dvd_finsetProd_iff _).mp exterior
  have same := (Nat.prime_dvd_prime_iff_eq rp (rows s sf).1).mp (rp.dvd_of_dvd_pow div)
  have rf : r∈F := same ▸ sf
  obtain ⟨_,floorR,positive,phase⟩ := rows r rf
  have er := phase modR
  have scale := Nat.mul_le_mul_left (2^((q+1).factorization 2)*p) floorR
  have upper := scale.trans size
  rw [show 2^((q+1).factorization 2)*p*2100=(2100*2^((q+1).factorization 2))*p by ring] at upper
  exact ⟨r,mem_filter.mpr ⟨rf,by obtain ⟨j,hj⟩ := er; omega⟩,modR,ne,hit,mult,size,upper⟩

/-- For the upper vertex three modulo eight, the full dyadic valuation is two. -/
theorem f7_flow_three_mod_eight {q : ℕ} (q8 : q%8=3) : (q+1).factorization 2=2 := by
  have nz : q+1≠0 := by omega
  have four : 2^2∣q+1 := by omega
  have eight : ¬2^3∣q+1 := by omega
  have lo := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp four
  have up := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr.mt eight
  omega
/-- The square of minus one controls powers in the two nonzero residue classes modulo three. -/
private theorem f7_flow_square_three {r j : ℕ} (r3 : r%3=2) (ej : Even j) :
    r^j ≡ 1 [MOD 3] := by
  obtain ⟨i,hi⟩ := ej
  have square : r*r ≡ 1 [MOD 3] := by change (r*r)%3=1; rw [Nat.mul_mod,r3]
  rw [show j=2*i by omega,pow_mul,pow_two]
  simpa only [one_pow] using square.pow i

private theorem f7_flow_odd_two_three {t : ℕ} (oddT : Odd t) : 2^t ≡ 2 [MOD 3] := by
  obtain ⟨k,hk⟩ := oddT
  rw [hk,pow_succ]
  simpa only [one_mul] using (f7_flow_square_three (by decide : 2%3=2)
    (show Even (2*k) from ⟨k,by omega⟩)).mul (Nat.ModEq.refl 2)

private theorem f7_flow_power_three {r j : ℕ} (rp : r.Prime) (rl : 2100≤r)
    (phase : r%3=2 → Even j) : r^j ≡ 1 [MOD 3] := by
  have no : ¬3∣r := fun d => (show 3≠r by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp d)
  by_cases one : r%3=1
  · simpa only [one_pow] using (show r ≡ 1 [MOD 3] from one).pow j
  · have two : r%3=2 := by omega
    exact f7_flow_square_three two (phase two)

/-- The cardinality of the exterior support is even. The subset of rows whose
dyadic valuation is even has odd cardinality. -/
theorem f7_flow_profile_parity {t : ℕ} (F : Finset ℕ) (e : ℕ→ℕ)
    (rows : ∀r∈F,r.Prime ∧ 2100≤r ∧ 0<e r ∧ (r%3=2 → Even (e r)))
    (tm : t%256=99) (tv : t=(∏r∈F,(1+r^(e r))).factorization 2)
    (bal : (2^(29+t)+1)*(∏r∈F,(1+r^(e r)))=223*607*3967*2^t*(∏r∈F,r^(e r))) :
    Even F.card ∧ Odd (F.filter (fun r => Even ((1+r^(e r)).factorization 2))).card := by
  have oddT : Odd t := Nat.odd_iff.mpr (by omega)
  have evenA : Even (29+t) := Nat.even_iff.mpr (by omega)
  have power (r : ℕ) (rf : r∈F) : r^(e r) ≡ 1 [MOD 3] :=
    f7_flow_power_three (rows r rf).1 (rows r rf).2.1 (rows r rf).2.2.2
  have M := Nat.ModEq.prod_one power
  have U : (∏r∈F,(1+r^(e r))) ≡ 2^F.card [MOD 3] := by
    have cast := Nat.ModEq.prod (s:=F) (g:=fun _ => 2)
      (fun r rf => (Nat.ModEq.refl 1).add (power r rf))
    simpa only [prod_const] using cast
  have D : 2^(29+t)+1 ≡ 2 [MOD 3] :=
    (f7_flow_square_three (by decide : 2%3=2) evenA).add (Nat.ModEq.refl 1)
  have rhs := (((by decide : (223*607*3967:ℕ) ≡ 1 [MOD 3]).mul
    (f7_flow_odd_two_three oddT)).mul M)
  have evenF : Even F.card := by
    by_contra fail
    have cmp := D.mul (U.trans (f7_flow_odd_two_three (Nat.not_even_iff_odd.mp fail)))
    rw [bal] at cmp
    exact (by decide : ¬(2*2:ℕ) ≡ 2 [MOD 3]) (cmp.symm.trans rhs)
  let w (r : ℕ) := (1+r^(e r)).factorization 2
  have sumW : (∑r∈F,w r)=t := by
    rw [tv,Nat.factorization_prod_apply (fun _ _ => by positivity)]
  have oddRows := (Finset.odd_sum_iff_odd_card_odd w).mp (sumW ▸ oddT)
  have part := F.card_filter_add_card_filter_not (fun r => Odd (w r))
  simp only [Nat.not_odd_iff_even] at part
  refine ⟨evenF,Nat.odd_iff.mpr ?_⟩
  have := Nat.odd_iff.mp oddRows
  have := Nat.even_iff.mp evenF
  change (F.filter (fun r => Even (w r))).card%2=1
  omega
/-- Each even-valuation row sends an odd number of copies of a repeated
negative prime. Its own base is a positive nonbinary prime of odd exponent. -/
theorem f7_flow_even_sender {t q : ℕ} (F : Finset ℕ) (e : ℕ→ℕ)
    (rows : ∀r∈F,r.Prime ∧ 2100≤r ∧ 0<e r ∧ (r%3=2 → Even (e r)))
    (tm : t%256=99)
    (bal : (2^(29+t)+1)*(∏r∈F,(1+r^(e r)))=223*607*3967*2^t*(∏r∈F,r^(e r)))
    (qf : q∈F) (evenW : Even ((1+q^(e q)).factorization 2)) :
    q%3=1 ∧ q%4=3 ∧ Odd (e q) ∧ ¬q∣2^(29+t)+1 ∧
    ∃r∈F.filter (fun r => 2≤e r), r%3=2 ∧ r≠q ∧ r∣1+q^(e q) ∧
      Odd ((1+q^(e q)).factorization r) := by
  obtain ⟨qp,ql,_,phase⟩ := rows q qf
  let N := 1+q^(e q)
  let h := ordCompl[2] N
  have nz : N≠0 := by dsimp [N]; positivity
  have qo := qp.odd_of_ne_two (by omega)
  have vpos : 1≤N.factorization 2 := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization nz).mp
    have := Nat.odd_iff.mp (qo.pow (n:=e q))
    dsimp [N]
    omega
  have d4 : 4∣N := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization nz (k:=2)).mpr
    change Even (N.factorization 2) at evenW
    obtain ⟨i,hi⟩ := evenW
    omega
  have power4 : q^(e q)%4=3 := by dsimp [N] at d4; omega
  have q4 : q%4=3 := by
    by_contra fail
    have single : q ≡ 1 [MOD 4] := by
      change q%4=1
      have := Nat.odd_iff.mp qo
      omega
    have pow4 : q^(e q) ≡ 1 [MOD 4] := by simpa only [one_pow] using single.pow (e q)
    change q^(e q)%4=1 at pow4
    omega
  have eo : Odd (e q) := by
    by_contra fail
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp fail
    have sq : q*q ≡ 1 [MOD 4] := by change (q*q)%4=1; rw [Nat.mul_mod,q4]
    have whole : q^(e q) ≡ 1 [MOD 4] := by
      rw [show e q=2*j by omega,pow_mul,pow_two]
      simpa only [one_pow] using sq.pow j
    change q^(e q)%4=1 at whole
    omega
  have no3 : ¬3∣q := fun d => (show 3≠q by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d)
  have q3 : q%3=1 := by
    have n2 : q%3≠2 := fun hh => (Nat.not_even_iff_odd.mpr eo) (phase hh)
    have n0 : q%3≠0 := Nat.dvd_of_mod_eq_zero.mt no3
    clear * - n2 n0
    omega
  have off : ¬q∣2^(29+t)+1 := by
    intro hit
    have k := f7_flow_seed_residue qp (by omega) (by omega : 128∣29+t) hit
    omega
  have pw : q^(e q)%3=1 := f7_flow_power_three qp ql phase
  have Nv : 2^(N.factorization 2) ≡ 1 [MOD 3] := f7_flow_square_three (by decide : 2%3=2) evenW
  have split : 2^(N.factorization 2)*h=N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have modN := congrArg (fun x : ℕ => x%3) split
  change (2^(N.factorization 2)*h)%3=N%3 at modN
  change 2^(N.factorization 2)%3=1 at Nv
  rw [Nat.mul_mod,Nv,one_mul,Nat.mod_mod] at modN
  have h3 : h%3=2 := by change h%3=(1+q^(e q))%3 at modN; omega
  obtain ⟨r,rf,rr,mult⟩ := f7_chain_negative_factor h3
  have rp := Nat.prime_of_mem_primeFactors rf
  have rd := Nat.dvd_of_mem_primeFactors rf
  have r2 : r≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz rd
  have hit : r∣N := rd.trans (Nat.ordCompl_dvd _ _)
  have oddR : Odd (N.factorization r) := by
    change Odd ((ordCompl[2] N).factorization r) at mult
    rwa [Nat.factorization_ordCompl,Finsupp.erase_ne r2] at mult
  have notB : ¬r∣223*607*3967 := by
    intro divide
    have term := f7_flow_targets_complete rp divide
    simp only [mem_insert,mem_singleton] at term
    rcases term with rfl|rfl|rfl <;> norm_num at rr
  have twoC := (Nat.coprime_primes rp Nat.prime_two).mpr r2
  have cop := (rp.coprime_iff_not_dvd.mpr notB).mul_right (twoC.pow_right t)
  have source : N ∣ (∏r∈F,(1+r^(e r))) := dvd_prod_of_mem (fun r => 1+r^(e r)) qf
  have total := dvd_mul_of_dvd_right (hit.trans source) (2^(29+t)+1)
  rw [bal] at total
  obtain ⟨s,sf,sup⟩ := (rp.prime.dvd_finsetProd_iff _).mp (cop.dvd_of_dvd_mul_left total)
  have eq := (Nat.prime_dvd_prime_iff_eq rp (rows s sf).1).mp (rp.dvd_of_dvd_pow sup)
  have inF : r∈F := eq ▸ sf
  have pos := (rows r inF).2.2.1
  obtain ⟨j,hj⟩ := (rows r inF).2.2.2 rr
  exact ⟨q3,q4,eo,off,r,mem_filter.mpr ⟨inF,by omega⟩,rr,by omega,hit,oddR⟩
/-- A simple exterior prime receives one copy, from the binary seed or from
one exterior row. A simple exterior supplier is strictly larger. -/
theorem f7_simple_source {F : Finset ℕ} {e : ℕ → ℕ} {D B t r : ℕ}
    (valid : ∀ q ∈ F, q.Prime ∧ q≠2 ∧ 0<e q) (Dpos : 0<D) (Bpos : 0<B)
    (absent : ∀ q ∈ F, ¬q∣B)
    (balance : D*(∏ q ∈ F, (1+q^e q))=B*2^t*(∏ q ∈ F, q^e q))
    (hr : r∈F) (one : e r=1) :
    (r∣D ∧ ¬r^2∣D ∧ ∀ q ∈ F, ¬r∣1+q^e q) ∨
    (¬r∣D ∧ ∃ q ∈ F, r∣1+q^e q ∧ ¬r^2∣1+q^e q ∧
      (∀ y ∈ F, r∣1+y^e y → y=q) ∧ (e q=1 → r<q ∧ 2*r≤q+1)) := by
  classical
  let M := ∏ q ∈ F, q^e q
  let w := fun q : ℕ => 1+q^e q
  let U := ∏ q ∈ F, w q
  obtain ⟨rp,r2,_⟩ := valid r hr
  have mpos : 0<M := Finset.prod_pos fun q hq => pow_pos (valid q hq).1.pos _
  have upos : 0<U := Finset.prod_pos fun q _ => by dsimp [w]; positivity
  have valueM : M.factorization r=e r := by
    rw [show M=∏ q ∈ F, q^e q from rfl, Nat.factorization_prod_apply (fun q hq => (pow_pos (valid q hq).1.pos _).ne')]
    calc (∑ q ∈ F, (q^e q).factorization r) = ∑ q ∈ F, if q=r then e r else 0 := by
           apply Finset.sum_congr rfl
           intro q hq
           rw [(valid q hq).1.factorization_pow,Finsupp.single_apply]
           split <;> simp_all
         _ = _ := by simp [hr]
  have not2 : ¬r∣2^t := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  have eqn : D*U=B*2^t*M := by simpa only [U,M,w] using balance
  have val : (D*U).factorization r=1 := by
    rw [eqn, Nat.factorization_mul (by positivity) mpos.ne',Nat.factorization_mul Bpos.ne' (by positivity),
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (absent r hr),
      Nat.factorization_eq_zero_of_not_dvd not2,valueM,one]
  have nosq : ¬r^2∣D*U := by rw [rp.pow_dvd_iff_le_factorization (mul_pos Dpos upos).ne',val]; decide
  have all := Nat.dvd_of_factorization_pos (show (D*U).factorization r ≠ 0 by rw [val]; decide)
  have unit (q : ℕ) (hq : q∈F) : w q∣U := Finset.dvd_prod_of_mem w hq
  by_cases seed : r∣D
  · left
    refine ⟨seed,fun sq => nosq (sq.trans (dvd_mul_right _ _)),?_⟩
    intro q hq d
    exact nosq (by rw [pow_two]; exact Nat.mul_dvd_mul seed (d.trans (unit q hq)))
  · right
    have du : r∣U := (rp.dvd_mul.mp all).resolve_left seed
    obtain ⟨q,hq,dq⟩ := (rp.prime.dvd_finsetProd_iff w).mp du
    have oneRow : ¬r^2∣U := fun h => nosq (h.trans (dvd_mul_left U D))
    refine ⟨seed,q,hq,dq,fun sq => oneRow (sq.trans (unit q hq)),?_,?_⟩
    · intro y hy dy
      by_contra neq
      have other := dy.trans (Finset.dvd_prod_of_mem w (Finset.mem_erase.mpr ⟨neq,hy⟩))
      apply oneRow
      change r^2∣∏ z ∈ F, w z
      rw [←Finset.mul_prod_erase F w hq,pow_two]
      exact Nat.mul_dvd_mul dq other
    · intro simple
      have hit : r∣q+1 := by simpa only [w,simple,pow_one,Nat.add_comm 1 q] using dq
      have two : 2∣q+1 := by have := Nat.odd_iff.mp ((valid q hq).1.odd_of_ne_two (valid q hq).2.1); omega
      have evenMult := ((Nat.coprime_primes Nat.prime_two rp).mpr r2.symm).mul_dvd_of_dvd_of_dvd two hit
      have size := Nat.le_of_dvd (Nat.succ_pos q) evenMult
      have := rp.two_le
      exact ⟨by omega,size⟩
/-- The three possible sources partition the exterior simple support. -/
theorem f7_simple_channels {F : Finset ℕ} {e : ℕ → ℕ} {D B t : ℕ}
    (valid : ∀ q ∈ F, q.Prime ∧ q≠2 ∧ 0<e q) (Dpos : 0<D) (Bpos : 0<B)
    (absent : ∀ q ∈ F, ¬q∣B)
    (balance : D*(∏ q ∈ F, (1+q^e q))=B*2^t*(∏ q ∈ F, q^e q)) :
    let P := F.filter (fun r => e r=1)
    let A := P.filter (fun r => r∣D)
    let R := P.filter (fun r => ∃ q ∈ F, 2≤e q ∧ r∣1+q^e q)
    let C := P.filter (fun r => ∃ q ∈ P, r∣q+1)
    Disjoint A R ∧ Disjoint A C ∧ Disjoint R C ∧ P=A∪R∪C ∧
      P.card=A.card+R.card+C.card ∧
      ∀ r ∈ P, r∉A∪R → ∃ q ∈ P, r<q ∧ r∣q+1 := by
  classical
  let P := F.filter (fun r => e r=1)
  let A := P.filter (fun r => r∣D)
  let R := P.filter (fun r => ∃ q ∈ F, 2≤e q ∧ r∣1+q^e q)
  let C := P.filter (fun r => ∃ q ∈ P, r∣q+1)
  change Disjoint A R ∧ Disjoint A C ∧ Disjoint R C ∧ P=A∪R∪C ∧ P.card=A.card+R.card+C.card ∧ _
  have profile (r) (hr : r∈P) := f7_simple_source valid Dpos Bpos absent balance
    (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
  have simpleHit {r q : ℕ} (hq : q∈P) : r∣q+1 ↔ r∣1+q^e q := by
    rw [(Finset.mem_filter.mp hq).2,pow_one, Nat.add_comm 1 q]
  have ar : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    intro r inA inR
    obtain ⟨hr,seed⟩ := Finset.mem_filter.mp inA
    obtain ⟨q,hq,_,hit⟩ := (Finset.mem_filter.mp inR).2
    exact (profile r hr).elim (fun h => h.2.2 q hq hit) (fun h => h.1 seed)
  have ac : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro r inA inC
    obtain ⟨hr,seed⟩ := Finset.mem_filter.mp inA
    obtain ⟨q,hq,hit⟩ := (Finset.mem_filter.mp inC).2
    exact (profile r hr).elim (fun h => h.2.2 q (Finset.mem_filter.mp hq).1 ((simpleHit hq).mp hit)) (fun h => h.1 seed)
  have rc : Disjoint R C := by
    apply Finset.disjoint_left.mpr
    intro r inR inC
    obtain ⟨hr,q,hq,multi,hit⟩ := Finset.mem_filter.mp inR
    obtain ⟨y,hy,ysup⟩ := (Finset.mem_filter.mp inC).2
    rcases profile r hr with h | ⟨_,u,_,_,_,unique,_⟩
    · exact h.2.2 q hq hit
    · have uy := unique y (Finset.mem_filter.mp hy).1 ((simpleHit hy).mp ysup)
      have uq := unique q hq hit
      have simple := (Finset.mem_filter.mp hy).2
      rw [uy] at simple
      rw [uq] at multi
      omega
  have roots (r) (hr : r∈P) (out : r∉A∪R) : ∃ q ∈ P, r<q ∧ r∣q+1 := by
    rcases profile r hr with h | ⟨_,q,hq,dq,_,_,edge⟩
    · exact (out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,h.1⟩))).elim
    · have lo := (valid q hq).2.2
      by_cases one : e q=1
      · have inP : q∈P := Finset.mem_filter.mpr ⟨hq,one⟩
        exact ⟨q,inP,(edge one).1,(simpleHit inP).mpr dq⟩
      · exact (out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,q,hq,by omega,dq⟩))).elim
  have cover : P=A∪R∪C := by
    apply Finset.Subset.antisymm
    · intro r hr
      by_cases h : r∈A∪R
      · exact Finset.mem_union_left _ h
      · obtain ⟨q,hq,_,edge⟩ := roots r hr h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,q,hq,edge⟩)
    · exact Finset.union_subset (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)) (Finset.filter_subset ..)
  refine ⟨ar,ac,rc,cover,?_,roots⟩
  calc P.card = (A∪R∪C).card := congrArg Finset.card cover
       _ = _ := by rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,rc⟩),Finset.card_union_of_disjoint ar]
/-- Roots, a branching cap, and a path-length cap bound all simple vertices.
Each round takes the previous set together with every child of that set. -/
theorem f7_forest_count (P R : Finset ℕ) (B h : ℕ) (roots : R⊆P)
    (parent : ∀ p ∈ P, p∉R → ∃ q ∈ P, p∣q+1)
    (branch : ∀ q ∈ P, (P.filter (fun p => p∣q+1)).card ≤ B)
    (height : ∀ (k : ℕ) (f : ℕ→ℕ), (∀ j ≤ k, f j∈P) →
      (∀ j < k, f j∣f (j+1)+1) → k≤h) : P.card ≤ R.card*(B+1)^(h+1) := by
  classical
  let children := fun q : ℕ => P.filter (fun p => p∣q+1)
  let A : ℕ → Finset ℕ := Nat.rec R (fun _ prev => prev ∪ prev.biUnion children)
  have step (n : ℕ) : A (n+1)=A n ∪ (A n).biUnion children := rfl
  have start : A 0=R := rfl
  have stays (n : ℕ) : R⊆A n := by
    induction n with
    | zero => rw [start]
    | succ n ih => exact ih.trans (Finset.subset_union_left (s₂ := (A n).biUnion children))
  have good (n : ℕ) : A n⊆P := by
    induction n with
    | zero => simpa only [start] using roots
    | succ n ih =>
      rw [step]
      intro x hx
      rcases Finset.mem_union.mp hx with old|new
      · exact ih old
      · obtain ⟨q,_,cq⟩ := Finset.mem_biUnion.mp new
        exact (Finset.mem_filter.mp cq).1
  have growth (n : ℕ) : (A n).card≤R.card*(B+1)^n := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have spread := Finset.card_biUnion_le_card_mul (A n) children B (fun q hq => branch q (good n hq))
      calc (A (n+1)).card ≤ (A n).card + ((A n).biUnion children).card := Finset.card_union_le _ _
           _ ≤ (A n).card*(B+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
           _ ≤ (R.card*(B+1)^n)*(B+1) := Nat.mul_le_mul_right _ ih
           _ = _ := by rw [pow_succ,Nat.mul_assoc]
  have escape : ∀ k p, p∈P → p∉A k → ∃ f : ℕ→ℕ,
      f 0=p ∧ (∀ j ≤ k, f j∈P) ∧ ∀ j < k, f j∣f (j+1)+1 := by
    intro k
    induction k with
    | zero =>
      intro p hp _
      exact ⟨fun _ => p,rfl,fun _ _ => hp,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ k ih =>
      intro p hp outside
      obtain ⟨q,hq,edge⟩ := parent p hp (fun h => outside (stays (k+1) h))
      have missing : q∉A k := by
        intro h
        apply outside
        rw [step]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,h,Finset.mem_filter.mpr ⟨hp,edge⟩⟩)
      obtain ⟨f,fq,path,edges⟩ := ih q hq missing
      let g : ℕ→ℕ := fun n => match n with | 0 => p | j+1 => f j
      refine ⟨g,rfl,?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact hp
        | succ j => exact path j (by omega)
      · intro j hj
        cases j with
        | zero => simpa only [g,fq] using edge
        | succ j => exact edges j (by omega)
  have covered : P⊆A (h+1) := by
    intro p hp
    by_contra absent
    obtain ⟨f,_,path,edges⟩ := escape (h+1) p hp absent
    exact (Nat.not_succ_le_self h) (height (h+1) f path edges)
  exact (Finset.card_le_card covered).trans (growth (h+1))
/-- Uniqueness of the supplier and the decreasing direction of simple edges
turn the two source counts, branching and path length into a rank bound. -/
theorem fseven_rank_from_forest {F : Finset ℕ} {e : ℕ→ℕ} {D b t x y w h : ℕ}
    (valid : ∀q∈F,q.Prime ∧ q≠2 ∧ 0<e q) (dp : 0<D) (bp : 0<b) (absent : ∀q∈F,¬q∣b)
    (balance : D*(∏q∈F,(1+q^(e q)))=b*2^t*(∏q∈F,q^(e q))) :
    let P := F.filter (fun r => e r=1)
    let R := F.filter (fun r => 2≤e r)
    (P.filter (fun r => r∣D)).card≤x →
    (P.filter (fun r => ∃ q∈R,r∣1+q^(e q))).card≤y →
    (∀q∈P,(P.filter (fun r => r∣q+1)).card≤w) →
    (∀(k:ℕ)(f:ℕ→ℕ),(∀j≤k,f j∈P) → (∀j<k,f j∣f (j+1)+1) → k≤h) →
    F.card≤R.card+(x+y)*(w+1)^(h+1) := by
  intro P R a1 a2 branch height
  let A := P.filter (fun r => r∣D)
  let Y := P.filter (fun r => ∃q∈F,2≤e q ∧ r∣1+q^(e q))
  have matchY : Y=P.filter (fun r => ∃q∈R,r∣1+q^(e q)) := by
    ext r
    simp only [Y,R,mem_filter]
    constructor
    · rintro ⟨pr,q,qf,qe,dv⟩
      exact ⟨pr,q,⟨qf,qe⟩,dv⟩
    · rintro ⟨pr,q,⟨qf,qe⟩,dv⟩
      exact ⟨pr,q,qf,qe,dv⟩
  have rootIn : A∪Y⊆P := union_subset (filter_subset _ _) (filter_subset _ _)
  have channels := f7_simple_channels valid dp bp absent balance
  have parent (r : ℕ) (rp : r∈P) (out : r∉A∪Y) : ∃q∈P,r∣q+1 := by
    obtain ⟨q,qp,_,dv⟩ := channels.2.2.2.2.2 r rp out
    exact ⟨q,qp,dv⟩
  have forest := f7_forest_count P (A∪Y) w h rootIn parent branch height
  have rootBound : (A∪Y).card≤x+y := (card_union_le A Y).trans
    (Nat.add_le_add a1 (matchY ▸ a2 : Y.card≤y))
  have allRows : F⊆R∪P := by
    intro r rf
    by_cases one : e r=1
    · exact mem_union_right _ (mem_filter.mpr ⟨rf,one⟩)
    · have pos := (valid r rf).2.2
      exact mem_union_left _ (mem_filter.mpr ⟨rf,by omega⟩)
  exact ((card_le_card allRows).trans (card_union_le R P)).trans
    (Nat.add_le_add_left (forest.trans (Nat.mul_le_mul_right _ rootBound)) _)

/-- None of the deleted terminal primes belongs to the exterior. -/
theorem fseven_no_terminal {p : ℕ} (pp : p.Prime) (lo : 2100≤p) (ne : p≠3967) :
    ¬p∣536977087 := by
  intro hd
  change p∣(223*607)*3967 at hd
  rcases pp.dvd_mul.mp hd with h|h
  · rcases pp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0<223) h; omega
    · have := Nat.le_of_dvd (by decide : 0<607) h; omega
  · exact ne ((Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp h)

/-- Each edge with even binary valuation v contributes a multiplier at
least 2100 times 2^v, since its odd cofactor has a repeated prime.
The edge multipliers accumulate along the path. -/
theorem fseven_weighted_path {k : ℕ} (f : ℕ→ℕ)
    (simple : ∀j<k,2*f j≤f (j+1)+1 ∧ (f (j+1)%4=3 → 8*f j≤f (j+1)+1))
    (extra : ∀j<k,Even ((f (j+1)+1).factorization 2) →
      (2100*2^((f (j+1)+1).factorization 2))*f j≤f (j+1)+1) :
    (∏j∈range k,let v := (f (j+1)+1).factorization 2
      if Even v then 2100*2^v else if f (j+1)%4=3 then 8 else 2)*(f 0-1)≤f k-1 := by
  let w (j : ℕ) := let v := (f (j+1)+1).factorization 2
                    if Even v then 2100*2^v else if f (j+1)%4=3 then 8 else 2
  have weight (j : ℕ) (jk : j<k) : 2≤w j ∧ w j*f j≤f (j+1)+1 := by
    dsimp only [w]
    by_cases ev : Even ((f (j+1)+1).factorization 2)
    · rw [if_pos ev]
      have pos : 0<(2:ℕ)^((f (j+1)+1).factorization 2) := pow_pos (by decide) _
      exact ⟨by omega,extra j jk ev⟩
    · rw [if_neg ev]
      by_cases four : f (j+1)%4=3
      · rw [if_pos four]; exact ⟨by decide,(simple j jk).2 four⟩
      · rw [if_neg four]; exact ⟨by decide,(simple j jk).1⟩
  simpa only [one_mul,w] using f7_flow_edge_telescope (m:=1) f w
    (fun j jk => (weight j jk).1) (fun j jk => (weight j jk).2)
private theorem f7gap_facprod {J : Finset ℕ} {e : ℕ→ℕ} (h : ∀p∈J,p.Prime) (q : ℕ) :
    (∏p∈J,p^(e p)).factorization q = if q∈J then e q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (h p hp).ne_zero)]
  calc
    _ = ∑p∈J, (if p=q then e p else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(h p hp).factorization_pow,Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' J q e

theorem f7gap_realize {F : Finset ℕ} {e : ℕ→ℕ}
    (hf : ∀p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<e p ∧
      (e p=1 → 5057≤p) ∧ (p%3=2 → Even (e p))) :
    let M := ∏p∈F,p^(e p)
    let U := ∏p∈F,(1+p^(e p))
    let t := U.factorization 2
    let a := 29+t
    let n := 2^a*33209347945515*M
    let C := ({3,5,7,19,31,223,607,3967}:Finset ℕ)
    536977087*M=2^29*U+U/2^t →
    Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors=insert 2 C∪F ∧ padicValNat 2 n=a ∧
      (∀p∈C,n.factorization p=1) ∧ (∀p∈F,n.factorization p=e p) := by
  classical
  intro M U t a n C scalar
  let K := insert 2 C ∪ F
  let d (p : ℕ) := if p=2 then a else if p∈C then 1 else e p
  have Cpr : ∀p∈C,p.Prime ∧ p≠2 := by
    intro p hp
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have twoC : 2∉C := by decide
  have dis : Disjoint (insert 2 C) F := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp pf
    obtain ⟨_,lo,nq,_⟩ := hf p pf
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  have d2 : d 2 = a := by simp [d]
  have dc {p : ℕ} (pc : p∈C) : d p = 1 := by simp [d,(Cpr p pc).2,pc]
  have df {p : ℕ} (pf : p∈F) : d p=e p := by
    have pc : p∉C := fun h => Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem h) pf
    have lo := (hf p pf).2.1
    simp [d,show p≠2 by omega,pc]
  have Kpr : ∀p∈K,p.Prime ∧ 0<d p := by
    intro p h
    rcases Finset.mem_union.mp h with b | pf
    · rcases Finset.mem_insert.mp b with rfl | pc
      · exact ⟨Nat.prime_two,by rw [d2]; dsimp [a]; omega⟩
      · exact ⟨(Cpr p pc).1,by rw [dc pc]; decide⟩
    · exact ⟨(hf p pf).1,by rw [df pf]; exact (hf p pf).2.2.2.1⟩
  have Cx : (∏p∈C,p^(d p))=33209347945515 := by
    calc _=∏p∈C,p := by apply Finset.prod_congr rfl; intro p pc; rw [dc pc,pow_one]
         _=_ := by decide
  have Fx : (∏p∈F,p^(d p))=M := Finset.prod_congr rfl (fun p pf => by rw [df pf])
  have ndef : n=∏p∈K,p^(d p) := by
    rw [Finset.prod_union dis,Finset.prod_insert twoC,d2,Cx,Fx]
  have fac (p : ℕ) : n.factorization p=if p∈K then d p else 0 := by
    rw [ndef,f7gap_facprod (fun p hp => (Kpr p hp).1)]
  have K2 : 2∈K := Finset.mem_union_left _ (Finset.mem_insert_self 2 C)
  have KC {p : ℕ} (pc : p∈C) : p∈K := Finset.mem_union_left _ (Finset.mem_insert_of_mem pc)
  have KF {p : ℕ} (pf : p∈F) : p∈K := Finset.mem_union_right _ pf
  have at2 : n.factorization 2=a := by rw [fac,if_pos K2,d2]
  have atC {p : ℕ} (pc : p∈C) : n.factorization p=1 := by rw [fac,if_pos (KC pc),dc pc]
  have atF {p : ℕ} (pf : p∈F) : n.factorization p=e p := by rw [fac,if_pos (KF pf),df pf]
  have support : n.primeFactors=K := by
    ext p
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,fac]
    by_cases h : p∈K
    · simp [h,(Kpr p h).2.ne']
    · simp [h]
  have n0 : n≠0 := by
    rw [ndef]; exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (Kpr p hp).1.ne_zero)
  have U0 : U≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by dsimp; omega)
  have Ud : 2^t∣U := (Nat.prime_two.pow_dvd_iff_le_factorization U0).mpr le_rfl
  have scale := congrArg (fun b : ℕ => 2^t*b) scalar
  change 2^t*(536977087*M)=2^t*(2^29*U+U/2^t) at scale
  rw [Nat.mul_add,Nat.mul_div_cancel' Ud] at scale
  have tail : (1+2^a)*U=536977087*(2^t*M) := by
    dsimp [a]; rw [pow_add]; nlinarith only [scale]
  have CS : (∏p∈C,(1+p^n.factorization p))=66405563105280 := by
    calc _=∏p∈C,(1+p) := by apply Finset.prod_congr rfl; intro p pc; rw [atC pc,pow_one]
         _=_ := by decide
  have FS : (∏p∈F,(1+p^n.factorization p))=U := Finset.prod_congr rfl (fun p pf => by rw [atF pf])
  have full : (∏p∈n.primeFactors,(1+p^n.factorization p))=2*n := by
    rw [support,Finset.prod_union dis,Finset.prod_insert twoC,at2,CS,FS]
    calc _=((1+2^a)*U)*66405563105280 := by ring
         _=2*n := by rw [tail]; dsimp [n,a]; rw [pow_add]; ring
  have ud := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_sum_proper_add n0).symm.trans
    ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod n0).trans full)
  exact ⟨⟨by omega,Nat.pos_of_ne_zero n0⟩,support,(Nat.factorization_def n Nat.prime_two).symm.trans at2,
    fun _ => atC,fun _ => atF⟩

/-- Every exterior profile is realized, so the parent uniformly bounds its support. -/
theorem f7gap_rebuild (upper : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1) :
  ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ→ℕ),
    (∀p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<e p ∧
      (e p=1 → 5057≤p) ∧ (p%3=2 → Even (e p))) →
    let R := F.filter (fun p => 2≤e p)
    (∀z∈R,R.card+3≤z) →
    (∏z∈R,(((z:ℚ)+1)/((z:ℚ)-2-(R.card:ℚ))))≤2101/2097 →
    let M := ∏p∈F,p^(e p)
    let U := ∏p∈F,(1+p^(e p))
    let t := U.factorization 2
    let a := 29+t
    let D := 2^a+1
    t%256=99 → 536977087*M=2^29*U+U/2^t →
    (∃z∈R,z%3=2 ∧ z%512=1 ∧ z∣Nat.fermatNumber 7 ∧ z∣D) →
    (∀q∈({223,607,3967}:Finset ℕ),∃p∈F,Odd (e p) ∧ p%3=1 ∧ q∣1+p^(e p)) →
    F.card≤B := by
  classical
  obtain ⟨A,cap⟩ := upper
  refine ⟨A+2,?_⟩
  intro F e hf R rsize rprod M U t a D tmod scalar anchor supply
  let C := ({3,5,7,19,31,223,607,3967} : Finset ℕ)
  let n := 2^a*33209347945515*M
  obtain ⟨perfect,supp,v2,vC,vF⟩ := f7gap_realize hf scalar
  change Erdos1052.IsUnitaryPerfect n at perfect
  change n.primeFactors=insert 2 C∪F at supp
  change padicValNat 2 n=a at v2
  change ∀p∈C,n.factorization p=1 at vC
  change ∀p∈F,n.factorization p=e p at vF
  have n0 := perfect.2.ne'
  have fs : F⊆n.primeFactors := by rw [supp]; exact Finset.subset_union_right
  have cd {p : ℕ} (pc : p∈C) : p∣n := by
    apply Nat.dvd_of_mem_primeFactors
    rw [supp]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem pc)
  have classify {p : ℕ} (pp : p.Prime) (pn : p∣n) : p=2 ∨ p∈C ∨ p∈F := by
    have hit := pp.mem_primeFactors pn n0
    rw [supp,Finset.mem_union,Finset.mem_insert] at hit
    tauto
  have rep (p : ℕ) : p∈R ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
    constructor
    · intro pr
      obtain ⟨pf,eh⟩ := Finset.mem_filter.mp pr
      have pp := (hf p pf).1
      have lo := (hf p pf).2.1
      exact ⟨pp,by omega,(pp.pow_dvd_iff_le_factorization n0).mpr ((vF p pf).symm ▸ eh)⟩
    · rintro ⟨pp,p2,sq⟩
      have v := (pp.pow_dvd_iff_le_factorization n0).mp sq
      have pn := (dvd_pow_self p (by decide : 2≠0)).trans sq
      rcases classify pp pn with hit | pc | pf
      · exact (p2 hit).elim
      · rw [vC p pc] at v; omega
      · exact Finset.mem_filter.mpr ⟨pf,vF p pf ▸ v⟩
  have low : ∀z∈R,2100≤z ∧ R.card+3≤z := fun z zr =>
    ⟨(hf z (Finset.mem_filter.mp zr).1).2.1,rsize z zr⟩
  have small : ∀q : ℕ,q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 := by
    intro q qp qn ql
    rcases classify qp qn with rfl | qc | qf
    · exact Or.inl rfl
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at qc
      omega
    · have := (hf q qf).2.1; omega
  have gap : ∀q : ℕ,q.Prime → n.factorization q=1 → q∉C → 5057≤q := by
    intro q qp qv qc
    have qn := (qp.dvd_iff_one_le_factorization n0).mpr qv.ge
    rcases classify qp qn with rfl | hit | qf
    · rw [Nat.factorization_def n Nat.prime_two,v2] at qv
      dsimp [a] at qv
      omega
    · exact (qc hit).elim
    · exact (hf q qf).2.2.2.2.1 ((vF q qf).symm.trans qv)
  have sign : ∀ q : ℕ,q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈R ∧ Even (n.factorization q) := by
    intro q qp q2 q5 qm qn
    rcases classify qp qn with h | qc | qf
    · exact (q2 h).elim
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at qc
      rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · have pos := (hf q qf).2.2.2.1
      have even := (hf q qf).2.2.2.2.2 qm
      have large : 2≤e q := by obtain ⟨k,h⟩ := even; omega
      exact ⟨Finset.mem_filter.mpr ⟨qf,large⟩,(vF q qf).symm ▸ even⟩
  obtain ⟨z,zR,zm,zr,zfer,zD⟩ := anchor
  have zF := (Finset.mem_filter.mp zR).1
  have ze : 2≤e z := (Finset.mem_filter.mp zR).2
  have nsq : ¬Squarefree (n/2^(padicValNat 2 n)) := by
    have divM : z^2∣M := (Nat.pow_dvd_pow z ze).trans (Finset.dvd_prod_of_mem (fun p => p^(e p)) zF)
    rw [v2]
    change ¬Squarefree ((2^a*33209347945515*M)/2^a)
    rw [mul_assoc,Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
    intro sf
    apply (Nat.squarefree_iff_prime_squarefree.mp sf z (hf z zF).1)
    simpa only [←sq] using divM.trans (dvd_mul_left M 33209347945515)
  have mod256 : padicValNat 2 n % 256=128 := by rw [v2]; dsimp [a]; omega
  have w : ∃u z k : ℕ,Odd u ∧ padicValNat 2 n = 128*u ∧ z∈R ∧ z%3=2 ∧
      Even (n.factorization z) ∧ z∣Nat.fermatNumber 7 ∧ z=k*512+1 ∧ z∣2^(padicValNat 2 n)+1 := by
    refine ⟨2*(t/256)+1,z,z/512,⟨t/256,by omega⟩,?_,zR,zm,?_,zfer,by omega,?_⟩
    · rw [v2]; dsimp [a]; omega
    · rw [vF z zF]; exact (hf z zF).2.2.2.2.2 zm
    · rwa [v2]
  have supps : ∀q∈({223,607,3967} : Finset ℕ), ∃p∈n.primeFactors,
      Odd (n.factorization p) ∧ p%3=1 ∧ q∣1+p^(n.factorization p) := by
    intro q hq
    obtain ⟨p,pf,odd,pm,qp⟩ := supply q hq
    exact ⟨p,fs pf,by rwa [vF p pf],pm,by rwa [vF p pf]⟩
  have bound := cap n perfect nsq R rep low rprod (cd (p:=3) (by decide)) (cd (p:=5) (by decide))
    (cd (p:=7) (by decide)) (cd (p:=19) (by decide)) (cd (p:=31) (by decide))
    (cd (p:=223) (by decide)) (cd (p:=607) (by decide)) (cd (p:=3967) (by decide))
    (vC 3967 (by decide)) small gap sign mod256 w supps
  have number := (Finset.card_le_card fs).trans (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le perfect)
  omega
/-- Count exterior simple primes supplied by the binary factor. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ→ℕ),
    (∀p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<e p ∧
      (e p=1 → 5057≤p) ∧ (p%3=2 → Even (e p))) →
    let R := F.filter (fun p => 2≤e p)
    let P := F.filter (fun p => e p=1)
    (∀z∈R,R.card+3≤z) →
    (∏z∈R,(((z:ℚ)+1)/((z:ℚ)-2-(R.card:ℚ))))≤2101/2097 →
    let M := ∏p∈F,p^(e p)
    let U := ∏p∈F,(1+p^(e p))
    let t := U.factorization 2
    let a := 29+t
    let D := 2^a+1
    t%256=99 → 536977087*M=2^29*U+U/2^t →
    (∃z∈R,z%3=2 ∧ z%512=1 ∧ z∣Nat.fermatNumber 7 ∧ z∣D) →
    (∀q∈({223,607,3967}:Finset ℕ),∃p∈F,Odd (e p) ∧ p%3=1 ∧ q∣1+p^(e p)) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1+p^(e p)).factorization 2))).card) →
    (∀z∈R,z%3=2 → z∣Nat.fermatNumber 7 →
      let u := a/128
      (∀ j<u.factorization z,∃r∈R.erase z, r%3=2 ∧ r∣D ∧
        orderOf ((2:ZMod r)^128)=2*z^(j+1)) ∧
      u.factorization z+1≤R.card ∧ 2101*(u.factorization z+1)+6299≤4*z ∧
      D.factorization z=(Nat.fermatNumber 7).factorization z+u.factorization z) →
    (P.filter (fun p => p∣D)).card≤B

/-- Count exterior simple primes supplied by the repeated exterior prime powers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ→ℕ),
    (∀p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<e p ∧
      (e p=1 → 5057≤p) ∧ (p%3=2 → Even (e p))) →
    let R := F.filter (fun p => 2≤e p)
    let P := F.filter (fun p => e p=1)
    (∀z∈R,R.card+3≤z) →
    (∏z∈R,(((z:ℚ)+1)/((z:ℚ)-2-(R.card:ℚ))))≤2101/2097 →
    let M := ∏p∈F,p^(e p)
    let U := ∏p∈F,(1+p^(e p))
    let t := U.factorization 2
    let a := 29+t
    let D := 2^a+1
    t%256=99 → 536977087*M=2^29*U+U/2^t →
    (∃z∈R,z%3=2 ∧ z%512=1 ∧ z∣Nat.fermatNumber 7 ∧ z∣D) →
    (∀q∈({223,607,3967}:Finset ℕ),∃p∈F,Odd (e p) ∧ p%3=1 ∧ q∣1+p^(e p)) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1+p^(e p)).factorization 2))).card) →
    (∀p∈F,p∣D → (∃q∈({223,607,3967}:Finset ℕ),q∣1+p^(e p)) →
      let T := ({223,607,3967}:Finset ℕ).filter (fun q => q∣1+p^(e p))
      ∃s∈F,s%128≠1 ∧ ¬s∣D ∧ s∣1+p^(e p) ∧
        (Odd T.card → s%4=3) ∧ 2*(∏q∈T,q)*s≤1+p^(e p)) →
    (∀q∈F,Even ((1+q^(e q)).factorization 2) →
      q%3=1 ∧ q%4=3 ∧ Odd (e q) ∧ ¬q∣D ∧
      ∃r∈R,r%3=2 ∧ r≠q ∧ r∣1+q^(e q) ∧ Odd ((1+q^(e q)).factorization r)) →
    (P.filter (fun p => ∃q∈R,p∣1+q^(e q))).card≤B

/-- Bound the number of simple exterior children of one simple prime. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ→ℕ),
    (∀p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<e p ∧
      (e p=1 → 5057≤p) ∧ (p%3=2 → Even (e p))) →
    let R := F.filter (fun p => 2≤e p)
    let P := F.filter (fun p => e p=1)
    (∀z∈R,R.card+3≤z) →
    (∏z∈R,(((z:ℚ)+1)/((z:ℚ)-2-(R.card:ℚ))))≤2101/2097 →
    let M := ∏p∈F,p^(e p)
    let U := ∏p∈F,(1+p^(e p))
    let t := U.factorization 2
    let a := 29+t
    let D := 2^a+1
    t%256=99 → 536977087*M=2^29*U+U/2^t →
    (∃z∈R,z%3=2 ∧ z%512=1 ∧ z∣Nat.fermatNumber 7 ∧ z∣D) →
    (∀q∈({223,607,3967}:Finset ℕ),∃p∈F,Odd (e p) ∧ p%3=1 ∧ q∣1+p^(e p)) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1+p^(e p)).factorization 2))).card) →
    (∀p∈P,∀q∈P,p∣q+1 → 2*p≤q+1 ∧
      (q%4=3 → 8*p≤q+1) ∧ (q%8=3 → 20*p≤q+1)) →
    (∀p∈P,∀q∈P,p∣q+1 → Even ((q+1).factorization 2) →
      let v := (q+1).factorization 2
      ∃r∈R,r%3=2 ∧ r≠p ∧ r∣q+1 ∧ Odd ((ordCompl[2] (q+1)).factorization r) ∧
        2^v*p*r≤q+1 ∧ (2100*2^v)*p≤q+1) →
    ∀q∈P,(P.filter (fun p => p∣q+1)).card≤B

/-- Bound the length of increasing exterior chains of simple primes. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ→ℕ),
    (∀p∈F,p.Prime ∧ 2100≤p ∧ p≠3967 ∧ 0<e p ∧
      (e p=1 → 5057≤p) ∧ (p%3=2 → Even (e p))) →
    let R := F.filter (fun p => 2≤e p)
    let P := F.filter (fun p => e p=1)
    (∀z∈R,R.card+3≤z) →
    (∏z∈R,(((z:ℚ)+1)/((z:ℚ)-2-(R.card:ℚ))))≤2101/2097 →
    let M := ∏p∈F,p^(e p)
    let U := ∏p∈F,(1+p^(e p))
    let t := U.factorization 2
    let a := 29+t
    let D := 2^a+1
    t%256=99 → 536977087*M=2^29*U+U/2^t →
    (∃z∈R,z%3=2 ∧ z%512=1 ∧ z∣Nat.fermatNumber 7 ∧ z∣D) →
    (∀q∈({223,607,3967}:Finset ℕ),∃p∈F,Odd (e p) ∧ p%3=1 ∧ q∣1+p^(e p)) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1+p^(e p)).factorization 2))).card) →
    (∀p∈P,∀q∈P,p∣q+1 → 2*p≤q+1 ∧
      (q%4=3 → 8*p≤q+1) ∧ (q%8=3 → 20*p≤q+1)) →
    ∀(k : ℕ) (f : ℕ→ℕ), (∀j≤k,f j∈P) → (∀j<k,f j∣f (j+1)+1) →
      (∏j∈range k,let v := (f (j+1)+1).factorization 2
        if Even v then 2100*2^v else if f (j+1)%4=3 then 8 else 2)*(f 0-1)≤f k-1 →
      ((∀j<k,f (j+1)%4=3) → 8^k*(7*f 0-1)≤7*f k-1) → k≤B
/-- A strictly increasing list of vertices from a finite set cannot have
more edges than there are vertices. -/
theorem fseven_length {F : Finset ℕ} {k : ℕ} (f : ℕ→ℕ) (inside : ∀i≤k,f i∈F)
    (grow : ∀i<k,f i<f (i+1)) : k≤F.card := by
  have strict {i j : ℕ} (less : i<j) (stop : j≤k) : f i<f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i=j
      · subst i; exact grow j (by omega)
      · exact (ih (by omega) (by omega)).trans (grow j (by omega))
  have inj : Set.InjOn f (range (k+1)) := by
    intro i hi j hj eq
    have ci := mem_range.mp hi
    have cj := mem_range.mp hj
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (strict lt (by omega)).ne eq
    · exact (strict gt (by omega)).ne eq.symm
  have sub : (range (k+1)).image f⊆F := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact inside j (by have := mem_range.mp hj; omega)
  have cap := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at cap
  omega
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  classical
  rintro ⟨X,binaryBound⟩ ⟨Y,repeatBound⟩ ⟨W,widthBound⟩ ⟨H,pathBound⟩
  obtain ⟨A,total⟩ := fseven_fixed_rank (9+((4*Nat.fermatNumber 7)/2101)+(X+Y)*(W+1)^(H+1))
  refine ⟨A,?_⟩
  intro n hn _ S spec lo weight h3 h5 h7 h19 h31 h223 h607 h3967 last gap1 gap2 mod3 rem witness suppliers
  let C := ({3,5,7,19,31,223,607,3967}:Finset ℕ)
  let F := n.primeFactors \ insert 2 C
  let e := fun p : ℕ => n.factorization p
  let R := F.filter (fun p => 2≤e p)
  let P := F.filter (fun p => e p=1)
  let M := ∏p∈F,p^(e p)
  let U := ∏p∈F,(1+p^(e p))
  let t := U.factorization 2
  let a := padicValNat 2 n
  let D := 2^(29+t)+1
  have minA : 29≤a := by change a%256=128 at rem; clear * - rem; omega
  have av : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have forced : ∀r∈C,r∣n := by
    intro r hr
    simp only [C,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have core := fseven_small hn spec lo forced last
  obtain ⟨_,mp,mo,up,scalar⟩ := fseven_remove hn minA av core
  change (2^a+1)*U=536977087*2^(a-29)*M at scalar
  obtain ⟨coord,normal⟩ := fseven_coordinate minA mp mo up scalar
  change a=29+t at coord
  change 536977087*M=2^29*U+U/2^t at normal
  have eqD : D=2^a+1 := by dsimp only [D]; rw [←coord]
  have eqT : t=a-29 := by clear * - coord; omega
  have balance : D*U=536977087*2^t*M := by rw [eqD,eqT]; exact scalar
  obtain ⟨valid,SR,rank⟩ := fseven_layout hn spec lo last gap1 gap2 mod3
  change S=R at SR
  change n.primeFactors.card≤9+F.card at rank
  have size : ∀z∈R,R.card+3≤z := by rw [←SR]; exact fun z hz => (lo z hz).2
  have weightR : (∏z∈R,(((z:ℚ)+1)/((z:ℚ)-2-(R.card:ℚ))))≤2101/2097 := SR ▸ weight
  have tm : t%256=99 := by change a%256=128 at rem; clear * - rem coord; omega
  obtain ⟨u,z,k,uo,au,zs,zm,_,zf,zk,zd⟩ := witness
  change a=128*u at au
  have fwin : ∃z∈R,z%3=2 ∧ z%512=1 ∧ z∣Nat.fermatNumber 7 ∧ z∣D :=
    ⟨z,SR ▸ zs,zm,by clear * - zk; omega,zf,eqD ▸ zd⟩
  have rcap : R.card≤(4*Nat.fermatNumber 7)/2101 := by
    have price := fseven_repeated_cost size weightR (SR ▸ zs)
    have capZ := Nat.le_of_dvd (Nat.succ_pos _) zf
    apply (Nat.le_div_iff_mul_le (by decide : 0<2101)).mpr
    calc R.card*2101 ≤ 4*z := by
           rw [Nat.mul_comm]; exact (Nat.le_add_right _ 6299).trans price
         _ ≤ 4*Nat.fermatNumber 7 := Nat.mul_le_mul_left _ capZ
  have terminalOff : ∀p∈C,∀q∈({223,607,3967}:Finset ℕ),¬q∣1+p := by decide
  have route : ∀q∈({223,607,3967}:Finset ℕ),∃p∈F,Odd (e p) ∧ p%3=1 ∧ q∣1+p^(e p) := by
    intro q qmem
    obtain ⟨p,pn,od,lc,dv⟩ := suppliers q qmem
    refine ⟨p,mem_sdiff.mpr ⟨pn,?_⟩,od,lc,dv⟩
    intro inCore
    rcases mem_insert.mp inCore with rfl|pc
    · norm_num at lc
    · rw [(core p pc).2,pow_one] at dv
      exact terminalOff p pc q qmem dv
  have validRaw : ∀p∈F,p.Prime ∧ p≠2 ∧ 0<e p := by
    intro p pf
    obtain ⟨pp,pl,_,ep,_,_⟩ := valid p pf
    exact ⟨pp,by clear * - pl; omega,ep⟩
  have absent : ∀p∈F,¬p∣536977087 :=
    fun p pf => fseven_no_terminal (valid p pf).1 (valid p pf).2.1 (valid p pf).2.2.1
  have two : 2∣n := Nat.dvd_of_factorization_pos (show n.factorization 2 ≠ 0 by clear * - minA av; omega)
  have capture (r : ℕ) (rp : r.Prime) (rm : r%3=2) (r2 : r≠2) (r5 : r≠5)
      (rd : r∣2^(128*u)+1) : r∈R := by
    rw [←au] at rd
    have rn := Erdos1052H3H1H1R1.dvd_n_of_two_pow hn two rp r2
      (d:=a) (Nat.mod_eq_of_lt (show a<2*a by clear * - minA; omega)) rd
    exact SR ▸ (mod3 r rp r2 r5 rm rn).1
  have tower (p : ℕ) (pr : p∈R) (pm : p%3=2) (pdiv : p∣Nat.fermatNumber 7) :
      let v := (29+t)/128
      (∀j<v.factorization p,∃r∈R.erase p, r%3=2 ∧ r∣D ∧
        orderOf ((2:ZMod r)^128)=2*p^(j+1)) ∧
      v.factorization p+1≤R.card ∧ 2101*(v.factorization p+1)+6299≤4*p ∧
      D.factorization p=(Nat.fermatNumber 7).factorization p+v.factorization p := by
    have hv : (29+t)/128=u := by clear * - coord au; omega
    have hd : D=2^(128*u)+1 := by rw [eqD,au]
    dsimp only
    rw [hv,hd]
    obtain ⟨wits,sz,vals⟩ := f7gap_seed_tower (validRaw p (mem_filter.mp pr).1).1 pm pr pdiv uo capture
    have cost := fseven_repeated_cost size weightR pr
    have spent : 2101*(u.factorization p+1)+6299≤4*p := by clear * - sz cost; omega
    refine ⟨?_,sz,spent,vals⟩
    intro j counted
    obtain ⟨r,rr,_,rm,rd,ro⟩ := wits j counted
    exact ⟨r,rr,rm,rd,ro⟩
  have flow (p : ℕ) (pf : p∈F) (seed : p∣D) (mark : ∃q∈({223,607,3967}:Finset ℕ),q∣1+p^(e p)) :
      let T := ({223,607,3967}:Finset ℕ).filter (fun q => q∣1+p^(e p))
      ∃s∈F,s%128≠1 ∧ ¬s∣D ∧ s∣1+p^(e p) ∧
        (Odd T.card → s%4=3) ∧ 2*(∏q∈T,q)*s≤1+p^(e p) := by
    have stride : 128∣29+t := ⟨u,by clear * - coord au; omega⟩
    have pl := (valid p pf).2.1
    obtain ⟨s,sf,_,sm,sn,sd,odd,lim⟩ := f7_flow_exterior F e (fun r rf => (validRaw r rf).1)
      stride balance pf (by clear * - pl; omega) seed mark
    exact ⟨s,sf,sm,sn,sd,odd,lim⟩
  have primeOne (p : ℕ) (ps : p∈P) : p%3=1 := by
    obtain ⟨pf,ep⟩ := mem_filter.mp ps
    obtain ⟨pp,pl,_,_,_,par⟩ := valid p pf
    have nz : ¬3∣p := fun h => (show 3≠p by clear * - pl; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
    by_contra bad
    have := par (show p%3=2 by have np := Nat.dvd_of_mod_eq_zero.mt nz; clear * - np bad; omega)
    rw [show n.factorization p=1 from ep] at this
    norm_num at this
  have oddP (p : ℕ) (ps : p∈P) : Odd p :=
    (validRaw p (mem_filter.mp ps).1).1.odd_of_ne_two (validRaw p (mem_filter.mp ps).1).2.1
  have edge (p : ℕ) (ps : p∈P) (q : ℕ) (qs : q∈P) (d : p∣q+1) :
      2*p≤q+1 ∧ (q%4=3 → 8*p≤q+1) ∧ (q%8=3 → 20*p≤q+1) :=
    f7_flow_simple_edge (oddP p ps) (primeOne p ps) (primeOne q qs) d
  have rowProps (r : ℕ) (rf : r∈F) :
      r.Prime ∧ 2100≤r ∧ 0<e r ∧ (r%3=2 → Even (e r)) := by
    obtain ⟨rp,rl,_,er,_,evenN⟩ := valid r rf
    exact ⟨rp,rl,er,evenN⟩
  have evenEdge (p : ℕ) (ps : p∈P) (q : ℕ) (qs : q∈P) (hit : p∣q+1)
      (evenV : Even ((q+1).factorization 2)) :
      let v := (q+1).factorization 2
      ∃r∈R,r%3=2 ∧ r≠p ∧ r∣q+1 ∧ Odd ((ordCompl[2] (q+1)).factorization r) ∧
        2^v*p*r≤q+1 ∧ (2100*2^v)*p≤q+1 :=
    f7_flow_even_kernel F e rowProps balance (mem_filter.mp qs).1 (mem_filter.mp qs).2
      (validRaw p (mem_filter.mp ps).1).1 (oddP p ps) (primeOne p ps) (primeOne q qs) hit evenV
  have sender (q : ℕ) (qf : q∈F) (evenW : Even ((1+q^(e q)).factorization 2)) :
      q%3=1 ∧ q%4=3 ∧ Odd (e q) ∧ ¬q∣D ∧
      ∃r∈R,r%3=2 ∧ r≠q ∧ r∣1+q^(e q) ∧ Odd ((1+q^(e q)).factorization r) :=
    f7_flow_even_sender F e rowProps tm balance qf evenW
  have parity := f7_flow_profile_parity F e rowProps tm (show t=U.factorization 2 from rfl) balance
  have b₁ := binaryBound F e valid size weightR tm normal fwin route parity tower
  have b₂ := repeatBound F e valid size weightR tm normal fwin route parity flow sender
  have b₃ := widthBound F e valid size weightR tm normal fwin route parity edge evenEdge
  have b₄ (k : ℕ) (f : ℕ→ℕ) (vertices : ∀j≤k,f j∈P) (edges : ∀j<k,f j∣f (j+1)+1) : k≤H := by
    have geom := f7_flow_simple_chain f (fun j hj => ⟨oddP _ (vertices j hj),primeOne _ (vertices j hj)⟩) edges
    have weighted := fseven_weighted_path f (fun j hj => by
      have gain := edge _ (vertices j hj.le) _ (vertices (j+1) hj) (edges j hj)
      exact ⟨gain.1,gain.2.1⟩) (fun j hj ev => by
      obtain ⟨r,_,_,_,_,_,_,gain⟩ := evenEdge _ (vertices j hj.le) _ (vertices (j+1) hj) (edges j hj) ev
      exact gain)
    exact pathBound F e valid size weightR tm normal fwin route parity edge k f vertices edges weighted geom.2
  have num := fseven_rank_from_forest validRaw (show 0<D by exact Nat.succ_pos _)
    (by decide : 0<536977087) absent balance b₁ b₂ b₃ b₄
  change F.card≤R.card+(X+Y)*(W+1)^(H+1) at num
  apply total n hn
  clear * - rank num rcap
  omega
/-- The original exponent bound implies every child. Exterior data reconstruct
an admissible unitary perfect number, whose rank bounds every displayed
subfamily, branching number and increasing path length. -/
theorem fseven_children_of_parent (upper : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  classical
  obtain ⟨B,bound⟩ := f7gap_rebuild upper
  refine ⟨⟨B,?_⟩,⟨B,?_⟩,⟨B,?_⟩,⟨B,?_⟩⟩
  · refine fun F e valid sz budget rem normal root route _ _ => ?_
    exact (card_filter_le ..).trans ((card_filter_le ..).trans
      (bound F e valid sz budget rem normal root route))
  · refine fun F e valid sz budget rem normal root route _ _ _ => ?_
    exact (card_filter_le ..).trans ((card_filter_le ..).trans
      (bound F e valid sz budget rem normal root route))
  · refine fun F e valid sz budget rem normal root route _ _ _ p _ => ?_
    exact (card_filter_le ..).trans ((card_filter_le ..).trans
      (bound F e valid sz budget rem normal root route))
  · refine fun F e valid sz budget rem normal root route _ edge k f inP link _ _ => ?_
    apply (fseven_length (F:=F) f (fun i hi => (mem_filter.mp (inP i hi)).1) ?_).trans
      (bound F e valid sz budget rem normal root route)
    intro i hi
    have next : i+1≤k := hi
    have here := inP i (Nat.le_of_lt hi)
    have lb := (valid _ (mem_filter.mp here).1).2.1
    have gain := (edge _ here _ (inP _ next) (link i hi)).1
    clear * - lb gain
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
