import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1

/-!
# Prime-power divisors of the exponent of two in a unitary perfect number

For each prime l congruent to one modulo three, all primes dividing the j-th
quotient (2^(l^(j+1))+1)/(2^(l^j)+1) have exact binary order 2*l^(j+1).
The first quotient has either an odd-multiplicity prime 19 modulo 24 or
two odd-multiplicity primes in the classes 11 and 17 modulo 24.

Every prime in the 19 class with an odd exponent in n forces a prime
congruent to two modulo three in its unitary divisor sum. Each such
contribution is charged to an explicit inequality for the exponent of three
and the multiplicities of these primes in n.

For l congruent to seven modulo twelve, any first-level prime s congruent to
three modulo four detects an odd-multiplicity quadratic nonresidue in every
higher quotient. The same s works at every depth and for every admissible n.
For l congruent to one modulo twelve, we also count primes with the other
Jacobi symbol. Exact orders keep different depths distinct. The first two
child statements bound the prime bases, and the last two bound these counts
at each fixed base and first-level prime. The converse gives the bounds on
all four children from the original uniform product bound.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1
open Finset
open scoped BigOperators Classical


/-- A uniform upper bound on the prime bases and individual bounds on their
tower heights give a single finite product bound. The height bound may vary
arbitrarily with the prime. -/
theorem dindex_box (B : ℕ) (h : ℕ→ℕ) (a : ℕ)
    (localBounds : ∀ p∈a.primeFactors, p%3=1 → p≤B ∧ a.factorization p≤h p) :
    (∏p∈a.primeFactors.filter (fun p => p%3=1), p^a.factorization p) ≤
      ∏p∈(range (B+1)).filter (fun p => p.Prime ∧ p%3=1),p^h p := by
  let S := a.primeFactors.filter (fun p => p%3=1)
  let T := (range (B+1)).filter (fun p => p.Prime ∧ p%3=1)
  have small {p : ℕ} (hp : p∈S) := localBounds p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have sub : S⊆T := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (small hp).1; omega),
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  calc
    (∏p∈S,p^a.factorization p) ≤ ∏p∈S,p^h p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos (small hp).2)
    _ ≤ ∏p∈T,p^h p := prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      (fun p hp _ => Nat.one_le_pow _ _ (mem_filter.mp hp).2.1.pos)


/-- Different heights use different primes. At a fixed first-level prime the two families of witnesses
contribute at most the sum of their capacities. -/
theorem dindex_tower_capacity {l t : ℕ} (lp : l.Prime) (lc : l%3=1)
    (Y G : Finset ℕ) (hits : ∀i<t-1,∃r : ℕ,
      (r∈Y ∨ r∈G) ∧ orderOf (2:ZMod r)=2*l^(i+2)) :
    t≤1+Y.card+G.card := by
  classical
  let V := Y∪G
  let height := fun r : ℕ => (orderOf (2:ZMod r)).factorization l - 2
  have sub : range (t-1)⊆V.image height := by
    intro i hi
    obtain ⟨r,mem,ord⟩ := hits i (mem_range.mp hi)
    have rV : r∈V := mem_union.mpr mem
    refine mem_image.mpr ⟨r,rV,?_⟩
    have lo : l≠2 := by omega
    have nod := (Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).not.mpr lo
    simp only [height,ord,Nat.factorization_mul (by decide : 2≠0) (pow_ne_zero _ lp.ne_zero),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod,Nat.factorization_pow_self lp,
      zero_add,Nat.add_sub_cancel]
  have imageBound := (card_le_card sub).trans (card_image_le (f:=height))
  have unionBound := card_union_le Y G
  change (range (t-1)).card≤V.card at imageBound
  rw [card_range] at imageBound
  dsimp only [V] at imageBound
  omega

/-- A layer of a binary shift at a one-modulo-three index prime. Each of its
prime divisors is primitive at the whole prime-power level. -/
theorem dindex_layer {l : ℕ} (lp : l.Prime) (res : l%3=1) (j : ℕ) :
    let L := 2^(l^j)+1
    let H := 2^(l^(j+1))+1
    1<H/L ∧ H=L*(H/L) ∧ L.Coprime (H/L) ∧
      ∀ r : ℕ, r.Prime → r∣H/L → orderOf (2 : ZMod r)=2*l^(j+1) := by
  let : Fact l.Prime := ⟨lp⟩
  have l2 : l≠2 := by omega
  have l3 : l≠3 := by omega
  have odd := lp.odd_of_ne_two l2
  let x : ℕ := 2^(l^j)
  have xbig : 1<x := one_lt_pow₀ (by decide) (pow_ne_zero _ lp.ne_zero)
  obtain ⟨c,eq,m⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=x) odd
  have eq' : 2^(l^(j+1))+1=(x+1)*c := by
    rw [pow_succ,pow_mul]; simpa only [x,Nat.add_comm _ 1] using eq
  have qc : (2^(l^(j+1))+1)/(x+1)=c := by rw [eq',Nat.mul_div_cancel_left _ (Nat.succ_pos x)]
  change 1<_/(x+1) ∧ _=(x+1)*(_/(x+1)) ∧ (x+1).Coprime (_/(x+1)) ∧ _
  rw [qc]
  have cop : (x+1).Coprime c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have same := (show c ≡ l [MOD x+1] from m).gcd_eq
    rw [Nat.gcd_comm, same, ← Nat.coprime_iff_gcd_eq_one,lp.coprime_iff_not_dvd]
    intro bad
    have h := (ZMod.natCast_eq_zero_iff (x+1) l).mpr bad
    change (((2^(l^j)+1 : ℕ)) : ZMod l)=0 at h
    push_cast at h
    rw [ZMod.pow_card_pow] at h
    have three : l∣3 := (ZMod.natCast_eq_zero_iff 3 l).mp (by norm_num at h ⊢; exact h)
    exact l3 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_three).mp three)
  have lg : x<x^l := by simpa only [pow_one] using Nat.pow_lt_pow_right xbig lp.one_lt
  have csize : 1<c := by
    by_contra! small
    have h := Nat.mul_le_mul_left (x+1) small
    rw [←eq,mul_one] at h
    omega
  refine ⟨csize,eq',cop,?_⟩
  intro r rp rd
  have top := rd.trans (dvd_mul_left c (x+1))
  rw [←eq'] at top
  have bot : ¬r∣2^(l^j)+1 := by
    intro both
    have d : r ∣ (x+1).gcd c := Nat.dvd_gcd both rd
    rw [cop.gcd_eq_one] at d
    exact rp.not_dvd_one d
  have rn : r≠2 := by
    rintro rfl
    have hp := dvd_pow_self 2 (pow_ne_zero (j+1) lp.ne_zero)
    exact (by omega : False)
  let : Fact r.Prime := ⟨rp⟩
  have upper := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.signed_pow_eq_one_iff (odd.pow (n:=j+1))).mpr top
  have lower := mt (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.signed_pow_eq_one_iff (odd.pow (n:=j))).mp bot
  have signed := orderOf_eq_prime_pow lower upper
  have sign : orderOf (-1 : ZMod r)=2 := by simp [orderOf_neg_one,ZMod.ringChar_zmod_n,rn]
  have separate : (orderOf (-1 : ZMod r)).Coprime (orderOf (-2 : ZMod r)) := by
    rw [sign,signed]; exact Nat.coprime_two_left.mpr (odd.pow (n:=j+1))
  have ord := (Commute.all (-1 : ZMod r) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime separate
  rw [sign,signed] at ord
  simpa only [neg_mul_neg,one_mul] using ord

theorem dindex_layer_seed {l a j : ℕ} (la : l^(j+1)∣a) (odd : Odd a) :
    (2^(l^(j+1))+1)/(2^(l^j)+1) ∣ 2^a+1 := by
  obtain ⟨t,ht⟩ := la
  rw [ht] at odd ⊢
  obtain ⟨lo,coOdd⟩ := Nat.odd_mul.mp odd
  have lodd : Odd l := Nat.Odd.of_mul_right (by simpa only [pow_succ] using lo)
  have lower : 2^(l^j)+1∣2^(l^(j+1))+1 := by
    rw [pow_succ,pow_mul]; simpa only [one_pow] using lodd.nat_add_dvd_pow_add_pow (2^(l^j)) 1
  apply (Nat.div_dvd_of_dvd lower).trans
  rw [pow_mul]
  simpa only [one_pow] using coOdd.nat_add_dvd_pow_add_pow (2^(l^(j+1))) 1


private theorem dcolour_two_residues {F c : ℕ} (f0 : F≠0) (cc : c*c ≡ 1 [MOD 24])
    (rows : ∀ r∈F.primeFactors, r^(F.factorization r) ≡ 1 [MOD 24] ∨
      r^(F.factorization r) ≡ c [MOD 24]) : F ≡ 1 [MOD 24] ∨ F ≡ c [MOD 24] := by
  rw [Nat.prod_primeFactors_pow_factorization f0]
  apply Finset.prod_induction _ (fun x : ℕ => x ≡ 1 [MOD 24] ∨ x ≡ c [MOD 24]) _ (Or.inl Nat.ModEq.rfl) rows
  intro a b ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact Or.inl (by simpa using ha.mul hb)
  · exact Or.inr (by simpa using ha.mul hb)
  · exact Or.inr (by simpa using ha.mul hb)
  · exact Or.inl ((ha.mul hb).trans cc)

private theorem dcolour_power_pair {r c e : ℕ} (cc : r*r ≡ 1 [MOD 24])
    (onOdd : Odd e → r ≡ 1 [MOD 24] ∨ r ≡ c [MOD 24]) :
    r^e ≡ 1 [MOD 24] ∨ r^e ≡ c [MOD 24] := by
  have squ : r^2 ≡ 1 [MOD 24] := by simpa [pow_two] using cc
  rcases Nat.even_or_odd e with ⟨k,h⟩|h
  · left
    rw [show e=2*k by omega,pow_mul]
    simpa using squ.pow k
  · obtain ⟨k,hk⟩ := h
    have pp : r^e ≡ r [MOD 24] := by
      rw [hk,pow_succ,pow_mul]
      simpa using (squ.pow k).mul_right r
    exact (onOdd ⟨k,hk⟩).elim (fun eq => Or.inl (pp.trans eq)) (fun eq => Or.inr (pp.trans eq))

/-- In the first layer, either a prime congruent to 19 occurs oddly, or
both an 11-class prime and a 17-class prime occur oddly. -/
theorem dcolour_first_alternatives {l : ℕ} (lp : l.Prime) (lc : l%3=1) :
    let F := (2^l+1)/3
    (∃r∈F.primeFactors,r%24=19 ∧ Odd (F.factorization r)) ∨
    ((∃r∈F.primeFactors,r%24=11 ∧ Odd (F.factorization r)) ∧
      ∃s∈F.primeFactors,s%24=17 ∧ Odd (F.factorization s)) := by
  intro F
  have l2 : l≠2 := by omega
  have ol := lp.odd_of_ne_two l2
  obtain ⟨q,eq,mod3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) ol
  change 1+2^l=3*q at eq
  change q%3=l%3 at mod3
  have qf : F=q := by dsimp [F]; omega
  have h3 : 3≤l := by have := lp.two_le; omega
  have eight : 8∣2^l := pow_dvd_pow 2 h3
  have f19 : F%24=19 := by omega
  have f0 : F≠0 := by omega
  have ff : F∣2^l+1 := ⟨3,by omega⟩
  have colour (r : ℕ) (rf : r∈F.primeFactors) :
      r%24=1 ∨ r%24=11 ∨ r%24=17 ∨ r%24=19 := by
    have rp := Nat.prime_of_mem_primeFactors rf
    let : Fact r.Prime := ⟨rp⟩
    have rd := Nat.dvd_of_mem_primeFactors rf
    have r2 : r≠2 := by intro eq; rw [eq] at rd; omega
    have r3 : ¬3∣r := by intro dd; have := dd.trans rd; omega
    have zr := (ZMod.natCast_eq_zero_iff (2^l+1) r).mpr (rd.trans ff)
    push_cast at zr
    have pm : (2:ZMod r)^l = -1 := by linear_combination zr
    obtain ⟨h,lh⟩ := ol
    have square : IsSquare (-2:ZMod r) := by
      refine ⟨(2:ZMod r)^(h+1),?_⟩
      rw [←pow_two,←pow_mul,show (h+1)*2=l+1 by omega,pow_succ,pm]
      ring
    have typ := (ZMod.exists_sq_eq_neg_two_iff r2).mp square
    omega
  have sq (r : ℕ) (rf : r∈F.primeFactors) : r*r ≡ 1 [MOD 24] := by
    change (r*r)%24=1
    rw [Nat.mul_mod]
    rcases colour r rf with h|h|h|h <;> rw [h]
  by_cases red : ∃r∈F.primeFactors,r%24=19 ∧ Odd (F.factorization r)
  · exact Or.inl red
  right
  constructor
  · by_contra absent
    have bad := dcolour_two_residues f0 (c:=17) (by decide) (fun r rf =>
      dcolour_power_pair (sq r rf) fun odd => by
        rcases colour r rf with h|h|h|h
        · exact Or.inl h
        · exact (absent ⟨r,rf,h,odd⟩).elim
        · exact Or.inr h
        · exact (red ⟨r,rf,h,odd⟩).elim)
    change F%24=1 ∨ F%24=17 at bad
    omega
  · by_contra absent
    have bad := dcolour_two_residues f0 (c:=11) (by decide) (fun r rf =>
      dcolour_power_pair (sq r rf) fun odd => by
        rcases colour r rf with h|h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · exact (absent ⟨r,rf,h,odd⟩).elim
        · exact (red ⟨r,rf,h,odd⟩).elim)
    change F%24=1 ∨ F%24=11 at bad
    omega

private theorem d_source_lte {r e : ℕ} (negative : r%3=2) (odd : Odd e) :
    (1+r^e).factorization 3 = (r+1).factorization 3 + e.factorization 3 ∧
    1≤(r+1).factorization 3 := by
  have hit : 3∣r+1 := by omega
  have lift := padicValNat.pow_add_pow (p:=3) (x:=r) (y:=1) (by decide) hit
    (by omega : ¬3∣r) odd
  refine ⟨?_,(Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp hit⟩
  simpa only [one_pow, Nat.add_comm 1, Nat.factorization_def _ Nat.prime_three] using lift

/-- Each marked negative odd-exponent row uses its full LTE weight, in
addition to the one copy already supplied by the binary row. -/
theorem d_marked_ternary_budget {n : ℕ} (R : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ao : padicValNat 2 n%2=1) (a3 : padicValNat 2 n%3≠0)
    (rows : ∀ r∈R,r∈n.primeFactors ∧ r≠2 ∧ r%3=2 ∧ Odd (n.factorization r)) :
    1+(∑ r∈R, ((r+1).factorization 3+(n.factorization r).factorization 3)) ≤ n.factorization 3 ∧
    R.card≤∑ r∈R, ((r+1).factorization 3+(n.factorization r).factorization 3) := by
  let w := fun r : ℕ => (1+r^n.factorization r).factorization 3
  have total : (∑ r∈n.primeFactors,w r)=n.factorization 3 := by
    have all := congrArg (fun x : ℕ => x.factorization 3)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at all
    exact all
  have twomem := Nat.prime_two.mem_primeFactors
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn) hn.2.ne'
  have three := d_source_lte (r:=2) (e:=padicValNat 2 n) (by decide) (Nat.odd_iff.mpr ao)
  have one : w 2=1 := by
    dsimp [w]
    rw [Nat.factorization_def n Nat.prime_two, three.1,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣padicValNat 2 n)]
    exact Nat.prime_three.factorization_self
  have vals (r : ℕ) (hr : r∈R) :=
    d_source_lte (e:=n.factorization r) (rows r hr).2.2.1 (rows r hr).2.2.2
  have sumval : (∑ r∈R,w r)=∑ r∈R,((r+1).factorization 3+(n.factorization r).factorization 3) :=
    sum_congr rfl (fun r hr => (vals r hr).1)
  have notin : 2∉R := fun h => (rows 2 h).2.1 rfl
  have sub : insert 2 R ⊆ n.primeFactors := insert_subset twomem (fun _ hr => (rows _ hr).1)
  have lower := sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => Nat.zero_le (w r))
  rw [sum_insert notin,one,sumval,total] at lower
  refine ⟨lower,?_⟩
  calc
    R.card = ∑ _r∈R,1 := by simp
    _ ≤ _ := sum_le_sum fun r hr => by have h := (vals r hr).2; omega

/-- At a nineteen-modulo-twenty-four prime of odd exponent, the odd cofactor
of its shifted power is five modulo six. -/
theorem d_nineteen_oddpart {r e : ℕ} (r19 : r%24=19) (eo : Odd e) :
    let h := (1+r^e)/4
    1+r^e=4*h ∧ h%6=5 := by
  have rm : r ≡ 19 [MOD 24] := r19
  obtain ⟨j,hj⟩ := eo
  have sq : r^2 ≡ 1 [MOD 24] := (rm.pow 2).trans (by decide)
  have val : r^e ≡ 19 [MOD 24] := by
    rw [hj,pow_add,pow_mul,pow_one]
    simpa only [one_pow,one_mul] using ((sq.pow j).mul rm)
  change r^e%24=19 at val
  dsimp only
  omega

theorem d_nineteen_row {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rf : r∈n.primeFactors) (r19 : r%24=19) :
    Even (n.factorization r) ∨
      ∃ s∈n.primeFactors, s≠2 ∧ s%3=2 ∧ s∣1+r^n.factorization r := by
  rcases Nat.even_or_odd (n.factorization r) with even|odd
  · exact .inl even
  let h := (1+r^n.factorization r)/4
  obtain ⟨raw,res⟩ := d_nineteen_oddpart r19 odd
  change 1+r^n.factorization r=4*h at raw
  change h%6=5 at res
  obtain ⟨s,sp,sd,s3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 h (by omega)
  have s2 : s≠2 := by rintro rfl; omega
  have hit : s∣1+r^n.factorization r := raw ▸ dvd_mul_of_dvd_right sd 4
  have unit : 1+r^n.factorization r∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun v => 1+v^n.factorization v) rf
  have cop := (Nat.coprime_primes sp Nat.prime_two).mpr s2
  exact .inr ⟨s,sp.mem_primeFactors (cop.dvd_of_dvd_mul_left (hit.trans unit)) hn.2.ne',s2,s3,hit⟩

private theorem d_odd_column {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (tp : t.Prime) (t2 : t≠2) :
    (∑ r∈n.primeFactors,(1+r^n.factorization r).factorization t)=n.factorization t := by
  have eq := congrArg (fun x : ℕ => x.factorization t)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn)
  have no : ¬t∣2 := fun d => t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp d)
  rwa [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add] at eq


private theorem dcolour_mod_jacobi {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym (a:ℤ) m = jacobiSym (b:ℤ) m := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

private theorem dcolour_quotient_data (x l : ℕ) (ol : Odd l) :
    let F := (x^l+1)/(x+1)
    x^l+1=(x+1)*F ∧ F ≡ l [MOD x+1] := by
  intro F
  obtain ⟨t,eq,cong⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=x) ol
  have reform : x^l+1=(x+1)*t := by simpa only [Nat.add_comm 1] using eq
  have ft : F=t := by dsimp [F]; rw [reform,Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨ft ▸ reform,ft ▸ cong⟩

/-- Distinct layers have mutual Jacobi symbol one, except that the first
layer records the sign minus one for primes congruent to seven modulo twelve. -/
theorem dcolour_layers_jacobi {l h j : ℕ} (lp : l.Prime) (lc : l%3=1) (hj : h<j) :
    let F : ℕ → ℕ := fun k : ℕ => ((2^(l^k))^l+1)/(2^(l^k)+1)
    jacobiSym (F j : ℤ) (F h) = if h=0 ∧ l%12=7 then -1 else 1 := by
  intro F
  let : Fact l.Prime := ⟨lp⟩
  let x := fun k : ℕ => 2^(l^k)
  have l2 : l≠2 := by omega
  have ol := lp.odd_of_ne_two l2
  have lbig : 3<l := by have := lp.two_le; omega
  have data (k : ℕ) : (x k)^l+1=(x k+1)*F k ∧ F k ≡ l [MOD x k+1] :=
    dcolour_quotient_data _ _ ol
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show h+1≤j by omega)
  have relate : x j = ((x h)^l)^(l^b) := by
    dsimp [x]
    rw [hb,pow_add,pow_succ,←pow_mul,←pow_mul,Nat.mul_assoc]
  have factor : F h∣(x h)^l+1 := (data h).1 ▸ dvd_mul_left _ _
  have fd : F h∣x j+1 := factor.trans (by
    rw [relate]
    simpa only [one_pow] using (ol.pow (n:=b)).nat_add_dvd_pow_add_pow ((x h)^l) 1)
  have primeCong : F h ≡ 1 [MOD l] := by
    have eqZ := congrArg (fun t : ℕ => (t:ZMod l)) (data h).1
    have x2 : (x h:ZMod l)=2 := by dsimp [x]; push_cast; exact ZMod.pow_card_pow _
    push_cast at eqZ
    rw [ZMod.pow_card,x2] at eqZ
    have non : (3:ZMod l)≠0 := by
      intro eq
      have dvd := (ZMod.natCast_eq_zero_iff 3 l).mp (by exact_mod_cast eq)
      exact (not_le_of_gt lbig) (Nat.le_of_dvd (by decide) dvd)
    have res : (F h:ZMod l)=1 := by
      apply mul_left_cancel₀ non
      norm_num at eqZ ⊢
      exact eqZ.symm
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using res)
  have unitJ : jacobiSym (F h:ℤ) l=1 := by
    rw [dcolour_mod_jacobi primeCong]
    simp
  have mainJ := dcolour_mod_jacobi ((data j).2.of_dvd fd)
  rw [mainJ]
  have hfour : F h%4 = if h=0 then 3 else 1 := by
    have eq := (data h).1
    by_cases hzero : h=0
    · subst h
      change 2^l+1=3*F 0 at eq
      have four : 4∣2^l := pow_dvd_pow 2 (show 2≤l by omega)
      simp only [ite_true]
      omega
    · have lh : 2≤l^h := (show 2≤l by omega).trans (Nat.le_self_pow (by omega) l)
      have xd : 4∣x h := pow_dvd_pow 2 lh
      have nd : 4∣(x h)^l := xd.trans (dvd_pow_self _ lp.ne_zero)
      have ma : 0 ≡ x h [MOD 4] := (Nat.modEq_zero_iff_dvd.mpr xd).symm
      have mb : 0 ≡ (x h)^l [MOD 4] := (Nat.modEq_zero_iff_dvd.mpr nd).symm
      have key : 1 ≡ F h [MOD 4] := by
        calc 1 ≡ (x h)^l+1 [MOD 4] := by simpa using mb.add_right 1
             _ = (x h+1)*F h := eq
             _ ≡ F h [MOD 4] := by simpa using ((ma.symm.add_right 1).mul_right (F h))
      simp only [hzero,if_false]
      exact key.symm
  by_cases both : h=0 ∧ l%12=7
  · have lfour : l%4=3 := by omega
    rw [if_pos both,jacobiSym.quadratic_reciprocity_three_mod_four lfour (by simpa [both.1] using hfour),unitJ]
  · rw [if_neg both]
    by_cases h0 : h=0
    · have lfour : l%4=1 := by have := Nat.odd_iff.mp ol; omega
      have f3 : F h%4=3 := by simpa only [if_pos h0] using hfour
      have fo : Odd (F h) := Nat.odd_iff.mpr (by omega)
      rw [jacobiSym.quadratic_reciprocity_one_mod_four lfour fo,unitJ]
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' ol (by simpa [h0] using hfour),unitJ]

private theorem dcolour_negative_factor {M : ℕ} (f : ℕ → ℤ) (one : f 1=1)
    (mul : ∀ x y, 0<x → 0<y → f (x*y)=f x*f y)
    (pow : ∀ x k, f (x^k)=(f x)^k) (trich : ∀ x, f x=0 ∨ f x=1 ∨ f x= -1)
    (m0 : M≠0) (negative : f M= -1) :
    ∃ r∈M.primeFactors, Odd (M.factorization r) ∧ f r= -1 := by
  by_contra absent
  have row (r : ℕ) (rr : r∈M.primeFactors) : 0<r^M.factorization r ∧ 0≤f (r^M.factorization r) := by
    refine ⟨pow_pos (Nat.prime_of_mem_primeFactors rr).pos _,?_⟩
    rw [pow]
    rcases Nat.even_or_odd (M.factorization r) with even|odd
    · exact even.pow_nonneg _
    · have nn : 0≤f r := by
        rcases trich r with z|o|no
        · omega
        · omega
        · exact (absent ⟨r,rr,odd,no⟩).elim
      exact pow_nonneg nn _
  have prod := Finset.prod_induction (fun r => r^M.factorization r) (fun x : ℕ => 0<x ∧ 0≤f x)
    (fun a b ha hb => ⟨Nat.mul_pos ha.1 hb.1,by rw [mul a b ha.1 hb.1]; exact mul_nonneg ha.2 hb.2⟩)
    ⟨by decide,by omega⟩ row
  rw [←Nat.prod_primeFactors_pow_factorization m0,negative] at prod
  omega

/-- Each first-layer prime that is three modulo four detects an
odd-multiplicity quadratic nonresidue in every higher layer for the
same index prime. The detecting prime can be prescribed before the depth. -/
theorem dcolour_fixed_anchor {l s j : ℕ} (lp : l.Prime) (lc : l%12=7)
    (sp : s.Prime) (s3 : s%4=3) (sd : s∣(2^l+1)/3) (hj : 0<j) :
    let F : ℕ := ((2^(l^j))^l+1)/(2^(l^j)+1)
    jacobiSym (F:ℤ) s= -1 ∧
      ∃ r∈F.primeFactors, Odd (F.factorization r) ∧ jacobiSym (r:ℤ) s= -1 := by
  intro F
  have ol : Odd l := Nat.odd_iff.mpr (by omega)
  let A := (2^l+1)/3
  have data0 := dcolour_quotient_data 2 l ol
  change 2^l+1=3*A ∧ A ≡ l [MOD 3] at data0
  have s2 : s≠2 := by omega
  have r3 : ¬s∣3 := by
    intro dv
    have same := (Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp dv
    change s∣A at sd
    rw [same] at sd
    have amod : A%3=l%3 := data0.2
    omega
  have firstDiv : A∣2^l+1 := ⟨3, data0.1.trans (Nat.mul_comm 3 A)⟩
  have seed : s∣2^l+1 := sd.trans firstDiv
  have prev := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.primePow_dvd_witness
    (j:=0) lp ol sp s2 (by simpa using seed) (by simpa using r3)
  have ld : l∣s-1 := by simpa using prev
  have sl : s ≡ 1 [MOD l] := ((Nat.modEq_iff_dvd' sp.one_lt.le).mpr ld).symm
  have one : jacobiSym (s:ℤ) l=1 := by rw [dcolour_mod_jacobi sl]; simp
  obtain ⟨b,jb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have earlier : s∣2^(l^j)+1 := seed.trans (by
    rw [jb,pow_succ',pow_mul]
    simpa only [one_pow] using (ol.pow (n:=b)).nat_add_dvd_pow_add_pow (2^l) 1)
  have quot := dcolour_quotient_data (2^(l^j)) l ol
  change (2^(l^j))^l+1=(2^(l^j)+1)*F ∧ F ≡ l [MOD 2^(l^j)+1] at quot
  have sign : jacobiSym (F:ℤ) s= -1 := by
    rw [dcolour_mod_jacobi (quot.2.of_dvd earlier),
      jacobiSym.quadratic_reciprocity_three_mod_four (by omega) s3,one]
  refine ⟨sign,?_⟩
  have f0 : F≠0 := by rintro z; rw [z,mul_zero] at quot; omega
  apply dcolour_negative_factor (fun r : ℕ => jacobiSym (r:ℤ) s) _ _ _ _ f0 sign
  · simp
  · intro x y _ _; push_cast; exact jacobiSym.mul_left ..
  · intro x k; push_cast; exact jacobiSym.pow_left ..
  · intro x; exact jacobiSym.trichotomy ..

theorem dcolour_fixed_negative {l s : ℕ} (lp : l.Prime) (lc : l%12=7)
    (s0 : s∈((2^l+1)/3).primeFactors) (s3 : s%4=3) :
    ∀j : ℕ, 0<j → let F : ℕ := ((2^(l^j))^l+1)/(2^(l^j)+1)
      ∃ r∈F.primeFactors, Odd (F.factorization r) ∧ jacobiSym (r:ℤ) s= -1 := by
  intro j hj
  exact (dcolour_fixed_anchor lp lc (Nat.prime_of_mem_primeFactors s0) s3
    (Nat.dvd_of_mem_primeFactors s0) hj).2

/-- Odd-exponent nineteen-class rows route to negative prime factors even when
repeated. Only even nineteen-class rows can escape the negative-prime budget. -/
theorem d_seed_mark_bound_sharp {n : ℕ} (W : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ao : padicValNat 2 n%2=1) (a3 : padicValNat 2 n%3≠0)
    (marks : ∀ r∈W,r.Prime ∧ r≠2 ∧ r∣2^padicValNat 2 n+1 ∧ (r%3=2 ∨ r%24=19)) :
    let X := W.filter (fun r => r%24=19 ∧ Even (n.factorization r))
    let G := n.primeFactors.filter (fun s => s≠2 ∧ s%3=2)
    let J := G.filter (fun s => Odd (n.factorization s))
    W.card+1 + (∑ s∈J, ((s+1).factorization 3+(n.factorization s).factorization 3-1)) ≤
      X.card+n.factorization 3+∑ s∈G,2*(n.factorization s/2) := by
  intro X G J
  let P := W\X
  have marksP (r : ℕ) (hr : r∈P) := marks r (mem_sdiff.mp hr).1
  have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.two_component_dvd hn
  have inside (r : ℕ) (hr : r∈P) := (marksP r hr).1.mem_primeFactors ((marksP r hr).2.2.1.trans seed) hn.2.ne'
  have route (r : ℕ) (hr : r∈P) : ∃ t∈G, t=r ∨ t∣1+r^n.factorization r := by
    rcases (marksP r hr).2.2.2 with neg|special
    · exact ⟨r,mem_filter.mpr ⟨inside r hr,(marksP r hr).2.1,neg⟩,.inl rfl⟩
    rcases d_nineteen_row hn (inside r hr) special with ev|⟨s,sf,s2,s3,hit⟩
    · exact ((mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,special,ev⟩)).elim
    · exact ⟨s,mem_filter.mpr ⟨sf,s2,s3⟩,.inr hit⟩
  choose! f into direction using route
  have twoF := Nat.prime_two.mem_primeFactors
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn) hn.2.ne'

  have cap (t : ℕ) (tg : t∈G) : (P.filter (fun r => f r=t)).card≤n.factorization t := by
    have both : t∈n.primeFactors ∧ t≠2 := ⟨(mem_filter.mp tg).1,(mem_filter.mp tg).2.1⟩
    let A := P.filter (fun r => f r=t)
    let src := fun r : ℕ => if r=t then 2 else r
    have inj : Set.InjOn src (A : Set ℕ) := by
      intro x hx y hy eq
      have x2 := (marksP x (mem_filter.mp hx).1).2.1
      have y2 := (marksP y (mem_filter.mp hy).1).2.1
      by_cases xt : x=t <;> by_cases yt : y=t <;> simp_all [src]
    have row (r : ℕ) (hr : r∈A) : src r∈n.primeFactors ∧ t∣1+(src r)^n.factorization (src r) := by
      obtain ⟨rw,fr⟩ := mem_filter.mp hr
      by_cases eq : r=t
      · subst r
        simp only [src,if_pos rfl]
        exact ⟨twoF,by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using (marksP t rw).2.2.1⟩
      · simp only [src,if_neg eq]
        exact ⟨inside r rw,fr ▸ (direction r rw).resolve_left (fun id => eq (id.symm.trans fr))⟩
    let C := A.image src
    have sub : C⊆n.primeFactors := fun x hx => by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      exact (row r hr).1
    let v := fun r : ℕ => (1+r^n.factorization r).factorization t
    have unit (x : ℕ) (hx : x∈C) : 1≤v x := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      exact ((Nat.prime_of_mem_primeFactors both.1).dvd_iff_one_le_factorization (by positivity)).mp (row r hr).2
    calc A.card = C.card := (card_image_of_injOn inj).symm
         _ = ∑ _x∈C,1 := by simp
         _ ≤ ∑ x∈C,v x := sum_le_sum unit
         _ ≤ ∑ x∈n.primeFactors,v x := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
         _ = _ := d_odd_column hn (Nat.prime_of_mem_primeFactors both.1) both.2
  have card : P.card≤∑ t∈G,n.factorization t :=
    (card_eq_sum_card_fiberwise into).trans_le (sum_le_sum cap)

  have complement : P.card+X.card=W.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have weight : (∑ r∈G,n.factorization r)=J.card+∑ r∈G,2*(n.factorization r/2) := by
    have par : (∑ r∈G,if Odd (n.factorization r) then 1 else 0)=J.card := by
      calc
        _ = ∑ r∈G.filter (fun r => Odd (n.factorization r)),1 :=
          (sum_filter (s:=G) (fun r => Odd (n.factorization r)) (fun _ => (1:ℕ))).symm
        _ = J.card := by simp [J]
    calc
      _ = ∑ r∈G, ((if Odd (n.factorization r) then 1 else 0)+2*(n.factorization r/2)) := by
        apply sum_congr rfl
        intro r _
        by_cases odd : Odd (n.factorization r)
        · rw [if_pos odd]; have := Nat.odd_iff.mp odd; omega
        · rw [if_neg odd]; have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp odd); omega
      _ = _ := by rw [sum_add_distrib,par]
  have rows (r : ℕ) (hr : r∈J) : r∈n.primeFactors ∧ r≠2 ∧ r%3=2 ∧ Odd (n.factorization r) := by
    obtain ⟨gg,odd⟩ := mem_filter.mp hr
    obtain ⟨rf,r2,r3⟩ := mem_filter.mp gg
    exact ⟨rf,r2,r3,odd⟩
  have money := (d_marked_ternary_budget J hn ao a3 rows).1
  let w := fun r : ℕ => (r+1).factorization 3+(n.factorization r).factorization 3
  have pay : (∑ r∈J,w r)=J.card+∑ r∈J,(w r-1) := by
    calc
      _ = ∑ r∈J,(1+(w r-1)) := by
        apply sum_congr rfl
        intro r hr
        have lo := (d_source_lte (rows r hr).2.2.1 (rows r hr).2.2.2).2
        dsimp [w]
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  change 1+(∑ r∈J,w r)≤n.factorization 3 at money
  change W.card+1+(∑ s∈J,(w s-1))≤X.card+n.factorization 3+∑ s∈G,2*(n.factorization s/2)
  omega

/-- Every supported index prime costs one marked binary row. A first layer
without an odd-multiplicity nineteen-class prime costs a second row, in a
different residue class. The binary order recovers the index in both counts. -/
theorem d_index_ternary_budget_sharp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ao : padicValNat 2 n%2=1) (a3 : padicValNat 2 n%3≠0) :
    let a := padicValNat 2 n
    let I := a.primeFactors.filter (fun l => l%3=1)
    let bad := I.filter (fun l => ¬∃r∈((2^l+1)/3).primeFactors,
      r%24=19 ∧ Odd (((2^l+1)/3).factorization r))
    let X := n.primeFactors.filter (fun r => r∣2^a+1 ∧ r%24=19 ∧ Even (n.factorization r))
    let G := n.primeFactors.filter (fun r => r≠2 ∧ r%3=2)
    let J := G.filter (fun r => Odd (n.factorization r))
    I.card+bad.card+1+(∑ r∈J,((r+1).factorization 3+(n.factorization r).factorization 3-1)) ≤
      X.card+n.factorization 3+∑ r∈G,2*(n.factorization r/2) := by
  intro a I bad X G J
  let W := n.primeFactors.filter (fun r => r≠2 ∧ r∣2^a+1 ∧ (r%3=2 ∨ r%24=19))
  let left := W.filter (fun r => r%24≠17)
  let right := W.filter (fun r => r%24=17)
  let idx := fun r : ℕ => orderOf (2:ZMod r)/2
  have marks (r : ℕ) (hr : r∈W) := Finset.mem_filter.mp hr
  have bound := d_seed_mark_bound_sharp W hn ao a3 (fun r hr =>
    ⟨Nat.prime_of_mem_primeFactors (marks r hr).1,(marks r hr).2⟩)
  have sub : W.filter (fun r => r%24=19 ∧ Even (n.factorization r)) ⊆ X := by
    intro r hr
    obtain ⟨ww,special,ev⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(marks r ww).1,(marks r ww).2.2.1,special,ev⟩
  have narrow := card_le_card sub
  change W.card+1+(∑ r∈J,((r+1).factorization 3+(n.factorization r).factorization 3-1)) ≤
    (W.filter (fun r => r%24=19 ∧ Even (n.factorization r))).card+n.factorization 3+
    ∑ r∈G,2*(n.factorization r/2) at bound
  have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.two_component_dvd hn
  have tag {l r : ℕ} (li : l∈I) (rf : r∈((2^l+1)/3).primeFactors)
      (colour : r%24=11 ∨ r%24=17 ∨ r%24=19) : r∈W ∧ idx r=l := by
    obtain ⟨lf,lc⟩ := mem_filter.mp li
    have lp := Nat.prime_of_mem_primeFactors lf
    have rp := Nat.prime_of_mem_primeFactors rf
    have rd := Nat.dvd_of_mem_primeFactors rf
    have order : orderOf (2:ZMod r)=2*l := by
      simpa using (dindex_layer lp lc 0).2.2.2 r rp (by simpa using rd)
    have ld := Nat.dvd_of_mem_primeFactors lf
    have layer : (2^l+1)/3∣2^a+1 := by
      simpa using dindex_layer_seed (a:=a) (l:=l) (j:=0) (by simpa using ld) (Nat.odd_iff.mpr ao)
    have hit := rd.trans layer
    refine ⟨mem_filter.mpr ⟨rp.mem_primeFactors (hit.trans seed) hn.2.ne',by omega,hit,by omega⟩,?_⟩
    dsimp [idx]
    omega
  have first : I⊆left.image idx := by
    intro l li
    obtain ⟨lf,lc⟩ := mem_filter.mp li
    rcases dcolour_first_alternatives (Nat.prime_of_mem_primeFactors lf) lc with a19|⟨a11,_⟩
    · obtain ⟨r,rf,c,_⟩ := a19
      obtain ⟨inside,id⟩ := tag li rf (by omega)
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨inside,by omega⟩,id⟩
    · obtain ⟨r,rf,c,_⟩ := a11
      obtain ⟨inside,id⟩ := tag li rf (by omega)
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨inside,by omega⟩,id⟩
  have second : bad⊆right.image idx := by
    intro l lb
    obtain ⟨li,no⟩ := mem_filter.mp lb
    obtain ⟨lf,lc⟩ := mem_filter.mp li
    obtain ⟨_,r,rf,c,_⟩ := (dcolour_first_alternatives (Nat.prime_of_mem_primeFactors lf) lc).resolve_left no
    obtain ⟨inside,id⟩ := tag li rf (by omega)
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨inside,c⟩,id⟩
  have lo := (card_le_card first).trans card_image_le
  have hi := (card_le_card second).trans card_image_le
  have split : right.card+left.card=W.card := card_filter_add_card_filter_not _
  omega

/-- The exact binary order recovers the half index and its first minus-one
congruence from every hit in a binary Euler factor. -/
theorem dindex_rank_converse {q a h : ℕ} (qp : q.Prime) (positive : 0<h)
    (hit : q∣2^a+1) (rank : orderOf (2 : ZMod q)=2*h) : h∣a ∧ q∣2^h+1 := by
  let : Fact q.Prime := ⟨qp⟩
  have sum : (2 : ZMod q)^a+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_two,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have double : orderOf (2 : ZMod q) ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,eq_neg_of_add_eq_zero_left sum]; norm_num
  rw [rank] at double
  refine ⟨(Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) double),?_⟩
  have sq : ((2 : ZMod q)^h)^2=1 := by rw [←pow_mul,Nat.mul_comm h 2,←rank,pow_orderOf_eq_one]
  have bad : (2 : ZMod q)^h≠1 := by
    intro eq
    have small := orderOf_dvd_of_pow_eq_one eq
    rw [rank] at small
    have := Nat.le_of_dvd positive small
    omega
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [(sq_eq_one_iff.mp sq).resolve_left bad,neg_add_cancel]

theorem dindex_bound_converse {q l a v : ℕ} (qp : q.Prime) (lp : l.Prime) (res : l%3=1)
    (a0 : a≠0) (vpos : 0<v) (hit : q∣2^a+1) (rank : orderOf (2 : ZMod q)=2*l^v) :
    let D := ∏ p ∈ a.primeFactors.filter (fun p => p%3=1), p^a.factorization p
    l^v∣a ∧ q∣2^(l^v)+1 ∧ l^v∣D ∧ l^v≤D ∧ q≤2^D+1 := by
  let F := a.primeFactors.filter (fun p => p%3=1)
  let D := ∏ p ∈ F, p^a.factorization p
  change l^v∣a ∧ q∣2^(l^v)+1 ∧ l^v∣D ∧ l^v≤D ∧ q≤2^D+1
  obtain ⟨fits,first⟩ := dindex_rank_converse qp (pow_pos lp.pos _) hit rank
  have member : l∈F := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨lp,(dvd_pow_self l vpos.ne').trans fits,a0⟩,res⟩
  have cap := (lp.pow_dvd_iff_le_factorization a0).mp fits
  have ddiv : l^v∣D := (pow_dvd_pow l cap).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => p^a.factorization p) member)
  have pos : 0<D := Finset.prod_pos fun r hr =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have size := Nat.le_of_dvd pos ddiv
  exact ⟨fits,first,ddiv,size,(Nat.le_of_dvd (Nat.succ_pos _) first).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) size) 1)⟩

/-- Bound the prime base when the first quotient has a prime in the class 19. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧ s^2∣n) →
    padicValNat 2 n % 2=1 → padicValNat 2 n % 3≠0 →
    let a := padicValNat 2 n
    let I := a.primeFactors.filter (fun l => l%3=1)
    let bad := I.filter (fun l => ¬∃r∈((2^l+1)/3).primeFactors,
      r%24=19 ∧ Odd (((2^l+1)/3).factorization r))
    let X := n.primeFactors.filter (fun r => r∣2^a+1 ∧ r%24=19 ∧ Even (n.factorization r))
    let G := n.primeFactors.filter (fun r => r≠2 ∧ r%3=2)
    let J := G.filter (fun r => Odd (n.factorization r))
    I.card+bad.card+1+(∑ r∈J,((r+1).factorization 3+(n.factorization r).factorization 3-1)) ≤
      X.card+n.factorization 3+∑ r∈G,2*(n.factorization r/2) →
    ∀ l q : ℕ, l.Prime → l%3=1 → q∈n.primeFactors → q%24=19 →
    q∣2^(padicValNat 2 n)+1 → orderOf (2:ZMod q)=2*l →
    Odd (((2^l+1)/3).factorization q) →
    (Even (n.factorization q) ∨ ∃s∈n.primeFactors,
      s≠2 ∧ s%3=2 ∧ s∣1+q^(n.factorization q)) → l≤B

/-- Bound the prime base when two odd-multiplicity classes occur in the first quotient. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧ s^2∣n) →
    padicValNat 2 n % 2=1 → padicValNat 2 n % 3≠0 →
    let a := padicValNat 2 n
    let I := a.primeFactors.filter (fun l => l%3=1)
    let bad := I.filter (fun l => ¬∃r∈((2^l+1)/3).primeFactors,
      r%24=19 ∧ Odd (((2^l+1)/3).factorization r))
    let X := n.primeFactors.filter (fun r => r∣2^a+1 ∧ r%24=19 ∧ Even (n.factorization r))
    let G := n.primeFactors.filter (fun r => r≠2 ∧ r%3=2)
    let J := G.filter (fun r => Odd (n.factorization r))
    I.card+bad.card+1+(∑ r∈J,((r+1).factorization 3+(n.factorization r).factorization 3-1)) ≤
      X.card+n.factorization 3+∑ r∈G,2*(n.factorization r/2) →
    ∀ l q r : ℕ, l.Prime → l%3=1 → q∈n.primeFactors → r∈n.primeFactors →
    q%24=11 → r%24=17 → q∣2^(padicValNat 2 n)+1 → r∣2^(padicValNat 2 n)+1 →
    orderOf (2:ZMod q)=2*l → orderOf (2:ZMod r)=2*l →
    Odd (((2^l+1)/3).factorization q) → Odd (((2^l+1)/3).factorization r) →
    let T := ({q,r}:Finset ℕ).filter (fun s => Odd (n.factorization s))
    1+(∑s∈T,((s+1).factorization 3+(n.factorization s).factorization 3)) ≤
      n.factorization 3 → l≤B

/-- For a fixed base that is one modulo twelve, count higher-order primes that avoid a negative Jacobi symbol at the fixed first-level prime. -/
def H3 : Prop :=
  ∀ l : ℕ, l.Prime → l%12=1 →
    let J := (2^l+1)/3
    ∀ s∈J.primeFactors, s%4=3 → Odd (J.factorization s) → ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧ s^2∣n) →
    padicValNat 2 n % 2=1 → padicValNat 2 n % 3≠0 →
    let S := (2^(padicValNat 2 n)+1).primeFactors
    (S.filter (fun r : ℕ => jacobiSym (r:ℤ) s ≠ -1 ∧
      ∃ j : ℕ, 0<j ∧ orderOf (2:ZMod r)=2*l^(j+1))).card ≤ B

/-- At each fixed odd-multiplicity divisor of the first quotient, count the higher-order primes with negative Jacobi symbol. -/
def H4 : Prop :=
  ∀ l : ℕ, l.Prime → l%3=1 →
    let J := (2^l+1)/3
    ∀ s∈J.primeFactors, s%4=3 → Odd (J.factorization s) → ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧ s^2∣n) →
    padicValNat 2 n % 2=1 → padicValNat 2 n % 3≠0 →
    let S := (2^(padicValNat 2 n)+1).primeFactors
    let Q := fun j : ℕ => (2^(l^(j+1))+1)/(2^(l^j)+1)
    (S.filter (fun r : ℕ => jacobiSym (r:ℤ) s= -1 ∧ ∃ j : ℕ, 0<j ∧
      orderOf (2:ZMod r)=2*l^(j+1) ∧
      (l%12=7 → Odd ((Q j).factorization r)))).card ≤ B

theorem dindex_prime_caps (h₁ : H1) (h₂ : H2)
    (class19 : ∀ {n r : ℕ}, Erdos1052.IsUnitaryPerfect n → r∈n.primeFactors → r%24=19 →
      Even (n.factorization r) ∨ ∃s∈n.primeFactors,s≠2 ∧ s%3=2 ∧ s∣1+r^n.factorization r) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧ s^2∣n) →
    padicValNat 2 n%2=1 → padicValNat 2 n%3≠0 →
    ∀ l∈(padicValNat 2 n).primeFactors,l%3=1 → l≤B := by
  classical
  obtain ⟨b,bound⟩ := h₁
  obtain ⟨c,other⟩ := h₂
  refine ⟨max b c,?_⟩
  intro n hn h9 rep ao a3 l la res
  let a := padicValNat 2 n
  let J := (2^l+1)/3
  have lp := Nat.prime_of_mem_primeFactors la
  have odd : Odd a := Nat.odd_iff.mpr ao
  have layer := dindex_layer lp res 0
  have order : ∀q : ℕ,q.Prime → q∣J → orderOf (2:ZMod q)=2*l := by
    simpa only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,show (2:ℕ)^1+1=3 by decide,J]
      using layer.2.2.2
  have dv : l^(0+1)∣a := by simpa only [Nat.zero_add,pow_one] using Nat.dvd_of_mem_primeFactors la
  have seed : J∣2^a+1 := by
    simpa only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,show (2:ℕ)^1+1=3 by decide,J]
      using dindex_layer_seed dv odd
  have binary := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.two_component_dvd hn
  have actual (q : ℕ) (mem : q∈J.primeFactors) :
      q∈n.primeFactors ∧ q∣2^a+1 ∧ orderOf (2:ZMod q)=2*l := by
    have qp := Nat.prime_of_mem_primeFactors mem
    have d := Nat.dvd_of_mem_primeFactors mem
    have qseed := d.trans seed
    exact ⟨qp.mem_primeFactors (qseed.trans binary) hn.2.ne',qseed,order q qp d⟩
  have globalCharge := d_index_ternary_budget_sharp hn ao a3
  rcases dcolour_first_alternatives lp res with ⟨q,hq,q19,vq⟩ | ⟨⟨q,hq,q11,vq⟩,⟨r,hr,r17,vr⟩⟩
  · obtain ⟨qn,qd,qo⟩ := actual q hq
    exact (bound n hn h9 rep ao a3 globalCharge l q lp res qn q19 qd qo vq (class19 hn qn q19)).trans (le_max_left ..)
  · obtain ⟨qn,qd,qo⟩ := actual q hq
    obtain ⟨rn,rd,ro⟩ := actual r hr
    let T := ({q,r}:Finset ℕ).filter (fun s => Odd (n.factorization s))
    have rows (s : ℕ) (hs : s∈T) : s∈n.primeFactors ∧ s≠2 ∧ s%3=2 ∧ Odd (n.factorization s) := by
      obtain ⟨mem,parity⟩ := mem_filter.mp hs
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl
      · exact ⟨qn,by omega,by omega,parity⟩
      · exact ⟨rn,by omega,by omega,parity⟩
    have charge := (d_marked_ternary_budget T hn ao a3 rows).1
    exact (other n hn h9 rep ao a3 globalCharge l q r lp res qn rn q11 r17 qd rd qo ro vq vr charge).trans (le_max_right ..)

/-- Choose a first-level prime before the unitary perfect number varies. The
same prime detects every higher level when the base is seven modulo twelve. -/
theorem dindex_local_height (h₃ : H3) (h₄ : H4)
    {l : ℕ} (lp : l.Prime) (lc : l%3=1) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧ s^2∣n) →
    padicValNat 2 n%2=1 → padicValNat 2 n%3≠0 →
    (padicValNat 2 n).factorization l ≤ B := by
  classical
  let J := (2^l+1)/3
  have fixed : ∃ s∈J.primeFactors, s%4=3 ∧ Odd (J.factorization s) := by
    rcases dcolour_first_alternatives lp lc with ⟨r,hr,col,odd⟩ | ⟨⟨r,hr,col,odd⟩,_⟩
    · exact ⟨r,hr,by omega,odd⟩
    · exact ⟨r,hr,by omega,odd⟩
  obtain ⟨s,sJ,s4,so⟩ := fixed
  let Q := fun j : ℕ => (2^(l^(j+1))+1)/(2^(l^j)+1)
  let seeds := fun n : ℕ => (2^(padicValNat 2 n)+1).primeFactors
  let Y := fun n : ℕ => if l%12=1 then (seeds n).filter (fun r : ℕ =>
    jacobiSym (r:ℤ) s≠ -1 ∧ ∃j : ℕ, 0<j ∧ orderOf (2:ZMod r)=2*l^(j+1)) else ∅
  let G := fun n : ℕ => (seeds n).filter (fun r : ℕ => jacobiSym (r:ℤ) s= -1 ∧
    ∃ j : ℕ, 0<j ∧ orderOf (2:ZMod r)=2*l^(j+1) ∧
      (l%12=7 → Odd ((Q j).factorization r)))
  let good := fun n : ℕ => Erdos1052.IsUnitaryPerfect n ∧ 9∣n ∧
    (∃ r : ℕ,r.Prime ∧ r≠2 ∧ r≠3 ∧ r^2∣n) ∧ padicValNat 2 n%2=1 ∧ padicValNat 2 n%3≠0
  have toY : ∃ b : ℕ, ∀n, good n → (Y n).card≤b := by
    by_cases lc1 : l%12=1
    · obtain ⟨b,hb⟩ := h₃ l lp lc1 s sJ s4 so
      refine ⟨b,fun n ⟨hn,h9,rep,od,a3⟩ => ?_⟩
      simpa only [Y,seeds,if_pos lc1] using hb n hn h9 rep od a3
    · exact ⟨0,fun _ _ => by simp [Y,lc1]⟩
  obtain ⟨y,yBound⟩ := toY
  obtain ⟨g,gBound⟩ := h₄ l lp lc s sJ s4 so
  refine ⟨1+y+g,?_⟩
  intro n hn h9 rep ao a3
  let a := padicValNat 2 n
  let t := a.factorization l
  have nz : a≠0 := by dsimp [a]; omega
  have lodd := lp.mod_two_eq_one_iff_ne_two.mpr (show l≠2 by omega)
  have colour : l%12=1 ∨ l%12=7 := by omega
  have orderHit (i : ℕ) (hi : i<t-1) :
      ∃r : ℕ,(r∈Y n ∨ r∈G n) ∧ orderOf (2:ZMod r)=2*l^(i+2) := by
    let j := i+1
    have jpos : 0<j := by dsimp [j]; omega
    have dv : l^(j+1)∣a := (lp.pow_dvd_iff_le_factorization nz).mpr
      (by change j+1≤t; dsimp [j]; omega)
    have seedDv := dindex_layer_seed dv (Nat.odd_iff.mpr ao)
    have layer := dindex_layer lp lc j
    have valid (r : ℕ) (rf : r∈(Q j).primeFactors) : r∈seeds n ∧ orderOf (2:ZMod r)=2*l^(j+1) := by
      have rp := Nat.prime_of_mem_primeFactors rf
      have rd := Nat.dvd_of_mem_primeFactors rf
      exact ⟨rp.mem_primeFactors (rd.trans seedDv) (by positivity),layer.2.2.2 r rp rd⟩
    rcases colour with one | seven
    · obtain ⟨r,rp,dr⟩ := Nat.exists_prime_and_dvd (show Q j≠1 by have pos := layer.1; change 1<Q j at pos; omega)
      have rf := rp.mem_primeFactors dr (show Q j≠0 by have pos := layer.1; change 1<Q j at pos; omega)
      obtain ⟨rs,ord⟩ := valid r rf
      refine ⟨r,?_,ord⟩
      by_cases minus : jacobiSym (r:ℤ) s= -1
      · exact Or.inr (mem_filter.mpr ⟨rs,minus,j,jpos,ord,fun h => by omega⟩)
      · exact Or.inl (by simp only [Y,if_pos one]; exact mem_filter.mpr ⟨rs,minus,j,jpos,ord⟩)
    · have neg : ∃r : ℕ, r∈(Q j).primeFactors ∧ Odd ((Q j).factorization r) ∧ jacobiSym (r:ℤ) s= -1 := by
        simpa only [Q,pow_succ l j,pow_mul] using dcolour_fixed_negative lp seven sJ s4 j jpos
      obtain ⟨r,rf,odd,minus⟩ := neg
      obtain ⟨rs,ord⟩ := valid r rf
      exact ⟨r,Or.inr (mem_filter.mpr ⟨rs,minus,j,jpos,ord,fun _ => odd⟩),ord⟩
  have total := dindex_tower_capacity lp lc (Y n) (G n) orderHit
  have ycap := yBound n ⟨hn,h9,rep,ao,a3⟩
  have gcap : (G n).card≤g := gBound n hn h9 rep ao a3
  change t≤1+y+g
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.H1 := by
  classical
  intro h₁ h₂ h₃ h₄
  obtain ⟨B,baseBound⟩ := dindex_prime_caps h₁ h₂ d_nineteen_row
  let Base := {l : ℕ // l.Prime ∧ l%3=1}
  have fixes (l : Base) := dindex_local_height h₃ h₄ l.property.1 l.property.2
  choose cap fit using fixes
  let height (l : ℕ) := if ok : l.Prime ∧ l%3=1 then cap (⟨l,ok⟩ : Base) else 0
  refine ⟨∏p∈(range (B+1)).filter (fun p => p.Prime ∧ p%3=1),p^height p,?_⟩
  intro n hn h9 rep ao a3
  apply dindex_box B height
  intro p hp pc
  have ok : p.Prime ∧ p%3=1 := ⟨Nat.prime_of_mem_primeFactors hp,pc⟩
  refine ⟨baseBound n hn h9 rep ao a3 p hp pc,?_⟩
  dsimp only [height]
  rw [dif_pos ok]
  exact fit (⟨p,ok⟩ : Base) n hn h9 rep ao a3

/-- All primes of the indicated exact orders lie in an explicit interval
when the original filtered prime-power product is bounded. -/
theorem dindex_reverse_count {l a U : ℕ} (lp : l.Prime) (lc : l%3=1) (nz : a≠0)
    (cap : (∏p∈a.primeFactors.filter (fun p => p%3=1),p^a.factorization p) ≤ U)
    (T : Finset ℕ) (ord : ∀r∈T, r∈(2^a+1).primeFactors ∧
      ∃v : ℕ, 0<v ∧ orderOf (2:ZMod r)=2*l^v) : T.card≤2^U+2 := by
  apply (Finset.card_le_card (t := Finset.range (2^U+2)) ?_).trans_eq (Finset.card_range _)
  intro r rt
  obtain ⟨rf,v,vp,hv⟩ := ord r rt
  have lim := (dindex_bound_converse (Nat.prime_of_mem_primeFactors rf) lp lc nz vp
    (Nat.dvd_of_mem_primeFactors rf) hv).2.2.2.2
  have bound := lim.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) cap) 1)
  exact Finset.mem_range.mpr (by omega)

/-- The uniform product bound also implies all four child bounds. In the
higher-level counts one may even choose a common interval for all bases. -/
theorem dindex_children_of_parent (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.H1) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  classical
  obtain ⟨U,cap⟩ := parent
  have base {a l r : ℕ} (lp : l.Prime) (lc : l%3=1) (rp : r.Prime)
      (nz : a≠0) (hit : r∣2^a+1) (ord : orderOf (2:ZMod r)=2*l)
      (leU : (∏p∈a.primeFactors.filter (fun p => p%3=1),p^a.factorization p) ≤ U) :
      l≤U := by
    have rank : orderOf (2:ZMod r)=2*l^1 := by simpa only [pow_one] using ord
    simpa only [pow_one] using
      ((dindex_bound_converse rp lp lc nz (Nat.zero_lt_succ 0) hit rank).2.2.2.1.trans leU)
  refine ⟨⟨U,?_⟩,⟨U,?_⟩,?_,?_⟩
  · exact fun n hn h9 rep ao a3 _ l q lp lc qn _ hit ord _ _ =>
      base lp lc (Nat.prime_of_mem_primeFactors qn) (by omega) hit ord (cap n hn h9 rep ao a3)
  · exact fun n hn h9 rep ao a3 _ l q r lp lc qn _ _ _ hit _ ord _ _ _ _ =>
      base lp lc (Nat.prime_of_mem_primeFactors qn) (by omega) hit ord (cap n hn h9 rep ao a3)
  · refine fun l lp lc s _ _ _ => ⟨2^U+2,fun n hn h9 rep ao a3 => ?_⟩
    apply dindex_reverse_count lp (show l%3=1 by omega) (show padicValNat 2 n≠0 by omega)
      (cap n hn h9 rep ao a3)
    intro r hr
    obtain ⟨rf,_,j,_,rank⟩ := Finset.mem_filter.mp hr
    exact ⟨rf,j+1,Nat.zero_lt_succ _,rank⟩
  · refine fun l lp lc s _ _ _ => ⟨2^U+2,fun n hn h9 rep ao a3 => ?_⟩
    apply dindex_reverse_count lp lc (show padicValNat 2 n≠0 by omega) (cap n hn h9 rep ao a3)
    intro r hr
    obtain ⟨rf,_,j,_,rank,_⟩ := Finset.mem_filter.mp hr
    exact ⟨rf,j+1,Nat.zero_lt_succ _,rank⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1
