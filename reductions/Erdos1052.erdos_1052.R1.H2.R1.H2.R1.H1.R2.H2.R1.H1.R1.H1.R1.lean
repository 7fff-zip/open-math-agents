import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-! Ramified prime factors of the exponent. The geometric quotient congruence follows Adam Carter (PR 1834), and the elementary residue-prime lemma follows studer (PR 35627). The parent binary-square branch is due to kumagi (PR 63967). -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
open Finset
open scoped BigOperators Classical

theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

lemma exists_two (n : ℕ) : n%3=2 → ∃ p, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => intro h; exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have am := Nat.mod_lt a (by decide : 0<3)
    have bm := Nat.mod_lt b (by decide : 0<3)
    have e : a%3=2 ∨ b%3=2 := by
      by_contra! hn
      have a01 : a%3=0 ∨ a%3=1 := by omega
      have b01 : b%3=0 ∨ b%3=1 := by omega
      rcases a01 with aa | aa <;> rcases b01 with bb | bb <;> simp [aa,bb] at h
    rcases e with ea | eb
    · obtain ⟨p,hp,dv,ep⟩ := ha ea
      exact ⟨p,hp,dv.trans (dvd_mul_right _ _),ep⟩
    · obtain ⟨p,hp,dv,ep⟩ := hb eb
      exact ⟨p,hp,dv.trans (dvd_mul_left _ _),ep⟩

lemma seed_mono {b m : ℕ} (om : Odd m) (dv : b∣m) : 65536^b+1 ∣ 65536^m+1 := by
  obtain ⟨k,rfl⟩ := dv
  simpa [pow_mul] using (Nat.odd_mul.mp om).2.nat_add_dvd_pow_add_pow (65536^b) 1

/-- A ramified step contributes exactly one copy of its own prime to the quotient.
After division the quotient is two modulo three, and the prime witnessing that residue is new. -/
lemma fresh {b p : ℕ} (pp : p.Prime) (op : Odd p) (pc : p%3=2)
    (ram : p∣65536^b+1) : ∃ r, r.Prime ∧ r%3=2 ∧ r∣65536^(b*p)+1 ∧ ¬r∣65536^b+1 := by
  let x := 65536^b
  have hx : x%3=1 := by dsimp [x]; rw [Nat.pow_mod]; norm_num
  have xp : ¬p∣x := fun h => pp.not_dvd_one ((Nat.dvd_add_right h).mp ram)
  obtain ⟨Q,eq,cong⟩ := exists_quot_mod (z:=x) op
  have Q0 : Q≠0 := by intro z; rw [z,mul_zero] at eq; omega
  have instanceP : Fact p.Prime := ⟨pp⟩
  have val := padicValNat.pow_add_pow (p:=p) op (x:=x) (y:=1) ram xp op
  simp only [one_pow,←Nat.factorization_def _ pp,pp.factorization_self] at val
  rw [show x^p+1=(x+1)*Q by omega, Nat.factorization_mul (by positivity) Q0] at val
  have vQ : Q.factorization p=1 := by
    simp only [Finsupp.add_apply] at val
    omega
  have pQ : p∣Q := (pp.dvd_iff_one_le_factorization Q0).mpr (by omega)
  obtain ⟨t,et⟩ := pQ
  have old : (x+1)%3=2 := by omega
  have newX : (x^p)%3=1 := by rw [Nat.pow_mod,hx]; simp
  have residue := congrArg (fun n : ℕ => n%3) eq
  change (1+x^p)%3=((x+1)*Q)%3 at residue
  rw [Nat.mul_mod,old] at residue
  have Q3 : Q%3=1 := by omega
  have T3 : t%3=2 := by
    rw [et,Nat.mul_mod,pc] at Q3
    omega
  obtain ⟨r,rp,rd,cr⟩ := exists_two t T3
  have rQ : r∣Q := et ▸ rd.mul_left p
  have rdnew : r∣65536^(b*p)+1 := by
    rw [pow_mul,add_comm,show 65536^b=x from rfl,eq]
    exact rQ.mul_left _
  refine ⟨r,rp,cr,rdnew,?_⟩
  intro rOld
  have cg : Q ≡ p [MOD x+1] := cong
  have rr : r∣p := (Nat.modEq_zero_iff_dvd.mp
    ((cg.of_dvd rOld).symm.trans (Nat.modEq_zero_iff_dvd.mpr rQ)))
  have er := (Nat.prime_dvd_prime_iff_eq rp pp).mp rr
  subst r
  have p2 : p^2∣Q := by rw [et,pow_two]; exact Nat.mul_dvd_mul_left p rd
  have := (pp.pow_dvd_iff_le_factorization Q0).mp p2
  omega

/-- Removing a prime power step preserves ramification at the smaller primes. -/
lemma retain {b p q : ℕ} (qp : q.Prime) (pp : p.Prime) (op : Odd p) (le : q≤p)
    (dv : q∣65536^(b*p)+1) : q∣65536^b+1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := -(65536:ZMod q)^b
  have eq0 := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  push_cast at eq0
  have eq : x^p=1 := by
    dsimp [x]; rw [op.neg_pow,←pow_mul]; linear_combination -eq0
  have non : x≠0 := by intro h; rw [h,zero_pow pp.ne_zero] at eq; exact zero_ne_one eq
  have d1 := orderOf_dvd_of_pow_eq_one eq
  have d2 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one non)
  have one : orderOf x=1 := by
    rcases (Nat.dvd_prime pp).mp d1 with a|a
    · exact a
    · rw [a] at d2
      have q2 := qp.two_le
      have hpq : p ≤ q-1 := Nat.le_of_dvd (by omega) d2
      omega
  have h := orderOf_eq_one_iff.mp one
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  dsimp [x] at h
  linear_combination -h

lemma iter_bound (f : ℕ → ℕ) (grow : ∀ d,d≤f d) {i j k : ℕ} (h : i≤j) : f^[i] k ≤ f^[j] k := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; apply grow)

/-- Remove the largest remaining ramified prime. Count each copy and bound the binary
exponent by iterating a single increasing function from the unramified cofactor. -/
lemma descend (R : Finset ℕ) (K : ℕ) :
    let M := fun m : ℕ => (65536^m+1).primeFactors.filter (fun r => r%3=2)
    let v := fun m : ℕ => (m.primeFactorsList.filter (fun p => decide (p∈R))).length
    let f := fun d : ℕ => d*(65536^d+1)
    ∀ m : ℕ, Odd m →
      (∀q∈m.primeFactors,q∈R → q%3=2 ∧ q∣65536^m+1) →
      (∀d, d∣m → (∀q∈d.primeFactors,q∉R) → d≤K) →
      v m < (M m).card ∧ m ≤ f^[(M m).card] K := by
  classical
  intro M v f
  have fm : Monotone f := fun a b ab => Nat.mul_le_mul ab
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ab) 1)
  have grow (d : ℕ) : d≤f d := Nat.le_mul_of_pos_right d (by positivity)
  have iter {i j k : ℕ} (h : i≤j) : f^[i] k ≤ f^[j] k := iter_bound f grow h
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro om ram base
    let B := m.primeFactors.filter (fun p => p∈R)
    by_cases hB : B.Nonempty
    · let p := B.max' hB
      have mp := B.max'_mem hB
      obtain ⟨pm,pR⟩ := mem_filter.mp mp
      have pp := Nat.prime_of_mem_primeFactors pm
      obtain ⟨b,eb⟩ := Nat.dvd_of_mem_primeFactors pm
      have mb : m=b*p := by rw [eb,mul_comm]
      have oddmul : Odd (b*p) := mb ▸ om
      obtain ⟨ob,op⟩ := Nat.odd_mul.mp oddmul
      have b0 : 0<b := ob.pos
      have less : b < m := mb ▸ lt_mul_of_one_lt_right b0 pp.one_lt
      have subset (q : ℕ) (hq : q∈b.primeFactors) : q∈m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans (mb ▸ dvd_mul_right b p),om.pos.ne'⟩
      have old (q : ℕ) (qm : q∈m.primeFactors) (qr : q∈R) : q%3=2 ∧ q∣65536^b+1 := by
        obtain ⟨cl,dt⟩ := ram q qm qr
        exact ⟨cl,retain (Nat.prime_of_mem_primeFactors qm) pp op (B.le_max' q (mem_filter.mpr ⟨qm,qr⟩)) (mb ▸ dt)⟩
      obtain ⟨count,bound⟩ := ih b less ob (fun q hq qr => old q (subset q hq) qr)
        (fun d db clean => base d (db.trans (mb ▸ dvd_mul_right b p)) clean)
      obtain ⟨pc,po⟩ := old p pm pR
      obtain ⟨r,rp,rc,rt,ro⟩ := fresh pp op pc po
      have inc : M b ⊆ M m := by
        intro z hz
        obtain ⟨zm,zc⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors zm,
          (Nat.dvd_of_mem_primeFactors zm).trans (seed_mono om (mb ▸ dvd_mul_right b p)),by positivity⟩,zc⟩
      have hlt : (M b).card < (M m).card := by
        apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,?_⟩)
        intro same
        have h : r∈M m := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,mb ▸ rt,by positivity⟩,rc⟩
        exact ro (Nat.dvd_of_mem_primeFactors (mem_filter.mp (same.symm ▸ h)).1)
      have add : v m = v b+1 := by
        have e := ((Nat.perm_primeFactorsList_mul b0.ne' pp.ne_zero).filter (fun q => decide (q∈R))).length_eq
        simpa [v,mb,List.filter_append,Nat.primeFactorsList_prime pp,pR,p] using e
      refine ⟨by omega,?_⟩
      have mx : m≤f b := mb ▸ Nat.mul_le_mul_left b (Nat.le_of_dvd (by positivity) po)
      exact mx.trans ((fm bound).trans (by
        rw [←Function.iterate_succ_apply' f (M b).card K]
        exact iter hlt))
    · have clean : ∀q∈m.primeFactors,q∉R := fun q qm qr => hB ⟨q,mem_filter.mpr ⟨qm,qr⟩⟩
      have zero : v m=0 := by
        unfold v
        simp only [List.length_eq_zero_iff,List.filter_eq_nil_iff]
        intro p hp
        simpa using clean p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
      have first : 65537∈M m := by
        apply mem_filter.mpr
        refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num,(?_),by positivity⟩,by decide⟩
        simpa using om.nat_add_dvd_pow_add_pow 65536 1
      exact ⟨zero ▸ card_pos.mpr ⟨_,first⟩,(base m dvd_rfl clean).trans (iter (Nat.zero_le _))⟩

lemma cardinal_budget {S : Finset ℕ} (key : 65537∈S)
    (size : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (budget : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) : S.card≤121 := by
  let f := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))
  have den (z : ℕ) (hz : z∈S) : 0<(z:ℚ)-2-(S.card:ℚ) := by
    have h : (S.card:ℚ)+3≤(z:ℚ) := by exact_mod_cast (size z hz).2
    linarith
  have one (z : ℕ) (hz : z∈S) : 1≤f z := by
    apply (le_div_iff₀ (den z hz)).mpr
    have h : (0:ℚ)≤S.card := by positivity
    linarith
  have rem : 1≤∏z∈S.erase 65537,f z := one_le_prod (fun z hz => one z (mem_of_mem_erase hz))
  have h : f 65537≤ ∏z∈S,f z := by
    rw [←prod_erase_mul _ _ key]
    exact le_mul_of_one_le_left ((one _ key).trans' zero_le_one) rem
  have bound := h.trans budget
  have cleared := (div_le_iff₀ (den _ key)).mp bound
  have sz : (S.card:ℚ)<122 := by norm_num at cleared; linarith
  have hlt : S.card < 122 := by exact_mod_cast sz
  omega

lemma account {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (om : Odd m) (eq : padicValNat 2 n=16*m)
    (simple : ∀ p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) :
    (65536^m+1).primeFactors.filter (fun r => r%3=2) ⊆ S := by
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,Nat.factorization_def n Nat.prime_two,eq]
    have := om.pos
    omega
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn
  rw [←prod_erase_mul _ _ two,Nat.factorization_def n Nat.prime_two,eq,pow_mul,
    show (2:ℕ)^16=65536 by decide] at bal
  intro r hr
  obtain ⟨hm,rc⟩ := mem_filter.mp hr
  have rp := Nat.prime_of_mem_primeFactors hm
  have rd := Nat.dvd_of_mem_primeFactors hm
  have nr (p : ℕ) (hp : (65536^m+1)%p≠0) : r≠p := fun e => hp (Nat.mod_eq_zero_of_dvd (e ▸ rd))
  have n2 : r≠2 := nr 2 (by rw [Nat.add_mod,Nat.pow_mod]; norm_num [zero_pow om.pos.ne'])
  have n3 : r≠3 := by intro e; simp [e] at rc
  have n5 : r≠5 := nr 5 (by rw [Nat.add_mod,Nat.pow_mod]; norm_num)
  have total : r∣2*n := by rw [←bal]; exact (by simpa [add_comm] using rd : r∣1+65536^m).mul_left _
  have rn := (rp.dvd_mul.mp total).resolve_left (fun h => n2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
  by_contra outside
  have := simple r (rp.mem_primeFactors rn hn.2.ne') n2 n3 n5 outside
  omega

lemma clean_bound {d N : ℕ} (F : ℕ → ℕ) (d0 : d≠0) (mag : ∀q∈d.primeFactors,q≤N)
    (high : ∀q∈d.primeFactors,d.factorization q≤F q) : d ≤ ∏q∈range (N+1),(q+1)^(F q) := by
  calc
    d = ∏q∈d.primeFactors,q^d.factorization q := by
      simpa [Finsupp.prod,Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self d0).symm
    _ ≤ ∏q∈d.primeFactors,(q+1)^(F q) := prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun q hq => (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (by omega) (high q hq)))
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (fun q hq => mem_range.mpr (by have := mag q hq; omega))
      (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.one_le_pow _ _ (by omega))

/-- The bound on the total number of ramified class-two factors has no open hypotheses. -/
lemma ramified_multiplicity {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (om : Odd m) (eq : padicValNat 2 n=16*m) (key : 65537∈S)
    (size : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (budget : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (simple : ∀ p∈n.primeFactors,p≠2 → p≠3 → p≠5 → p∉S → p%3=1) :
    let R := (65536^m+1).primeFactors.filter (fun r => r%3=2)
    (m.primeFactorsList.filter (fun q => decide (q∈R))).length≤120 ∧ m.factorization 65537≤120 := by
  classical
  intro R
  have cap : R.card≤121 := (card_le_card (account hn om eq simple)).trans (cardinal_budget key size budget)
  have strict := (descend R m m om (fun _ _ h => ⟨(mem_filter.mp h).2,Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1⟩)
    (fun _ dm _ => Nat.le_of_dvd om.pos dm)).1
  have count : (m.primeFactorsList.filter (fun q => decide (q∈R))).length < 121 := strict.trans_le cap
  have pi : 65537∈R := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨by norm_num,by simpa using om.nat_add_dvd_pow_add_pow 65536 1,by positivity⟩,by decide⟩
  have single : m.factorization 65537 ≤ (m.primeFactorsList.filter (fun q => decide (q∈R))).length := by
    rw [←Nat.primeFactorsList_count_eq,←List.count_filter (p:=fun q => decide (q∈R)) (by simpa using pi)]
    exact List.count_le_length
  omega


lemma transfer {m : ℕ} (om : Odd m) (N : ℕ) (F : ℕ → ℕ)
    (mag : ∀q∈m.primeFactors,¬(q%3=2 ∧ q∣65536^m+1) → q≤N)
    (exp : ∀q∈m.primeFactors,¬(q%3=2 ∧ q∣65536^m+1) → m.factorization q≤F q)
    (cap : ((65536^m+1).primeFactors.filter (fun r => r%3=2)).card≤121) :
    let f := fun d : ℕ => d*(65536^d+1)
    let K := ∏q∈range (N+1),(q+1)^(F q)
    m ≤ f^[121] K := by
  classical
  intro f K
  let R := (65536^m+1).primeFactors.filter (fun r => r%3=2)
  have rd (q : ℕ) (qm : q∈m.primeFactors) : q∈R ↔ q%3=2 ∧ q∣65536^m+1 := by
    constructor
    · intro h
      exact ⟨(mem_filter.mp h).2,Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1⟩
    · rintro ⟨cl,dv⟩
      exact mem_filter.mpr ⟨(Nat.prime_of_mem_primeFactors qm).mem_primeFactors dv (by positivity),cl⟩
  have budget := descend R K m om (fun q qm => (rd q qm).mp) (by
    intro d dm clean
    have d0 : d≠0 := ne_zero_of_dvd_ne_zero om.pos.ne' dm
    have sub : d.primeFactors ⊆ m.primeFactors := fun q hq => (Nat.prime_of_mem_primeFactors hq).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hq).trans dm) om.pos.ne'
    apply clean_bound F d0
    · exact fun q hq => mag q (sub hq) (fun h => clean q hq ((rd q (sub hq)).mpr h))
    · exact fun q hq => ((Nat.factorization_le_iff_dvd d0 om.pos.ne').mpr dm q).trans
        (exp q (sub hq) (fun h => clean q hq ((rd q (sub hq)).mpr h))))
  exact budget.2.trans (iter_bound f (fun x => Nat.le_mul_of_pos_right x (by positivity)) cap)

lemma split_phase (a : ℕ) (phase : a%32=16) : a=16*(a/16) ∧ Odd (a/16) :=
  ⟨by omega,⟨a/32,by omega⟩⟩

/-- Bound only the prime bases in the odd exponent cofactor that escape the residue-two seed class. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    1048592 ∣ padicValNat 2 n → 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    let m := padicValNat 2 n / 16
    ∀ q∈m.primeFactors, ¬(q%3=2 ∧ q∣65536^m+1) → q≤N

/-- Bound the multiplicity of each fixed prime only when it escapes the residue-two seed class. -/
def H2 : Prop :=
  ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    1048592 ∣ padicValNat 2 n → 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    let m := padicValNat 2 n / 16
    ∀ q∈m.primeFactors, ¬(q%3=2 ∧ q∣65536^m+1) → m.factorization q≤F q

lemma necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,bound⟩ := parent
  constructor
  · refine ⟨A,?_⟩
    intro n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed m q qm _
    have le := bound n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed
    have md : m ≤ padicValNat 2 n := Nat.div_le_self _ _
    exact (Nat.le_of_dvd (by have := Nat.prime_of_mem_primeFactors qm; exact Nat.pos_of_ne_zero (fun z => by simp [z] at qm)) (Nat.dvd_of_mem_primeFactors qm)).trans (md.trans le)
  · refine ⟨fun _ => A,?_⟩
    intro n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed m q qm _
    have le := bound n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed
    have md : m ≤ padicValNat 2 n := Nat.div_le_self _ _
    exact (Nat.factorization_lt q (fun z => by simp [z] at qm)).le.trans (md.trans le)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨N,mag⟩ ⟨F,exp⟩
  let f := fun d : ℕ => d*(65536^d+1)
  let K := ∏q∈range (N+1),(q+1)^(F q)
  refine ⟨16*(f^[121] K),?_⟩
  intro n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed
  let m := padicValNat 2 n / 16
  obtain ⟨eq,om⟩ := split_phase _ phase
  have cap := (card_le_card (account hn om eq simple)).trans (cardinal_budget key size budget)
  rw [eq]
  exact Nat.mul_le_mul_left 16 (transfer om N F (mag n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed) (exp n hn nonsquare S hS size budget minA phase key square h3 h5 h7 h19 h13 simple donor7 donor19 divisor seed) cap)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
