import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2
import Mathlib

/-! Odd binary seed heights under exceptional prime extensions. The supplier branch and exact balance are due to mattdorman. The geometric quotient uses Adam Carter’s lemma from PR 1834, and the signed-order witness adapts the prime-power construction by PianothShaveck. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H2_R1
open Finset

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

lemma seed_dvd {d a : ℕ} (oa : Odd a) (hd : d∣a) : 2^d+1∣2^a+1 := by
  obtain ⟨t,rfl⟩ := hd
  simpa [pow_mul] using (Nat.odd_mul.mp oa).2.nat_add_dvd_pow_add_pow (2^d) 1

lemma primitive_marker {a p k : ℕ} (ha : Odd a) (hp : p.Prime) (hp3 : p%3=2)
    (hd : p^(k+1)∣a) : ∃ r, r.Prime ∧ r%3=2 ∧ r∣2^a+1 ∧ orderOf (-2:ZMod r)=p^(k+1) := by
  have hpodd : Odd p := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_succ] at ha
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp ha).1).2
  let z := 2 ^ (p ^ k)
  obtain ⟨Q, heq, hmod⟩ := exists_quot_mod (z := z) hpodd
  have hcon : Q ≡ p [MOD z+1] := hmod
  have hthree : 3 ∣ z+1 := by simpa [z] using (hpodd.pow : Odd (p^k)).nat_add_dvd_pow_add_pow 2 1
  obtain ⟨r, hr, hrQ, hr3⟩ := exists_two Q (Eq.trans (hcon.of_dvd hthree) hp3)
  have hlarge : r ∣ 2 ^ (p ^ (k+1)) + 1 := by
    rw [pow_succ, pow_mul, add_comm]
    change r ∣ 1 + z ^ p
    rw [heq]
    exact Dvd.dvd.mul_left hrQ _
  have hsmall : ¬ r ∣ z+1 := by
    intro hz
    have hrp : r ∣ p := ((hcon.of_dvd hz).dvd_iff dvd_rfl).mp hrQ
    have her := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst r
    let : Fact p.Prime := ⟨hp⟩
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    change ((2 ^ (p ^ k) + 1 : ℕ) : ZMod p) = 0 at hzero
    push_cast at hzero
    rw [ZMod.pow_card_pow] at hzero
    have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff (3 : ℕ) p).mp (by norm_num at hzero ⊢; exact hzero)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
    omega
  refine ⟨r,hr,hr3,hlarge.trans (seed_dvd ha hd),?_⟩
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · rw [(hpodd.pow : Odd (p ^ k)).neg_pow]
    intro h
    apply hsmall
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change ((2 ^ (p ^ k) + 1 : ℕ) : ZMod r) = 0
    push_cast
    linear_combination -h
  · rw [(hpodd.pow : Odd (p ^ (k+1))).neg_pow]
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hlarge
    push_cast at h
    linear_combination -h

lemma marked_mono :
    let marked (d : ℕ) := (2^d+1).primeFactors.filter (fun r => r%3=2)
    ∀ {d a : ℕ},
    Odd a →
    d∣a →
    marked d ⊆ marked a := by
  intro marked d a oa hd r hr
  obtain ⟨hm,hc⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,
    (Nat.dvd_of_mem_primeFactors hm).trans (seed_dvd oa hd), by positivity⟩,hc⟩

lemma prime_step :
    let marked (d : ℕ) := (2^d+1).primeFactors.filter (fun r => r%3=2)
    let cost (d : ℕ) := (2^d+1).factorization 3 + (marked d).card
    ∀ {d p : ℕ},
    Odd d →
    Odd p →
    p.Prime →
    p%3≠1 →
    cost d < cost (d*p) := by
  intro marked cost d p od op pp bad
  have oa := od.mul op
  have sub : marked d ⊆ marked (d*p) := marked_mono oa (dvd_mul_right d p)
  have val : (2^d+1).factorization 3 ≤ (2^(d*p)+1).factorization 3 :=
    (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (seed_dvd oa (dvd_mul_right d p)) 3
  by_cases eq3 : p=3
  · subst p
    have three : 3 ∣ 2^d+1 := by simpa using od.nat_add_dvd_pow_add_pow 2 1
    have vv := padicValNat.pow_add_pow (p:=3) (by decide : Odd 3) (x:=2^d) (y:=1)
      (by simpa using three) (fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)) (by decide : Odd 3)
    simp only [one_pow,←Nat.factorization_def _ Nat.prime_three, Nat.prime_three.factorization_self] at vv
    unfold cost
    rw [pow_mul]
    have card := card_le_card sub
    omega
  · have cls : p%3=2 := by
      have n3 : ¬3∣p := fun h => eq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
      omega
    have d0 : d≠0 := by rintro rfl; simp at od
    let k := d.factorization p
    have top : p^(k+1)∣d*p := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_right (Nat.ordProj_dvd d p) p
    obtain ⟨r,hr,cr,rd,ord⟩ := primitive_marker oa pp cls top
    have newmem : r∈marked (d*p) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,rd,by positivity⟩,cr⟩
    have absent : r∉marked d := by
      intro h
      have div := Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1
      have zero := (ZMod.natCast_eq_zero_iff _ r).mpr div
      push_cast at zero
      have eq : (-2:ZMod r)^d=1 := by rw [od.neg_pow]; linear_combination -zero
      have power := orderOf_dvd_of_pow_eq_one eq
      rw [ord] at power
      exact (Nat.not_succ_le_self k) ((pp.pow_dvd_iff_le_factorization d0).mp power)
    have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => absent (eq ▸ newmem)⟩)
    unfold cost
    omega

lemma exceptional_mul :
    let exceptional (a : ℕ) := (a.primeFactorsList.filter (fun q => decide (q%3≠1))).length
    ∀ {d q : ℕ},
    d≠0 →
    q.Prime →
    q%3≠1 →
    exceptional (d*q)=exceptional d+1 := by
  intro exceptional d q d0 qp bad
  have eq := ((Nat.perm_primeFactorsList_mul d0 qp.ne_zero).filter (fun n => decide (n%3≠1))).length_eq
  simpa [exceptional,Nat.primeFactorsList_prime qp,bad] using eq

lemma multiplicity_bound :
    let marked (d : ℕ) := (2^d+1).primeFactors.filter (fun r => r%3=2)
    let cost (d : ℕ) := (2^d+1).factorization 3 + (marked d).card
    let exceptional (a : ℕ) := (a.primeFactorsList.filter (fun q => decide (q%3≠1))).length
    ∀ {a : ℕ},
    Odd a →
    exceptional a+1≤cost a := by
  intro marked cost exceptional a oa
  have costMono {x y : ℕ} (oy : Odd y) (h : x∣y) : cost x≤cost y :=
    Nat.add_le_add ((Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (seed_dvd oy h) 3)
      (card_le_card (marked_mono oy h))
  have first : 1≤cost 1 := by
    unfold cost
    change 1≤(3:ℕ).factorization 3+_
    rw [Nat.prime_three.factorization_self]
    omega
  have go (L : List ℕ) (pr : ∀p∈L,p.Prime) (o : Odd L.prod) :
      (L.filter (fun q => decide (q%3≠1))).length+1 ≤ cost L.prod := by
    induction L with
    | nil => exact first
    | cons q L ih =>
      rw [List.prod_cons] at o ⊢
      have tail := ih (fun p hp => pr p (List.mem_cons_of_mem _ hp)) (Nat.odd_mul.mp o).2
      by_cases good : q%3=1
      · simpa [List.filter_cons,good] using tail.trans (costMono o (dvd_mul_left L.prod q))
      · have bump : cost L.prod < cost (L.prod*q) := prime_step (Nat.odd_mul.mp o).2 (Nat.odd_mul.mp o).1 (pr q (by simp)) good
        rw [mul_comm L.prod q] at bump
        rw [List.filter_cons_of_pos (p:=fun n : ℕ => decide (n%3≠1)) (a:=q) (l:=L) (show decide (q%3≠1)=true from decide_eq_true good),List.length_cons]
        omega
  have a0 : a≠0 := fun e => by simp [e] at oa
  have result := go a.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)
    (by rwa [Nat.prod_primeFactorsList a0])
  simpa only [Nat.prod_primeFactorsList a0,exceptional] using result

lemma ledger :
    let marked (d : ℕ) := (2^d+1).primeFactors.filter (fun r => r%3=2)
    let cost (d : ℕ) := (2^d+1).factorization 3 + (marked d).card
    let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧
        (∀p∈S, p.Prime ∧ ¬p∣b) ∧
        u*(∏p∈S, (1+p)) = 2*b*∏p∈S,p
    let fixedSum (c : ℕ) := ∏ q∈c.primeFactors,(1+q^c.factorization q)
    let allowance (c : ℕ) := c.factorization 3 + (if 3∣c then 0 else 1)
    let budget (c : ℕ) := (allowance c -
        (fixedSum c).factorization 3) + (c.primeFactors.filter (fun r => r%3=2)).card
    ∀ {c a : ℕ} {S : Finset ℕ},
    Odd c →
    admissible c a S →
    (∀ p, p.Prime → p≠2 → p∣2^a+1 → p∣c ∨ p∈S) ∧
    (∀ r∈S, ∀ p, p.Prime → p≠2 → p∣r+1 → p∣c ∨ p∈S) ∧
    cost a ≤ budget c ∧ 1+(fixedSum c).factorization 3≤allowance c := by
  intro marked cost admissible fixedSum allowance budget c a S oc ok
  classical
  obtain ⟨a5,oa,_,_,pr,eq⟩ := ok
  have c0 : c≠0 := by rintro rfl; simp at oc
  let T := ∏p∈S, (1+p)
  let B := 2*(2^a*c)*(∏p∈S,p)
  have T0 : T≠0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have S0 := prod_ne_zero_iff.mpr (fun p hp => (pr p hp).1.ne_zero)
  have balance : (2^a+1)*T*fixedSum c=B := by
    have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.u_eq_mul_sigmaStar oc a5
    dsimp only at hu
    rw [hu] at eq
    dsimp only [B,T,fixedSum]
    rw [←eq]
    ring
  have dvd : (2^a+1)*T∣B := ⟨_,balance.symm⟩
  have forced (p : ℕ) (pp : p.Prime) (p2 : p≠2) (h : p∣(2^a+1)*T) : p∣c ∨ p∈S := by
    have d := h.trans dvd
    have nt : ¬p∣2 := fun u => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp u)
    rcases pp.dvd_mul.mp d with db|ds
    · exact Or.inl ((pp.dvd_mul.mp ((pp.dvd_mul.mp db).resolve_left nt)).resolve_left
        (fun z => nt (pp.dvd_of_dvd_pow z)))
    · obtain ⟨s,hs,ds⟩ := (pp.prime.dvd_finsetProd_iff id).mp ds
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq pp (pr s hs).1).mp ds) ▸ hs)
  have roots (p : ℕ) (pp : p.Prime) (p2 : p≠2) (h : p∣2^a+1) : p∣c ∨ p∈S :=
    forced p pp p2 (h.mul_right _)
  refine ⟨roots,?_,?_⟩
  · intro r hr p pp p2 hd
    have v : p∣1+r := Nat.add_comm r 1 ▸ hd
    exact forced p pp p2 ((v.trans (dvd_prod_of_mem (fun j => 1+j) hr)).mul_left _)
  · have ss : (∑p∈S,p.factorization 3) = if 3∈S then 1 else 0 := by
      calc _ = ∑p∈S,(if p=3 then 1 else 0) := sum_congr rfl (fun p hp => by
                 rw [(pr p hp).1.factorization]; simp [Finsupp.single_apply])
           _ = _ := by simp
    have sig0 : fixedSum c≠0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
    have fv := congrArg (fun n : ℕ => n.factorization 3) balance
    change ((2^a+1)*T*fixedSum c).factorization 3=B.factorization 3 at fv
    rw [Nat.factorization_mul (mul_ne_zero (Nat.succ_ne_zero _) T0) sig0,Finsupp.add_apply] at fv
    dsimp only [B,T] at fv
    rw [Nat.factorization_mul (Nat.succ_ne_zero _) T0,Nat.factorization_mul (mul_ne_zero
      (by decide : 2≠0) (mul_ne_zero (by positivity) c0)) S0,
      Nat.factorization_mul (by decide : 2≠0) (mul_ne_zero (by positivity) c0),
      Nat.factorization_mul (by positivity : (2:ℕ)^a≠0) c0] at fv
    dsimp only [T] at fv
    simp only [Finsupp.add_apply,Nat.factorization_prod_apply (fun p hp => (pr p hp).1.ne_zero),
      Nat.factorization_prod_apply (show ∀ p ∈ S, 1+p≠0 from fun p _ => by positivity),
      Nat.Prime.factorization_pow Nat.prime_two,Nat.prime_two.factorization,Finsupp.single_apply,
      show (2:ℕ)≠3 by decide,if_false,zero_add,ss] at fv
    change (2^a+1).factorization 3 + (∑p∈S,(1+p).factorization 3) + (fixedSum c).factorization 3 = c.factorization 3 + (if 3∈S then 1 else 0) at fv
    let E := S.filter (fun p => p%3=2)
    have count : E.card ≤ ∑p∈S,(1+p).factorization 3 := by
      calc
        E.card = ∑_p∈E,1 := by simp
        _ ≤ ∑p∈E,(1+p).factorization 3 := sum_le_sum (fun p hp =>
          (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
            (show 3∣1+p by have := (mem_filter.mp hp).2; omega))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
    have cover : marked a ⊆ c.primeFactors.filter (fun r => r%3=2) ∪ E := by
      intro r hr
      obtain ⟨m,h3⟩ := mem_filter.mp hr
      have seed := Nat.dvd_of_mem_primeFactors m
      have r2 : r≠2 := by
        intro he
        have tw := dvd_pow_self 2 (by omega : a≠0)
        rw [he] at seed
        omega
      have prime := Nat.prime_of_mem_primeFactors m
      rcases roots r prime r2 seed with d|s
      · exact mem_union_left _ (mem_filter.mpr ⟨prime.mem_primeFactors d c0,h3⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨s,h3⟩)
    have cards := (card_le_card cover).trans (card_union_le _ _)
    have slots : c.factorization 3 + (if 3∈S then 1 else 0) ≤ allowance c := by
      unfold allowance
      by_cases cd : 3∣c
      · have ns : 3∉S := fun h => (pr 3 h).2 (dvd_mul_of_dvd_right cd _)
        simp [ns,cd]
      · simp only [cd,if_false]
        split_ifs <;> omega
    have first : 1≤(2^a+1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
        (by simpa using oa.nat_add_dvd_pow_add_pow 2 1)
    constructor
    · unfold cost budget
      omega
    · omega

/-- Maximum successor height over two generations of prime factors. -/

lemma height_le_iff :
    let height (d : ℕ) := (2^d+1).primeFactors.sup
        (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
    ∀ {d K : ℕ},
    height d ≤ K ↔
    ∀ r∈(2^d+1).primeFactors, ∀ p∈(r+1).primeFactors, (1+p).factorization 2≤K := by
  intro height d K
  simp only [height,Finset.sup_le_iff]

lemma height_mono :
    let height (d : ℕ) := (2^d+1).primeFactors.sup
        (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
    ∀ {d a : ℕ},
    Odd a →
    d∣a →
    height d ≤ height a := by
  intro height d a oa dvd
  apply height_le_iff.mpr
  intro r hr p hp
  exact (height_le_iff.mp (le_refl (height a))) r
    ((Nat.prime_of_mem_primeFactors hr).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hr).trans (seed_dvd oa dvd)) (by positivity)) p hp

lemma val_le_succ (p : ℕ) : (1+p).factorization 2 ≤ 1+p := by
  have h := Nat.le_of_dvd (by positivity : 0<1+p) (Nat.ordProj_dvd (1+p) 2)
  exact (le_of_lt (Nat.lt_two_pow_self (n := (1+p).factorization 2))).trans h

lemma intrinsic_bound :
    let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧
        (∀p∈S, p.Prime ∧ ¬p∣b) ∧
        u*(∏p∈S, (1+p)) = 2*b*∏p∈S,p
    let height (d : ℕ) := (2^d+1).primeFactors.sup
        (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
    ∀ {c a V : ℕ} {S : Finset ℕ},
    Odd c →
    admissible c a S →
    (∀ p∈S, p%4=3 → 2≤(1+p).factorization 2 →
      (∃ r∈S, p<r ∧ 2*p∣r+1 ∧ r∣2^a+1) → (1+p).factorization 2≤V) →
    height a ≤ max (c+2) V := by
  intro admissible height c a V S oc ok original
  obtain ⟨roots,children,_⟩ := ledger oc ok
  have a5 := ok.1
  have cp : 0<c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at oc
  apply height_le_iff.mpr
  intro r hr p hp
  have pr := Nat.prime_of_mem_primeFactors hr
  have pp := Nat.prime_of_mem_primeFactors hp
  have hs := Nat.dvd_of_mem_primeFactors hr
  have he := Nat.dvd_of_mem_primeFactors hp
  have r2 : r≠2 := by rintro rfl; have := dvd_pow_self 2 (by omega : a≠0); omega
  by_cases small : (1+p).factorization 2≤1
  · exact (small.trans (by omega : 1≤c+2)).trans (le_max_left _ _)
  have four : 2^2∣1+p := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr
    (by omega : 2≤(1+p).factorization 2)
  change 4∣1+p at four
  have p4 : p%4=3 := by omega
  have both := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.two_mul_dvd_succ_of_odd_primes
    pp (by omega) pr r2 he
  have size := Nat.le_of_dvd (Nat.succ_pos _) both
  have lt : p<r := by have := pp.two_le; omega
  rcases roots r pr r2 hs with rc|rs
  · have := Nat.le_of_dvd cp rc
    exact ((val_le_succ p).trans (by omega : 1+p≤c+2)).trans (le_max_left _ _)
  rcases children r rs p pp (by omega) he with pc|ps
  · have := Nat.le_of_dvd cp pc
    exact ((val_le_succ p).trans (by omega : 1+p≤c+2)).trans (le_max_left _ _)
  exact (original p ps p4 (by omega) ⟨r,rs,lt,both,hs⟩).trans (le_max_right _ _)

/-- Bound the height along divisor chains by induction on the exponent. -/
lemma telescope :
    let exceptional (a : ℕ) := (a.primeFactorsList.filter (fun q => decide (q%3≠1))).length
    let height (d : ℕ) := (2^d+1).primeFactors.sup
        (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
    ∀ {a K J : ℕ},
    Odd a →
    (∀ d, d∣a → (∀p∈d.primeFactors, p%3=1) → height d≤K) →
    (∀ d p : ℕ, p.Prime → p%3≠1 → d*p∣a → height (d*p) ≤ height d+J) →
    height a ≤ K + J*exceptional a := by
  intro exceptional height a K J oa base step
  suffices go : ∀ d : ℕ, d∣a → height d ≤ K+J*exceptional d from go a dvd_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases pure : ∀p∈d.primeFactors, p%3=1
    · exact (base d hd pure).trans (Nat.le_add_right _ _)
    push Not at pure
    obtain ⟨p,hp,bad⟩ := pure
    have pp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨u,hu⟩ := Nat.dvd_of_mem_primeFactors hp
    have du : d=u*p := by rw [hu,mul_comm]
    have od : Odd d := by obtain ⟨t,ht⟩ := hd; rw [ht] at oa; exact (Nat.odd_mul.mp oa).1
    have part : Odd u ∧ Odd p := Nat.odd_mul.mp (du ▸ od)
    have up : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at part
    have smaller : u<d := by rw [du]; exact lt_mul_of_one_lt_right up pp.one_lt
    have jump := step u p pp bad (du ▸ hd)
    have prev := ih u smaller ((Dvd.intro p du.symm).trans hd)
    have delta : exceptional (u*p)=exceptional u+1 := exceptional_mul up.ne' pp bad
    rw [←du] at jump delta
    rw [delta,Nat.mul_succ]
    omega

/-- Second-generation primes reached by the binary seed at exponent d. -/

lemma old_height :
    let height (d : ℕ) := (2^d+1).primeFactors.sup
        (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
    let successors (d : ℕ) : Finset ℕ :=
      (2^d+1).primeFactors.biUnion (fun r => (r+1).primeFactors)
    ∀ {d p : ℕ},
    p∈successors d →
    (1+p).factorization 2≤height d := by
  intro height successors d p hp
  obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
  exact height_le_iff.mp (le_refl _) r hr p hp

lemma signed_order {d r : ℕ} (od : Odd d) :
    orderOf (-2:ZMod r)∣d ↔ r∣2^d+1 := by
  rw [orderOf_dvd_iff_pow_eq_one,od.neg_pow,←ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

lemma full_order_depth {d q l : ℕ} (d0 : d≠0) (qp : q.Prime) (dv : l∣d*q) (nd : ¬l∣d) :
    l.factorization q=d.factorization q+1 := by
  have nm := mul_ne_zero d0 qp.ne_zero
  have l0 : l≠0 := fun eq => nm (by simpa [eq] using dv)
  have bound := (Nat.factorization_le_iff_dvd l0 nm).mpr dv
  rw [Nat.factorization_mul d0 qp.ne_zero,qp.factorization] at bound
  have atq := bound q
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at atq
  by_contra different
  apply nd
  apply (Nat.factorization_le_iff_dvd l0 d0).mp
  intro t
  by_cases ht : t=q
  · subst t; omega
  · simpa [Finsupp.single_apply,ht,Ne.symm ht] using bound t

lemma new_supplier :
    let successors (d : ℕ) : Finset ℕ :=
      (2^d+1).primeFactors.biUnion (fun r => (r+1).primeFactors)
    ∀ {d q r p : ℕ},
    Odd d →
    Odd q →
    q.Prime →
    r∈(2^(d*q)+1).primeFactors →
    p∈(r+1).primeFactors →
    p∉successors d →
    r∈((2^(d*q)+1)/(2^d+1)).primeFactors ∧
    (orderOf (-2:ZMod r)).factorization q = d.factorization q+1 := by
  intro successors d q r p od oq qp hr hp fresh
  have rp := Nat.prime_of_mem_primeFactors hr
  have big := Nat.dvd_of_mem_primeFactors hr
  have absent : ¬r∣2^d+1 := fun h => fresh (mem_biUnion.mpr ⟨r,rp.mem_primeFactors h (by positivity),hp⟩)
  have dvd := seed_dvd (od.mul oq) (dvd_mul_right d q)
  have fac := Nat.div_mul_cancel dvd
  let Q := (2^(d*q)+1)/(2^d+1)
  have q0 : Q≠0 := (Nat.div_pos (Nat.le_of_dvd (by positivity) dvd) (by positivity)).ne'
  have prod : r∣Q*(2^d+1) := by rwa [show Q*(2^d+1)=_ from fac]
  refine ⟨rp.mem_primeFactors ((rp.dvd_mul.mp prod).resolve_right absent) q0,?_⟩
  exact full_order_depth (fun h => by simp [h] at od) qp ((signed_order (od.mul oq)).mpr big)
    (fun h => absent ((signed_order od).mp h))

/-- Bound the intrinsic height at divisors supported on primes one modulo three. -/
def H1 : Prop :=
  let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧
      (∀p∈S, p.Prime ∧ ¬p∣b) ∧
      u*(∏p∈S, (1+p)) = 2*b*∏p∈S,p
  let fixedSum (c : ℕ) := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  let allowance (c : ℕ) := c.factorization 3 + (if 3∣c then 0 else 1)
  let height (d : ℕ) := (2^d+1).primeFactors.sup
      (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
  ∀ c : ℕ, Odd c → (∀p∈c.primeFactors, 2≤c.factorization p) →
    2≤c.primeFactors.card → 225≤c → 1+(fixedSum c).factorization 3≤allowance c →
    ∃ K : ℕ, ∀ a : ℕ, (∃ S, admissible c a S) →
      ∀ d, d∣a → (∀p∈d.primeFactors, p%3=1) → height d≤K

/-- Bound a height increase only at newly reached primes and full order-depth suppliers. -/
def H2 : Prop :=
  let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧
      (∀p∈S, p.Prime ∧ ¬p∣b) ∧
      u*(∏p∈S, (1+p)) = 2*b*∏p∈S,p
  let fixedSum (c : ℕ) := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  let allowance (c : ℕ) := c.factorization 3 + (if 3∣c then 0 else 1)
  let height (d : ℕ) := (2^d+1).primeFactors.sup
      (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
  let successors (d : ℕ) : Finset ℕ :=
    (2^d+1).primeFactors.biUnion (fun r => (r+1).primeFactors)
  ∀ c : ℕ, Odd c → (∀p∈c.primeFactors, 2≤c.factorization p) →
    2≤c.primeFactors.card → 225≤c → 1+(fixedSum c).factorization 3≤allowance c →
    ∃ J : ℕ, ∀ a : ℕ, (∃ S, admissible c a S) →
      ∀ d q : ℕ, q.Prime → q%3≠1 → d*q∣a →
      ∀ r∈((2^(d*q)+1)/(2^d+1)).primeFactors,
        (orderOf (-2:ZMod r)).factorization q=d.factorization q+1 →
        ∀ p∈(r+1).primeFactors, p∉successors d →
          (1+p).factorization 2 ≤ height d + J

lemma necessary_ceiling :
    let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧
        (∀p∈S, p.Prime ∧ ¬p∣b) ∧
        u*(∏p∈S, (1+p)) = 2*b*∏p∈S,p
    let height (d : ℕ) := (2^d+1).primeFactors.sup
        (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H2 →
    ∀ {c : ℕ},
    Odd c →
    (∀p∈c.primeFactors, 2≤c.factorization p) →
    2≤c.primeFactors.card →
    225≤c →
    ∃ B : ℕ, ∀ a : ℕ, (∃ S, admissible c a S) → height a≤B := by
  intro admissible height parent c oc powc size lo
  obtain ⟨V,v⟩ := parent c oc powc size lo
  refine ⟨max (c+2) V,?_⟩
  intro a ⟨S,ok⟩
  apply intrinsic_bound oc ok
  obtain ⟨a5,oa,sc,sub,pr,eq⟩ := ok
  exact v a S a5 oa sc sub pr eq
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.two_adic_exact_multi oc a5 pr eq)

theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H2) :
    H1 ∧ H2 := by
  dsimp only [H1,H2]
  constructor
  · intro c oc powc size lo _
    obtain ⟨B,hB⟩ := necessary_ceiling parent oc powc size lo
    refine ⟨B,?_⟩
    intro a feas d hd _
    obtain ⟨S,ok⟩ := feas
    exact (height_mono ok.2.1 hd).trans (hB a ⟨S,ok⟩)
  · intro c oc powc size lo _
    obtain ⟨B,hB⟩ := necessary_ceiling parent oc powc size lo
    refine ⟨B,?_⟩
    intro a ⟨S,ok⟩ d q _ _ hd r hr _ p hp _
    have fac := Nat.div_mul_cancel (seed_dvd (show Odd (d*q) by
      obtain ⟨t,ht⟩ := hd
      have oa := ok.2.1
      rw [ht] at oa
      exact (Nat.odd_mul.mp oa).1) (dvd_mul_right d q))
    have root := (Nat.dvd_of_mem_primeFactors hr).trans (Dvd.intro (2^d+1) fac)
    have inside := (Nat.prime_of_mem_primeFactors hr).mem_primeFactors
      (root.trans (seed_dvd ok.2.1 hd)) (by positivity)
    exact (height_le_iff.mp (hB a ⟨S,ok⟩) r inside p hp).trans (Nat.le_add_left _ _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H2 := by
  let exceptional (a : ℕ) := (a.primeFactorsList.filter (fun q => decide (q%3≠1))).length
  let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧
      (∀p∈S, p.Prime ∧ ¬p∣b) ∧
      u*(∏p∈S, (1+p)) = 2*b*∏p∈S,p
  let fixedSum (c : ℕ) := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  let allowance (c : ℕ) := c.factorization 3 + (if 3∣c then 0 else 1)
  let budget (c : ℕ) := (allowance c -
      (fixedSum c).factorization 3) + (c.primeFactors.filter (fun r => r%3=2)).card
  let height (d : ℕ) := (2^d+1).primeFactors.sup
      (fun r => (r+1).primeFactors.sup (fun p => (1+p).factorization 2))
  let successors (d : ℕ) : Finset ℕ :=
    (2^d+1).primeFactors.biUnion (fun r => (r+1).primeFactors)
  intro hbase hstep c oc powc size lo
  by_cases hc : ¬1+(fixedSum c).factorization 3≤allowance c
  · refine ⟨0,?_⟩
    intro a S b u a5 oa sc sub pr eq
    have ok : admissible c a S := ⟨a5,oa,sc,sub,pr,eq⟩
    exact (hc (ledger oc ok).2.2.2).elim
  have capacity := not_not.mp hc
  obtain ⟨K,base⟩ := hbase c oc powc size lo capacity
  obtain ⟨J,step⟩ := hstep c oc powc size lo capacity
  refine ⟨K+J*(budget c-1),?_⟩
  intro a S b u a5 oa sc sub pr eq _ p hp _ _ ⟨r,hr,_,div,seed⟩
  have ok : admissible c a S := ⟨a5,oa,sc,sub,pr,eq⟩
  have ex : ∃ T, admissible c a T := ⟨S,ok⟩
  have path := telescope oa (base a ex) (J:=J) (by
    intro d q qp bad hd
    have odp : Odd (d*q) := by obtain ⟨t,ht⟩ := hd; rw [ht] at oa; exact (Nat.odd_mul.mp oa).1
    apply height_le_iff.mpr
    intro z hz t ht
    by_cases old : t∈successors d
    · exact (old_height old).trans (Nat.le_add_right _ _)
    obtain ⟨markedRoot,full⟩ := new_supplier (Nat.odd_mul.mp odp).1 (Nat.odd_mul.mp odp).2 qp hz ht old
    exact step a ex d q qp bad hd z markedRoot full t ht old)
  have reached := (height_le_iff.mp (le_refl (height a))) r
    ((pr r hr).1.mem_primeFactors seed (by positivity)) p
    ((pr p hp).1.mem_primeFactors ((dvd_mul_left p 2).trans div) (by positivity))
  exact (reached.trans path).trans (Nat.add_le_add_left (Nat.mul_le_mul_left J (show exceptional a ≤ budget c-1 by
    have z : exceptional a+1 ≤ budget c := (multiplicity_bound oa).trans (ledger oc ok).2.2.1
    omega)) K)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H2_R1
