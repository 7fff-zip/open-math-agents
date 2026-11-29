import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-! Forks in the exponent-five branch use distinct successor primes. Binary-seed roots offset Mersenne leaves, and prime indices shared with the binary exponent supply distinct canonical roots. The parent split is due to gdyan2022 in PR 64059. The balance and ternary budget follow JaviSoto in PR 53035. The collision and closure lemmas are from the odd-seed obstruction reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H2_R1
open Nat Finset OMA.Erdos1052OddSeedObstructions
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime facts)
open scoped Classical

lemma balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    ((∀ p∈((n.primeFactors.erase 2).erase 3), p.Prime ∧ 5≤p) ∧
      (2^(padicValNat 2 n)+1)*244*(∏ p ∈ ((n.primeFactors.erase 2).erase 3), (p+1)) = 2^((padicValNat 2 n)+1)*243*(∏ p ∈ ((n.primeFactors.erase 2).erase 3), p)) := by
  let P := (n.primeFactors.erase 2).erase 3
  let a := padicValNat 2 n
  have hn := (sum_udiv_of_isUnitaryPerfect perfect).1.ne'
  have h2val : n.factorization 2=a := Nat.factorization_def n prime_two
  have a1 : 1≤a := by obtain ⟨k,h⟩ := odd_two; change a=2*k+1 at h; omega
  have h2 : 2∈n.primeFactors :=
    mem_primeFactors.mpr ⟨prime_two,(prime_two.dvd_iff_one_le_factorization hn).mpr (by rw [h2val]; exact a1),hn⟩
  have h3 : 3∈n.primeFactors := mem_primeFactors.mpr ⟨prime_three,
    (prime_three.dvd_iff_one_le_factorization hn).mpr (by rw [c3];decide),hn⟩
  have h3' : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have props (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣n := by
    have t := mem_erase.mp hp
    have u := mem_erase.mp t.2
    obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp u.2
    exact ⟨hp,u.1,t.1,hd⟩
  have un (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨pr,p2,p3,dp⟩ := props p hp
    have positive := pr.factorization_pos_of_dvd hn dp
    by_contra! different
    have pd := (pr.pow_dvd_iff_le_factorization hn).mpr (show 2≤n.factorization p by omega)
    exact p3 ((single p).mp ⟨pr,p2,pd⟩)
  have split (f : ℕ→ℕ) : ∏ p∈n.primeFactors,f p = (∏ p∈P,f p)*f 3*f 2 := by
    dsimp only [P]
    rw [prod_erase_mul _ f h3',prod_erase_mul _ f h2]
  constructor
  · intro p hp
    obtain ⟨pr,p2,p3,_⟩ := props p hp
    refine ⟨pr,?_⟩
    have low := pr.two_le
    by_contra! lt
    have eq : p=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ pr)
  · have plus : (∏ p∈P,(1+p^n.factorization p)) = ∏ p∈P,(p+1) := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one,add_comm]
    have simple : (∏ p∈P,p^n.factorization p) = ∏ p∈P,p := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one]
    have numer := split (fun p => 1+p^n.factorization p)
    rw [h2val,c3,plus] at numer
    have size : n=2^a*243*(∏ p∈P,p) := calc
      n = ∏ p∈n.primeFactors,p^n.factorization p := prod_primeFactors_pow_factorization hn
      _ = _ := by
        have s := split (fun p => p^n.factorization p)
        rw [c3,h2val,simple] at s
        rw [s]
        ring
    have eq := prod_eq_two_mul perfect
    rw [numer] at eq
    nth_rw 1 [size] at eq
    change (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)
    rw [pow_succ]
    linear_combination eq

lemma threes_budget {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (odd : Odd a) :
    (P.filter fun q=>q%3=2).card+a.factorization 3≤4 := by
  let Z := P.filter fun q=>q%3=2
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  change Z.card+a.factorization 3≤4
  have basic := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=a)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) odd
  rw [one_pow,padicValNat.self prime_three.one_lt] at basic
  change padicValNat 3 (2^a+1)=1+padicValNat 3 a at basic
  rw [←Nat.factorization_def a prime_three] at basic
  have d : 3^(1+a.factorization 3)∣2^a+1 :=
    (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^a+1≠0)).mpr (by omega)
  have comp : (∏ q∈Z,(3:ℕ))∣∏ q∈Z,(q+1) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_of_mod_eq_zero (by
      have r := (mem_filter.mp hq).2
      omega)
  have exposed : 3^Z.card∣∏ q∈P,(q+1) :=
    (by simpa only [Finset.prod_const] using comp :
      3^Z.card∣∏ q∈Z,(q+1)).trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
  have all := Nat.mul_dvd_mul (dvd_mul_of_dvd_left d 244) exposed
  rw [←pow_add] at all
  by_contra! many
  exact six_threes_impossible ok ((pow_dvd_pow 3 (by omega)).trans all)


lemma excess {P F Z M B : Finset ℕ} (C : ℕ → Finset ℕ)
    (sub : F ⊆ P) (zsub : Z ⊆ P) (children : ∀ p ∈ P, C p ⊆ P)
    (disj : (P : Set ℕ).PairwiseDisjoint C)
    (roots : Disjoint Z (P.biUnion C)) (fork : ∀ p ∈ F, 2 ≤ (C p).card)
    (terminal : ∀ p ∈ P, C p = ∅ → p ∈ M ∪ B) :
    F.card + Z.card ≤ M.card + B.card := by
  classical
  let L := P.filter (fun p => C p = ∅)
  have ls : L ⊆ P := filter_subset _ _
  have nonempty (p : ℕ) (hp : p ∈ P) (hn : p ∉ L) : 1 ≤ (C p).card := by
    by_contra! z
    have hz := Finset.card_eq_zero.mp (show (C p).card=0 by omega)
    exact hn (mem_filter.mpr ⟨hp,hz⟩)
  have slots := sum_le_sum (s := P) (f := fun p => (if p ∈ F then 1 else 0) +
      (if p ∈ L then 0 else 1)) (g := fun p => (C p).card) (by
    intro p hp
    by_cases hf : p∈F
    · have d := fork p hf
      split_ifs <;> omega
    · by_cases hl : p∈L
      · simp [hf,hl]
      · have d := nonempty p hp hl
        simpa only [if_neg hf, if_neg hl, zero_add] using d)
  have eqF : P.filter (fun p => p ∈ F) = F := by
    ext p
    simp [and_iff_right_of_imp (fun h => sub h)]
  have eqL : P.filter (fun p => p ∉ L) = P \ L := by ext; simp
  have hcount : (∑ p ∈ P, (if p ∈ F then 1 else 0 : ℕ)) = F.card := by
    simp only [sum_boole,Nat.cast_id,eqF]
  have flip (p : ℕ) : (if p∈L then 0 else 1 : ℕ) = (if p∉L then 1 else 0) := by
    by_cases h : p∈L <;> simp [h]
  have ncount : (∑ p ∈ P, (if p ∈ L then 0 else 1 : ℕ)) = (P \ L).card := by
    simp only [flip,sum_boole,Nat.cast_id,eqL]
  rw [sum_add_distrib,hcount,ncount,← card_biUnion disj] at slots
  have cover : Z ∪ P.biUnion C ⊆ P := by
    intro p hp
    rcases mem_union.mp hp with hz | hx
    · exact zsub hz
    · obtain ⟨q,hq,hm⟩ := mem_biUnion.mp hx
      exact children q hq hm
  have bound := card_le_card cover
  rw [card_union_of_disjoint roots] at bound
  have ends : L ⊆ M ∪ B := fun p hp => terminal p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have size := (card_le_card ends).trans (card_union_le M B)
  rw [card_sdiff_of_subset ls] at slots
  have := card_le_card ls
  omega

lemma fork_count {a : ℕ} {P N : Finset ℕ}
    (ok : (∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))
    (odd : Odd a) (erase : P = (N.erase 2).erase 3) :
    let F := (N.filter (fun p => p%12=1)).filter fun p =>
      2≤((p+1)/2).primeFactors.card ∧ ∀ r∈((p+1)/2).primeFactors, r%3=1
    let Z := P.filter (fun r => r ∣ 2^a+1)
    let M := P.filter (fun p => p+1 = 2^((p+1).factorization 2))
    F.card + Z.card ≤ M.card + 4 := by
  classical
  intro F Z M
  let C := fun p => P.filter (fun r => r ∣ p+1)
  let B := P.filter (fun p => p%3=2)
  have fs : F ⊆ P := by
    intro p hp
    obtain ⟨h12,_⟩ := mem_filter.mp hp
    obtain ⟨hn,mod⟩ := mem_filter.mp h12
    rw [erase]
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hn⟩⟩
  have only (q : ℕ) (hq : q.Prime) (qd : q ∣ 243) : q ∈ ({3} : Finset ℕ) := by
    have hd : q ∣ 3^5 := qd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd))
  have prop := facts (fun p hp => ⟨(ok.1 p hp).1,by have := (ok.1 p hp).2; omega⟩) only ok.2
  have disj : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨hrP,rd⟩ := mem_filter.mp hr
    exact duplicate ok hp hq ne (ok.1 r hrP).1 (ok.1 r hrP).2 rd (mem_filter.mp hs).2
  have roots : Disjoint Z (P.biUnion C) := by
    apply disjoint_left.mpr
    intro r hr hm
    obtain ⟨p,hp,rc⟩ := mem_biUnion.mp hm
    obtain ⟨rP,seed⟩ := mem_filter.mp hr
    have rp := ok.1 r rP
    exact prop.2.2.2.1 r rp.1 (by omega) (by simpa using (show r ≠ 3 by omega))
      seed p hp (mem_filter.mp rc).2
  have many (p : ℕ) (hp : p∈F) : 2 ≤ (C p).card := by
    obtain ⟨m,hf⟩ := mem_filter.mp hp
    have residue := (mem_filter.mp m).2
    apply hf.1.trans
    apply card_le_card
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rmod := hf.2 r hr
    have ge : 5≤r := by
      have := rp.two_le
      by_contra! hh
      have h4 : r=4 := by omega
      exact (by decide : ¬Nat.Prime 4) (h4 ▸ rp)
    have rd := (Nat.dvd_of_mem_primeFactors hr).trans (show (p+1)/2 ∣ p+1 by exact ⟨2,by omega⟩)
    exact mem_filter.mpr ⟨child ok (fs hp) rp ge rd,rd⟩
  have leaf (p : ℕ) (hp : p∈P) (hn : C p=∅) : p∈M∪B := by
    by_cases mark : p%3=2
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,mark⟩)
    apply mem_union_left
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=p+1) (by
      intro r rp r2 hd
      have r3 : r≠3 := by rintro rfl; omega
      have ge : 5≤r := by
        have := rp.two_le
        by_contra! hh
        have h4 : r=4 := by omega
        exact (by decide : ¬Nat.Prime 4) (h4 ▸ rp)
      have hrc : r∈C p := mem_filter.mpr ⟨child ok hp rp ge hd,hd⟩
      simp [hn] at hrc)
    exact mem_filter.mpr ⟨hp, by rw [hk,Nat.factorization_pow_self Nat.prime_two]⟩
  have h := excess C fs (filter_subset _ _) (fun p _ => filter_subset _ _) disj roots many leaf
  change F.card + Z.card ≤ M.card + B.card at h
  have hb := threes_budget ok odd
  change B.card + a.factorization 3 ≤ 4 at hb
  omega

lemma prime_layer {d : ℕ} (pd : d.Prime) (big : 5 ≤ d) :
    let q := ((2^d+1)/3).minFac
    q.Prime ∧ 5 ≤ q ∧ q ∣ 2^d+1 ∧ orderOf (-(2 : ZMod q)) = d := by
  let Q := (2^d+1)/3
  let q := Q.minFac
  change q.Prime ∧ 5≤q ∧ q∣2^d+1 ∧ orderOf (-(2:ZMod q))=d
  have odd := pd.odd_of_ne_two (by omega)
  have nd : ¬3∣d := fun h => (show (3:ℕ) ≠ d by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pd).mp h)
  have remainder : d%6=1 ∨ d%6=5 := by obtain ⟨k,hk⟩ := odd; omega
  have six : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
  have period := six.pow (d/6)
  rw [← pow_mul,one_pow] at period
  have congr : 2^d ≡ 2^(d%6) [MOD 9] := by
    nth_rw 1 [← Nat.div_add_mod d 6]
    rw [pow_add]
    simpa using period.mul_right (2^(d%6))
  have re : (2^d)%9=2 ∨ (2^d)%9=5 := by
    rcases remainder with h|h <;> rw [h] at congr
    · exact Or.inl congr
    · exact Or.inr congr
  have fac : 3*Q = 2^d+1 := by dsimp [Q]; omega
  have lower : 32 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) big
  have qp : q.Prime := Nat.minFac_prime (show Q≠1 by omega)
  have qd : q∣Q := Nat.minFac_dvd Q
  have dv : q∣2^d+1 := fac ▸ dvd_mul_of_dvd_right qd 3
  have q2 : q≠2 := by
    intro eq
    rw [eq] at dv
    have := dvd_pow_self 2 (show d≠0 by omega)
    omega
  have q3 : q≠3 := by
    intro eq
    rw [eq] at qd
    omega
  have ge : 5≤q := by
    have := qp.two_le
    by_contra! hh
    have e : q=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (e ▸ qp)
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  push_cast at z
  have pow1 : (-(2:ZMod q))^d=1 := by rw [odd.neg_pow]; linear_combination -z
  have not1 : -(2:ZMod q)≠1 := by
    intro eq
    have e : (3:ZMod q)=0 := by linear_combination -eq
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 q).mp e)
    omega
  rcases (Nat.dvd_prime pd).mp (orderOf_dvd_of_pow_eq_one pow1) with one|yes
  · exact False.elim (not1 (orderOf_eq_one_iff.mp one))
  · exact ⟨qp,ge,dv,yes⟩

lemma match_roots {a : ℕ} {P : Finset ℕ}
    (ok : (∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))
    (odd : Odd a) :
    let M := P.filter (fun p => p+1 = 2^((p+1).factorization 2))
    let I := M.image (fun p => (p+1).factorization 2)
    let T := I.filter (fun d => 5≤d ∧ d∣a)
    let f : ℕ → ℕ := fun d => Nat.minFac ((2^d+1)/3)
    let Z := P.filter (fun q => q∣2^a+1)
    M.card = I.card ∧ (∀ d ∈ I, d.Prime) ∧ T ⊆ I ∧ T.image f ⊆ Z ∧ (T.image f).card=T.card ∧
      ∀ d : ℕ, d ∈ T → orderOf (-(2 : ZMod (f d))) = d := by
  intro M I T f Z
  have inj : Set.InjOn (fun p : ℕ => (p+1).factorization 2) M := by
    intro p hp r hr eq
    have h := (mem_filter.mp hp).2
    change (p+1).factorization 2 = (r+1).factorization 2 at eq
    rw [eq, ← (mem_filter.mp hr).2] at h
    omega
  have ip {d : ℕ} (dm : d∈I) : d.Prime := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp dm
    have val := (mem_filter.mp hp).2
    have m : mersenne ((p+1).factorization 2) = p := by unfold mersenne; omega
    apply Nat.Prime.of_mersenne
    rw [m]
    exact (ok.1 p (mem_filter.mp hp).1).1
  have lay {d : ℕ} (dm : d ∈ T) : (f d).Prime ∧ 5≤f d ∧ f d∣2^d+1 ∧ orderOf (-(2:ZMod (f d)))=d := prime_layer (ip (mem_filter.mp dm).1) (mem_filter.mp dm).2.1
  have order {d : ℕ} (dm : d∈T) : orderOf (-(2:ZMod (f d)))=d := (lay dm).2.2.2
  have injf : Set.InjOn f T := by
    intro d hd k hk eq
    rw [← order hd, ← order hk, eq]
  refine ⟨(Finset.card_image_of_injOn inj).symm, fun _ hd => ip hd, filter_subset _ _, ?_, Finset.card_image_of_injOn injf,
    fun _ hd => order hd⟩
  intro q hq
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
  obtain ⟨qp,large,dv,_⟩ := lay hd
  have da := (mem_filter.mp hd).2.2
  have member := seed_of_dvd ok odd da qp large dv
  obtain ⟨k,hk⟩ := da
  have oddk := (Nat.odd_mul.mp (hk ▸ odd)).2
  apply mem_filter.mpr
  refine ⟨member,dv.trans ?_⟩
  rw [hk,pow_mul]
  simpa only [one_pow] using oddk.nat_add_dvd_pow_add_pow (2^d) 1

lemma second_class_labels {a : ℕ} (odd : Odd a)
    (cap : (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r) ≤ 4)
    (Y : Finset ℕ) (seed : ∀ q∈Y, q∣2^a+1) :
    let A := a.primeFactors.filter (fun r => r%3=2)
    let o := fun q : ℕ => orderOf (-(2:ZMod q))
    A.card ≤ 4 ∧ Y.filter (fun q => o q % 3 = 2) =
      A.biUnion (fun r => Y.filter (fun q => o q % 3 = 2 ∧ r ∣ o q)) := by
  classical
  intro A o
  have a0 : a≠0 := by obtain ⟨k,h⟩ := odd; omega
  have size := sum_le_sum (s:=A) (f:=fun _ => (1 : ℕ)) (g:=fun r => a.factorization r) (by
    intro r hr
    have rm := (mem_filter.mp hr).1
    exact (Nat.prime_of_mem_primeFactors rm).factorization_pos_of_dvd a0 (Nat.dvd_of_mem_primeFactors rm))
  constructor
  · simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using size.trans cap
  ext q
  constructor
  · intro h
    obtain ⟨hq,ord2⟩ := mem_filter.mp h
    have z := (ZMod.natCast_eq_zero_iff _ q).mpr (seed q hq)
    push_cast at z
    have zpow : (-(2:ZMod q))^a=1 := by rw [odd.neg_pow]; linear_combination -z
    have da : o q ∣ a := orderOf_dvd_of_pow_eq_one zpow
    obtain ⟨r,pr,rd,rm⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ ord2
    exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rd.trans da,a0⟩,rm⟩,
      mem_filter.mpr ⟨hq,ord2,rd⟩⟩
  · intro h
    obtain ⟨_,_,hq⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩

lemma residual_count {F M Z I T : Finset ℕ} (f : ℕ → ℕ)
    (bound : F.card + Z.card ≤ M.card + 4) (same : M.card=I.card)
    (prime : ∀ d∈I, d.Prime) (ts : T ⊆ I) (roots : T.image f ⊆ Z)
    (matchsize : (T.image f).card=T.card) {K L : ℕ}
    (first : ((I \ T).filter (fun d => d%3=1)).card ≤
      ((Z \ T.image f).filter (fun q : ℕ => orderOf (-(2:ZMod q))%3=1)).card + K)
    (second : ((I \ T).filter (fun d => d%3=2)).card ≤
      ((Z \ T.image f).filter (fun q : ℕ => orderOf (-(2:ZMod q))%3=2)).card + L) :
    F.card ≤ K+L+5 := by
  classical
  let X := I \ T
  let Y := Z \ T.image f
  let X1 := X.filter (fun d => d%3=1)
  let X2 := X.filter (fun d => d%3=2)
  let Y1 := Y.filter (fun q : ℕ => orderOf (-(2:ZMod q))%3=1)
  let Y2 := Y.filter (fun q : ℕ => orderOf (-(2:ZMod q))%3=2)
  have xsub : X ⊆ (X1 ∪ X2) ∪ {3} := by
    intro d hd
    by_cases h1 : d%3=1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd,h1⟩))
    by_cases h2 : d%3=2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd,h2⟩))
    have dv : 3∣d := Nat.dvd_of_mod_eq_zero (by omega)
    exact mem_union_right _ (mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime d (mem_sdiff.mp hd).1)).mp dv).symm)
  have xcount := (card_le_card xsub).trans (card_union_le _ _)
  rw [card_singleton] at xcount
  have xpair := card_union_le X1 X2
  have ydis : Disjoint Y1 Y2 := by
    apply disjoint_left.mpr
    intro q h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have ysub : Y1 ∪ Y2 ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  have ycount := card_le_card ysub
  rw [card_union_of_disjoint ydis] at ycount
  have xx : X.card + T.card = I.card := card_sdiff_add_card_eq_card ts
  have yy : Y.card + (T.image f).card = Z.card := card_sdiff_add_card_eq_card roots
  change X1.card ≤ Y1.card + K at first
  change X2.card ≤ Y2.card + L at second
  omega

/-- Compare the unpaired Mersenne indices and unused binary-seed primes in signed order class one modulo three. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-0 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    let P := (n.primeFactors.erase 2).erase 3
    let M := P.filter (fun p => p+1 = 2^((p+1).factorization 2))
    let I := M.image (fun p => (p+1).factorization 2)
    let T := I.filter (fun d => 5≤d ∧ d∣a)
    let Z := P.filter (fun q => q∣2^a+1)
    let f : ℕ → ℕ := fun d => Nat.minFac ((2^d+1)/3)
    ((I \ T).filter (fun d => d%3=1)).card ≤
      ((Z \ T.image f).filter (fun q : ℕ => orderOf (-(2:ZMod q))%3=1)).card + K

/-- In class two every unused seed prime is charged to one of at most four prime divisors of the binary exponent. The union counts a prime charged to several divisors once. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-0 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    let P := (n.primeFactors.erase 2).erase 3
    let M := P.filter (fun p => p+1 = 2^((p+1).factorization 2))
    let I := M.image (fun p => (p+1).factorization 2)
    let T := I.filter (fun d => 5≤d ∧ d∣a)
    let Z := P.filter (fun q => q∣2^a+1)
    let f : ℕ → ℕ := fun d => Nat.minFac ((2^d+1)/3)
    let A := a.primeFactors.filter (fun r => r%3=2)
    let o := fun q : ℕ => orderOf (-(2:ZMod q))
    ((I \ T).filter (fun d => d%3=2)).card ≤
      (A.biUnion (fun r => (Z \ T.image f).filter (fun q => o q%3=2 ∧ r∣o q))).card + K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  refine ⟨K+L+5,?_⟩
  intro n hn rep h5 a big d61 d31 odd skip allowed zero layers veto
  let P := (n.primeFactors.erase 2).erase 3
  let M := P.filter (fun p => p+1 = 2^((p+1).factorization 2))
  let I := M.image (fun p => (p+1).factorization 2)
  let T := I.filter (fun d => 5≤d ∧ d∣a)
  let Z := P.filter (fun q => q∣2^a+1)
  let f : ℕ → ℕ := fun d => Nat.minFac ((2^d+1)/3)
  have ok := balance hn rep h5 odd
  have count := fork_count ok odd (N:=n.primeFactors) rfl
  obtain ⟨same,prime,ts,roots,size,_⟩ := match_roots ok odd
  have labels := second_class_labels odd layers (Z \ T.image f)
    (fun q hq => (mem_filter.mp (mem_sdiff.mp hq).1).2)
  have second := hL n hn rep h5 big d61 d31 odd skip allowed zero layers veto
  have hsecond : ((I \ T).filter (fun d => d%3=2)).card ≤
      ((Z \ T.image f).filter (fun q : ℕ => orderOf (-(2:ZMod q))%3=2)).card + L := by
    rw [labels.2]
    exact second
  exact residual_count (M:=M) (I:=I) (T:=T) (Z:=Z) f count same prime ts roots size
    (hK n hn rep h5 big d61 d31 odd skip allowed zero layers veto)
    hsecond

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H2_R1
