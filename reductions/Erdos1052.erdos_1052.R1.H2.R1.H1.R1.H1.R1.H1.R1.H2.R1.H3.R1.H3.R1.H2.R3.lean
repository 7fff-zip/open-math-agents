import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-!
# Recover the unique prime support from the Fermat seed

Starting at the seed's prime divisors greater than three, repeatedly adjoin the ordinary
prime divisors of each successor. A balance forces exactly this set and no other.
Every edge from a to b satisfies 2*(b-1) ≤ a-1. For a seed 2^e+1, e rounds suffice.
The remaining bounds involve just the level, with explicit finite operations on integers.
In the prime branch, nineteen congruence certificates force an excluded support prime.

The prime-seed cancellation in descend is adapted from @ryansolves's reduction in PR #55352.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3

theorem forced {n F p : ℕ} {Q : Finset ℕ}
    (hbal : F*256*(∏ q ∈ Q, (q+1)) = 2^(n+1)*243*(∏ q ∈ Q, q))
    (hQ : ∀ q ∈ Q, q.Prime) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hdiv : p ∣ F*256*(∏ q ∈ Q, (q+1))) : p ∈ Q := by
  rw [hbal] at hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
    · rw [show 243 = 3^5 by decide] at h
      exact False.elim (h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)))
  · obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp hd]

theorem successor {n F u v : ℕ} {Q : Finset ℕ}
    (hbal : F*256*(∏ q ∈ Q, (q+1)) = 2^(n+1)*243*(∏ q ∈ Q, q))
    (hQ : ∀ q ∈ Q, q.Prime) (hu : u ∈ Q) (hv : v.Prime) (hv2 : v ≠ 2) (hv3 : v ≠ 3)
    (hd : v ∣ u+1) : v ∈ Q := by
  apply forced hbal hQ hv hv2 hv3
  exact (hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hu)).trans (dvd_mul_left ..)

/-- The seed and its descending ordinary-prime successor graph determine the full support. -/
theorem support {n F : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (bal : F*256*(∏ q ∈ Q,(q+1)) = 2^(n+1)*243*(∏ q ∈ Q,q)) (hF : 0 < F) :
    ∀ p : ℕ, p ∈ Q ↔ p ≤ F ∧ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ F ∧
      Relation.ReflTransGen (fun a b : ℕ => b.Prime ∧ 3 < b ∧ b < a ∧ b ∣ a+1) r p := by
  classical
  let R (a b : ℕ) := b.Prime ∧ 3 < b ∧ b < a ∧ b ∣ a+1
  have ascent {p : ℕ} (hp : p ∈ Q) (hn : ¬p ∣ F) : ∃ q ∈ Q, R q p := by
    obtain ⟨pr, h2, h3⟩ := hQ p hp
    have h4 : 3 < p := by have := pr.two_le; omega
    have hprod := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have hL : p ∣ F*256*(∏ q ∈ Q,(q+1)) := by
      rw [bal]
      exact hprod.trans (dvd_mul_left ..)
    rcases pr.dvd_mul.mp hL with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact False.elim (hn h)
      · rw [show 256 = 2^8 by decide] at h
        exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)))
    · obtain ⟨q, hq, hd⟩ := (pr.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp h
      have hle := Nat.le_of_dvd (Nat.succ_pos q) hd
      have hne1 : p ≠ q+1 := by
        have := pr.odd_of_ne_two h2
        have := (hQ q hq).1.odd_of_ne_two (hQ q hq).2.1
        grind [Odd]
      have hne2 : p ≠ q := by
        rintro rfl
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hd
        exact pr.not_dvd_one this
      exact ⟨q,hq,pr,h4,by omega,hd⟩
  have reach (k : ℕ) : ∀ p ∈ Q, Q.sup id - p = k →
      p ≤ F ∧ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ F ∧ Relation.ReflTransGen R r p := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp hkp
      by_cases hd : p ∣ F
      · obtain ⟨pr,h2,h3⟩ := hQ p hp
        exact ⟨Nat.le_of_dvd hF hd, p, pr, by have := pr.two_le; omega, hd, .refl⟩
      · obtain ⟨q,hq,hqp⟩ := ascent hp hd
        have hbound : q ≤ Q.sup id := Finset.le_sup (f := id) hq
        have hlt := hqp.2.2.1
        obtain ⟨hqF,r,hr,hr3,hrF,hrq⟩ := ih (Q.sup id-q) (by omega) q hq rfl
        exact ⟨hlt.le.trans hqF,r,hr,hr3,hrF,hrq.tail hqp⟩
  intro p
  constructor
  · exact fun hp => reach _ p hp rfl
  · rintro ⟨hle,r,hr,hr3,hrF,hrp⟩
    clear hle
    have hroot : r ∈ Q := forced bal (fun q hq => (hQ q hq).1) hr (by omega) (by omega)
      ((hrF.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
    induction hrp with
    | refl => exact hroot
    | tail _ hstep ih =>
      exact successor bal (fun q hq => (hQ q hq).1) ih hstep.1 (by have := hstep.2.1; omega)
        (by have := hstep.2.1; omega) hstep.2.2.2

theorem reachable_mem_iterate{n r p : ℕ} {S : Finset ℕ}
    (hr : r ∈ S) (hbound : r ≤ 2 ^ n + 1)
    (path : Relation.ReflTransGen (fun a b : ℕ => b.Prime ∧ 3 < b ∧ b < a ∧ b ∣ a+1) r p) :
    let supportStep := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    p ∈ supportStep^[n] S := by
  intro supportStep
  have retain (T : Finset ℕ) (k : ℕ) : T ⊆ supportStep^[k] T := by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  induction n generalizing r S with
  | zero =>
    rcases path.cases_head with rfl | ⟨b, ⟨_, h₃, hlt, _⟩, _⟩
    · exact hr
    · simp at hbound
      omega
  | succ n ih =>
    rcases path.cases_head with rfl | ⟨b, ⟨hb, h₃, hlt, hd⟩, rest⟩
    · exact retain _ _ hr
    · have hmem : b ∈ supportStep S := Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
        ⟨r, hr, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hb, hd, by omega⟩, h₃, hlt⟩⟩
      obtain ⟨c, hc⟩ := hd
      have htwo : 2 ≤ c := by
        by_contra! hc'
        interval_cases c
        · simp at hc
        · simp at hc
          omega
      have hhalf := Nat.mul_le_mul_left b htwo
      rw [pow_succ] at hbound
      rw [Function.iterate_succ_apply]
      exact ih hmem (by omega) rest

theorem computed {n F depth : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (bal : F*256*(∏ q ∈ Q,(q+1)) = 2^(n+1)*243*(∏ q ∈ Q,q)) (hF : 0 < F) (size : F ≤ 2^depth+1) :
    let supportStep := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    Q = supportStep^[depth] (F.primeFactors.filter (fun p => 3 < p)) := by
  intro supportStep
  classical
  let roots := F.primeFactors.filter (fun p => 3 < p)
  let C (k : ℕ) := supportStep^[k] roots
  have hrec (k : ℕ) : C (k+1) = supportStep (C k) :=
    Function.iterate_succ_apply' supportStep k roots
  have hsrc : roots ⊆ Q := by
    intro r hr
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
    exact (support hQ bal hF r).2 ⟨Nat.le_of_dvd hF hd, r, hpr, h3, hd, .refl⟩
  have sub (k : ℕ) : C k ⊆ Q := by
    induction k with
    | zero => exact hsrc
    | succ k ih =>
      rw [hrec]
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact ih h
      · obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hf,h3,_⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hf
        exact successor bal (fun q hq => (hQ q hq).1) (ih ha) hpr (by omega) (by omega) hd
  apply Finset.Subset.antisymm _ (sub depth)
  intro p hp
  obtain ⟨_,r,hr,hr3,hd,path⟩ := (support hQ bal hF p).1 hp
  have hrroot : r ∈ roots := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,hF.ne'⟩,hr3⟩
  have hrle := Nat.le_of_dvd hF hd
  exact reachable_mem_iterate hrroot (hrle.trans size) path


theorem enters {t k d r : ℕ} {Q : Finset ℕ}
    (ht : 0 < t) (hkt : k ∣ t) (hd : d ∣ 2^k-1) (hrd : r ∣ 2^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hQ : ∀ q ∈ Q, q.Prime) (hF : (2^(2^t)+1).Prime)
    (hbal : (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) = 2^(2^t+1)*243*(∏ q ∈ Q, q)) : r ∈ Q := by
  let F := 2^(2^t)+1
  have hFbig : 3 < F := by
    have h : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    dsimp [F]
    have : 4 ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hFm : F ∈ Q := forced hbal hQ hF (by omega) (by omega) ((dvd_mul_right F 256).trans (dvd_mul_right ..))
  have hdt : d ∣ 2^t-1 := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ hkt)
  obtain ⟨j, hj⟩ := hdt
  have heven : 2 ∣ 2^t := dvd_pow_self 2 ht.ne'
  have hjodd : Odd j := by
    by_contra h
    obtain ⟨v,hv⟩ := (Nat.not_odd_iff_even.mp h).two_dvd
    have : 2 ∣ 2^t-1 := by rw [hj,hv]; exact ⟨d*v, by ring⟩
    have pos : 0 < 2^t := by positivity
    omega
  have h1 := hjodd.nat_add_dvd_pow_add_pow (2^d) 1
  rw [one_pow, ← pow_mul, ← hj] at h1
  have h2t : 2^(2^t-1) * 2 = 2^(2^t) := by
    rw [← pow_succ]
    congr 1
    have : 0 < 2^t := by positivity
    omega
  have hFsucc : F+1 = (2^(2^t-1)+1)*2 := by dsimp [F]; rw [add_mul,h2t]
  have hrF : r ∣ F+1 := hFsucc ▸ (hrd.trans h1).trans (dvd_mul_right ..)
  exact successor hbal hQ hFm hr hr2 hr3 hrF

-- These divisibilities force a prime omitted from the balanced support.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem excluded_levels {t : ℕ} {Q : Finset ℕ}
    (ht : 0 < t) (hQ : ∀ q ∈ Q, q.Prime)
    (h23 : 23 ∉ Q) (h547 : 547 ∉ Q) (hF : (2^(2^t)+1).Prime)
    (bal : (2^(2^t)+1)*256*(∏ q ∈ Q, (q+1)) = 2^(2^t+1)*243*(∏ q ∈ Q, q)) :
    ∀ k ∈ ([73,106,166,194,226,236,239,283,298,303,333,377,428,431,556,719,911,1121,1486] : List ℕ), ¬ k ∣ t := by
  have root {k d p : ℕ} (multiple : k ∣ t) (period : d ∣ 2^k-1)
      (divisor : (2 : ZMod p)^d + 1 = 0)
      (prime : p.Prime) (large : 3 < p) : p ∈ Q := by
    apply enters ht multiple period _ prime (by omega) (by omega) hQ hF bal
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using divisor
  have nextPrime {p q : ℕ} (mem : p ∈ Q) (prime : q.Prime) (large : 3 < q)
      (divisor : q ∣ p+1) : q ∈ Q :=
    successor bal hQ mem prime (by omega) (by omega) divisor
  intro k hk multiple
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h3740281 := root (d := 439) (p := 3740281) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h20551 := nextPrime (q := 20551) h3740281 (by norm_num) (by decide) (by decide)
    have h367 := nextPrime (q := 367) h20551 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h367 (by norm_num) (by decide) (by decide))
  · have h643 := root (d := 107) (p := 643) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h643 (by norm_num) (by decide) (by decide))
  · have h304609 := root (d := 501) (p := 304609) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h367 := nextPrime (q := 367) h304609 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h367 (by norm_num) (by decide) (by decide))
  · have h1870147 := root (d := 2913) (p := 1870147) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h66791 := nextPrime (q := 66791) h1870147 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h66791 (by norm_num) (by decide) (by decide))
  · have h698371 := root (d := 69837) (p := 698371) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h698371 (by norm_num) (by decide) (by decide))
  · have h1115131 := root (d := 557565) (p := 1115131) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h1115131 (by norm_num) (by decide) (by decide))
  · have h1067083 := root (d := 5737) (p := 1067083) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h9199 := nextPrime (q := 9199) h1067083 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h9199 (by norm_num) (by decide) (by decide))
  · have h2367259 := root (d := 9623) (p := 2367259) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h457 := nextPrime (q := 457) h2367259 (by norm_num) (by decide) (by decide)
    have h229 := nextPrime (q := 229) h457 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h229 (by norm_num) (by decide) (by decide))
  · have h324497 := root (d := 1193) (p := 324497) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h54083 := nextPrime (q := 54083) h324497 (by norm_num) (by decide) (by decide)
    have h4507 := nextPrime (q := 4507) h54083 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h4507 (by norm_num) (by decide) (by decide))
  · have h115331 := root (d := 607) (p := 115331) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h1373 := nextPrime (q := 1373) h115331 (by norm_num) (by decide) (by decide)
    have h229 := nextPrime (q := 229) h1373 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h229 (by norm_num) (by decide) (by decide))
  · have h1018987 := root (d := 169831) (p := 1018987) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h254747 := nextPrime (q := 254747) h1018987 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h254747 (by norm_num) (by decide) (by decide))
  · have h1900441 := root (d := 5279) (p := 1900441) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    have h950221 := nextPrime (q := 950221) h1900441 (by norm_num) (by decide) (by decide)
    exact h23 (nextPrime h950221 (by norm_num) (by decide) (by decide))
  · have h899851 := root (d := 4285) (p := 899851) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h899851 (by norm_num) (by decide) (by decide))
  · have h6899 := root (d := 3449) (p := 6899) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h6899 (by norm_num) (by decide) (by decide))
  · have h317491 := root (d := 8355) (p := 317491) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h317491 (by norm_num) (by decide) (by decide))
  · have h20147 := root (d := 1439) (p := 20147) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h20147 (by norm_num) (by decide) (by decide))
  · have h10939 := root (d := 1823) (p := 10939) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h547 (nextPrime h10939 (by norm_num) (by decide) (by decide))
  · have h17939 := root (d := 8969) (p := 17939) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h17939 (by norm_num) (by decide) (by decide))
  · have h8923 := root (d := 4461) (p := 8923) multiple (by decide)
        (by reduce_mod_char) (by norm_num) (by decide)
    exact h23 (nextPrime h8923 (by norm_num) (by decide) (by decide))


theorem descend {t : ℕ} {Q : Finset ℕ} (ht : 1≤t)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^(2^t)+1)*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p))
    (fp : (2^(2^t)+1).Prime) :
    let F:=2^(2^t)+1
    let M:=2^t-1
    F∈Q ∧ Odd M ∧
      (2^M+1)*256*(∏p∈Q.erase F,(p+1))=2^(M+1)*243*(∏p∈Q.erase F,p) := by
  intro F M
  have a : 1≤2^t := Nat.one_le_two_pow
  have ae : 2∣2^t := dvd_pow_self 2 (by omega)
  have mo : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
  have fm : F∈Q := by
    have x : 2≤2^t := by simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
    have y:=Nat.pow_le_pow_right (by decide : 0<2) x
    have l : 3<F := by dsimp [F]; omega
    exact forced E (fun p h => (qp p h).1) fp (by omega) (by omega)
      ((dvd_mul_right F 256).trans (dvd_mul_right ..))
  refine ⟨fm,mo,?_⟩
  have shift:=Finset.mul_prod_erase Q (fun q : ℕ => q+1) fm
  have prod:=Finset.mul_prod_erase Q (fun q : ℕ => q) fm
  change F*256*(∏p∈Q,(p+1))=2^(2^t+1)*243*(∏p∈Q,p) at E
  rw [←shift,←prod] at E
  have cancel : 256*((F+1)*(∏p∈Q.erase F,(p+1))) = 2^(2^t+1)*243*(∏p∈Q.erase F,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<F from fp.pos)
    convert E using 1 <;> ac_rfl
  have M1 : M+1=2^t := by dsimp [M]; omega
  have fs : F+1=(2^M+1)*2 := by
    dsimp [F]
    rw [←M1,pow_succ]
    ring
  rw [fs,pow_succ] at cancel
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [M1]
  convert cancel using 1 <;> ac_rfl

def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, 33 ≤ t →
    (2^(2^t)+1).Prime →
    (∀ k ∈ ([73,106,166,194,226,236,239,283,298,303,333,377,428,431,556,719,911,1121,1486] : List ℕ), ¬ k ∣ t) →
    let e := 2^t-1
    let seed := 2^e+1
    let supportStep := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    let C := supportStep^[e] (seed.primeFactors.filter (fun p => 3 < p))
    23 ∉ C → 137 ∉ C → 547 ∉ C →
    seed*256*(∏ q ∈ C, (q+1)) = 2^(e+1)*243*(∏ q ∈ C, q) → t ≤ T

def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, 33 ≤ t →
    ¬ (2^(2^t)+1).Prime →
    let e := 2^t
    let seed := 2^e+1
    let supportStep := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    let C := supportStep^[e] (seed.primeFactors.filter (fun p => 3 < p))
    23 ∉ C → 137 ∉ C → 547 ∉ C →
    seed*256*(∏ q ∈ C, (q+1)) = 2^(e+1)*243*(∏ q ∈ C, q) → t ≤ T

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro ⟨A, primeBound⟩ ⟨B, compositeBound⟩
  refine ⟨max A B, fun t Q ht hQ h23 h137 h547 bal => ?_⟩
  by_cases prime : (2^(2^t)+1).Prime
  · obtain ⟨_, _, shifted⟩ := descend (by omega : 1 ≤ t) hQ bal prime
    let M := 2^t-1
    have eqC := computed (depth := M) (fun q h => hQ q (Finset.mem_of_mem_erase h)) shifted
      (by positivity) (le_refl _)
    have allowed := excluded_levels (by omega : 0 < t) (fun q h => (hQ q h).1) h23 h547 prime bal
    apply Nat.le_trans _ (Nat.le_max_left A B)
    apply primeBound t ht prime allowed
    all_goals rw [← eqC]
    · exact fun h => h23 (Finset.mem_of_mem_erase h)
    · exact fun h => h137 (Finset.mem_of_mem_erase h)
    · exact fun h => h547 (Finset.mem_of_mem_erase h)
    · exact shifted
  · have eqC := computed (depth := 2^t) hQ bal (by positivity) (le_refl _)
    apply Nat.le_trans _ (Nat.le_max_right A B)
    apply compositeBound t ht prime
    all_goals rw [← eqC]
    exacts [h23, h137, h547, bal]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3
