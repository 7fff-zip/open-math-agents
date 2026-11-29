import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.Present37.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,137,257,547}

def cost (p : ℕ) : ℕ :=
  if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

def parents (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)

def supplier (p : ℕ) : ℕ :=
  if h : (parents p).Nonempty then (parents p).min' h else 1

theorem parent_spec (p : ℕ) (hne : supplier p ≠ 1) :
    (supplier p).Prime ∧ 3 < supplier p ∧ supplier p ∣ p+1 := by
  by_cases h : (parents p).Nonempty
  · simp only [supplier, dif_pos h]
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem (parents p) h)
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt, Nat.dvd_of_mem_primeFactors hm⟩
  · simp [supplier,h] at hne

theorem no_supplier (p : ℕ) (h : supplier p = 1) :
    ∀ q, q.Prime → 3 < q → ¬ q ∣ p+1 := by
  intro q hq hq3 hdiv
  have hmem : q ∈ parents p := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩,hq3⟩
  have hne : (parents p).Nonempty := ⟨q,hmem⟩
  have hlt := (Finset.mem_filter.mp (Finset.min'_mem (parents p) hne)).2
  simp only [supplier, dif_pos hne] at h
  omega

structure Conditions (a : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  fixed : core ⊆ P
  closedEnds : ∀ p ∈ P, ¬257 ∣ p+1 ∧ ¬547 ∣ p+1
  balance : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)
  hasThirteen : 13 ∈ P
  noNine : ∀ p ∈ P, p ∉ core → ¬9 ∣ p+1
  missing : ¬((61∈P ∨ 73∈P) ∧ (103∈P ∨ 127∈P))

theorem budget {a P} (C : Conditions a P) : ∑ p ∈ P \ core, cost p ≤ 2 := by
  have divcost (p : ℕ) : 3^(cost p) ∣ p+1 := by
    unfold cost
    split <;> (first | assumption | skip)
    split <;> (first | assumption | skip)
    split <;> simp_all
  have hd : 3^(∑ p ∈ P, cost p) ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => divcost p)
  have h7 : ∑ p ∈ P, cost p ≤ 7 := by
    by_contra! h
    have hm : 3^8 ∣ 2^(a+1)*2187*(∏ p ∈ P, p) :=
      C.balance ▸ (((Nat.pow_dvd_pow 3 h).trans hd).mul_left ((2^a+1)*2188))
    have hd' : 2187*3 ∣ 2187*(2^(a+1)*(∏ p ∈ P, p)) := by
      convert hm using 1 <;> ring
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2187) hd'
    rcases Nat.prime_three.dvd_mul.mp h3 with h2 | hp
    · have := Nat.prime_three.dvd_of_dvd_pow h2
      norm_num at this
    · obtain ⟨p,hpP,hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hp
      exact (C.primes p hpP).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.primes p hpP).1).mp hdiv).symm
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core, cost p = 5 := by decide
  omega

def ab (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def loss (p : ℕ) : ℚ := 1/((p:ℚ)+1)
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
def upper : ℚ := 4374/2188
def lower : ℚ := upper*((2:ℚ)^64/((2:ℚ)^64+1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1

theorem divisors {a P} (C : Conditions a P) : Divisors P := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(C.primes p hp).1,(C.primes p hp).2.1⟩
  have eqn : (2^a+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^7*(∏ p ∈ P, p) := C.balance
  obtain ⟨step,_,single,_,_,sq,_,_⟩ := facts hP
    (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) eqn
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    have pr := C.primes p hp
    have := pr.1.two_le
    exact ⟨pr.1,by omega⟩
  all_goals intro q pr gt
  · exact step q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact single q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact sq q pr (by omega) (by simpa using (show q ≠ 3 by omega))

theorem mass_interval_basic {a : ℕ} {P : Finset ℕ}
    (primes : ∀p∈P, Nat.Prime p ∧ p≠2 ∧ p≠3)
    (balance : (2^a+1)*2188*(∏p∈P,(p+1))=2^(a+1)*2187*(∏p∈P,p))
    (ha : 64 ≤ a) :
    lower ≤ ∏ p ∈ P, ab p ∧ (∏ p ∈ P, ab p) < upper := by
  have pos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (primes p hp).1.pos
  have castBal : ((2:ℚ)^a+1)*2188*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(a+1)*2187*(∏ p ∈ P, (p:ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at h
    exact h
  have mass : (∏ p ∈ P, ab p) = upper*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    simp only [ab,Finset.prod_div_distrib,upper]
    rw [pow_succ] at castBal
    have hp : 0 < (2:ℚ)^a+1 := by positivity
    field_simp
    linarith
  have grow : (2:ℚ)^64 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : 0 < (2:ℚ)^a+1 := by positivity
  rw [mass]
  constructor
  · unfold lower
    apply mul_le_mul_of_nonneg_left _ (by norm_num [upper])
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  · have lt : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := by
      apply (div_lt_iff₀ hp).2; linarith
    simpa using mul_lt_mul_of_pos_left lt (by norm_num [upper] : 0 < upper)

theorem mass_interval {a P} (C : Conditions a P) (ha : 64≤a) :
    lower ≤ ∏ p∈P, ab p ∧ (∏ p∈P, ab p) < upper :=
  mass_interval_basic C.primes C.balance ha

theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 4/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2*K<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤e by omega)
        rw [pow_succ,← hj,← he] at le
        exact ⟨by omega,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4/(2*(K:ℚ)) = 2/K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

structure Prefix (P Q : Finset ℕ) (F : List ℕ) (x b : ℕ) : Prop where
  sub : Q ⊆ P
  init : core ⊆ Q
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3<s → s∣p+1 → s∈F
  remaining : ∑ p ∈ P \ Q, cost p ≤ b
  two : b ≤ 2

theorem charged_sum {T F : Finset ℕ} (g : ℕ → ℕ) (v w r : ℕ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : w 1=0)
    (hparent : ∀ p ∈ T, g p ≠ 1 → g p ∈ T ∪ F)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p ≠ 1 → g p = g q → p = q)
    (hlocal : ∀ p ∈ T, v p + w p ≤ r p + w (g p)) :
    (∑ p ∈ T, v p) ≤ (∑ p ∈ T, r p) + ∑ s ∈ F, w s := by
  classical
  let S := T.filter (fun p => g p ≠ 1)
  have hST : S⊆T := Finset.filter_subset _ _
  have hfilter : ∑ p ∈ T, w (g p) = ∑ p ∈ S, w (g p) := by
    symm
    apply Finset.sum_subset hST
    intro p hp hn
    have eq : g p=1 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [eq,hw1]
  have hsub : S.image g ⊆ T ∪ F := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hparent p (hST hp) (Finset.mem_filter.mp hp).2
  have himage : ∑ p ∈ S.image g, w p = ∑ p ∈ S, w (g p) := by
    apply Finset.sum_image
    intro p hp q hq eq
    exact hinj p (hST hp) q (hST hq) (Finset.mem_filter.mp hp).2 eq
  have hmass : ∑ p ∈ T, w (g p) ≤ (∑ p ∈ T, w p) + ∑ s ∈ F, w s := by
    rw [hfilter,←himage]
    calc
      _ ≤ ∑ p ∈ T ∪ F, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ _ := by
        rw [← Finset.union_sdiff_self_eq_union,Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p _ _ => hw p))
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib] at h
  linarith

theorem loss_sum {P Q F x b K} (D : Divisors P) (S : Prefix P Q F x b)
    (hk : 0<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∑ p ∈ P \ Q, loss p) ≤ (2*((F.length:ℚ)+b)+4)/K := by
  classical
  let T := P \ Q
  let w (p : ℕ) : ℚ := if p=1 then 0 else if p∈T then pathWeight p else 2/(K:ℚ)
  let pure (p : ℕ) : Prop := supplier p=1 ∧ cost p=0
  let r (p : ℕ) : ℚ := (p |> cost : ℚ) * (2/(K:ℚ)) + if pure p then 2*pathWeight p else 0
  have kpos : 0 < (K:ℚ) := by exact_mod_cast hk
  have ps {p : ℕ} (hp : p∈T) := D.prime p (Finset.mem_sdiff.mp hp).1
  have wk (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]
    split
    · rfl
    · split
      · rename_i h
        have gt : 3<(p:ℚ) := by exact_mod_cast (ps h).2
        unfold pathWeight
        exact one_div_nonneg.mpr (by linarith)
      · positivity
  have inside {p : ℕ} (hp : p∈T) : w p=pathWeight p := by
    have g := (ps hp).2
    simp [w,hp,show p≠1 by omega]
  have pospath {p : ℕ} (hp : p∈T) : 0 ≤ pathWeight p := inside hp ▸ wk p
  have rootpos (p : ℕ) (hp : p∈T) : 0≤r p := by
    dsimp only [r]
    split <;> have := pospath hp <;> positivity
  have ht (p : ℕ) (hp : p∈T) (hne : supplier p≠1) :
      supplier p ∈ T ∪ F.toFinset := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hne
    by_cases qin : supplier p∈Q
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (S.available p hp _ qin pr gt dv))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨D.step _ pr gt p (Finset.mem_sdiff.mp hp).1 dv,qin⟩)
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : supplier p≠1)
      (he : supplier p=supplier q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hn
    exact D.single _ pr gt p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 dv
      (he ▸ (parent_spec q (he ▸ hn)).2.2)
  have edge (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (supplier p) := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (ps hp).2
    have pk : (K:ℚ)+1 ≤ p := by exact_mod_cast (show K+1≤p from cut p hp)
    have one : loss p ≤ pathWeight p := by
      unfold loss pathWeight
      apply one_div_le_one_div_of_le (by linarith) (by linarith)
    have kk : 2*pathWeight p ≤ 2/(K:ℚ) := by
      rw [pathWeight,mul_one_div]
      apply (div_le_div_iff₀ (by linarith) kpos).2
      linarith
    rw [inside hp]
    by_cases hs : supplier p=1
    · by_cases hz : cost p=0
      · simp [w,r,pure,hs,hz]
        linarith
      · have c1 : 1 ≤ (cost p:ℚ) := by exact_mod_cast (show 1≤cost p by omega)
        have c := le_mul_of_one_le_left (by positivity : 0≤2/(K:ℚ)) c1
        simp [w,r,pure,hs,hz]
        linarith
    · have non := rootpos p hp
      have bound : 2*pathWeight p ≤ w (supplier p) := by
        by_cases hT : supplier p∈T
        · rw [inside hT]
          obtain ⟨pr,hq,dv⟩ := parent_spec p hs
          have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
            (ps hp).1 (by have := (ps hp).2; omega) dv
          have le : 2*(supplier p : ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast two
          have gq : 3 < (supplier p:ℚ) := by exact_mod_cast hq
          rw [pathWeight,pathWeight,mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).2
          linarith
        · simpa [w,hs,hT] using kk
      linarith
  have charge := charged_sum (T := T) (F := F.toFinset) supplier loss w r wk (by simp [w]) ht inj edge
  have free (p : ℕ) (hp : p∈F.toFinset) : w p ≤ 2/(K:ℚ) := by
    have ht : p∉T := fun h => (Finset.mem_sdiff.mp h).2 (S.free hp)
    by_cases h : p=1 <;> simp [w,h,ht] <;> positivity
  have fsum := Finset.sum_le_sum free
  simp only [Finset.sum_const,nsmul_eq_mul] at fsum
  have card : (F.toFinset.card:ℚ) ≤ F.length := by exact_mod_cast List.toFinset_card_le F
  have fbound := fsum.trans (mul_le_mul_of_nonneg_right card (by positivity))
  let R := T.filter pure
  have hR (p : ℕ) (hp : p∈R) : K<p ∧ ∃ j : ℕ, p+1=2^j := by
    obtain ⟨hT,hs,hz⟩ := Finset.mem_filter.mp hp
    refine ⟨cut p hT,two_pow_of_no_odd_prime ?_⟩
    intro q hq hn hd
    by_cases h3 : q=3
    · subst q
      by_cases h27 : 27 ∣ p+1 <;> by_cases h9 : 9 ∣ p+1 <;> simp [cost,h27,h9,hd] at hz
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, cost p):ℚ) * (2/(K:ℚ)) + ∑ p ∈ R, 2*pathWeight p := by
    simp only [r,Finset.sum_add_distrib,←Finset.sum_mul, Nat.cast_sum,Finset.sum_filter,R]
  have ncost : ((∑ p ∈ T, cost p):ℚ) ≤ b := by exact_mod_cast S.remaining
  have cbound := mul_le_mul_of_nonneg_right ncost (by positivity : 0≤2/(K:ℚ))
  rw [rs] at charge
  change (∑ p ∈ T, loss p) ≤ _
  refine (charge.trans (add_le_add (add_le_add cbound ms) fbound)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem loss_product (T : Finset ℕ) :
    1-(∑ p ∈ T, loss p) ≤ ∏ p ∈ T, (1-loss p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq,Finset.prod_insert hq]
    have lo (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity
    have hi : loss q ≤ 1 := by
      unfold loss
      apply (div_le_iff₀ (by positivity)).2
      simp
    have sum := Finset.sum_nonneg (s := T) (fun p _ => lo p)
    have bound := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (lo q) sum]

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2*(F.length+b)+4

theorem tail_bound {P Q F x b K} (D : Divisors P) (S : Prefix P Q F x b)
    (hk : allowance F b<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∏ p ∈ P \ Q, ab p) ≤ (K:ℚ)/((K:ℚ)-(allowance F b:ℚ)) := by
  have kpos : 0<(K:ℚ) := by exact_mod_cast (show 0<K by omega)
  have slack : 0<(K:ℚ)-(allowance F b:ℚ) := by exact_mod_cast (sub_pos.mpr (show (allowance F b:ℚ)<K by exact_mod_cast hk))
  have sum : (∑ p ∈ P \ Q, loss p) ≤ (allowance F b:ℚ)/K := by
    simpa [allowance] using loss_sum D S (by omega : 0<K) cut
  have prodPos : 0 < ∏ p ∈ P \ Q, ab p := Finset.prod_pos fun p hp => by
    have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab
    positivity
  have inv : (∏ p ∈ P \ Q, (1-loss p)) = (∏ p ∈ P \ Q, ab p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold loss ab
    field_simp
    ring
  have lo := (sub_le_sub_left sum 1).trans (loss_product (P \ Q))
  rw [inv,← one_div,le_div_iff₀ prodPos] at lo
  apply (le_div_iff₀ slack).2
  field_simp at lo
  linarith

def subsetProducts : List ℕ → List ℕ
  | [] => [1]
  | s::ss => let rest := subsetProducts ss; rest ++ rest.map (s*·)

theorem subset_complete (F : List ℕ) (U : Finset ℕ) (h : U ⊆ F.toFinset) :
    (∏ s ∈ U, s) ∈ subsetProducts F := by
  classical
  induction F generalizing U with
  | nil =>
    have : U=∅ := Finset.subset_empty.mp (by simpa using h)
    simp [this,subsetProducts]
  | cons s ss ih =>
    simp only [subsetProducts,List.mem_append,List.mem_map]
    by_cases hs : s∈U
    · right
      have sub : U.erase s ⊆ ss.toFinset := by
        intro r hr
        obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
        simpa [hne] using h hr
      exact ⟨_,ih _ sub,by
        rw [mul_comm,Finset.prod_erase_mul U (fun x => x) hs]⟩
    · left
      apply ih
      intro r hr
      have hne : r≠s := fun he => hs (he ▸ hr)
      simpa [hne] using h hr

def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | u,t+1 => if cap<u then [] else u :: doubles cap (2*u) t

theorem doubles_complete {cap u e t : ℕ} (he : e<t) (hc : 2^e*u≤cap) :
    2^e*u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤cap := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hc
    rw [doubles,if_neg (by omega : ¬cap<u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2^(e+1)*u = 2^e*(2*u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

def aboveDoubles (x K u : ℕ) : List ℕ :=
  if K+1<u then []
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    doubles (K+1) (2^j*u) ((K+1).log2+1-j)

theorem above_complete {x K u e : ℕ} (hu : 0<u) (hlo : x+1<2^e*u) (hhi : 2^e*u≤K+1) :
    2^e*u ∈ aboveDoubles x K u := by
  let j := if x+1<u then 0 else ((x+1)/u).log2+1
  have hj : j≤e := by
    dsimp only [j]
    split
    · omega
    · rename_i h
      have hd : 0<(x+1)/u := Nat.div_pos (by omega) hu
      by_contra! bad
      have bound := (Nat.le_log2 hd.ne').mp (show e≤((x+1)/u).log2 by omega)
      have := (Nat.le_div_iff_mul_le hu).mp bound
      omega
  have el : e≤(K+1).log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_mul_of_pos_right _ hu).trans hhi)
  have heq : 2^(e-j)*(2^j*u)=2^e*u := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  have block := doubles_complete (by omega : e-j<(K+1).log2+1-j)
    (heq ▸ hhi : 2^(e-j)*(2^j*u)≤K+1)
  have us : u≤K+1 := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hhi
  dsimp only [aboveDoubles]
  rw [if_neg (by omega : ¬K+1<u)]
  rw [←heq]
  exact block

def limitedProducts : List ℕ → ℕ → List ℕ
  | [],_ => [1]
  | s::ss,cap =>
    let without := limitedProducts ss cap
    if s=0 ∨ cap<s then without else without ++ (limitedProducts ss (cap/s)).map (s*·)

theorem limited_complete (F : List ℕ) (U : Finset ℕ) (sub : U ⊆ F.toFinset)
    {cap : ℕ} (positive : 0<∏q∈U,q) (limit : (∏q∈U,q)≤cap) :
    (∏ q∈U,q) ∈ limitedProducts F cap := by
  classical
  induction F generalizing U cap with
  | nil =>
    have := Finset.subset_empty.mp (by simpa using sub : U⊆∅)
    simp [this,limitedProducts]
  | cons s tail ih =>
    by_cases mem : s∈U
    · let V := U.erase s
      have sv : V⊆tail.toFinset := by
        intro r hr
        obtain ⟨neq,hin⟩ := Finset.mem_erase.mp hr
        simpa [neq] using sub hin
      have eq : s*(∏r∈V,r) = ∏q∈U,q := by
        rw [mul_comm]; exact Finset.prod_erase_mul U (fun r => r) mem
      have prodPos : 0<s*(∏r∈V,r) := eq ▸ positive
      have posS : 0<s := Nat.pos_of_mul_pos_right prodPos
      have posV : 0<∏r∈V,r := Nat.pos_of_mul_pos_left prodPos
      have fits : s*(∏r∈V,r)≤cap := eq ▸ limit
      have sc : s≤cap := (Nat.le_mul_of_pos_right s posV).trans fits
      have div : (∏r∈V,r)≤cap/s := (Nat.le_div_iff_mul_le posS).mpr (by rwa [mul_comm])
      rw [limitedProducts,if_neg (by omega : ¬(s=0 ∨ cap<s))]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih _ sv posV div,eq⟩
    · have st : U⊆tail.toFinset := by
        intro r hr
        have ne : r≠s := fun e => mem (e ▸ hr)
        simpa [ne] using sub hr
      have keep := ih _ st positive limit
      rw [limitedProducts]
      split
      · exact keep
      · exact List.mem_append_left _ keep


def shifts (F : List ℕ) (b x K : ℕ) : List (ℕ×ℕ) :=
  (limitedProducts F.reverse ((K+1)/2)).flatMap fun d =>
    (List.range (b+1)).flatMap fun v =>
      (aboveDoubles x K (2*3^v*d)).map fun y => (y-1,v)

theorem exact_three {p : ℕ} (h : cost p≤2) :
    (p+1).factorization 3 = cost p := by
  have nz : p+1 ≠ 0 := by omega
  have no27 : ¬27∣p+1 := by
    intro hd
    simp [cost,hd] at h
  have not3 : ¬3≤(p+1).factorization 3 := fun hh =>
    no27 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases h9 : 9∣p+1
  · have ge : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h9
    simp [cost,no27,h9]; omega
  · have lt : ¬2≤(p+1).factorization 3 := fun hh =>
      h9 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
    by_cases h3 : 3∣p+1
    · have ge : 1≤(p+1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by simpa using h3)
      simp [cost,no27,h9,h3]; omega
    · simp [cost,no27,h9,h3,Nat.factorization_eq_zero_of_not_dvd h3]

theorem shift_available {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (available : parents p ⊆ F.toFinset) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  have hcost : cost p≤b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
  have nz : p+1≠0 := by omega
  let U := parents p
  have sub : U⊆F.toFinset := available
  have ones (q : ℕ) (hq : q∈U) : (p+1).factorization q=1 := by
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have ge : 1≤(p+1).factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using dv)
    have lt : ¬2≤(p+1).factorization q := fun hh =>
      D.sq q pr gt p pP (by simpa [pow_two] using (pr.pow_dvd_iff_le_factorization nz).mpr hh)
    omega
  have not2 : 2∉U := by simp [U,parents]
  have not3 : 3∉U := by simp [U,parents]
  have ext : (p+1).primeFactors ⊆ insert 2 (insert 3 U) := by
    intro q hq
    have gt := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases e2 : q=2
    · simp [e2]
    by_cases e3 : q=3
    · simp [e3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,by omega⟩))
  have big := Finset.prod_subset (f := fun q => q^(p+1).factorization q) ext (by
    intro q _ hq
    have z : (p+1).factorization q=0 := Finsupp.notMem_support_iff.mp hq
    simp [z])
  have fac := (Nat.prod_primeFactors_pow_factorization nz).trans big
  rw [Finset.prod_insert (by simp [not2]),Finset.prod_insert not3] at fac
  have expo : (∏ q ∈ U, q^(p+1).factorization q) = ∏ q ∈ U, q :=
    Finset.prod_congr rfl fun q hq => by rw [ones q hq,pow_one]
  rw [expo,exact_three (hcost.trans S.two)] at fac
  have even : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨k+1,by omega⟩
  have epos : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even)
  obtain ⟨e,ee⟩ : ∃ e, (p+1).factorization 2=e+1 := ⟨(p+1).factorization 2-1,by omega⟩
  rw [ee,pow_succ] at fac
  let u := 2*3^(cost p)*(∏ q ∈ U, q)
  have eq : 2^e*u=p+1 := by dsimp [u]; rw [fac]; ring
  have nonzero : u≠0 := by intro z; rw [z,mul_zero] at eq; omega
  have low := S.cut p hp
  apply List.mem_flatMap.mpr
  have pU : 0 < ∏q∈U,q := Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
  have fU : (∏q∈U,q) ≤ (K+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have base : 2*(∏q∈U,q) ≤ u := by
      dsimp only [u]
      have := Nat.one_le_pow (cost p) 3 (by decide)
      nlinarith
    have ue : u≤2^e*u := Nat.le_mul_of_pos_left _ (by positivity)
    rw [eq] at ue
    omega
  refine ⟨_,limited_complete F.reverse U (by simpa using sub) pU fU,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_,above_complete (by omega : 0<u) (by omega : x+1<2^e*u) (by omega : 2^e*u≤K+1),by
    change (2^e*u-1,cost p) = (p,cost p)
    simp [eq]⟩

theorem shift_complete {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  let U := parents p
  have sub : U⊆F.toFinset := by
    intro q hq
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have inP := D.step q pr gt p pP dv
    have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega) prime (by omega) dv
    have inQ : q∈Q := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨inP,hn⟩)
      omega
    exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)
  exact shift_available D S hp sub lim

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq

def advance (s : State) (z : ℕ × ℕ) : State :=
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1+1)))) ++ [z.1],
    s.budget-z.2,s.num*(z.1+1),s.den*z.1⟩

structure Fits {a P} (_C : Conditions a P) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix P Q s.free s.cut s.budget
  positive : 0<s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num:ℚ)/s.den
  product : s.den = ∏ q ∈ Q, q

theorem can_advance {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) :
    Fits C (insert p Q) (advance s (p,cost p)) := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have pg := (D.prime p pP).2
  have old {r : ℕ} (hr : r ∈ P \ insert p Q) : r∈P\Q ∧ r≠p := by
    rw [Finset.sdiff_insert] at hr
    exact ⟨(Finset.mem_erase.mp hr).2,(Finset.mem_erase.mp hr).1⟩
  have costLe : cost p≤ s.budget :=
    (Finset.single_le_sum (f := cost) (fun i _ => Nat.zero_le (cost i)) hp).trans H.pref.remaining
  constructor
  · constructor
    · exact Finset.insert_subset pP H.pref.sub
    · exact H.pref.init.trans (Finset.subset_insert _ _)
    · intro q hq
      simp only [advance,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton] at hq
      rcases hq with h|eq
      · exact Finset.mem_insert_of_mem (H.pref.free (List.mem_toFinset.mpr h.1))
      · exact eq ▸ Finset.mem_insert_self _ _
    · intro q hq
      exact lt_of_le_of_ne (least q (old hq).1) (old hq).2.symm
    · intro r hr q hq pr gt dv
      simp only [advance,List.mem_append,List.mem_filter,List.mem_singleton]
      rcases Finset.mem_insert.mp hq with eq|qin
      · exact Or.inr eq
      · left
        refine ⟨H.pref.available r (old hr).1 q qin pr gt dv,?_⟩
        have no : ¬q∣p+1 := fun hd => (old hr).2
          (D.single q pr gt r (Finset.mem_sdiff.mp (old hr).1).1 p pP dv hd)
        simp [no]
    · change ∑ r ∈ P \ insert p Q, cost r ≤ s.budget-cost p
      rw [Finset.sdiff_insert]
      have eq := Finset.sum_erase_add (P \ Q) cost hp
      have := H.pref.remaining
      omega
    · exact (Nat.sub_le _ _).trans H.pref.two
  · exact Nat.mul_pos H.positive (by omega)
  · rw [Finset.prod_insert pQ,H.ratio]
    change ab p * ((s.num:ℚ)/s.den) = ((s.num*(p+1):ℕ):ℚ)/((s.den*p:ℕ):ℚ)
    push_cast
    have pp : 0 < (p:ℚ) := by exact_mod_cast (show 0<p by omega)
    have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    unfold ab
    field_simp
  · change s.den*p = ∏ q ∈ insert p Q, q
    rw [Finset.prod_insert pQ,H.product,mul_comm]

def lowNum : ℕ := 4374*2^64
def lowDen : ℕ := 2188*(2^64+1)
def above (s : State) : Bool := decide (4374*s.den ≤ 2188*s.num)
def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget*lowNum*s.den/(lowNum*s.den-lowDen*s.num)+1)
def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget<k ∧ s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget))

theorem impossible_above {a P Q s} {C : Conditions a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (high : above s = true) : False := by
  have test : 4374*s.den ≤ 2188*s.num := of_decide_eq_true high
  have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
  have qt : upper ≤ (s.num:ℚ)/s.den := by
    unfold upper
    apply (div_le_div_iff₀ (by norm_num) den).2
    exact_mod_cast (by simpa [Nat.mul_comm] using test : 4374*s.den≤ s.num*2188)
  have mass := (mass_interval C ha).2
  have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
    (fun p h => by unfold ab; positivity)
    (fun p hp _ => by
      have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p hp).1.pos
      unfold ab
      apply (le_div_iff₀ pos).2; linarith)
  rw [H.ratio] at hq
  exact (not_lt_of_ge (qt.trans hq)) mass

theorem least_below {a P Q s k} {C : Conditions a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (valid : adequate s k=true) :
    ∃ p ∈ P \ Q, (∀ r ∈ P \ Q, p≤r) ∧ p≤k := by
  have facts := of_decide_eq_true valid
  change allowance s.free s.budget<k ∧
    s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget) at facts
  obtain ⟨hk,num⟩ := facts
  have existsSmall : ∃p∈P\Q, p≤k := by
    by_contra! no
    have bd := tail_bound D H.pref hk no
    have eq := Finset.prod_sdiff (f := ab) H.pref.sub
    rw [H.ratio] at eq
    have pos : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    have ck : (allowance s.free s.budget:ℚ) < k := by exact_mod_cast hk
    have cross : (s.num:ℚ)*lowDen*k < (lowNum:ℚ)*s.den*((k:ℚ)-allowance s.free s.budget) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast num
    have marker : lower = (lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
    have rat : (k:ℚ)/((k:ℚ)-allowance s.free s.budget)*((s.num:ℚ)/s.den) < lower := by
      rw [marker,div_mul_div_comm]
      apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr ck) pos) (by norm_num [lowDen])).2
      linarith
    have h := (mul_le_mul_of_nonneg_right bd (by positivity : 0≤(s.num:ℚ)/s.den)).trans_lt rat
    rw [eq] at h
    exact (not_lt_of_ge (mass_interval C ha).1) h
  obtain ⟨p,hp,lim⟩ := existsSmall
  let q := (P\Q).min' ⟨p,hp⟩
  exact ⟨q,Finset.min'_mem _ _,fun r hr => Finset.min'_le _ r hr,(Finset.min'_le _ p hp).trans lim⟩

def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)

def smallFactors : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]

def keep (factor : ℕ → ℕ) (s : State) (q : ℕ) : Bool :=
  (decide (547<q) || decide (q∉core)) && decide (¬9∣q+1) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun hh => pQ (H.pref.init hh)
  have nine := C.noNine p pP pc
  simp [keep,pc,nine,no]

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget s.cut k).filter (fun z => keep factor s z.1)).map (advance s)

def impossible (s : State) : Prop :=
  ∀ {a P}, ∀ C : Conditions a P, 64≤a → ∀ Q, ¬ Fits C Q s

theorem branch_sound {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k=true)
    (next : ∀ t ∈ branches factor s k, impossible t) : impossible s := by
  intro a P C ha Q fit
  obtain ⟨p,hp,least,lim⟩ := least_below (divisors C) ha fit valid
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p,cost p),List.mem_filter.mpr ⟨?_,keep_prime (divisors C) fit hp factor⟩,rfl⟩
  exact shift_complete (divisors C) fit.pref hp least lim

def walk (factor : ℕ → ℕ) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    (let k := threshold s; adequate s k && (branches factor s k).all (walk factor stop d))

theorem walk_sound (factor : ℕ → ℕ) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible s) (d : ℕ) (s : State) :
    walk factor stop d s=true → impossible s := by
  induction d generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · intro a P C h64 Q fit
      exact impossible_above (divisors C) h64 fit ha
  | succ d ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · intro a P C h64 Q fit
        exact impossible_above (divisors C) h64 fit ha
    · obtain ⟨valid,cont⟩ := Bool.and_eq_true_iff.mp h
      exact branch_sound factor valid (fun t ht => ih t (List.all_eq_true.mp cont t ht))

def initial : State := ⟨3,[13,31,37],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

theorem start {a P} (C : Conditions a P) : Fits C core initial := by
  let D := divisors C
  constructor
  · constructor
    · exact C.fixed
    · exact Finset.Subset.rfl
    · decide
    · intro p hp
      exact (D.prime p (Finset.mem_sdiff.mp hp).1).2
    · intro p hp q hq pr gt dv
      obtain ⟨pP,pc⟩ := Finset.mem_sdiff.mp hp
      have fixed (s t : ℕ) (hs : s.Prime) (hg : 3<s) (ht : t∈core) (hd : s∣t+1) (h : s∣p+1) : False :=
        pc ((D.single s hs hg p pP t (C.fixed ht) h hd) ▸ ht)
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 19 37 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel
  · rfl

def reached (s : State) : Bool := decide
  ((61∣s.den ∨ 73∣s.den) ∧ (103∣s.den ∨ 127∣s.den))

theorem stop_sound (s : State) (hit : reached s=true) : impossible s := by
  intro a P C _ Q H
  obtain ⟨choice,alt⟩ := of_decide_eq_true hit
  have member (p : ℕ) (pr : p.Prime) (hd : p ∣ s.den) : p∈P := by
    rw [H.product] at hd
    obtain ⟨q,hq,dv⟩ := (pr.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp hd
    have qP := H.pref.sub hq
    have eq := (Nat.prime_dvd_prime_iff_eq pr (C.primes q qP).1).mp dv
    exact eq ▸ qP
  apply C.missing
  exact ⟨choice.imp (member 61 (by decide)) (member 73 (by decide)),
    alt.imp (member 103 (by decide)) (member 127 (by decide))⟩

end OMA.Present37.Search

namespace OMA.Present37.Search

private def factor0 (q : ℕ) : ℕ :=
  (if q < 2627 then (if q < 1751 then (if q < 961 then (if q < 731 then 19 else 17) else (if q < 1247 then 31 else (if q < 1501 then 29 else 19))) else (if q < 2047 then (if q < 1853 then 17 else 17) else (if q < 2231 then 23 else (if q < 2291 then 23 else 29)))) else (if q < 3551 then (if q < 3007 then (if q < 2921 then 37 else 23) else (if q < 3043 then 31 else (if q < 3071 then 17 else 37))) else (if q < 3901 then (if q < 3743 then 53 else 19) else (if q < 4063 then 47 else (if q < 4607 then 17 else 17)))))

private def factor1 (q : ℕ) : ℕ :=
  (if q < 15853 then (if q < 12013 then (if q < 7093 then (if q < 7087 then 29 else 19) else (if q < 7807 then 41 else (if q < 11653 then 37 else 43))) else (if q < 12223 then (if q < 12031 then 41 else 53) else (if q < 12247 then 17 else (if q < 13303 then 37 else 53)))) else (if q < 26623 then (if q < 18943 then (if q < 15871 then 83 else 59) else (if q < 24487 then 19 else (if q < 24511 then 47 else 127))) else (if q < 30487 then (if q < 28267 then 79 else 23) else (if q < 31711 then 43 else (if q < 32761 then 19 else 181)))))

private def factor2 (q : ℕ) : ℕ :=
  (if q < 104641 then (if q < 79447 then (if q < 48967 then (if q < 48127 then 17 else 17) else (if q < 60967 then 23 else (if q < 78103 then 41 else 83))) else (if q < 94921 then (if q < 90427 then 53 else 31) else (if q < 96127 then 23 else (if q < 103063 then 97 else 23)))) else (if q < 121801 then (if q < 105463 then (if q < 104647 then 269 else 227) else (if q < 113293 then 263 else (if q < 113401 then 277 else 151))) else (if q < 123103 then (if q < 123061 then 349 else 109) else (if q < 150361 then 257 else (if q < 156181 then 53 else 47)))))

private def factor3 (q : ℕ) : ℕ :=
  (if q < 303103 then (if q < 204103 then (if q < 192223 then (if q < 158911 then 59 else 367) else (if q < 195583 then 19 else (if q < 195847 then 131 else 151))) else (if q < 249343 then (if q < 222583 then 53 else 103) else (if q < 253663 then 23 else (if q < 287263 then 29 else 83)))) else (if q < 378943 then (if q < 317791 then (if q < 314767 then 47 else 53) else (if q < 318343 then 23 else (if q < 367483 then 23 else 41))) else (if q < 388873 then (if q < 384511 then 29 else 29) else (if q < 391927 then 19 else (if q < 391933 then 349 else 31)))))

private def factor4 (q : ℕ) : ℕ :=
  (if q < 629527 then (if q < 507391 then (if q < 487807 then (if q < 425983 then 17 else 23) else (if q < 492493 then 23 else (if q < 503863 then 587 else 17))) else (if q < 524191 then (if q < 507841 then 67 else 17) else (if q < 576607 then 19 else (if q < 582613 then 29 else 23)))) else (if q < 723397 then (if q < 636583 then (if q < 635647 then 17 else 17) else (if q < 664297 then 53 else (if q < 722461 then 19 else 41))) else (if q < 757123 then (if q < 734893 then 53 else 17) else (if q < 777493 then 47 else (if q < 816583 then 199 else 193)))))

private def factor5 (q : ℕ) : ℕ :=
  (if q < 1015543 then (if q < 975487 then (if q < 889033 then (if q < 836167 then 59 else 71) else (if q < 889183 then 673 else (if q < 907261 then 139 else 149))) else (if q < 984967 then (if q < 975607 then 127 else 311) else (if q < 985021 then 61 else (if q < 985087 then 23 else 31)))) else (if q < 1212193 then (if q < 1040383 then (if q < 1015801 then 211 else 17) else (if q < 1048441 then 17 else (if q < 1202911 then 17 else 211))) else (if q < 1249663 then (if q < 1249453 then 31 else 37) else (if q < 1261543 then 149 else (if q < 1446847 then 19 else 53)))))

private def factor6 (q : ℕ) : ℕ :=
  (if q < 1812703 then (if q < 1567231 then (if q < 1540093 then (if q < 1539907 then 67 else 167) else (if q < 1566841 then 271 else (if q < 1566973 then 29 else 373))) else (if q < 1620727 then (if q < 1567711 then 661 else 29) else (if q < 1703623 then 277 else (if q < 1809151 then 509 else 71)))) else (if q < 1968991 then (if q < 1948831 then (if q < 1935733 then 29 else 31) else (if q < 1950847 then 257 else (if q < 1950967 then 127 else 479))) else (if q < 1969951 then (if q < 1969927 then 17 else 23) else (if q < 1970047 then 59 else (if q < 1970167 then 139 else 19)))))

private def factor7 (q : ℕ) : ℕ :=
  (if q < 2405503 then (if q < 2330401 then (if q < 2080513 then (if q < 2031607 then 1051 else 587) else (if q < 2096767 then 71 else (if q < 2306431 then 233 else 31))) else (if q < 2346391 then (if q < 2330407 then 47 else 19) else (if q < 2348167 then 17 else (if q < 2348461 then 47 else 23)))) else (if q < 2542333 then (if q < 2515087 then (if q < 2422003 then 97 else 223) else (if q < 2518111 then 19 else (if q < 2542207 then 227 else 83))) else (if q < 2889847 then (if q < 2546023 then 17 else 89) else (if q < 2980927 then 17 else (if q < 3030787 then 487 else 173)))))

private def factor8 (q : ℕ) : ℕ :=
  (if q < 3561463 then (if q < 3241261 then (if q < 3133687 then (if q < 3133567 then 31 else 37) else (if q < 3133693 then 577 else (if q < 3133951 then 79 else 379))) else (if q < 3375103 then (if q < 3297631 then 47 else 1801) else (if q < 3556141 then 19 else (if q < 3561343 then 53 else 23)))) else (if q < 3747943 then (if q < 3625333 then (if q < 3623623 then 379 else 19) else (if q < 3629047 then 19 else (if q < 3734431 then 307 else 19))) else (if q < 3871213 then (if q < 3813367 then 599 else 389) else (if q < 3901927 then 1303 else (if q < 3939967 then 23 else 53)))))

private def factor9 (q : ℕ) : ℕ :=
  (if q < 4696063 then (if q < 4160773 then (if q < 4030471 then (if q < 4027423 then 19 else 43) else (if q < 4058623 then 857 else (if q < 4063207 then 1367 else 19))) else (if q < 4596223 then (if q < 4193767 then 113 else 41) else (if q < 4612567 then 41 else (if q < 4676443 then 43 else 31)))) else (if q < 5085181 then (if q < 4836883 then (if q < 4696927 then 17 else 29) else (if q < 5036287 then 89 else (if q < 5082127 then 23 else 43))) else (if q < 5823133 then (if q < 5314381 then 587 else 61) else (if q < 5833423 then 31 else (if q < 5879743 then 43 else 23)))))

private def factor10 (q : ℕ) : ℕ :=
  (if q < 6221983 then (if q < 6060811 then (if q < 5961847 then (if q < 5961103 then 101 else 61) else (if q < 5961853 then 37 else (if q < 6056227 then 23 else 337))) else (if q < 6159253 then (if q < 6066901 then 89 else 47) else (if q < 6159631 then 17 else (if q < 6209767 then 1607 else 103)))) else (if q < 6814903 then (if q < 6482527 then (if q < 6270973 then 17 else 23) else (if q < 6482911 then 23 else (if q < 6482941 then 73 else 23))) else (if q < 7179307 then (if q < 7122943 then 953 else 2543) else (if q < 7246597 then 71 else (if q < 7247263 then 277 else 43)))))

private def factor11 (q : ℕ) : ℕ :=
  (if q < 8387551 then (if q < 7803391 then (if q < 7734553 then (if q < 7626517 then 239 else 59) else (if q < 7795327 then 727 else (if q < 7795453 then 373 else 19))) else (if q < 7879903 then (if q < 7803871 then 17 else 29) else (if q < 7880701 then 1307 else (if q < 8053831 then 283 else 31)))) else (if q < 9357463 then (if q < 8635873 then (if q < 8388607 then 137 else 47) else (if q < 9313417 then 53 else (if q < 9321607 then 139 else 31))) else (if q < 9392671 then (if q < 9385567 then 17 else 43) else (if q < 9393781 then 23 else (if q < 9393847 then 157 else 19)))))

private def factor12 (q : ℕ) : ℕ :=
  (if q < 11759191 then (if q < 11559391 then (if q < 10164247 then (if q < 9699253 then 37 else 19) else (if q < 10170367 then 61 else (if q < 10628767 then 1667 else 277))) else (if q < 11644123 then (if q < 11574781 then 19 else 19) else (if q < 11758303 then 41 else (if q < 11758723 then 167 else 101)))) else (if q < 12318511 then (if q < 11923711 then (if q < 11906143 then 83 else 149) else (if q < 12302881 then 733 else (if q < 12304381 then 541 else 19))) else (if q < 12419551 then (if q < 12320767 then 43 else 17) else (if q < 12443713 then 907 else (if q < 12534733 then 23 else 449)))))

private def factor13 (q : ℕ) : ℕ :=
  (if q < 14226943 then (if q < 13192183 then (if q < 12965023 then (if q < 12541951 then 113 else 563) else (if q < 13047841 then 1223 else (if q < 13065343 then 1193 else 389))) else (if q < 13629823 then (if q < 13497943 then 1039 else 101) else (if q < 13631461 then 23 else (if q < 14224543 then 557 else 241)))) else (if q < 15253471 then (if q < 14493343 then (if q < 14357851 then 17 else 271) else (if q < 14516191 then 47 else (if q < 14991733 then 191 else 101))) else (if q < 15758521 then (if q < 15467461 then 17 else 2281) else (if q < 15759871 then 71 else (if q < 15760351 then 541 else 107)))))

private def factor14 (q : ℕ) : ℕ :=
  (if q < 20337661 then (if q < 18643231 then (if q < 16775167 then (if q < 16775071 then 113 else 1447) else (if q < 16777087 then 1531 else (if q < 18385981 then 71 else 131))) else (if q < 18787711 then (if q < 18703483 then 349 else 101) else (if q < 19685221 then 23 else (if q < 20328487 then 37 else 47)))) else (if q < 21257527 then (if q < 20340223 then (if q < 20338687 then 17 else 1621) else (if q < 20369023 then 29 else (if q < 20370661 then 137 else 587))) else (if q < 23551657 then (if q < 23516683 then 73 else 53) else (if q < 23815711 then 3217 else (if q < 24059887 then 41 else 151)))))

private def factor15 (q : ℕ) : ℕ :=
  (if q < 25068541 then (if q < 24638527 then (if q < 24261661 then (if q < 24246301 then 23 else 17) else (if q < 24272473 then 29 else (if q < 24608767 then 31 else 89))) else (if q < 24641503 then (if q < 24641347 then 43 else 17) else (if q < 24839071 then 29 else (if q < 24839167 then 41 else 29)))) else (if q < 25930111 then (if q < 25071583 then (if q < 25069567 then 89 else 1307) else (if q < 25075711 then 17 else (if q < 25080841 then 83 else 59))) else (if q < 26127391 then (if q < 25931767 then 73 else 619) else (if q < 26384383 then 257 else (if q < 26385157 then 659 else 29)))))

private def factor16 (q : ℕ) : ℕ :=
  (if q < 30504961 then (if q < 28717231 then (if q < 27259621 then (if q < 27259543 then 643 else 53) else (if q < 27262897 then 4007 else (if q < 28449151 then 59 else 59))) else (if q < 28946431 then (if q < 28720213 then 467 else 41) else (if q < 29980693 then 1129 else (if q < 29981617 then 29 else 59)))) else (if q < 31518967 then (if q < 31181767 then (if q < 30970657 then 31 else 2801) else (if q < 31181791 then 23 else (if q < 31518847 then 17 else 31))) else (if q < 31519231 then (if q < 31518973 then 19 else 1571) else (if q < 31520767 then 467 else (if q < 31522681 then 29 else 29)))))

private def factor17 (q : ℕ) : ℕ :=
  (if q < 36902911 then (if q < 33550207 then (if q < 32215327 then (if q < 31913983 then 101 else 139) else (if q < 32243521 then 71 else (if q < 32473087 then 181 else 37))) else (if q < 33554431 then (if q < 33550303 then 761 else 29) else (if q < 36774853 then 31 else (if q < 36774967 then 317 else 1499)))) else (if q < 38494207 then (if q < 37575127 then (if q < 37417663 then 41 else 17) else (if q < 38488063 then 137 else (if q < 38490103 then 257 else 41))) else (if q < 38797237 then (if q < 38792353 then 211 else 151) else (if q < 39370447 then 73 else (if q < 40681471 then 479 else 41)))))

private def factor18 (q : ℕ) : ℕ :=
  (if q < 49274047 then (if q < 47694847 then (if q < 47621647 then (if q < 47036767 then 997 else 89) else (if q < 47624701 then 691 else (if q < 47631391 then 17 else 79))) else (if q < 48492607 then (if q < 48119767 then 23 else 1367) else (if q < 48504067 then 37 else (if q < 48529093 then 1847 else 29)))) else (if q < 50139007 then (if q < 49678183 then (if q < 49283071 then 37 else 3659) else (if q < 49678207 then 23 else (if q < 49775617 then 311 else 3947))) else (if q < 50158621 then (if q < 50143231 then 53 else 233) else (if q < 50167807 then 41 else (if q < 51860191 then 23 else 103)))))

private def factor19 (q : ℕ) : ℕ :=
  (if q < 59967223 then (if q < 54525847 then (if q < 52762111 then (if q < 52191367 then 23 else 1429) else (if q < 53929543 then 37 else (if q < 54519217 then 19 else 29))) else (if q < 57973303 then (if q < 56981503 then 23 else 31) else (if q < 58064767 then 41 else (if q < 59963383 then 31 else 7487)))) else (if q < 63034087 then (if q < 61941727 then (if q < 61012141 then 193 else 41) else (if q < 62363647 then 17 else (if q < 62430847 then 467 else 1567))) else (if q < 63037921 then (if q < 63037861 then 43 else 109) else (if q < 63037951 then 17 else (if q < 63832063 then 41 else 47)))))

private def factor20 (q : ℕ) : ℕ :=
  (if q < 74823103 then (if q < 67108333 then (if q < 64987063 then (if q < 64487551 then 197 else 167) else (if q < 67096573 then 53 else (if q < 67100287 then 397 else 29))) else (if q < 73543927 then (if q < 73537693 then 17 else 23) else (if q < 73801087 then 19 else (if q < 74816227 then 317 else 3023)))) else (if q < 77390143 then (if q < 76975543 then (if q < 75141301 then 17 else 1013) else (if q < 76980223 then 211 else (if q < 76986367 then 31 else 163))) else (if q < 77594623 then (if q < 77594401 then 223 else 29) else (if q < 77983771 then 61 else (if q < 79917127 then 19 else 29)))))

private def factor21 (q : ℕ) : ℕ :=
  (if q < 92592223 then (if q < 81433783 then (if q < 80580607 then (if q < 80482813 then 2999 else 307) else (if q < 81313951 then 47 else (if q < 81354751 then 887 else 19))) else (if q < 85030111 then (if q < 85027087 then 293 else 67) else (if q < 92464621 then 19 else (if q < 92592067 then 19 else 2621)))) else (if q < 94214221 then (if q < 94019293 then (if q < 92598271 then 97 else 31) else (if q < 94075903 then 157 else (if q < 94206631 then 73 else 61))) else (if q < 95250823 then (if q < 95234977 then 17 else 1721) else (if q < 95262847 then 1427 else (if q < 95307061 then 1091 else 2557)))))

private def factor22 (q : ℕ) : ℕ :=
  (if q < 98417047 then (if q < 96984451 then (if q < 95389663 then (if q < 95389561 then 17 else 271) else (if q < 96239551 then 37 else (if q < 96972991 then 2837 else 23))) else (if q < 97046647 then (if q < 97042333 then 971 else 1063) else (if q < 97070431 then 31 else (if q < 98406673 then 89 else 23)))) else (if q < 100138243 then (if q < 98548063 then (if q < 98423053 then 2731 else 73) else (if q < 98565391 then 127 else (if q < 100126783 then 487 else 8807))) else (if q < 100277887 then (if q < 100274221 then 37 else 2971) else (if q < 100290601 then 1777 else (if q < 100302847 then 379 else 887)))))

private def factor23 (q : ℕ) : ℕ :=
  (if q < 115945567 then (if q < 109038463 then (if q < 103726591 then (if q < 103720447 then 23 else 41) else (if q < 104499601 then 29 else (if q < 104509567 then 19 else 359))) else (if q < 113796541 then (if q < 112283623 then 29 else 17) else (if q < 113796607 then 47 else (if q < 114868927 then 41 else 19)))) else (if q < 122019847 then (if q < 119926693 then (if q < 116012461 then 29 else 19) else (if q < 120477451 then 31 else (if q < 122013901 then 5039 else 37))) else (if q < 122027701 then (if q < 122027671 then 59 else 19) else (if q < 124727047 then 179 else (if q < 124727167 then 43 else 31)))))

private def factor24 (q : ℕ) : ℕ :=
  (if q < 129989623 then (if q < 127663153 then (if q < 126083071 then (if q < 126076927 then 4723 else 41) else (if q < 126090301 then 3673 else (if q < 126090751 then 23 else 17))) else (if q < 128991223 then (if q < 128989183 then 349 else 17) else (if q < 129868567 then 17 else (if q < 129892351 then 47 else 227)))) else (if q < 134216701 then (if q < 134193151 then (if q < 129990583 then 2239 else 37) else (if q < 134200831 then 1381 else (if q < 134216671 then 41 else 229))) else (if q < 147086353 then (if q < 134217463 then 31 else 19) else (if q < 147602101 then 19 else (if q < 147605503 then 43 else 173)))))

private def factor25 (q : ℕ) : ℕ :=
  (if q < 154782601 then (if q < 150187957 then (if q < 149143711 then (if q < 147611647 then 283 else 43) else (if q < 149145727 then 19 else (if q < 149718787 then 131 else 107))) else (if q < 153972703 then (if q < 150282751 then 11261 else 6827) else (if q < 154764703 then 3701 else (if q < 154779523 then 1697 else 593)))) else (if q < 161281663 then (if q < 155188063 then (if q < 155170153 then 101 else 61) else (if q < 155188951 then 157 else (if q < 160965631 then 67 else 29))) else (if q < 162696091 then (if q < 162627967 then 67 else 17) else (if q < 162706021 then 31 else (if q < 162709471 then 1291 else 7237)))))

private def factor26 (q : ℕ) : ℕ :=
  (if q < 188416621 then (if q < 184938253 then (if q < 173113081 then (if q < 162965293 then 17 else 11959) else (if q < 184927741 then 283 else (if q < 184936753 then 19 else 71))) else (if q < 188128123 then (if q < 185196511 then 53 else 31) else (if q < 188139583 then 491 else (if q < 188151043 then 347 else 29)))) else (if q < 190525567 then (if q < 190486591 then (if q < 188428447 then 23 else 31) else (if q < 190498303 then 61 else (if q < 190498807 then 29 else 19))) else (if q < 193823743 then (if q < 192476047 then 10987 else 2153) else (if q < 194016271 then 2749 else (if q < 194068813 then 37 else 1297)))))

private def factor27 (q : ℕ) : ℕ :=
  (if q < 200667127 then (if q < 200252803 then (if q < 198712573 then (if q < 196868641 then 17 else 5351) else (if q < 198713341 then 31 else (if q < 200241343 then 1699 else 461))) else (if q < 200556541 then (if q < 200536201 then 1487 else 677) else (if q < 200572927 then 331 else (if q < 200634487 then 11813 else 2027)))) else (if q < 215744383 then (if q < 208948177 then (if q < 200671231 then 12823 else 67) else (if q < 211048447 then 41 else (if q < 211074943 then 19 else 433))) else (if q < 218063863 then (if q < 217932823 then 101 else 313) else (if q < 218076871 then 2503 else (if q < 218076973 then 1307 else 3229)))))

private def factor28 (q : ℕ) : ℕ :=
  (if q < 240876211 then (if q < 232026037 then (if q < 230176663 then (if q < 227892397 then 14639 else 59) else (if q < 231571453 then 23 else (if q < 231912151 then 709 else 23))) else (if q < 239003647 then (if q < 232026103 then 97 else 31) else (if q < 239853343 then 1847 else (if q < 239867743 then 127 else 47)))) else (if q < 249454111 then (if q < 244037713 then (if q < 241630813 then 4813 else 29) else (if q < 247479391 then 139 else (if q < 247505473 then 101 else 1453))) else (if q < 249454207 then (if q < 249454201 then 37 else 29) else (if q < 249454441 then 3499 else (if q < 249454591 then 2113 else 19)))))

private def factor29 (q : ℕ) : ℕ :=
  (if q < 259752991 then (if q < 252165631 then (if q < 252150781 then (if q < 252030901 then 983 else 71) else (if q < 252151807 then 647 else (if q < 252157951 then 643 else 449))) else (if q < 255281503 then (if q < 252182527 then 43 else 13331) else (if q < 257982463 then 17 else (if q < 259704373 then 17 else 41)))) else (if q < 298291711 then (if q < 266336263 then (if q < 259948543 then 2153 else 67) else (if q < 268401151 then 17 else (if q < 298287487 then 17 else 31))) else (if q < 299341183 then (if q < 299267203 then 107 else 53) else (if q < 299432983 then 71 else (if q < 299439103 then 67 else 4007)))))

private def factor30 (q : ℕ) : ℕ :=
  (if q < 340108333 then (if q < 322849783 then (if q < 310340311 then (if q < 310321663 then 1951 else 29) else (if q < 319913983 then 23 else (if q < 322556743 then 103 else 107))) else (if q < 325412047 then (if q < 325255927 then 191 else 19) else (if q < 325443583 then 17627 else (if q < 325451647 then 23 else 347)))) else (if q < 369876511 then (if q < 346056091 then (if q < 340120447 then 2243 else 137) else (if q < 369858487 then 23 else (if q < 369862993 then 79 else 797))) else (if q < 372963847 then (if q < 370157191 then 47 else 107) else (if q < 381523591 then 47 else (if q < 384958141 then 19 else 7331)))))

private def factor31 (q : ℕ) : ℕ :=
  (if q < 401111551 then (if q < 393740287 then (if q < 387937807 then (if q < 387891967 then 7243 else 1951) else (if q < 387940831 then 17 else (if q < 393690721 then 251 else 409))) else (if q < 401039641 then (if q < 394264063 then 19 else 367) else (if q < 401096671 then 3463 else (if q < 401096701 then 1009 else 23)))) else (if q < 414908287 then (if q < 401145343 then (if q < 401113087 then 2269 else 47) else (if q < 401339401 then 97 else (if q < 414906367 then 7019 else 3823))) else (if q < 422149927 then (if q < 417998407 then 67 else 8069) else (if q < 422149933 then 223 else (if q < 422162527 then 17 else 41)))))

private def factor32 (q : ℕ) : ℕ :=
  (if q < 459523201 then (if q < 441439717 then (if q < 436153951 then (if q < 435945463 then 31 else 79) else (if q < 440500243 then 277 else (if q < 440769631 then 17 else 23))) else (if q < 455186167 then (if q < 445107163 then 659 else 1439) else (if q < 455784943 then 457 else (if q < 459475711 then 17 else 17)))) else (if q < 478007107 then (if q < 463782271 then (if q < 463058107 then 113 else 383) else (if q < 464049847 then 683 else (if q < 464049853 then 47 else 101))) else (if q < 488079391 then (if q < 479691103 then 37 else 41) else (if q < 488097151 then 19 else (if q < 488110807 then 307 else 23)))))

private def factor33 (q : ℕ) : ℕ :=
  (if q < 515901943 then (if q < 504061951 then (if q < 498908191 then (if q < 498900991 then 151 else 59) else (if q < 498908407 then 2371 else (if q < 498908887 then 37 else 773))) else (if q < 504328183 then (if q < 504239941 then 17 else 17) else (if q < 504332287 then 29 else (if q < 504363007 then 79 else 389)))) else (if q < 536870911 then (if q < 519504001 then (if q < 519474271 then 67 else 43) else (if q < 519569143 then 1949 else (if q < 536803327 then 211 else 5197))) else (if q < 590408407 then (if q < 588349921 then 233 else 2131) else (if q < 598584067 then 47 else (if q < 598865983 then 53 else 3187)))))

private def factor34 (q : ℕ) : ℕ :=
  (if q < 744453823 then (if q < 692113711 then (if q < 615841663 then (if q < 601202047 then 17 else 19) else (if q < 650903551 then 1289 else (if q < 680216671 then 73 else 97))) else (if q < 739710967 then (if q < 739233433 then 101 else 293) else (if q < 739751521 then 17183 else (if q < 740786047 then 2357 else 23)))) else (if q < 787379941 then (if q < 776341471 then (if q < 761995231 then 9949 else 4643) else (if q < 776703313 then 23 else (if q < 787349503 then 163 else 53))) else (if q < 787479073 then (if q < 787384447 then 101 else 571) else (if q < 787480423 then 19 else (if q < 788384767 then 103 else 2521)))))

private def factor35 (q : ℕ) : ℕ :=
  (if q < 872415223 then (if q < 802226167 then (if q < 801112063 then (if q < 794850943 then 1171 else 31) else (if q < 802144807 then 17 else (if q < 802225663 then 89 else 71))) else (if q < 862971463 then (if q < 829763581 then 191 else 71) else (if q < 872307487 then 3257 else (if q < 872412733 then 229 else 157)))) else (if q < 927536053 then (if q < 911704063 then (if q < 882281341 then 547 else 6067) else (if q < 911736823 then 131 else (if q < 919045663 then 83 else 223))) else (if q < 927649783 then (if q < 927648607 then 19 else 29) else (if q < 976103287 then 127 else (if q < 976156801 then 17021 else 26953)))))

private def factor36 (q : ℕ) : ℕ :=
  (if q < 1021313023 then (if q < 998893561 then (if q < 997817341 then (if q < 997816447 then 613 else 199) else (if q < 997818103 then 103 else (if q < 998834167 then 1129 else 17))) else (if q < 1008492301 then (if q < 1008123607 then 1039 else 29) else (if q < 1008607231 then 47 else (if q < 1008662527 then 5009 else 18353)))) else (if q < 1073545183 then (if q < 1039007743 then (if q < 1038880903 then 19 else 43) else (if q < 1039130887 then 3343 else (if q < 1039793023 then 5879 else 79))) else (if q < 1073610751 then (if q < 1073604607 then 1483 else 43) else (if q < 1073733613 then 19 else (if q < 1073733631 then 29 else 8941)))))

private def factor37 (q : ℕ) : ℕ :=
  (if q < 1479433951 then (if q < 1301806591 then (if q < 1241511541 then (if q < 1193174677 then 31 else 1307) else (if q < 1241513983 then 67 else (if q < 1278674041 then 29 else 3709))) else (if q < 1303722367 then (if q < 1302940543 then 31 else 3083) else (if q < 1360433407 then 17 else (if q < 1360481791 then 61 else 211)))) else (if q < 1539808351 then (if q < 1493343661 then (if q < 1480628767 then 439 else 3163) else (if q < 1507320733 then 29 else (if q < 1524205567 then 29 else 17))) else (if q < 1552740421 then (if q < 1539832831 then 163 else 3793) else (if q < 1552746367 then 61 else (if q < 1554802177 then 19 else 137)))))

private def factor38 (q : ℕ) : ℕ :=
  (if q < 1604386813 then (if q < 1576769527 then (if q < 1574768863 then (if q < 1574762887 then 997 else 17) else (if q < 1574960887 then 61 else (if q < 1576769023 then 7607 else 17))) else (if q < 1602028543 then (if q < 1589702143 then 29 else 41) else (if q < 1604386687 then 61 else (if q < 1604386807 then 1693 else 29)))) else (if q < 1605361663 then (if q < 1604571181 then (if q < 1604448253 then 103 else 17) else (if q < 1605337021 then 619 else (if q < 1605337087 then 29 else 53))) else (if q < 1659527167 then (if q < 1605369343 then 17 else 461) else (if q < 1688650111 then 79 else (if q < 1744825471 then 67 else 23)))))

private def factor39 (q : ℕ) : ℕ :=
  (if q < 1995603943 then (if q < 1852571647 then (if q < 1820744671 then (if q < 1765758871 then 229 else 197) else (if q < 1820745727 then 29 else (if q < 1838092807 then 313 else 67))) else (if q < 1856199391 then (if q < 1855145983 then 61 else 23) else (if q < 1952222431 then 131 else (if q < 1979835133 then 19 else 29)))) else (if q < 2016968221 then (if q < 1995633631 then (if q < 1995632767 then 83 else 29) else (if q < 1995634687 then 19 else (if q < 1995635533 then 43 else 367))) else (if q < 2017230847 then (if q < 2017206271 then 31 else 89) else (if q < 2017255423 then 23 else (if q < 2017329151 then 149 else 857)))))

private def factor40 (q : ℕ) : ℕ :=
  (if q < 2353399687 then (if q < 2079834103 then (if q < 2078016007 then (if q < 2077999633 then 431 else 251) else (if q < 2078277631 then 809 else (if q < 2079586303 then 23 else 281))) else (if q < 2147213311 then (if q < 2147090431 then 4021 else 7247) else (if q < 2147466751 then 71 else (if q < 2147479423 then 31 else 17)))) else (if q < 2463348373 then (if q < 2404521661 then (if q < 2386333693 then 101 else 197) else (if q < 2404808173 then 67 else (if q < 2404808191 then 181 else 619))) else (if q < 2580506623 then (if q < 2483008357 then 2081 else 15601) else (if q < 2607444703 then 29 else (if q < 2768454847 then 23 else 73)))))

private def factor41 (q : ℕ) : ℕ :=
  (if q < 3149921791 then (if q < 3048409633 then (if q < 3047980927 then (if q < 2958988063 then 29 else 163) else (if q < 3048026623 then 1051 else (if q < 3048409087 then 109 else 31))) else (if q < 3105490753 then (if q < 3105101023 then 6857 else 1697) else (if q < 3148821343 then 379 else (if q < 3149537791 then 103 else 37)))) else (if q < 3208896511 then (if q < 3179405287 then (if q < 3149922301 then 1123 else 43) else (if q < 3179405311 then 47 else (if q < 3203861503 then 41 else 83))) else (if q < 3451905607 then (if q < 3208904701 then 44699 else 89) else (if q < 3489231583 then 17 else (if q < 3529125367 then 23 else 79)))))

private def factor42 (q : ℕ) : ℕ :=
  (if q < 3991269367 then (if q < 3904413151 then (if q < 3705143263 then (if q < 3676182583 then 809 else 19309) else (if q < 3710594431 then 1613 else (if q < 3837901663 then 83 else 71))) else (if q < 3959670271 then (if q < 3904777087 then 19 else 109) else (if q < 3991207903 then 23 else (if q < 3991265791 then 491 else 659)))) else (if q < 4127719423 then (if q < 4033788487 then (if q < 3991273471 then 17 else 79) else (if q < 4033920061 then 4211 else (if q < 4033969207 then 149 else 46141))) else (if q < 4155507793 then (if q < 4155269983 then 283 else 2617) else (if q < 4156047871 then 1171 else (if q < 4156523551 then 9371 else 83)))))

private def factor43 (q : ℕ) : ℕ :=
  (if q < 4966046167 then (if q < 4706015953 then (if q < 4294443007 then (if q < 4294436863 then 37 else 21407) else (if q < 4294959103 then 33601 else (if q < 4294967293 then 59 else 9241))) else (if q < 4789458943 then (if q < 4772667391 then 47 else 4211) else (if q < 4809616087 then 17 else (if q < 4966016863 then 97 else 17)))) else (if q < 5442244663 then (if q < 5161011601 then (if q < 5110639063 then 677 else 1153) else (if q < 5204099071 then 173 else (if q < 5441927167 then 23 else 23))) else (if q < 6153111793 then (if q < 5973374647 then 17 else 39191) else (if q < 6159330271 then 1553 else (if q < 6159331327 then 29 else 19)))))

private def factor44 (q : ℕ) : ℕ :=
  (if q < 6417784831 then (if q < 6358802431 then (if q < 6298795903 then (if q < 6297991093 then 4451 else 31) else (if q < 6299843551 then 607 else (if q < 6358802413 then 89 else 347))) else (if q < 6417513481 then (if q < 6417001501 then 1447 else 37) else (if q < 6417547231 then 17 else (if q < 6417743743 then 2879 else 163)))) else (if q < 6974236183 then (if q < 6418325503 then (if q < 6418284727 then 19 else 29) else (if q < 6686341693 then 17 else (if q < 6903824383 then 199 else 113))) else (if q < 7052314111 then (if q < 6975125503 then 45757 else 43) else (if q < 7063035487 then 359 else (if q < 7281649357 then 37 else 19)))))

private def factor45 (q : ℕ) : ℕ :=
  (if q < 8169979903 then (if q < 7808221831 then (if q < 7352371231 then (if q < 7282982911 then 17 else 769) else (if q < 7420516351 then 853 else (if q < 7732645813 then 827 else 47))) else (if q < 7982542207 then (if q < 7982531071 then 227 else 37) else (if q < 7991148511 then 67 else (if q < 8068923391 then 53 else 433)))) else (if q < 8318337541 then (if q < 8312064031 then (if q < 8254431103 then 89 else 71) else (if q < 8313106303 then 17 else (if q < 8313110527 then 57329 else 19))) else (if q < 8319401983 then (if q < 8319378181 then 17 else 101) else (if q < 8588869633 then 353 else (if q < 8589866743 then 1447 else 17)))))

private def factor46 (q : ℕ) : ℕ :=
  (if q < 9932092927 then (if q < 9577357303 then (if q < 9412812817 then (if q < 8589868927 then 43 else 761) else (if q < 9413598751 then 63067 else (if q < 9446534527 then 17 else 83))) else (if q < 9619232767 then (if q < 9616310023 then 17 else 347) else (if q < 9930292951 then 24917 else (if q < 9932033431 then 71 else 1759)))) else (if q < 12717615103 then (if q < 10883467261 then (if q < 10414115233 then 19 else 6737) else (if q < 12193642561 then 41 else (if q < 12421402897 then 271 else 13523))) else (if q < 12817767811 then (if q < 12717621151 then 809 else 14557) else (if q < 12833478781 then 31 else (if q < 12835094527 then 619 else 22147)))))

private def factor47 (q : ℕ) : ℕ :=
  (if q < 13958643583 then (if q < 12842954623 then (if q < 12835586047 then (if q < 12835567543 then 1471 else 41) else (if q < 12835618813 then 37 else (if q < 12836667391 then 131 else 21227))) else (if q < 13372683391 then (if q < 12842958847 then 17 else 547) else (if q < 13807622431 then 23 else (if q < 13950255103 then 97 else 10939)))) else (if q < 14841032407 then (if q < 14565957631 then (if q < 14116501471 then 421 else 97) else (if q < 14587265023 then 19 else (if q < 14820573181 then 83 else 23))) else (if q < 14842396663 then (if q < 14842377727 then 313 else 109) else (if q < 15965063167 then 11933 else (if q < 15965093887 then 61 else 34123)))))

private def factor48 (q : ℕ) : ℕ :=
  (if q < 17179738111 then (if q < 17176690693 then (if q < 16624076341 then (if q < 16137723661 then 68389 else 31) else (if q < 16624092193 then 1223 else (if q < 16626094207 then 37 else 9851))) else (if q < 17177673727 then (if q < 17176722943 then 263 else 23) else (if q < 17179733503 then 73 else (if q < 17179737823 then 17 else 59)))) else (if q < 20458784767 then (if q < 18828759583 then (if q < 17179820023 then 61 else 29) else (if q < 18828782113 then 23 else (if q < 19235078143 then 317 else 2017))) else (if q < 20816379391 then (if q < 20644046407 then 157 else 17) else (if q < 21767145181 then 4133 else (if q < 23690060287 then 27799 else 2593)))))

private def factor49 (q : ℕ) : ℕ :=
  (if q < 25685393407 then (if q < 25435242463 then (if q < 25435209661 then (if q < 25199378431 then 65539 else 59) else (if q < 25435209727 then 491 else (if q < 25435242367 then 269 else 29))) else (if q < 25670188927 then (if q < 25668601093 then 59167 else 251) else (if q < 25670189023 then 461 else (if q < 25671172063 then 17 else 5059)))) else (if q < 27900297343 then (if q < 26554130431 then (if q < 25685909503 then 104891 else 107) else (if q < 26745365137 then 43 else (if q < 27615243217 then 439 else 146647))) else (if q < 28744607743 then (if q < 28209256447 then 89 else 61) else (if q < 29126597431 then 17 else (if q < 29409484927 then 1223 else 439)))))

private def factor50 (q : ℕ) : ℕ :=
  (if q < 31930168573 then (if q < 31236819463 then (if q < 29699332567 then (if q < 29699190271 then 19 else 1301) else (if q < 30924330343 then 23 else (if q < 31232887327 then 53 else 106751))) else (if q < 31930124287 then (if q < 31238217727 then 1889 else 83) else (if q < 31930125823 then 821 else (if q < 31930126873 then 2063 else 241)))) else (if q < 32679826117 then (if q < 32259964327 then (if q < 31964594047 then 37 else 31) else (if q < 32273064223 then 29 else (if q < 32675805703 then 37 else 1031))) else (if q < 33244189183 then (if q < 33244141621 then 173 else 1453) else (if q < 33248184391 then 21179 else (if q < 33248256127 then 59 else 2689)))))

private def factor51 (q : ℕ) : ℕ :=
  (if q < 39728133727 then (if q < 37654395007 then (if q < 34359670783 then (if q < 34355412991 then 150889 else 131) else (if q < 34359738367 then 33773 else (if q < 37651251271 then 31 else 107))) else (if q < 38476930783 then (if q < 37786138111 then 23 else 31) else (if q < 39721171807 then 67 else (if q < 39721172983 then 3637 else 23)))) else (if q < 43533869047 then (if q < 39728144383 then (if q < 39728143717 then 47 else 43) else (if q < 39728369341 then 107 else (if q < 41632792573 then 229 else 29))) else (if q < 48768425983 then (if q < 48165650431 then 919 else 47) else (if q < 50392604671 then 113 else (if q < 50398372351 then 17 else 881)))))

private def factor52 (q : ℕ) : ℕ :=
  (if q < 55800910657 then (if q < 51346665463 then (if q < 50870484607 then (if q < 50870418943 then 19 else 139) else (if q < 51342475231 then 41 else (if q < 51346522663 then 263 else 29))) else (if q < 51370784701 then (if q < 51346669567 then 19 else 19) else (if q < 51370784767 then 29 else (if q < 54036743713 then 613 else 4211)))) else (if q < 63929187961 then (if q < 59364129631 then (if q < 58263829501 then 29 else 29) else (if q < 62473654783 then 491 else (if q < 63860252671 then 3499 else 3229))) else (if q < 64550862847 then (if q < 63929187967 then 349 else 37) else (if q < 64551387007 then 104047 else (if q < 66484319743 then 191 else 59)))))

private def factor53 (q : ℕ) : ℕ :=
  (if q < 97524945613 then (if q < 76940161237 then (if q < 68710694911 then (if q < 66554691583 then 31 else 80909) else (if q < 68719345663 then 17 else (if q < 68719476703 then 20897 else 17))) else (if q < 76953857401 then (if q < 76944683743 then 179 else 19) else (if q < 79442343583 then 23 else (if q < 79456267381 then 163 else 29)))) else (if q < 100797513727 then (if q < 100767857503 then (if q < 97594323361 then 43 else 43) else (if q < 100780544287 then 29 else (if q < 100797225343 then 17 else 1607))) else (if q < 101740969471 then (if q < 101740838623 then 79559 else 593) else (if q < 102672024031 then 71 else (if q < 102680215711 then 30307 else 67)))))

private def factor54 (q : ℕ) : ℕ :=
  (if q < 118796761087 then (if q < 110461190143 then (if q < 102693208063 then (if q < 102684950527 then 41 else 29) else (if q < 102741569407 then 43 else (if q < 110460972871 then 73 else 193))) else (if q < 111601721533 then (if q < 111587778943 then 23 else 19) else (if q < 111602038783 then 17 else (if q < 116527659007 then 179 else 557)))) else (if q < 129101725663 then (if q < 124931549311 then (if q < 122293185121 then 23 else 3673) else (if q < 127858375927 then 29 else (if q < 129039857311 then 181 else 258499))) else (if q < 132992737567 then (if q < 129102774271 then 227 else 179) else (if q < 132992991223 then 107 else (if q < 132993024511 then 19 else 19)))))

private def factor55 (q : ℕ) : ℕ :=
  (if q < 158913789877 then (if q < 150605005087 then (if q < 137421651967 then (if q < 137413787647 then 43 else 19) else (if q < 137437904893 then 28627 else (if q < 137438953471 then 31 else 223))) else (if q < 153889367551 then (if q < 150617580031 then 41 else 371099) else (if q < 158912574871 then 71 else (if q < 158913477367 then 6607 else 113)))) else (if q < 201561473023 then (if q < 183249974503 then (if q < 168621932341 then 198571 else 43) else (if q < 186727666711 then 116041 else (if q < 198742446367 then 29 else 23))) else (if q < 201594993661 then (if q < 201570130303 then 37 else 307) else (if q < 203481938431 then 191 else (if q < 205361344543 then 35771 else 569)))))

private def factor56 (q : ℕ) : ℕ :=
  (if q < 265985459281 then (if q < 233055322111 then (if q < 205483138807 then (if q < 205386678271 then 73351 else 23) else (if q < 223203642631 then 229 else (if q < 223204081663 then 47 else 331))) else (if q < 258079714687 then (if q < 255716751847 then 61 else 19) else (if q < 258205548031 then 53 else (if q < 258216034303 then 1567 else 2557)))) else (if q < 274844352511 then (if q < 266019405823 then (if q < 265985475103 then 19 else 521) else (if q < 266187014143 then 10859 else (if q < 274827567103 then 23 else 677))) else (if q < 274877120383 then (if q < 274875736063 then 23 else 79) else (if q < 301210394623 then 1511 else (if q < 301260153343 then 719 else 75011)))))

private def factor57 (q : ℕ) : ℕ :=
  (if q < 410698129453 then (if q < 397672080913 then (if q < 317827579903 then (if q < 317826954751 then 953 else 47) else (if q < 327340556287 then 1439 else (if q < 390377293447 then 41 else 3389))) else (if q < 403186870663 then (if q < 403122177151 then 6863 else 79) else (if q < 403190054653 then 127 else (if q < 410697617503 then 113 else 53)))) else (if q < 499726197247 then (if q < 410738753527 then (if q < 410738753023 then 23 else 17) else (if q < 432293949727 then 19 else (if q < 446326410247 then 79 else 31))) else (if q < 522814387231 then (if q < 511433504767 then 661 else 101) else (if q < 531874542097 then 443 else (if q < 531907026943 then 211 else 2617)))))

private def factor58 (q : ℕ) : ℕ :=
  (if q < 806373944113 then (if q < 667505844223 then (if q < 549751611391 then (if q < 549655150591 then 196073 else 18719) else (if q < 549754732543 then 18583 else (if q < 615557470207 then 17 else 2437))) else (if q < 771747230791 then (if q < 757470181921 then 53 else 213721) else (if q < 794969785471 then 31 else (if q < 806098264063 then 103 else 311)))) else (if q < 821546713087 then (if q < 813926703103 then (if q < 806377802623 then 823 else 27737) else (if q < 821544097537 then 17 else (if q < 821544362623 then 53 else 127))) else (if q < 821932556287 then (if q < 821932555231 then 29 else 221623) else (if q < 864587899423 then 967 else (if q < 932220034441 then 10009 else 19)))))

private def factor59 (q : ℕ) : ℕ :=
  (if q < 2045734019071 then (if q < 1099375247623 then (if q < 949912174591 then (if q < 948516675583 then 101 else 41) else (if q < 1022867007391 then 59 else (if q < 1064553095383 then 374531 else 29))) else (if q < 1271300278111 then (if q < 1271077535743 then 61 else 31) else (if q < 1643091329023 then 2579 else (if q < 1785632620543 then 17 else 151)))) else (if q < 2199006478303 then (if q < 2127887859583 then (if q < 2064637716991 then 1185697 else 751943) else (if q < 2198734899223 then 199 else (if q < 2199005886463 then 31 else 17))) else (if q < 2409680081407 then (if q < 2199023255551 then 26627 else 13367) else (if q < 3225520437247 then 22037 else (if q < 3286176390151 then 17209 else 239)))))

private def factor60 (q : ℕ) : ℕ :=
  (if q < 6449954834431 then (if q < 4397490767377 then (if q < 4256298315781 then (if q < 4131288768511 then 2113 else 17) else (if q < 4258992226303 then 3169 else (if q < 4397241073663 then 29 else 401))) else (if q < 4398012891133 then (if q < 4398012882943 then 37 else 2297) else (if q < 4398012956671 then 4421 else (if q < 6246036695167 then 311 else 723353)))) else (if q < 8511569670661 then (if q < 6571820048383 then (if q < 6451040878591 then 53 else 16061) else (if q < 6571820056441 then 29 else (if q < 6571820056447 then 599 else 827))) else (if q < 8796093022207 then (if q < 8517968205841 then 3187 else 3301) else (if q < 12119522910751 then 431 else (if q < 12486285860863 then 67 else 2732593)))))

private def factor61 (q : ℕ) : ℕ :=
  (if q < 34071872823367 then (if q < 16525155074047 then (if q < 12902081748991 then (if q < 12897572225023 then 1358491 else 17) else (if q < 13144705560607 then 227 else (if q < 16517101735933 then 19 else 307))) else (if q < 25799819337727 then (if q < 17592152489983 then 11743 else 67) else (if q < 25804089688063 then 17 else (if q < 26289461264383 then 149 else 1231)))) else (if q < 70355725082623 then (if q < 38554881302527 then (if q < 35177929637887 then 23 else 559201) else (if q < 50916519812167 then 462863 else (if q < 51599329531207 then 131 else 19))) else (if q < 105138590081023 then (if q < 77109762605047 then 524047 else 31) else (if q < 105157644484861 then 23 else (if q < 132136813887487 then 43 else 19)))))

private def factor62 (q : ℕ) : ℕ :=
  (if q < 528450475656967 then (if q < 281472753467383 then (if q < 140737488355327 then 19 else (if q < 210315288969727 then 2351 else 757)) else (if q < 420630577939447 then (if q < 412797896753023 then 17 else 349) else (if q < 420631380230143 then 41 else 17))) else (if q < 814664316994687 then (if q < 562846874206207 then 179 else (if q < 562949953421311 then 5416303 else 127)) else (if q < 1090302009933823 then (if q < 1090299930347773 then 1433 else 29) else (if q < 1125691601321983 then 407377 else 151))))

private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else (if q < 384958207 then (if q < 24224911 then (if q < 2031583 then (if q < 158887 then (if q < 6583 then factor0 q else (if q < 36703 then factor1 q else factor2 q)) else (if q < 824407 then (if q < 418591 then factor3 q else factor4 q) else (if q < 1488271 then factor5 q else factor6 q))) else (if q < 7625773 then (if q < 3940087 then (if q < 3080191 then factor7 q else factor8 q) else (if q < 5888401 then factor9 q else factor10 q)) else (if q < 12534751 then (if q < 9623293 then factor11 q else factor12 q) else (if q < 16646143 then factor13 q else factor14 q)))) else (if q < 100333567 then (if q < 51863551 then (if q < 31522807 then (if q < 26968063 then factor15 q else factor16 q) else (if q < 42515071 then factor17 q else factor18 q)) else (if q < 80070301 then (if q < 64430623 then factor19 q else factor20 q) else (if q < 95380897 then factor21 q else factor22 q))) else (if q < 196801333 then (if q < 147607423 then (if q < 124861951 then factor23 q else factor24 q) else (if q < 162725887 then factor25 q else factor26 q)) else (if q < 249708541 then (if q < 218077183 then factor27 q else factor28 q) else (if q < 300565207 then factor29 q else factor30 q))))) else (if q < 12835520881 then (if q < 1744830463 then (if q < 788529151 then (if q < 498848281 then (if q < 435945343 then factor31 q else factor32 q) else (if q < 600751831 then factor33 q else factor34 q)) else (if q < 1188395881 then (if q < 997680181 then factor35 q else factor36 q) else (if q < 1574672767 then factor37 q else factor38 q))) else (if q < 4294418431 then (if q < 2958843871 then (if q < 2017459711 then factor39 q else factor40 q) else (if q < 3641489407 then factor41 q else factor42 q)) else (if q < 7282978687 then (if q < 6219208711 then factor43 q else factor44 q) else (if q < 8589867007 then factor45 q else factor46 q)))) else (if q < 133009768447 then (if q < 33277512727 then (if q < 24876834847 then (if q < 15981346687 then factor47 q else factor48 q) else (if q < 29682335743 then factor49 q else factor50 q)) else (if q < 66504358993 then (if q < 50398756831 then factor51 q else factor52 q) else (if q < 102684656743 then factor53 q else factor54 q))) else (if q < 932221288447 then (if q < 307760644951 then (if q < 205369376767 then factor55 q else factor56 q) else (if q < 531970950271 then factor57 q else factor58 q)) else (if q < 12729129953041 then (if q < 3287730225151 then factor59 q else factor60 q) else (if q < 140710607133463 then factor61 q else factor62 q))))))


private def proofsFor : List State → Prop
  | [] => True
  | s::ss => impossible s ∧ proofsFor ss

private theorem fromFront (front : List State) (proved : proofsFor front) (t : State) (mem : t∈front) : impossible t := by
  induction front with
  | nil => simp at mem
  | cons s rest ih =>
    rcases List.mem_cons.mp mem with eq|h
    · subst t; exact @proved.1
    · exact @ih proved.2 h

private theorem replay (front : List State) (proved : proofsFor front) (s : State)
    (done : walk witness (fun t => reached t || front.contains t) 32 s=true) : impossible s := by
  intro a P C ha Q fit
  exact walk_sound witness (fun t => reached t || front.contains t)
    (fun t ht => by
      rcases Bool.or_eq_true_iff.mp ht with hit|mem
      · exact @stop_sound t hit
      · exact @fromFront front proved t (List.contains_iff_mem.mp mem)) 32 s done C ha Q fit

private def state0 : State := ⟨524287,[47,191,991,8191,15391,524287],0,2442116696865154002023465068728774819840,1221620022180561632522987700834768335795⟩
private def state1 : State := ⟨15391,[47,191,991,8191,15391],0,4657967942934329990431718957383680,2330059723358697874490475065822285⟩
private def state2 : State := ⟨2029567,[13,37,47,191,16381,131071,2029567],0,1318808978843826969992451363429906228581498880,659706298786524592587270675886699017741220295⟩
private def state3 : State := ⟨131071,[13,37,47,191,991,16381,131071],0,649797877599482732282166137537597276160,325047805165596697515908898738843811385⟩
private def state4 : State := ⟨524287,[13,37,47,191,991,16381,524287],0,2599191510397930929128664550150389104640,1300198660472989416045680042061876428345⟩
private def state5 : State := ⟨16381,[13,37,47,191,991,16381],0,4957564373775350435502366161633280,2479936867541994014815702167060935⟩
private def state6 : State := ⟨991,[13,37,47,191,991],0,36941242360250508635013120,18482609538591400554837485⟩
private def state7 : State := ⟨16381,[37,47,191,1663,7933,16381],0,261802549575647843644715545929308040069120,130966093824338221796790954102390904110005⟩
private def state8 : State := ⟨191,[13,31,37,47,191],0,37239155605091238543360,18650463711999395110835⟩
private def state9 : State := ⟨524287,[991,6007,12241,123127,131071,524287],0,15283774911511361898149052769432370020642834465757983200010662051840,7645394511681062434222360206311230450882481142055987618258393554515⟩
private def state10 : State := ⟨15391,[991,6007,12241,15391],0,1806316978118327432746985150524827922984052698644480,903588927217678415274417056229784066674632786801285⟩
private def state11 : State := ⟨15391,[3061,6007,7927,8191,15391],0,1565315366567602386405542525199663246811600540139520,783028207205297834672230142321448487109710553441045⟩
private def state12 : State := ⟨6007,[13,37,991,3061,6007],0,1565861004940049679216232931944625602560,783546517516931811919933064583117978035⟩
private def state13 : State := ⟨12241,[13,37,751,7927,8191,12241],0,1268593758787886965344001884521391421969217020231680,634588524515917738527297929587985010783022294718885⟩
private def state14 : State := ⟨783487,[751,7927,8191,123127,131071,524287,783487],0,10573877340584834469633900989580209038165572946492505462721019009271070720,5289357843298519065242122558661143854216853785938240419704471233078704355⟩
private def state15 : State := ⟨2096893,[751,6121,7927,123127,131071,524287,2096893],0,29670529146959345145892576165145005742773802169555558739777338801893003262689280,14842050534641767204200516437944421445402097310081447774806497339486211511760215⟩
private def state16 : State := ⟨4194271,[751,6121,7927,123127,524287,1048447,4194271],0,59347906773673569805509075431249778733095407194310314430106327917049393331568640,29687533955229217501002342170389040585393770729766670993648899778188096313756605⟩
private def state17 : State := ⟨1048447,[751,6121,7927,123127,131071,524287,1048447],0,14149751559668416784965084627618280057443915700820145767872548064848773120,7078115351923902270740813402469473380569298152114317599804328279738742755⟩
private def state18 : State := ⟨1048573,[751,6121,7927,8191,123127,131071,1048573],0,14151452043332383162424820924185281857521018173597339618561139145242050560,7078965983891319232862993486430523537273405972125406766941604026975605545⟩
private def state19 : State := ⟨131071,[751,6121,7927,8191,123127,131071],0,25741390409414767609494777967086672057840147127330881279098880,12876625513224780196271452695652740060004999852848788612957795⟩
private def state20 : State := ⟨492511,[751,6121,7927,131071,262111,492511],0,26988509291970094270639580970036087145698386575355807815308662538240,13500502994317189517825081762715761144174909053395922749369848927285⟩
private def state21 : State := ⟨15391,[751,6121,7927,8191,15391],0,1595016756678905094802718265524690145968811336007680,797888406243320800071370184975792606891716047546635⟩
private def state22 : State := ⟨1048573,[751,7927,24481,123127,131071,1048573],0,517738342594992407092135599503222366976980658973170807993949736854957766737920,258987588217112280519631252336603884928633459880319020724672173554525153681895⟩
private def state23 : State := ⟨24481,[751,7927,15391,24481],0,58354529944032298506837663436820902364315736304527605760,29191155102254222631747581544844476743357146496743675685⟩
private def state24 : State := ⟨131071,[751,7927,12241,61561,131071],0,592034700131156186780210384968574388774458386007583268379704688640,296153677768079888518281713414245804121501409387411800432191019735⟩
private def state25 : State := ⟨61561,[751,7927,12241,61561],0,4516866303490876669160540656803698644824664199886957308805120,2259490488117736864129225484006727682870363462454790155199785⟩
private def state26 : State := ⟨7927,[13,37,751,6121,7927],0,12649700749124896509901893485060869450629120,6329048015433240182084178933820418310793835⟩
private def state27 : State := ⟨6152191,[12241,15391,16381,524287,2029567,6152191],0,264134001209491402177893060624895517940445187981388491229070755211688017920,132127402348711046315474306545399179176970354633809865058685667334496715095⟩
private def state28 : State := ⟨16381,[751,991,12241,15391,16381],0,40347897162699422853980529152542312355723762104679792640,20183226996074929894775821460335918111145486090182760105⟩
private def state29 : State := ⟨524221,[751,991,24481,123127,131071,524221],0,133711812543408071149215638694256201314591664875992223392875945858635776655360,66886569296994228566131057370688132343516452688551019670701526213610071496335⟩
private def state30 : State := ⟨67108351,[991,24481,262111,1048573,3940063,6152191,67108351],0,228104191819301697788901923134998515477544360674960717540963148769563692797588577396244382945821390274560,114104247160957458578203273905201107533929334326437857388720443657010575381328081311937237121630761745455⟩
private def state31 : State := ⟨6152191,[991,24481,123127,262111,1048573,4194271,6152191],0,3618345282895495126933565088266943688566105155191652939218803754989190733919369352189526346301440,1809999955211309391784897072135877577741178082400145842218604611379678186683362830822398282059985⟩
private def state32 : State := ⟨1048573,[751,991,24481,123127,131071,262111,1048573],0,140224382273623468620705810864940815296008116036741034055204840674836862481266114560,70144280757767460503780903403709570708817384379820390791974115471700292378207902385⟩
private def state33 : State := ⟨3940063,[751,24481,131071,262111,524287,2029567,3940063],0,1069378217711993818031498804268545610280698053033282747438352482786013583207341128291450880,534933941317884031200266490519803703040844193396204837604941565194451915283398817091020645⟩
private def state34 : State := ⟨524287,[751,991,24481,123127,131071,262111,524287],0,133728646975438518045179272864805741221895751789326298435022078246110300733440,66894990389574650981649254180404769824148995234304517465139876262024954274245⟩
private def state35 : State := ⟨1048447,[751,991,24481,123127,131071,524287,1048447],0,534914587901754072180717091459222964887583007157305193740088312984441202933760,267580727207093079259387113084467419176682938169023308532543494348925749907365⟩
private def state36 : State := ⟨24481,[751,991,8191,15391,24481],0,60297718125821466872857484721800811322966008048270704640,30163334356321980267017085963645907531832772417664620605⟩
private def state37 : State := ⟨97927,[751,991,8191,61561,97927],0,457057061320981513772487091473279458437698354132115715706102743040,228634116200322557861276094436398258782320406725741596973872888935⟩
private def state38 : State := ⟨246241,[751,991,8191,12241,246241],0,141501593135922133785193394800889104341731644127819156274743962050232320,70783345547174603900993417643990935678628714154380705557412930478430705⟩
private def state39 : State := ⟨524287,[751,991,12241,123121,262111,524287],0,78968887811297387261801232703498089368829935005343651718557651067400366325760,39502543133844592198407127471240373476663298926514126497228198454397372660785⟩
private def state40 : State := ⟨783421,[751,991,8191,123121,524287,783421],0,92455288200868037616447457166194014547056663175245914829713652857270133748106526720,46248833680445076890239205759859724109292676678147346802260835356947667651775141485⟩
private def state41 : State := ⟨2029567,[751,123121,391711,1048447,1048573,2029567],0,263321051587515166616568583953875326122442814289215393785470951661197206584915501817697518223360,131720727621874469025363860892845433988015316592214262319748696782076556838257571053980265014445⟩
private def state42 : State := ⟨524287,[751,991,8191,123121,391711,524287],0,118014669234292677020108520269017227684513152777488907421177415055066278133760,59034457437884709358364411676301406407656517604388121842867162556208817036785⟩
private def state43 : State := ⟨123121,[751,991,8191,12241,123121],0,574644427579056918743323213752686805426091585220308299456404520960,287455564049750463574276491908296894825105137464438113707355519505⟩
private def state44 : State := ⟨49217527,[12241,61561,131071,262111,1048573,2029567,49217527],0,54172971175950835059437476758388398948656738147190710477260772126959385460516632744551292571203477176320,27098870929395991633594139983740139640619051944727505239770850544288455542040361224715166994533216939045⟩
private def state45 : State := ⟨64946143,[12241,61561,131071,262111,1048573,6152191,64946143],0,71485215326156816951279530425561929198250450983189181669556561883983497307508405229591040466630328975360,35758951206936808837677045808213906886049222995838467286976993920905165895118944352324048501986589565405⟩
private def state46 : State := ⟨196870111,[12241,61561,262111,1048573,2029567,67108351,196870111],0,14541835274246250295450684449174990517451545243014008039352415566751116516752129168304296895693232039889794498560,7274242278982759029097861333280222078396366609277476129305763983740082135902505412910512564487651329153916134435⟩
private def state47 : State := ⟨1048573,[751,991,12241,61561,131071,262111,1048573],0,88151431883922963557183758766312867323470832034288983115212405048855352177841930240,44095899427928440907521464541540996874620864629674114236623649841970755986315439555⟩
private def state48 : State := ⟨2029567,[751,61561,131071,262111,524287,1566847,2029567],0,267338040554816422984622095025381130296768107485908665434063428595160152563655146880368640,133730207302995430516746154264488336185594645456798181607820372789691542471561893286097215⟩
private def state49 : State := ⟨262111,[751,991,12241,61561,131071,262111],0,160346826341550225105588832019253442457135879463750693861693383528939520,80210356271571353111930242849886822211160363417118259015953680948842305⟩
private def state50 : State := ⟨524287,[751,991,8191,131071,391711,492487,524287],0,61873674903508839049518655874802504268258031843404104294034264584390588830192762880,30951010022411814692661207312543191972232427859617742471438566564458234760799199545⟩
private def state51 : State := ⟨492487,[751,991,8191,131071,391711,492487],0,118014669234292677020108520269017227684513152777488907421177415055066278133760,59034479249746445539678091031330534558805440263858807240001309520278463438535⟩
private def state52 : State := ⟨2096893,[751,991,61561,131071,524287,783421,2096893],0,216386117177323705192906863187289261379104144058543027240271323522247299965041070292700118384640,108242550006377388959633753457168142512049381059843954865414347369352991211977197109912721162185⟩
private def state53 : State := ⟨16777183,[991,61561,1048447,4194271,6152191,6267367,16777183],0,279990729614525109275426213468029587764814224163315254402334718390688751600833024607675073579229589137314131770081280,140059383689300603985745792815906606919079855335124997795607313687552010783004286757217203021657964044508809406987445⟩
private def state54 : State := ⟨1048447,[751,991,61561,131071,524287,783421,1048447],0,103193636482017548427773107838207015413799717133313857181274458090035690867082966660546560,51620445109205566979160955498047893961231870705774665119018637273982502307927584817114045⟩
private def state55 : State := ⟨200555743,[751,8191,61561,131071,1048573,2029567,200555743],0,263286756197270249696204377469381019806912208754036493053007004473639484204256807542634013272370414945493319680,131703572801245331808470281106863021172153829130150978838313915741286299474558349845877994537806977587761413185⟩
private def state56 : State := ⟨1048573,[751,991,8191,61561,131071,783421,1048573],0,103206038049092629129059103339736527687123848386708205347330228697370861039613461691105280,51626648738081189591881841036747278894031635706493754980313482266906819698592824810825655⟩
private def state57 : State := ⟨1574961151,[131071,391711,1048573,2096893,64946143,504307711,1574961151],0,30321811890172332538143098945625762628277598128416945064519802486008016012573932642959564115269127804980053169144987730879447040,15167838240868032934212219662059493242582958714503218681793841608288120909130761052801977061494076066517180637779227283489224105⟩
private def state58 : State := ⟨64946143,[751,61561,131071,391711,1048573,2096893,64946143],0,38175935976574810710077751205208347854074049051844048215034499903985443136524650803220121892143735847738408960,19096695975808599581094469560618319488026711875430931719066351856228504750573929792218885954819708313602299305⟩
private def state59 : State := ⟨504307711,[751,391711,1048573,2029567,2096893,67108351,504307711],0,19893376674131400587302836466652261566394913733357645749418929573523662425784029423498811586364283145387642412240732160,9951236452890125265487786447135653793836684688021150660445704774557732522506357556147761831153136967368455603488655735⟩
private def state60 : State := ⟨2029567,[751,61561,131071,391711,1048447,1048573,2029567],0,280323718536726075914677128669143993319803321538929192948857625575741461814282131984935666319360,140226017414792834119471630437424516355805716011550552517537880913276828334299251107579107672195⟩
private def state61 : State := ⟨524287,[751,991,8191,61561,131071,391711,524287],0,125634888369886858257497961117433326838944363808669661583702069054252263669760,62846349289243806826700415061805066879394639573466390933036946283776495137535⟩
private def state62 : State := ⟨1048573,[751,991,12241,131071,492487,1048447,1048573],0,173654089542597809905401259949215565609606012507611650865778907750802698733444066160148480,86866877444957356591984781653749688559580162578733816821828157325571589939028609070659445⟩
private def state63 : State := ⟨524287,[751,991,8191,12241,131071,492487,524287],0,157957057489964154913606567771226064731889837031809350476968447697263777546240,79014911560849235004023903624210685868490871738648499713918083904864133917095⟩
private def state64 : State := ⟨524287,[751,991,8191,12241,61561,131071,524287],0,320732804636791464794282434843541496913406696268354458335976607952404480,160440603631870963099582128308383136749783997828670603922373755865361185⟩
private def state65 : State := ⟨131071,[751,991,8191,12241,61561,131071],0,611749276422102861012043828665812486483395950829228321716263976960,306016749665490395717578593992189653281092222062859853329137964255⟩
private def state66 : State := ⟨492487,[751,991,262111,391711,492487],0,236000526293479325554616428106328152334923641211037998214566456717785127976960,118054996075640611476608587088776905217348252115268028965095125845302990976935⟩
private def state67 : State := ⟨262111,[751,991,12241,61561,262111],0,1223349199993516732067785888818767108590209041318898726361796444160,611961122380781050819252487963674819076381224047411395472329355455⟩
private def state68 : State := ⟨391711,[751,991,8191,61561,391711],0,1828228245283926055089948365893117833750793416528462862824410972160,914543469022277303117611284199209598434359357878286547042518643455⟩
private def state69 : State := ⟨1048573,[751,991,97927,131071,246247,524221,1048573],0,18101371865682699097559662172589930771732449568551107844875860551921189705790420398997095055360,9054831068681607778005650528577598679633838691038376730429036494015521563803770875939963006495⟩
private def state70 : State := ⟨246247,[751,991,8191,97927,131071,246247],0,239629532565854755892749712214342740705383994691218684356121194942955520,119870669349093406953988775220664756730440266440132845096675543259101895⟩
private def state71 : State := ⟨131071,[751,991,8191,12241,30781,131071],0,9937124791626374403236474264413314812439426120483875145646080,4970951571051321383953779080784744453161778107289677772114455⟩
private def state72 : State := ⟨30781,[751,991,8191,12241,30781],0,75814245541583056665317339053446310519709977115508080640,37925640080958575000982513910664788192367328450150512105⟩
private def state73 : State := ⟨8191,[13,37,751,991,6121,8191],0,13070931954696159461291159362969051783495680,6539829985418654009265990872577651871289555⟩
private def state74 : State := ⟨1531,[13,37,751,991,1531],0,85117350877039283960175510159360,42613168091268659389915351646705⟩
private def state75 : State := ⟨262111,[1663,2293,6007,6121,131071,262111],0,10381697532452640818140875997330113379597211265832450711879680,5193242467216463341195719663545322603038326914033862604583065⟩
private def state76 : State := ⟨8191,[1663,2293,6007,6121,8191],0,302184052539318296215146674422059106867451390853120,151163430636788980696769703223278433170282396991865⟩
private def state77 : State := ⟨524287,[1663,6121,7933,16381,131071,444517,524287],0,2075286707591951389126971543563450186346672276186730746708048364491358863360,1038118251971743628082321096622719977362280403717798523243337520681369745295⟩
private def state78 : State := ⟨452953,[1663,6007,7933,16381,131071,452953],0,4033415234478364024233319647252828710306770258198758864208277966684160,2017634536569026932822757360629567814827243546559107141455977536108565⟩
private def state79 : State := ⟨54493183,[37,6007,16381,524287,783487,8123383,33554167,54493183],0,231393288937014337893764388140961275749729505731631379250597825189701863309890005563759031082887951144965898240,115749546591550140616877061205934925673824284523996249350510374507124621651687298571479950006240938968788002355⟩
private def state80 : State := ⟨4194271,[37,1663,6007,16381,524287,783487,1015423,4194271],0,15578481287844842980009978465479329159067608592409491167929910813915933605761719237345280,7792803597476143092306638828566353269543202770837868806963400129733375229196547971313085⟩
private def state81 : State := ⟨1015423,[37,1663,6007,16381,131071,524287,783487,1015423],0,3714227710516829375874997726775785919241195752781291048346390223122375851104010240,1857963779039585923824816953546004363939097585930396201619637865491613495932081635⟩
private def state82 : State := ⟨33548287,[1663,6121,131071,1048573,1778071,8123383,33548287],0,2408751235520988534125291465511434412120680328485227023587852926432622353511827334907857579268353556480,1204926337282900755734938773161319164871125515835792421300207216630078474124718752431299050594673999015⟩
private def state83 : State := ⟨1778071,[1663,6121,16381,131071,1015423,1048573,1778071],0,8838622889049961296493536253741842505796822948748633585964672831436887125853151365693440,4421332919624004290718290154139768082552098936742191701081771823504619097210752087271215⟩
private def state84 : State := ⟨3405823,[37,6007,6121,16381,131071,1015423,1048573,3405823],0,16930019685634606125437441013560787758011463384271765279631278081796296583333905149460480,8468884171842735844309388729495485472864602851647713486105686081851609034464661594574295⟩
private def state85 : State := ⟨1015423,[37,1663,6007,6121,16381,131071,524287,1015423],0,4740631267507389233625783326325082093460519820062708105735365727518961172480,2371403455372694025331392803640653085423367057692592476479683600993524456605⟩
private def state86 : State := ⟨524287,[37,1663,6007,6121,7933,16381,131071,524287],0,4668622435068886724782734430469520213684647812207223884540217414123520,2335384815365314775548114237751806966577837076462314204503624204881635⟩
private def state87 : State := ⟨131071,[37,1663,6007,6121,7933,16381,131071],0,8904690618646405648770779477061310222024245857634017724113879040,4454401530774775601050787522390993800299906494844072434570424605⟩
private def state88 : State := ⟨12534271,[37,1663,6007,16381,126943,131071,12534271],0,535225998920198876887002117933353813429976354076544943697620129572018774888939520,267735400496491572765263180473276734263921971825784308465117614492893151423609905⟩
private def state89 : State := ⟨131071,[37,1663,6007,16381,24481,126943,131071],0,42701004008864565639472489342289190264099610577825736005858188618534748160,21360269017359810775214863351309121548745991835168100998065034216420975055⟩
private def state90 : State := ⟨24481,[37,1663,3967,6007,16381,24481],0,2566350567684298931904604150829381912945175133505469520407429120,1283782193329728082111987622630759912097589999976850801565053935⟩
private def state91 : State := ⟨6121,[37,1663,3967,6007,6121],0,63805754336849302410292794430333426281134161920,31927723919812954930434343454235616606555463285⟩
private def state92 : State := ⟨3061,[31,37,751,1663,3061],0,437184679872442030621773723535933440,218889912429890926650634583635224965⟩
private def state93 : State := ⟨3967,[13,37,751,3061,3967],0,1042517313541977149944229648431841280,522150500667093990392704385616919685⟩
private def state94 : State := ⟨3061,[13,31,37,751,3061],0,262731177807957951094815939624960,131623519200174940860273351554555⟩
private def state95 : State := ⟨1531,[13,31,37,751,1531],0,85803781126047665282434990080,43000169617829121483264734255⟩
private def state96 : State := ⟨383,[13,31,37,47,383],0,74478311210182477086720,37398573830867897002355⟩
private def state97 : State := ⟨47,[13,31,37,47],1,193953935443183534080,97646406869106780685⟩
private def state98 : State := ⟨1270531,[37,15583,131071,195967,524287,1270531],0,6126930615001079300334852755021854741730202691454322144706560,3064867962408754157732285343672590965470342502706103683623055⟩
private def state99 : State := ⟨131071,[37,191,1531,1663,15583,131071],0,46935589448268764807933348670854642396037120,23478722886581329042615118069402825145277445⟩
private def state100 : State := ⟨15391,[191,487,6121,8191,15391],0,32639507615552341681169694201606378585493340160,16327286384132397323912609686161525442149064655⟩
private def state101 : State := ⟨1048447,[13,37,191,15583,524287,783487,1048447],0,14232350997322565908492158752217090567805495998009902280568995840,7119436296469925037173564571167998848193740800273661635596300145⟩
private def state102 : State := ⟨1048447,[13,37,191,6121,15583,524287,1048447],0,18165372025254459428213525608837774883349197432519582023680,9086859509436563768350418795931520048442081106991770936335⟩
private def state103 : State := ⟨15583,[13,37,191,6121,8191,15583],0,33046653240694366733325657123040137985728184320,16530966391003518127381599424303492363394768015⟩
private def state104 : State := ⟨33554167,[37,191,6121,3241471,33548287,33554167],0,69685287269049042430161537250713368729781298785061669757792914022747766018539520,34858575447442338978453698409385765710141922987410912572729466331501711230837995⟩
private def state105 : State := ⟨131071,[13,37,191,487,6121,16381,131071],0,4553290841481662740083360139214743207012500158545920,2277687799273360304242388801822406930765678539059955⟩
private def state106 : State := ⟨16381,[13,37,191,487,6121,16381],0,34738852245190908356348878015249200492954255360,17377511419561613966799588023456042379822222605⟩
private def state107 : State := ⟨131071,[6121,8191,36037,39727,131071],0,397938403557485073682577679391237146789391108887376035840,199061918459242071062620796077001728777982879414159065445⟩
private def state108 : State := ⟨36037,[13,191,6121,8191,36037],0,76420385619105723070815582097030319091996426240,38229252122992606221937412465739905942351104085⟩
private def state109 : State := ⟨12241,[37,487,9931,12241],0,31473691693219170429303128924176384074826383360,15744182894189220422011598421298948191969915605⟩
private def state110 : State := ⟨131071,[191,487,12241,30781,131071],0,196794424597300700280185433287669146455417387406212464640,98442655473932714750491107186903650467287457976953257155⟩
private def state111 : State := ⟨15391,[191,487,12241,15391],0,48775982938182588728134691945320469560987484160,24400233503621618317911641456269470508771419905⟩
private def state112 : State := ⟨39727,[37,12241,15583,39727],0,1961944045388510207881039844617459077688377433128960,981440522026891929683514760692347767080584558524655⟩
private def state113 : State := ⟨12241,[13,37,191,487,12241],0,3168917810432860494291495058817598074388480,1585357254474798149432242314097165259487455⟩
private def state114 : State := ⟨61561,[191,6121,15583,61561],0,117663604626796803227321959195909482921265492701090938880,58859496944668642593840575493361222247859380719316233115⟩
private def state115 : State := ⟨6121,[13,37,191,487,6121],0,258856217156744036455766627905374781440,129512070457870937785494838174754126255⟩
private def state116 : State := ⟨131071,[37,3061,8191,15583,19861,131071],0,139573758292357532576059013889980349285799309618320506880,69819473510512696491653239824007912410074192365246403615⟩
private def state117 : State := ⟨15583,[191,3061,8191,15391,15583],0,83086260483627522502343762567434466494009835520,41566427662789600963654663737862285731908001065⟩
private def state118 : State := ⟨8191,[13,37,191,487,3061,8191],0,346381922729181173904874259359821987840,173310467100215790132492765804510872105⟩
private def state119 : State := ⟨1531,[13,37,191,487,1531],0,13808931924200522131836984360960,6912331173126279711407172931355⟩
private def state120 : State := ⟨191,[13,37,61,191],1,48100575989909516451840,24205920987914108548105⟩
private def state121 : State := ⟨60901,[127,191,1531,3967,60901],0,1209824335875295070890089161490472768634880,605191955021055568307005914169851958792565⟩
private def state122 : State := ⟨67108351,[37,823,126943,776221,3135487,16777183,67108351],0,184300531113390207588759234694128465617874975086790285939802982920461028462311726120960,92192403115713324635532686140996386043183996362186798309521476706358690017627295343715⟩
private def state123 : State := ⟨3135487,[37,823,126943,131071,524287,776221,3135487],0,163693315572910917904316774923410395973383079657633843607271639844126720,81884089914814811211941284666914228708167295550134004806818002694692355⟩
private def state124 : State := ⟨4194271,[37,823,1531,126943,524287,776221,4194271],0,218968878239886174483963749244635083387362157431884037347410813051207680,109534520057362774279312969239286595338470084830316981851654097427375715⟩
private def state125 : State := ⟨776221,[37,823,1531,126943,131071,524287,776221],0,52206647122524761027411610225716187073075412713310924362418749440,26115270104712541054050386643897496212922361199435368351652551165⟩
private def state126 : State := ⟨67108351,[1531,388111,16248703,16777183,62363551,67108351],0,145719506485387361609194603756504996974399930167343666391875210826823842663244533092764219957229649920,72893069119423282624038219060287188704663767766174381680840988793225111608100355105692769101664820035⟩
private def state127 : State := ⟨4194271,[126943,388111,524287,974431,3135487,4194271],0,861892549612720161714143211935194443994571655641878976909995695711013872599040,431143375954248198874037530029422214294621752068096188187270876223466609260255⟩
private def state128 : State := ⟨974431,[1531,126943,131071,388111,524287,974431],0,65537729630049197185164489251097077385066412136034524463775088640,32783870525797609304359676313575233254774283800524599847555202815⟩
private def state129 : State := ⟨3104887,[37,823,1531,126943,131071,1048573,3104887],0,218970131199417115078228407123280500575851911241789156809595511101194240,109535174312972907833764410057400014612767553109180777409838813947677115⟩
private def state130 : State := ⟨6209773,[37,126943,524287,1685503,3135487,4194271,6209773],0,28744390882095098182454335595936056318083979664975990761399586035104058599527806904366530560,14378768105766612597283168639577927055401449470447806810830119977654202615067350618853492565⟩
private def state131 : State := ⟨3104887,[37,1531,126943,131071,524287,1685503,3104887],0,351978050206415899242985514727542144705667601719745665026217007424471040,176069634550993373921065499917485856330330410060323437535217434003404265⟩
private def state132 : State := ⟨524287,[37,823,1531,126943,131071,388111,524287],0,67257365962990949789379340221890370374809542519164522987520,33644116952147057415414407293667004903142740533218462720865⟩
private def state133 : State := ⟨7795441,[126943,131071,776221,3135487,7795441],0,18015455943038091092849238974695493307774772409271890029464197628782676929237489080640471040,9011847455575117548345495019281236035631985083133195171566736808636406553506785137828514415⟩
private def state134 : State := ⟨7795441,[1531,126943,776221,4194271,7795441],0,24098871508715153878498965154028341395976355266734118815846483583056154553723944024418549760,12054947266355275545590400387568415735229073412397547700067768981691274609521091048001519695⟩
private def state135 : State := ⟨388111,[37,823,1531,126943,131071,388111],0,128283245016080760554083519405155888318652234114007040,64171182867679453077063530649562176638258702834932895⟩
private def state136 : State := ⟨974431,[127,191,1531,126943,131071,524287,974431],0,168862930365588276541731482796453285095710547821336429854720,84470346178793204274961741134817702293349798899089693019665⟩
private def state137 : State := ⟨131071,[37,127,191,823,1531,126943,131071],0,330531508987304593916404335359782455370233937920,165342345019026652367656496851576421792370488945⟩
private def state138 : State := ⟨524287,[37,823,126943,195967,388111,524287],0,100557643837245257937050556523158356488118564059414926458880,50302024603164715310988053452846487398846224062326696859105⟩
private def state139 : State := ⟨974431,[3967,131071,195967,524287,776221,974431],0,78532662473385277935221044132732070326844721430782205881097628952821760,39284370695337405482614136053524653682711523162941457747193228036690435⟩
private def state140 : State := ⟨1948861,[3967,131071,195967,388111,1048573,1948861],0,206749537378725977776144238401130849735557746127651818706556656371369026519040,103422241929069982779308120176113571048279091607015094038904287827579591658455⟩
private def state141 : State := ⟨524287,[37,823,3967,131071,195967,388111,524287],0,103827605030843603859379652008786646880598345950936107581440,51937772596845847352957746028674617346794808962079220469185⟩
private def state142 : State := ⟨131071,[37,127,191,823,1531,3967,131071],0,2603758420936039465562801986385984807239680,1302492811884283909846596479140846063133615⟩
private def state143 : State := ⟨3967,[37,127,191,823,1531,3967],0,19865100257385555004599014178359869440,9937307351620754475411009904104234065⟩
private def state144 : State := ⟨974431,[191,7873,8191,48991,524287,974431],0,8082599805695298646929119414981701427931477606941149102080,4043153080450685014749716646693798070651297354959799342895⟩
private def state145 : State := ⟨1048447,[37,191,823,7873,48991,524287,1048447],0,8696538702630480603854903566794537637015104013458336645120,4350263607930453107156172339628124008554880497352338689615⟩
private def state146 : State := ⟨48991,[37,191,823,7873,8191,48991],0,15820843002860647048926079057091616498914426880,7914072119198319280844758919086337063715235535⟩
private def state147 : State := ⟨60901,[191,1531,7873,8191,60901],0,19666904403988796672389289409189125326928609280,9838029559129163367204724601075238584991560885⟩
private def state148 : State := ⟨131071,[37,191,823,1531,8191,62983,131071],0,2665904676966132445667066250168054799564335187230720,1333563361708036181697560790923389854517729937847305⟩
private def state149 : State := ⟨524287,[37,191,823,8191,62983,195967,524287],0,2089728030942796172449934555651733451844094551884918947840,1045343626730975535075604394426013046758593694696980280695⟩
private def state150 : State := ⟨524221,[37,191,823,1531,62983,524221],0,2794710570294899946557605044894956886600812356929469808640,1397998496089567503873436596790391640069588877208384001605⟩
private def state151 : State := ⟨524287,[37,191,823,1531,62983,262111,524287],0,2795062426755787630394744275856196718493628098381673922560,1398174505636575180893730798692620215132862940753903454935⟩
private def state152 : State := ⟨524287,[37,191,823,1531,8191,62983,524287],0,10663618707864529782668265000672219198257340748922880,5334283969908073987332583518786392845522938528920585⟩
private def state153 : State := ⟨62983,[37,191,823,1531,8191,62983],0,20339238563279208722435503007263601681246453760,10174358643086847446785030944475817339592510455⟩
private def state154 : State := ⟨524287,[37,191,823,7873,131071,195967,524221,524287],0,597546357459564075825761518563120396258683369048395763256930682798080,298911075705688723618586091181211041302341587918202693132956328645165⟩
private def state155 : State := ⟨195967,[37,191,823,7873,8191,131071,195967],0,8294678136283802919987356136684449430982847040061440,4149284907099355801068953455930710503156025955100945⟩
private def state156 : State := ⟨262111,[37,191,823,1531,7873,131071,262111],0,11094335175424661939519339339579086428670885059624960,5549777341515251284012024776046244830470074650923185⟩
private def state157 : State := ⟨8191,[37,191,823,1531,7873,8191],0,322927069784059582154761574483418037616640,161541346761615792305622643324005165514385⟩
private def state158 : State := ⟨131071,[191,823,8191,9397,48991,63487,131071],0,157134382613760362516240474653350210020539054326923919360,78603230857280607208327283269932008507164858094858659355⟩
private def state159 : State := ⟨253951,[191,823,8191,9397,48991,131071,253951],0,628537530455041450064961898613400840082156217307695677440,314416637727995770490996927145439278787830939846700133915⟩
private def state160 : State := ⟨48991,[31,191,823,8191,9397,48991],0,18882941648575610993879513713302897111607541760,9446022571333240985913654205849651897336729115⟩
private def state161 : State := ⟨9397,[31,191,823,1531,8191,9397],0,385429083290651759346005750189886044897280,192811385179588924208806805450994098861765⟩
private def state162 : State := ⟨37591,[31,191,823,1531,16381,37591],0,25256396969869828486425064798442852750028963840,12634781538135976831026569836433540100978060395⟩
private def state163 : State := ⟨8191,[31,37,127,191,823,1531,8191],0,41011819886215339364333448626291343360,20518397912055860828860998770990113745⟩
private def state164 : State := ⟨823,[31,37,127,191,383,823],0,3267836599023512348888861245440,1636180947358614262540388298845⟩
private def state165 : State := ⟨243871,[127,191,991,3061,131071,243871],0,4496240728105964520733257569039644971857026366832640,2249170632919848005041103666003854363015579559333615⟩
private def state166 : State := ⟨7927,[37,103,127,191,3061,7927],0,146309452803935772571032625683035628503040,73190131750754691342020685536717486776805⟩
private def state167 : State := ⟨1048447,[103,191,991,3061,37591,524287,1048447],0,3123999339779881381967295456032989248248144160174353940480,1562715955305393939076013260211326433730499602121472573435⟩
private def state168 : State := ⟨37591,[103,191,991,3061,8191,37591],0,5683215447629552823400630340896988451066347520,2842918932444266073158904445790088185832161915⟩
private def state169 : State := ⟨131071,[37,127,991,3061,8191,78691,131071],0,1559334177195084997753528565065678977674924984893440,780031738391979972291162035547133251879236178887465⟩
private def state170 : State := ⟨131071,[127,191,991,3061,8191,121951,131071],0,2416559771988194551492379346908067944459569610096640,1208850447047824396702030745536445682478615486542365⟩
private def state171 : State := ⟨210943,[37,127,191,991,3061,8191,131071,210943],0,4179995281276877062040872383840982390416552839086080,2090991790568418641204389234657316968283052919432445⟩
private def state172 : State := ⟨8191,[37,103,127,191,991,3061,8191],0,151181513290847861869563480019604927938560,75627648438303478842246932664469904653565⟩
private def state173 : State := ⟨262111,[127,191,7927,15241,48991,131071,262111],0,76540279644342372093546311677686208794304079135222517154373959680,38287738448827228663886480761891194192909277954493876356328520605⟩
private def state174 : State := ⟨67108351,[7927,15241,48991,388111,1048447,1048573,67108351],0,4383819692262423599363705996214531377778129562420566635500329323987673820686905685426831360,2192912119640906589377700837673720159836774161609937537037722625815073953547443062789820935⟩
private def state175 : State := ⟨1048447,[7927,15241,48991,131071,388111,524287,1048447],0,62298418867496564488605157016941677495084530556111644949884984338571140792320,31163482917059064505549928474047015065946752194768893669321475402610693084845⟩
private def state176 : State := ⟨131071,[127,191,7927,8191,15241,48991,131071],0,292013641665938118413297795132180933319741481256953199984640,146074519760052911414959619252496820785504148831960033559555⟩
private def state177 : State := ⟨15241,[127,191,1531,7927,8191,15241],0,45474511772871191623598324735857774403069002383360,22748436344089784823685565475460289910863750622755⟩
private def state178 : State := ⟨16777183,[7927,16381,48991,388111,487741,4194271,16777183],0,534543246085864752800213172501416990815065117258533002983050406285099001162368188205363395297280,267393846306915670089206538103626928902189696123095042453514994248669716495726837534430636289805⟩
private def state179 : State := ⟨249723391,[7927,524287,25083391,33548287,33554167,198712831,249723391],0,44642861062340750557686556595282473548714230353481815700417923551221212786169179888944581095189727574626387413854265944771133440,22331637025013144833457257433559046598267722378907760675610768892079048239602353089756659242717926054586102896585544202052625365⟩
private def state180 : State := ⟨33548287,[7927,388111,487741,524287,4194271,25083391,33548287],0,26811456489811615948438122705444534683434292771736880269521304206972713280268863644316198313228836536320,13411858546904805004965516582487347849638932802428022223137070132071450054727774479074598684003782274195⟩
private def state181 : State := ⟨388111,[7927,16381,48991,131071,243871,388111],0,29706201013325006717970446117850149867574944761329481577818386239324160,14859956065306981116085195251349763922843669714448137388645971589252655⟩
private def state182 : State := ⟨16381,[127,191,1531,7621,7927,16381],0,48875702129850141790958388388848055391095420354560,24449979381440506869417574178434158456128803815455⟩
private def state183 : State := ⟨18793,[103,191,1531,7927,16381,18793],0,1132605661361235463417937260439430241102635057555701760,566567784051610202634126117178498566503224097775336455⟩
private def state184 : State := ⟨18793,[103,191,1531,7927,8191,18793],0,69137203110806706349526142134014787028606705991680,34586886273830059375747885793205455497419211145555⟩
private def state185 : State := ⟨8191,[37,103,127,191,1531,7927,8191],0,391432735914383360190038951533451296112640,195851149679984213257919449601846760597455⟩
private def state186 : State := ⟨8191,[37,103,127,191,991,1531,8191],0,49373453066900020205605316792816762880,24706843658380751010208079929588338665⟩
private def state187 : State := ⟨1531,[37,103,127,191,991,1531],0,6027032845080568872754555272560640,3016340331874099744867303128993815⟩
private def state188 : State := ⟨9397,[103,191,6121,7933,8191,9397],0,276044845195059363001468600085270796401795176291368960,138139602922760572941253572311633524144029834499632005⟩
private def state189 : State := ⟨6121,[37,103,127,191,3967,6121],0,451920519710239555842513488613291684003840,226232292410774511979047160580887476494555⟩
private def state190 : State := ⟨6121,[31,37,103,127,191,6121],0,113891260007620855807085052573914234880,57028558712068190566939037202139520165⟩
private def state191 : State := ⟨3061,[31,37,103,127,191,3061],0,18603603398827320451990371214295040,9316869582105569444035131057366365⟩
private def state192 : State := ⟨1531,[31,37,103,127,191,1531],0,6075637948669928299147737169920,3043733937309888743559337163465⟩
private def state193 : State := ⟨453631,[823,7927,131071,262111,388111,453631],0,1472430889457793538871993611886786158300314105994710615777607680,736556827605446467589944280923659507503897108982499313213282615⟩
private def state194 : State := ⟨262111,[127,191,443,823,7927,131071,262111],0,8363232414574044105515010290996204068174489473515520,4183575223117276022328741629260340025688425575087015⟩
private def state195 : State := ⟨131071,[127,191,443,823,7927,8191,131071],0,31907094732686958649413267194925085719747624960,15961082225153755555198910496928171750473751865⟩
private def state196 : State := ⟨8191,[127,191,443,823,7927,8191],0,243431814061637562938028466758156476743680,121774322505769816017264768689703837999815⟩
private def state197 : State := ⟨191,[31,37,103,127,191],1,10327659154478636822691840,5190781187588597605209205⟩
private def state198 : State := ⟨383,[31,37,103,127,383],1,20655318308957273645383680,10408739240033680014634165⟩
private def state199 : State := ⟨127,[31,37,103,127],2,53789891429576233451520,27176864856484804215755⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state2] ⟨checked2,True.intro⟩ state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state3,state4] ⟨checked3,checked4,True.intro⟩ state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state1,state5] ⟨checked1,checked5,True.intro⟩ state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state6,state7] ⟨checked6,checked7,True.intro⟩ state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [state10,state11] ⟨checked10,checked11,True.intro⟩ state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [] True.intro state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [state15,state16] ⟨checked15,checked16,True.intro⟩ state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [] True.intro state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state14,state17,state18] ⟨checked14,checked17,checked18,True.intro⟩ state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state19,state20] ⟨checked19,checked20,True.intro⟩ state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state22] ⟨checked22,True.intro⟩ state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [] True.intro state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state24] ⟨checked24,True.intro⟩ state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state13,state21,state23,state25] ⟨checked13,checked21,checked23,checked25,True.intro⟩ state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [state27] ⟨checked27,True.intro⟩ state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state30,state31] ⟨checked30,checked31,True.intro⟩ state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [state32,state33] ⟨checked32,checked33,True.intro⟩ state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state29,state34,state35] ⟨checked29,checked34,checked35,True.intro⟩ state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state40,state41] ⟨checked40,checked41,True.intro⟩ state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state38,state39,state42] ⟨checked38,checked39,checked42,True.intro⟩ state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [] True.intro state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state44,state45,state46] ⟨checked44,checked45,checked46,True.intro⟩ state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state47,state48] ⟨checked47,checked48,True.intro⟩ state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state50] ⟨checked50,True.intro⟩ state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state52,state53] ⟨checked52,checked53,True.intro⟩ state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state57] ⟨checked57,True.intro⟩ state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [] True.intro state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state58,state59] ⟨checked58,checked59,True.intro⟩ state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state54,state56,state60] ⟨checked54,checked56,checked60,True.intro⟩ state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state62] ⟨checked62,True.intro⟩ state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [state49,state51,state61,state63,state64] ⟨checked49,checked51,checked61,checked63,checked64,True.intro⟩ state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state66] ⟨checked66,True.intro⟩ state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [state69] ⟨checked69,True.intro⟩ state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [state37,state43,state65,state67,state68,state70,state71] ⟨checked37,checked43,checked65,checked67,checked68,checked70,checked71,True.intro⟩ state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state28,state36,state72] ⟨checked28,checked36,checked72,True.intro⟩ state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state12,state26,state73] ⟨checked12,checked26,checked73,True.intro⟩ state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state75] ⟨checked75,True.intro⟩ state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state79] ⟨checked79,True.intro⟩ state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [state80] ⟨checked80,True.intro⟩ state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state82] ⟨checked82,True.intro⟩ state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state83,state84] ⟨checked83,checked84,True.intro⟩ state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state81,state85] ⟨checked81,checked85,True.intro⟩ state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state77,state78,state86] ⟨checked77,checked78,checked86,True.intro⟩ state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [state88] ⟨checked88,True.intro⟩ state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state89] ⟨checked89,True.intro⟩ state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [state87,state90] ⟨checked87,checked90,True.intro⟩ state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state91] ⟨checked91,True.intro⟩ state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state93] ⟨checked93,True.intro⟩ state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state76,state92,state94] ⟨checked76,checked92,checked94,True.intro⟩ state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state74,state95] ⟨checked74,checked95,True.intro⟩ state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [state8,state96] ⟨checked8,checked96,True.intro⟩ state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state98] ⟨checked98,True.intro⟩ state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [state101,state102] ⟨checked101,checked102,True.intro⟩ state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state104] ⟨checked104,True.intro⟩ state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [state105] ⟨checked105,True.intro⟩ state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [] True.intro state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [state107] ⟨checked107,True.intro⟩ state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state110] ⟨checked110,True.intro⟩ state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state111,state112] ⟨checked111,checked112,True.intro⟩ state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [] True.intro state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [state100,state103,state106,state108,state109,state113,state114] ⟨checked100,checked103,checked106,checked108,checked109,checked113,checked114,True.intro⟩ state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [] True.intro state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [state116,state117] ⟨checked116,checked117,True.intro⟩ state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state99,state115,state118] ⟨checked99,checked115,checked118,True.intro⟩ state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state119] ⟨checked119,True.intro⟩ state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [state122] ⟨checked122,True.intro⟩ state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state123,state124] ⟨checked123,checked124,True.intro⟩ state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state126,state127] ⟨checked126,checked127,True.intro⟩ state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [] True.intro state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [state130] ⟨checked130,True.intro⟩ state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state125,state128,state129,state131] ⟨checked125,checked128,checked129,checked131,True.intro⟩ state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [state132,state133,state134] ⟨checked132,checked133,checked134,True.intro⟩ state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state135,state136] ⟨checked135,checked136,True.intro⟩ state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state139,state140] ⟨checked139,checked140,True.intro⟩ state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [state141] ⟨checked141,True.intro⟩ state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state121,state137,state138,state142] ⟨checked121,checked137,checked138,checked142,True.intro⟩ state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [state144,state145] ⟨checked144,checked145,True.intro⟩ state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state148,state149,state150,state151,state152] ⟨checked148,checked149,checked150,checked151,checked152,True.intro⟩ state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state154] ⟨checked154,True.intro⟩ state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state146,state147,state153,state155,state156] ⟨checked146,checked147,checked153,checked155,checked156,True.intro⟩ state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [] True.intro state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [state158,state159] ⟨checked158,checked159,True.intro⟩ state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state160] ⟨checked160,True.intro⟩ state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state161,state162] ⟨checked161,checked162,True.intro⟩ state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [state143,state157,state163] ⟨checked143,checked157,checked163,True.intro⟩ state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state167] ⟨checked167,True.intro⟩ state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state168,state169,state170,state171] ⟨checked168,checked169,checked170,checked171,True.intro⟩ state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state174] ⟨checked174,True.intro⟩ state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state173,state175] ⟨checked173,checked175,True.intro⟩ state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [state176] ⟨checked176,True.intro⟩ state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [] True.intro state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state179] ⟨checked179,True.intro⟩ state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state178,state180] ⟨checked178,checked180,True.intro⟩ state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state181] ⟨checked181,True.intro⟩ state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state183,state184] ⟨checked183,checked184,True.intro⟩ state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state165,state166,state172,state177,state182,state185,state186] ⟨checked165,checked166,checked172,checked177,checked182,checked185,checked186,True.intro⟩ state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state189,state190] ⟨checked189,checked190,True.intro⟩ state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state191] ⟨checked191,True.intro⟩ state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state193] ⟨checked193,True.intro⟩ state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [state194] ⟨checked194,True.intro⟩ state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state195] ⟨checked195,True.intro⟩ state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state164,state187,state192,state196] ⟨checked164,checked187,checked192,checked196,True.intro⟩ state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [] True.intro state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state197,state198] ⟨checked197,checked198,True.intro⟩ state199 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state97,state120,state199] ⟨checked97,checked120,checked199,True.intro⟩ initial (by decide +kernel) C ha Q fit

end OMA.Present37.Search

namespace OMA.Present37.Search

/-- The two-supplier branch containing 37 forces two disjoint prime choices and excludes 47. -/
theorem small_prime_alternatives {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h19 : 19∈P) (h31 : 31∈P)
    (h37 : 37∈P)
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) :
    47∉P ∧ ((61∈P ∧ 73∉P) ∨ (73∈P ∧ 61∉P)) ∧
      ((103∈P ∧ 127∉P) ∨ (127∈P ∧ 103∉P)) := by
  have known : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact base (by decide)
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  have yes : (61∈P ∨ 73∈P) ∧ (103∈P ∨ 127∈P) := by
    by_contra miss
    let C : Conditions a P := ⟨pr,known,ends,eqn,h13,noNine,miss⟩
    exact checkedInitial C ha core (start C)
  have excess (V : Finset ℕ) (sub : V⊆P) (big : upper ≤ ∏p∈V, ab p) : False := by
    have comp := Finset.prod_le_prod_of_subset_of_one_le (f := ab) sub
      (fun p _ => by unfold ab; positivity) (fun p hp _ => by
        have pos : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
        unfold ab
        apply (le_div_iff₀ pos).2
        linarith)
    exact (not_lt_of_ge (big.trans comp)) (mass_interval_basic pr eqn ha).2
  have bad6173 (h61 : 61∈P) (h73 : 73∈P) : False := by
    exact excess (insert 61 (insert 73 core)) (Finset.insert_subset h61 (Finset.insert_subset h73 known)) (by decide +kernel)
  have bad4761 (h47 : 47∈P) (h61 : 61∈P) : False := by
    exact excess (insert 47 (insert 61 core)) (Finset.insert_subset h47 (Finset.insert_subset h61 known)) (by decide +kernel)
  have bad4773 (h47 : 47∈P) (h73 : 73∈P) : False := by
    exact excess (insert 47 (insert 73 core)) (Finset.insert_subset h47 (Finset.insert_subset h73 known)) (by decide +kernel)
  have bad10312761 (h103 : 103∈P) (h127 : 127∈P) (h61 : 61∈P) : False := by
    exact excess (insert 103 (insert 127 (insert 61 core))) (Finset.insert_subset h103 (Finset.insert_subset h127 (Finset.insert_subset h61 known))) (by decide +kernel)
  have bad10312773 (h103 : 103∈P) (h127 : 127∈P) (h73 : 73∈P) : False := by
    exact excess (insert 103 (insert 127 (insert 73 core))) (Finset.insert_subset h103 (Finset.insert_subset h127 (Finset.insert_subset h73 known))) (by decide +kernel)
  tauto

end OMA.Present37.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1.H1 := by
  intro a P
  exact @OMA.Present37.Search.small_prime_alternatives a P
