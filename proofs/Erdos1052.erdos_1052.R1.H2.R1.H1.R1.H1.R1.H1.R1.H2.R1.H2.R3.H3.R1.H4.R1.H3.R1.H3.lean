import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT61127F.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,61,127,137,257,547}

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
  noNine : ∀ p∈P, p∉core → ¬9∣p+1
  no47 : 47∉P
  no73 : 73∉P
  no103 : 103∉P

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

theorem mass_interval {a P} (C : Conditions a P) (ha : 64 ≤ a) :
    lower ≤ ∏ p ∈ P, ab p ∧ (∏ p ∈ P, ab p) < upper := by
  have pos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (C.primes p hp).1.pos
  have castBal : ((2:ℚ)^a+1)*2188*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(a+1)*2187*(∏ p ∈ P, (p:ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.balance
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


/-- A large factor rules out its whole branch of subset products. -/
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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠73 ∧ q≠103)) && decide (¬9∣q+1) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have nine := C.noNine p pP pc
  have n47 : p≠47 := fun eq => C.no47 (eq ▸ pP)
  have n73 : p≠73 := fun eq => C.no73 (eq ▸ pP)
  have n103 : p≠103 := fun eq => C.no103 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n73,n103]

def massCut (s : State) : ℕ :=
  max s.cut (2188*s.num/(4374*s.den-2188*s.num))

theorem mass_prefix {a P Q s p} {C : Conditions a P} (D : Divisors P)
    (H : Fits C Q s) (ha : 64≤a) (hp : p∈P\Q) (least : ∀ r∈P\Q,p≤r) :
    Prefix P Q s.free (massCut s) s.budget := by
  have nxt := can_advance D H hp least
  have good : 2188*(s.num*(p+1)) < 4374*(s.den*p) := by
    by_contra! bad
    exact impossible_above D ha nxt (decide_eq_true bad)
  let X := 2188*s.num
  let Y := 4374*s.den
  have bound : X*(p+1)<Y*p := by simpa only [X,Y,Nat.mul_assoc] using good
  have xy : X<Y := by
    by_contra! bad
    have lo := Nat.mul_le_mul_right p bad
    rw [Nat.mul_succ] at bound
    omega
  have split : Y=(Y-X)+X := (Nat.sub_add_cancel xy.le).symm
  have limit : X<(Y-X)*p := by
    have expanded : X*(p+1)<((Y-X)+X)*p := by rwa [←split]
    simp only [Nat.add_mul,Nat.mul_succ] at expanded
    omega
  have low : X/(Y-X)<p := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt xy)).mpr
    (by simpa only [Nat.mul_comm] using limit)
  exact {H.pref with cut := fun r hr => (max_lt (H.pref.cut r hr) (low.trans_le (least r hr)))}

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget (massCut s) k).filter (fun z => keep factor s z.1)).map (advance s)

def impossible (s : State) : Prop :=
  ∀ {a P}, ∀ C : Conditions a P, 64≤a → ∀ Q, ¬ Fits C Q s

theorem branch_sound {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k=true)
    (next : ∀ t ∈ branches factor s k, impossible t) : impossible s := by
  intro a P C ha Q fit
  obtain ⟨p,hp,least,lim⟩ := least_below (divisors C) ha fit valid
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p,cost p),List.mem_filter.mpr ⟨?_,keep_prime (divisors C) fit hp factor⟩,rfl⟩
  exact shift_complete (divisors C) (mass_prefix (divisors C) fit ha hp least) hp least lim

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

def initial : State := ⟨3,[13,37,61,127],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 19 37 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 31 61 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT61127F.Search

namespace OMA.SuppliersT61127F.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime)

/-- Each unknown prime follows an unknown factor of its successor if one exists. -/
def inner (T : Finset ℕ) (p : ℕ) : ℕ :=
  if h : (parents p ∩ T).Nonempty then (parents p ∩ T).min' h else 1

theorem inner_mem {T : Finset ℕ} {p : ℕ} (h : inner T p ≠ 1) :
    inner T p ∈ parents p ∩ T := by
  by_cases ne : (parents p ∩ T).Nonempty
  · simpa [inner,ne] using Finset.min'_mem (parents p ∩ T) ne
  · simp [inner,ne] at h

theorem inner_empty {T : Finset ℕ} {p : ℕ} (h : inner T p = 1) :
    ∀ q ∈ parents p, q ∉ T := by
  intro q hp hT
  have ne : (parents p ∩ T).Nonempty := ⟨q,Finset.mem_inter.mpr ⟨hp,hT⟩⟩
  have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.min'_mem _ ne)).1).2
  simp only [inner,dif_pos ne] at h
  omega

theorem parent_divides {p q : ℕ} (hm : q∈parents p) : q.Prime ∧ 3<q ∧ q∣p+1 := by
  obtain ⟨hf,gt⟩ := Finset.mem_filter.mp hm
  exact ⟨Nat.prime_of_mem_primeFactors hf,gt,Nat.dvd_of_mem_primeFactors hf⟩

theorem root_available {P Q F x b} (D : Divisors P) (S : Prefix P Q F x b)
    {p : ℕ} (hp : p ∈ P\Q) (root : inner (P\Q) p=1) : parents p ⊆ F.toFinset := by
  intro q hq
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  have inP := D.step q pr gt p (Finset.mem_sdiff.mp hp).1 dv
  have inQ : q ∈ Q := by
    by_contra miss
    exact inner_empty root q hq (Finset.mem_sdiff.mpr ⟨inP,miss⟩)
  exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)

/-- No known prime can be charged by two different roots. -/
theorem total_parent_prices {P R F : Finset ℕ} (D : Divisors P) (Rsub : R ⊆ P)
    (avail : ∀ p ∈ R, parents p ⊆ F) (price : ℕ → ℚ) (pos : ∀ q, 0≤price q) :
    (∑ p ∈ R, ∑ q ∈ parents p, price q) ≤ ∑ q ∈ F, price q := by
  classical
  have expand (p : ℕ) (hp : p∈R) :
      (∑ q ∈ parents p, price q) = ∑ q ∈ F, if q ∈ parents p then price q else 0 := by
    rw [← Finset.sum_filter]
    have eq : F.filter (· ∈ parents p) = parents p := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨avail p hp h,h⟩⟩
    rw [eq]
  calc
    _ = ∑ p ∈ R, ∑ q ∈ F, if q ∈ parents p then price q else 0 := Finset.sum_congr rfl expand
    _ = ∑ q ∈ F, ∑ p ∈ R, if q ∈ parents p then price q else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ F, price q := by
      apply Finset.sum_le_sum
      intro q _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have unique : (R.filter (fun p => q∈parents p)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp t ht
        obtain ⟨pR,pq⟩ := Finset.mem_filter.mp hp
        obtain ⟨tR,tq⟩ := Finset.mem_filter.mp ht
        obtain ⟨pr,gt,dv⟩ := parent_divides pq
        exact D.single q pr gt p (Rsub pR) t (Rsub tR) dv (parent_divides tq).2.2
      have k : ((R.filter (fun p => q∈parents p)).card:ℚ) ≤ 1 := by exact_mod_cast unique
      simpa using mul_le_mul_of_nonneg_right k (pos q)

def roots (T : Finset ℕ) : Finset ℕ := T.filter (fun p => inner T p=1)

/-- The unknown primes decompose into paths starting at roots. A potential
for the unused part of each path cancels once along each internal edge. -/
theorem forest_loss {P T : Finset ℕ} (D : Divisors P) (sub : T ⊆ P)
    (weight : ℕ → ℚ) (nonneg : ∀ p∈T, 0≤weight p)
    (edge : ∀ p ∈ T, ∀ q ∈ parents p, q∈T → loss p+weight p ≤ weight q) :
    (∑ p∈T, loss p) ≤ ∑ p∈roots T, (loss p+weight p) := by
  classical
  let g := inner T
  let w (p : ℕ) := if p∈T then weight p else 0
  let r (p : ℕ) := if g p=1 then loss p+weight p else 0
  have one : 1∉T := by
    intro h
    have := (D.prime 1 (sub h)).2
    omega
  have wp (p : ℕ) : 0≤w p := by
    by_cases hp : p∈T <;> simp [w,hp,nonneg p]
  have parent (p : ℕ) (_ : p∈T) (hn : g p≠1) : g p∈T∪(∅:Finset ℕ) := by
    exact Finset.mem_union_left _ (Finset.mem_inter.mp (inner_mem hn)).2
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : g p≠1) (eq : g p=g q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_divides (Finset.mem_inter.mp (inner_mem hn)).1
    have hnq : g q ≠ 1 := eq ▸ hn
    have dvq := (parent_divides (Finset.mem_inter.mp (inner_mem hnq)).1).2.2
    change g q ∣ q+1 at dvq
    have same : g p ∣ q+1 := eq ▸ dvq
    exact D.single _ pr gt p (sub hp) q (sub hq) dv same
  have local_bound (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (g p) := by
    by_cases hn : g p=1
    · simp [w,r,hp,hn,one]
    · obtain ⟨hm,ht⟩ := Finset.mem_inter.mp (inner_mem hn)
      have ht' : g p ∈ T := ht
      simpa [w,r,hp,hn,ht'] using edge p hp (g p) hm ht
  have bound := charged_sum g loss w r wp (by simp [w,one]) parent inj local_bound
  simpa [roots,r,g,Finset.sum_filter] using bound

abbrev bare (p : ℕ) : Prop := parents p=∅ ∧ cost p=0

theorem bare_power {p : ℕ} (hp : bare p) : ∃ j : ℕ, p+1=2^j := by
  apply two_pow_of_no_odd_prime
  intro q pr odd dv
  by_cases eq : q=3
  · subst q
    obtain ⟨_,hz⟩ := hp
    by_cases h : 27∣p+1 <;> by_cases k : 9∣p+1 <;> simp [cost,h,k,dv] at hz
  · have := pr.two_le
    have hm : q ∈ parents p := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,by omega⟩
    simpa [hp.1] using hm

/-- A separate price for each available odd prime, a common price for a factor
of three, and a geometric estimate for roots of the form 2^j-1. -/
theorem priced_loss {P Q F x b M} (D : Divisors P) (S : Prefix P Q F x b)
    (weight price : ℕ → ℚ) (price3 : ℚ) (wpos : ∀ p∈P\Q, 0≤weight p)
    (upos : ∀ q, 0≤price q) (tpos : 0≤price3) (mpos : 0<M)
    (edge : ∀ p ∈ P\Q, ∀ q ∈ parents p, q∈P\Q → loss p+weight p ≤ weight q)
    (barebound : ∀ p ∈ roots (P\Q), bare p → M<p ∧ loss p+weight p ≤ 2*pathWeight p)
    (rootbound : ∀ p ∈ roots (P\Q), ¬bare p → loss p+weight p ≤
      (cost p:ℚ)*price3 + ∑ q ∈ parents p, price q) :
    (∑ p∈P\Q, loss p) ≤ (b:ℚ)*price3 + (∑ q∈F.toFinset, price q) + 4/(M:ℚ) := by
  classical
  let T := P\Q
  let R := roots T
  let B := R.filter bare
  have rt : R⊆T := Finset.filter_subset _ _
  have sub : T⊆P := Finset.sdiff_subset
  have sp := total_parent_prices D (rt.trans sub)
    (fun p hp => root_available D S (rt hp) (Finset.mem_filter.mp hp).2) price upos
  have sb : (∑ p∈R, cost p) ≤ b := (Finset.sum_le_sum_of_subset_of_nonneg rt
    (fun p _ _ => Nat.zero_le (cost p))).trans S.remaining
  have sc : ((∑ p∈R, cost p):ℚ)*price3 ≤ (b:ℚ)*price3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast sb) tpos
  have bm := mersenne_sum B M mpos (fun p hp =>
    ⟨(barebound p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1,
      bare_power (Finset.mem_filter.mp hp).2⟩)
  have point (p : ℕ) (hp : p∈R) : loss p+weight p ≤
      (cost p:ℚ)*price3 + (∑ q∈parents p,price q) + (if bare p then 2*pathWeight p else 0) := by
    by_cases hb : bare p
    · rw [if_pos hb]
      have non : 0 ≤ ∑ q∈parents p,price q := Finset.sum_nonneg (fun q _ => upos q)
      have nc : 0≤(cost p:ℚ)*price3 := mul_nonneg (by positivity) tpos
      linarith [(barebound p hp hb).2]
    · simpa [hb] using rootbound p hp hb
  have sums := Finset.sum_le_sum point
  have exactSum : (∑ p∈R, ((cost p:ℚ)*price3+(∑ q∈parents p,price q)+
      (if bare p then 2*pathWeight p else 0))) =
      ((∑ p∈R,cost p):ℚ)*price3 + (∑ p∈R,∑ q∈parents p,price q) +
      (∑ p∈B,2*pathWeight p) := by
    simp only [Finset.sum_add_distrib,Finset.sum_mul,Nat.cast_sum,B,Finset.sum_filter]
  exact (((forest_loss D sub weight wpos edge).trans sums).trans_eq exactSum).trans
    (add_le_add (add_le_add sc sp) bm)

theorem ordinary_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) : loss p+pathWeight p ≤ pathWeight q := by
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have tw := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
    pp (by omega) dv
  have h : 2*(q:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast tw
  have qp : 3<(q:ℚ) := by exact_mod_cast gt
  have pq : 3<(p:ℚ) := by exact_mod_cast pg
  have first : loss p ≤ pathWeight p :=
    one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have second : 2*pathWeight p ≤ pathWeight q := by
    rw [pathWeight,pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  linarith

end OMA.SuppliersT61127F.Search


namespace OMA.SuppliersT61127F.Search

def unit : ℕ := 2^128

structure Offer where
  k : ℕ
  h : ℕ
  m : ℕ
  three : ℕ
  tickets : List (ℕ × ℕ)
  deriving Inhabited

def Offer.ticket (o : Offer) (p : ℕ) : ℕ := (o.tickets.lookup p).getD 0

def users (s : State) (p : ℕ) : Finset ℕ := s.free.toFinset.filter (fun q => q∣p+1)

def payment (s : State) (o : Offer) (p v : ℕ) : ℕ :=
  v*o.three + ∑ q∈users s p, o.ticket q

def pool (s : State) (o : Offer) : ℕ := s.budget*o.three + ∑ q∈s.free.toFinset, o.ticket q

def auditRow (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (2*unit≤(z.1-1)*payment s o z.1 z.2)

def affordable (s : State) (o : Offer) : Bool := decide
  ((pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit)

def offerOK (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m≤o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
  (shifts s.free s.budget o.k o.h).all (auditRow factor s o)

theorem all_users {P Q F x b} (D : Divisors P) (S : Prefix P Q F x b)
    {p : ℕ} (hp : p∈P\Q) (root : inner (P\Q) p=1) :
    F.toFinset.filter (fun q => q∣p+1) = parents p := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hf,dv⟩
    obtain ⟨pr,gt⟩ := D.prime q (S.sub (S.free hf))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,gt⟩
  · intro hq
    exact ⟨root_available D S hp root hq,(parent_divides hq).2.2⟩

theorem payment_quotient (s : State) (o : Offer) (p v : ℕ) :
    ((payment s o p v:ℕ):ℚ)/(unit:ℚ) =
      (v:ℚ)*((o.three:ℚ)/unit) + ∑ q∈users s p,(o.ticket q:ℚ)/unit := by
  simp only [payment,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]

theorem ordinary_price {p credit : ℕ} (g : 3<p) (ok : 2*unit≤(p-1)*credit) :
    loss p+pathWeight p ≤ (credit:ℚ)/unit := by
  have gt : 3<(p:ℚ) := by exact_mod_cast g
  have one : loss p ≤ pathWeight p := one_div_le_one_div_of_le
    (by linarith : 0<(p:ℚ)-1) (by linarith)
  have converted : (2:ℚ)*unit ≤ ((p:ℚ)-1)*credit := by
    rw [←Nat.cast_pred (show 0<p by omega)]
    exact_mod_cast ok
  have hi : 2*pathWeight p ≤ (credit:ℚ)/unit := by
    rw [pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by norm_num [unit])).2
    linarith
  linarith

theorem far_payment (s : State) (o : Offer) {p : ℕ} (far : o.h<p)
    (t : 2*unit≤o.h*o.three) (tickets : ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q)
    (nonempty : ¬(cost p=0 ∧ users s p=∅)) :
    2*unit≤(p-1)*payment s o p (cost p) := by
  have hh : o.h≤p-1 := by omega
  by_cases hz : cost p=0
  · have hn : (users s p).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => nonempty ⟨hz,e⟩)
    obtain ⟨q,hq⟩ := hn
    have pay : o.ticket q ≤ payment s o p (cost p) := by
      have le := Finset.single_le_sum (f := o.ticket) (fun i _ => Nat.zero_le (o.ticket i)) hq
      simp only [payment,hz,Nat.zero_mul,Nat.zero_add]
      exact le
    exact (tickets q (Finset.mem_filter.mp hq).1).trans (Nat.mul_le_mul hh pay)
  · have small := Nat.le_mul_of_pos_left o.three (show 0<cost p by omega)
    have pay : o.three ≤ payment s o p (cost p) := small.trans (Nat.le_add_right _ _)
    exact t.trans (Nat.mul_le_mul hh pay)

theorem gap_lower {a P Q s} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) : 1 - ((s.num:ℚ)/s.den)/lower ≤ ∑ p∈P\Q,loss p := by
  have lp : 0<lower := by norm_num [lower,upper]
  have positive (V : Finset ℕ) (sub : V⊆P) : 0<∏ p∈V,ab p := by
    apply Finset.prod_pos
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (sub hp)).1.pos
    unfold ab
    positivity
  have totalP := positive P Finset.Subset.rfl
  have tailP := positive (P\Q) Finset.sdiff_subset
  have prefP := positive Q H.pref.sub
  have inverse : (∏ p∈P\Q, (1-loss p)) = (∏ p∈P\Q,ab p)⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab loss
    field_simp
    ring
  have product := Finset.prod_sdiff (f:=ab) H.pref.sub
  have ratio : (∏ p∈P\Q,ab p)⁻¹ = (∏ p∈Q,ab p)/(∏ p∈P,ab p) := by
    rw [←one_div]
    apply (div_eq_div_iff tailP.ne' totalP.ne').2
    simpa [mul_comm] using product.symm
  have low := (mass_interval C ha).1
  have divided := div_le_div_of_nonneg_left prefP.le lp low
  have lossbd := loss_product (P\Q)
  rw [inverse,ratio] at lossbd
  rw [←H.ratio]
  linarith

theorem affordable_bound (s : State) (o : Offer) (hd : 0<s.den) (hm : 0<o.m)
    (enough : affordable s o=true) :
    (pool s o:ℚ)/unit + 4/(o.m:ℚ) < 1-((s.num:ℚ)/s.den)/lower := by
  have n := of_decide_eq_true enough
  change (pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit at n
  have casted : ((pool s o:ℚ)*o.m+4*unit)*lowNum*s.den+(s.num:ℚ)*lowDen*o.m*unit <
      (lowNum:ℚ)*s.den*o.m*unit := by exact_mod_cast n
  have mpos : 0<(o.m:ℚ) := by exact_mod_cast hm
  have dpos : 0<(s.den:ℚ) := by exact_mod_cast hd
  have upos : 0<(unit:ℚ) := by norm_num [unit]
  have lpos : 0<(lowNum:ℚ) := by norm_num [lowNum]
  have zpos : 0<(lowDen:ℚ) := by norm_num [lowDen]
  have mark : lower=(lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
  rw [mark]
  field_simp
  linarith

theorem useful_offer {a P Q s} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) (factor : ℕ → ℕ) (o : Offer) (ok : offerOK factor s o=true)
    (cut : ∀ p∈P\Q, o.k<p) : False := by
  obtain ⟨h,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fallback,afford⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mpos,mh,nthree,ntick⟩ := of_decide_eq_true fallback
  let S : Prefix P Q s.free o.k s.budget := {H.pref with cut := cut}
  let R := roots (P\Q)
  have facts {p : ℕ} (hp : p∈R) : p∈P\Q ∧ inner (P\Q) p=1 := Finset.mem_filter.mp hp
  have shape {p : ℕ} (hp : p∈R) := all_users D S (facts hp).1 (facts hp).2
  have checked {p : ℕ} (hp : p∈R) (small : p≤o.h) :
      (if cost p=0 ∧ users s p=∅ then decide (o.m<p)
       else decide (2*unit≤(p-1)*payment s o p (cost p)))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+pathWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · omega
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+pathWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have pay : 2*unit ≤ (p-1)*payment s o p (cost p) := by
      by_cases small : p≤o.h
      · simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · exact far_payment s o (by omega) nthree ntick nz
    have bound := ordinary_price (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2 pay
    rwa [payment_quotient,sub] at bound
  have ppos (p : ℕ) (hp : p∈P\Q) : 0≤pathWeight p := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).2
    unfold pathWeight
    exact one_div_nonneg.mpr (by linarith)
  have upperBound := priced_loss D S pathWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    ppos (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => ordinary_edge D (Finset.mem_sdiff.mp hp).1 hq) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.SuppliersT61127F.Search


namespace OMA.SuppliersT61127F.Search

theorem offered_branch {s : State} (o : Offer) (factor : ℕ → ℕ)
    (good : offerOK factor s o=true) (next : ∀ t∈branches factor s o.k, impossible t) : impossible s := by
  intro a P C ha Q fit
  let D := divisors C
  have found : ∃ p∈P\Q, p≤o.k := by
    by_contra! none
    exact useful_offer D fit ha factor o good none
  obtain ⟨r,hr,rk⟩ := found
  let p := (P\Q).min' ⟨r,hr⟩
  have hp : p∈P\Q := Finset.min'_mem _ _
  have least : ∀ t∈P\Q, p≤t := fun t ht => Finset.min'_le _ t ht
  have pk := (least r hr).trans rk
  apply next (advance s (p,cost p)) _ C ha (insert p Q) (can_advance D fit hp least)
  exact List.mem_map.mpr ⟨(p,cost p),List.mem_filter.mpr
    ⟨shift_complete D (mass_prefix D fit ha hp least) hp least pk,keep_prime D fit hp factor⟩,rfl⟩


/-- Check outputs while they are generated, without constructing the lists of
all shifted primes and advanced states. The membership theorem relates it
directly to the original exhaustive enumeration. -/
def testDoubles (cap : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | u,t+1 => if cap<u then true else test u && testDoubles cap test (2*u) t

theorem test_double {cap u t y fuel : ℕ} {test : ℕ → Bool} (size : t≤fuel) (pass : testDoubles cap test u fuel=true)
    (mem : y∈doubles cap u t) : test y=true := by
  induction t generalizing u fuel with
  | zero => simp [doubles] at mem
  | succ t ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    by_cases high : cap<u
    · simp [doubles,high] at mem
    · rw [testDoubles,if_neg high] at pass
      rw [doubles,if_neg high,List.mem_cons] at mem
      obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp pass
      rcases mem with rfl|mem
      · exact now
      · exact ih (by omega) later mem

def testAbove (x K u : ℕ) (test : ℕ → Bool) : Bool :=
  if K+1<u then true
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    testDoubles (K+1) test (2^j*u) (K+2)

theorem test_above {x K u y : ℕ} {test : ℕ → Bool} (pass : testAbove x K u test=true)
    (mem : y∈aboveDoubles x K u) : test y=true := by
  by_cases high : K+1<u
  · simp [aboveDoubles,high] at mem
  · rw [aboveDoubles,if_neg high] at mem
    rw [testAbove,if_neg high] at pass
    apply test_double _ pass mem
    have bound := Nat.log2_le_self (K+1)
    omega

def testProducts (test : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [],_,a => test a
  | s::ss,cap,a => testProducts test ss cap a &&
      (s==0 || decide (cap<s) || testProducts test ss (cap/s) (s*a))

theorem test_prod {test : ℕ → Bool} {ss : List ℕ} {cap a u : ℕ}
    (pass : testProducts test ss cap a=true) (mem : u∈limitedProducts ss cap) :
    test (u*a)=true := by
  induction ss generalizing cap a u with
  | nil =>
    have one : u=1 := by simpa [limitedProducts] using mem
    simpa [one,testProducts] using pass
  | cons s ss ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    by_cases excluded : s=0 ∨ cap<s
    · rw [limitedProducts,if_pos excluded] at mem
      exact ih left mem
    · have z : s≠0 := fun eq => excluded (Or.inl eq)
      have h : ¬cap<s := fun eq => excluded (Or.inr eq)
      simp only [beq_iff_eq, Bool.or_eq_true,decide_eq_true_eq,z,h,false_or] at right
      rw [limitedProducts,if_neg excluded,List.mem_append] at mem
      rcases mem with kept|extra
      · exact ih left kept
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp extra
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih right hd

def testShifts (F : List ℕ) (b x K : ℕ) (test : ℕ×ℕ → Bool) : Bool :=
  testProducts (fun d => (List.range (b+1)).all (fun v =>
    testAbove x K (2*3^v*d) (fun y => test (y-1,v)))) F.reverse ((K+1)/2) 1

theorem test_shift {F : List ℕ} {b x K : ℕ} {z : ℕ×ℕ} {test : ℕ×ℕ → Bool}
    (pass : testShifts F b x K test=true) (mem : z∈shifts F b x K) : test z=true := by
  obtain ⟨d,hd,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
  have prod := test_prod pass hd
  simp only [Nat.mul_one] at prod
  exact test_above (List.all_eq_true.mp prod v hv) hy

def testBranches (factor : ℕ → ℕ) (s : State) (k : ℕ) (test : State → Bool) : Bool :=
  testShifts s.free s.budget (massCut s) k fun z => !keep factor s z.1 || test (advance s z)

theorem test_branch {factor : ℕ → ℕ} {s t : State} {k : ℕ} {test : State → Bool}
    (pass : testBranches factor s k test=true) (mem : t∈branches factor s k) : test t=true := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,kept⟩ := List.mem_filter.mp hz
  have row := test_shift pass hit
  simpa only [kept,Bool.not_true,Bool.false_or] using row

def testOffer (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m≤o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
    testShifts s.free s.budget o.k o.h (auditRow factor s o)

theorem test_offer {factor : ℕ → ℕ} {s : State} {o : Offer}
    (pass : testOffer factor s o=true) : offerOK factor s o=true := by
  obtain ⟨funds,rows⟩ := Bool.and_eq_true_iff.mp pass
  exact Bool.and_eq_true_iff.mpr ⟨funds,List.all_eq_true.mpr (fun z hz => test_shift rows hz)⟩

def smartWalk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && testBranches factor s k (smartWalk factor pick stop d)
    | some o => testOffer factor s o && testBranches factor s o.k (smartWalk factor pick stop d)

theorem smart_sound (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible s) (d : ℕ) (s : State) :
    smartWalk factor pick stop d s=true → impossible s := by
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
    · cases e : pick s with
      | none =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact branch_sound factor ok (fun t ht => ih t (test_branch cont ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor (test_offer ok) (fun t ht => ih t (test_branch cont ht))

end OMA.SuppliersT61127F.Search

namespace OMA.SuppliersT61127F.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,23,139,19,79,29] else [317,23,59,47,19,353,8971]) else (if r < 3 then [17,1453,59,29,4951] else (if r < 4 then [31,233,313,2423,137,19,23,107,113,937,41,2207,63409] else [19,991,13331,31,829,53,1153]))) else (if r < 7 then (if r < 6 then [31,229,971,131,347,19,17,241,1627,619] else [103,37,67,31,271,113,88657]) else (if r < 8 then [757,1021,89,2017,127,829,67] else (if r < 9 then [23,19,37,47,10771,31,17,59,607,209357] else [59,17,53,19,127,179,229,31,23,461])))) else (if r < 15 then (if r < 12 then (if r < 11 then [577,137,4861,733,15013,701,607] else [23,47,19,61,29,53281]) else (if r < 13 then [23,3929,17,2699,1381,61,31,41,601] else (if r < 14 then [31,1571,1283,29,19603,241,41,6143] else [37,29,409,23,2377,251,59,19]))) else (if r < 17 then (if r < 16 then [173,79,53,17669,827,935791,97] else [17,233,2797,3089,983,1511,10267,19,61,157,307,29,198689]) else (if r < 18 then [29,37,953,67,431,31,17,353,59,251,479,132637,139,1873] else (if r < 19 then [29,167,19,31,421,683,1289,137,43,293,97,2143,89] else [79,83,37,31,227,3877,19,43,179])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [17,29,157,71,191,6577,113,269,3623,83] else [29,101,73,37,4903,31,157,601,212837]) else (if r < 23 then [97,61,71,2837,281,53,85621] else (if r < 24 then [71,47,59,79,73,157,67,17,541,23,8971] else [23,101,19,151,17,4481,47,6619,53129,1487,29]))) else (if r < 27 then (if r < 26 then [29,23,1259,3631,17] else [17,41,29,47,929,13967,37,311197,137,373,311]) else (if r < 28 then [17,59,61,29,7019,31,23,2539] else (if r < 29 then [257,17,1319,29,19,41,44971,17093] else [43,271,31,419,251,67,79])))) else (if r < 35 then (if r < 32 then (if r < 31 then [53,41,31,127,13567,17449,5717,18217,59,61,157,37] else [37,359,61,17]) else (if r < 33 then [17,41,61,167,19,3691,607,3833,43,101,521] else (if r < 34 then [23,19,1373,29,211,79,41,6689,57809,103,311,271,17,173] else [31,53,191,613,89,193,1423,127]))) else (if r < 37 then (if r < 36 then [743,4457,157,373,1013,43,883,5279,151,79,257] else [17,4703,43,23,37,431,1231,16369,41,1567,5119,2297,67]) else (if r < 38 then [31,457,29,43,313,2459,227,17,37,19,167,59] else (if r < 39 then [37,2551,37799,151,17,59,41] else [97,9431,37,61,79801,89,4177,31])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [31,41,73,4099,43,61,109,258499,2207,51001,571] else [23,811,541,17,31,49697,61]) else (if r < 43 then [293,71,47] else (if r < 44 then [17,19,109,167,929,181] else [313,881,89,127,7537,71,37,2689,43,149,47,19,103,116741,1801]))) else (if r < 47 then (if r < 46 then [19,59,97,31,137,29,107,17] else [43,23,14821,1289,647,19,71,33769,13367,137,31]) else (if r < 48 then [19,23,17,29,503,173,53,31] else (if r < 49 then [17,29,31,23,53,37,199,641,73] else [17,19,953,379,1483,307,5167,67])))) else (if r < 55 then (if r < 52 then (if r < 51 then [47,883,53,31,19,207497,571,17] else [317,3851,19,83857,3533,37,653,29,47]) else (if r < 53 then [61,557,271,29,503,17,59] else (if r < 54 then [19,17,71,2579,29,193,34721,227,3319,83,6131,73] else [227,83,71,293,1531,47,61,223,97,19267,1567,17]))) else (if r < 57 then (if r < 56 then [197,8069,53,103,43,877,151] else [337,53,19,23,593,101,103,47,17]) else (if r < 58 then [367,809,1283,71,241,31,17,37,45553,29,89] else (if r < 59 then [37,23,127,137,1171,19,17,113,61,46649] else [31,17,41,47,59,19,1439,28163])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [71,83,31,23,907,353,6761,223211,97] else [19,491,83,1051,151,41,17,571]) else (if r < 63 then [23,19,127,863,71,17,1013,1291,719] else (if r < 64 then [23,163,71,1879,17,12841,31,29741,1151] else [19,283,211,61,1291,20441]))) else (if r < 67 then (if r < 66 then [29,23,59,43,1019,269,10061,17,577007,223] else [197,17,23,4657,167,57847]) else (if r < 68 then [31,1609,149,1861,43,47,74381,233] else (if r < 69 then [23,17,47,63439,3109,88499,1297,227569,25219] else [19,17,31,53,787,89,3671])))) else (if r < 75 then (if r < 72 then (if r < 71 then [1447,293,359,103,37,8039] else [59,277,53,157,61,293,29,17,79,37,5189,5791,251201,937]) else (if r < 73 then [29,431,23,19,59,31,46181] else (if r < 74 then [23,17,467,3907,83,823,61,19,3499,193,383,101,27581] else [19,23,1307,41,168781,677,17]))) else (if r < 77 then (if r < 76 then [61,71,43,20369,53,173,6203,439,31] else [1823,5431,1229,53,17,1999,23,1621,28627]) else (if r < 78 then [29,61,67,59,31,739,101] else (if r < 79 then [17,31,41,29,89,71,67,23,181,179,613] else [127,17,29,4049,19,139,7393])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [191,43,47,613,70921,41863,61,7477] else [29,31,43,11119,14303,17,23,1123]) else (if r < 83 then [17,373,191,97,157,47,4421] else (if r < 84 then [53,83,2671,31,107,223,131,1019,154267] else [29,181,19,83,229,73,37,1597,131,251969,17]))) else (if r < 87 then (if r < 86 then [31,53,157,367,29] else [23,17,283,179,463,719,709,113,97,181,31,1021,137,67]) else (if r < 88 then [23,53,8849,37,9931] else (if r < 89 then [61,41,43,47,71,79,1531] else [181,29,1229,7253,43,17,2089,197,44357])))) else (if r < 95 then (if r < 92 then (if r < 91 then [17,47,571,29251,59,37,101,23117,31] else [53,73,1381,709,421,229,137,47237]) else (if r < 93 then [17,83,3673,163,13043,23,67931,1193,37,347] else (if r < 94 then [17,23,101,2311,4297,29] else [31,37,47,383,139,29,3617,89,1171,43,17]))) else (if r < 97 then (if r < 96 then [41,53,2143,8737,23,331,1439,79,1511,797,40933,17,2131,600463,1087,19] else [19,487,79,59,971,227,17,109]) else (if r < 98 then [17,37,23,1249,53,61,76963,3583,31,79] else (if r < 99 then [941,317,2357,5813,53,107,17,31] else [2113,1049,19,317])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [17,53,227,79,73,52069,31] else [29,61,457,17,47,107,269,4271,31,1861,59]) else (if r < 103 then [211,761,89,6521,71,461,20107,103,37,41,47,7129] else (if r < 104 then [17,89,67] else [19,139,503,1811,113,1621,37,163,499,31,23]))) else (if r < 107 then (if r < 106 then [17,193,47,211,29,499,31] else [23,83,101,479,97,19,29,53,4519,41]) else (if r < 108 then [19,233,107,3823,83,677,17,263,122839,2099,37] else (if r < 109 then [37,7489,467,17,331,73,131,29,31,59] else [1499,2339,107,1181,43,101,17,79,3691,89519])))) else (if r < 115 then (if r < 112 then (if r < 111 then [19,149,4483,71,113,37] else [103,19,73,92077,1394633]) else (if r < 113 then [19,59,1259,1423,173,97,151,40787,101,257] else (if r < 114 then [349,163,23,19,17,73,39313,11317,859] else [19,1721,127,17,2411,24023]))) else (if r < 117 then (if r < 116 then [17,19,773,47,23,23197,89,149] else [23,41,61,79,53,17597,43,31,1697,241]) else (if r < 118 then [83,317,163,137,2081,55163,31,2677,7817,41] else (if r < 119 then [17,61,41,79,29,125803,89,2683,53,5683,23,19,357989] else [19,953,2503,103,4093,1061,83])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [97,43,71,691,4099,53,971,107,47,29023,211,83,193373,17] else [19,59,23,197,2179,431,19141,19801,29,239,199,283]) else (if r < 123 then [19,421,107,1663,80567,283,73877,37,1427,17] else (if r < 124 then [29,31,79,103,4297,1429,47,1171,53,19,1933] else [293,19,73,211,101,31,691,47]))) else (if r < 127 then (if r < 126 then [79,53,23,83,8707,401161,43,61,479] else [19,61,59,4007,73,79,43,313,47,109,251,23]) else (if r < 128 then [71,9013,5081,17,73,47] else (if r < 129 then [157,79,29,19,191,37273,41,89] else [59,17,67763,131,31,9497])))) else (if r < 135 then (if r < 132 then (if r < 131 then [31,41,15017,55541,113] else [19,809,53,3517,3877,73,1213]) else (if r < 133 then [43,701,887,4793,29,103,18353,45757,17,109,33469,53,19] else (if r < 134 then [421,73,31,283,547,167,22369,19,1201,26203,19699] else [19,17,181,3371,523,41,47,421,28387,349,2129]))) else (if r < 137 then (if r < 136 then [19,1069,163,4211,23,17,29,349,203309] else [19,61,1289,10891,101,383,113]) else (if r < 138 then [4357,29,79,8563,151,23] else (if r < 139 then [19,29,431,101,31,109] else [23,31,37,47,6577,409,233,41,17])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [31,2213,17,461,109,47,457] else [23,73,2411,733,43,37,6427,19]) else (if r < 143 then [17,19,53,23,29,59,107,4027,10313,61,41] else (if r < 144 then [179,7529,83,61,59,2477,53,47,67,31,367,17] else [37,211,7547,19,29,113,653,61,1783]))) else (if r < 147 then (if r < 146 then [17,73,29,211,37,167,53,19] else [23,89,17,2099,7001,181,271,449,43,19213,281,29,461,19]) else (if r < 148 then [19,17,29,37,149,503,719,101,163,313,1597,47] else (if r < 149 then [17,23,1873,179,17047,97,2503,347,139537,751,85363] else [19,883,53,17,29,599,5119,23,43])))) else (if r < 155 then (if r < 152 then (if r < 151 then [53,17,197,4813,193,163,19,151,61,2819] else [17,43,53,619,31,29,281,571,1993]) else (if r < 153 then [31,89,227,97,23,109,30949,103,563,233] else (if r < 154 then [541,23,8293,409,107,163,109,149,911,17,571] else [47,19,67,29,83,75611,18973]))) else (if r < 157 then (if r < 156 then [79,139,211,17,227,827,37] else [23,1447,101,17,31,43,503,257]) else (if r < 158 then [19,103,3391,73,523,29,313,839,631,22643,59] else (if r < 159 then [47,19,29,3449,43,79,211,283,6133,317,41,8389,23,23911,84457] else [419,3259,7741,19,73,409,55793,37])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [17,29,37,4871,8641,191,523,1447,163] else [571,31,157,191,15683,29,223]) else (if r < 163 then [53,29,1117,233,43,83,97973,163,89,41] else (if r < 164 then [31,19,17,3499,59,47,1063,137,29,6449,307,7247,46549,2851,1667,61,79,2689] else [43,1201,71,31,53,419,29,23,179,139,41,2111]))) else (if r < 167 then (if r < 166 then [43,29,283,6113,149,17,53,97,173,1582937] else [157,239,1571,1439,127,17,3911,83]) else (if r < 168 then [167,83,1873,43,10369,17,8941,223,23,139,31139] else (if r < 169 then [17,107,1187,1061,43,59,31,93581,1511] else [137,281,37,29,113,28439,11831,119653,19])))) else (if r < 175 then (if r < 172 then (if r < 171 then [23,181,1093,5387,109,6329,32839,151] else [19,223,7019]) else (if r < 173 then [53,29,37,31,2203,41,349,19,101,113,109,59,67] else (if r < 174 then [37,19,59,31,18013,53,198083,17] else [23,47,31]))) else (if r < 177 then (if r < 176 then [17,37,41,73,479,63521,443,881] else [17,67,1013,599,1453,137,23,281]) else (if r < 178 then [29,179,53,73,3691,23,4201,4013,10949,37] else (if r < 179 then [103,5323,283,17,331,59] else [17,223,53,29,457])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [17,19,223,3929,61,113,197] else [19,79,11731,59359,401,13649,53]) else (if r < 183 then [89,149,6547,751,461,25409,233,2311333,19] else (if r < 184 then [19,829,2011,41,89,23,17,46601] else [23,19,107,37,17,1451,181,29,2767,188677,853,293,107827]))) else (if r < 187 then (if r < 186 then [181,1153,521,17,23,19,97,727] else [23,43,1217,73,37,31,83,5051,619,71]) else (if r < 188 then [659,89,23,6163,431] else (if r < 189 then [17,83,293,1627] else [4703,233,67,23,89])))) else (if r < 195 then (if r < 192 then (if r < 191 then [23,4129,41,829,1657,9013,5483] else [19,43,563,53,31,61,73,59,41,23]) else (if r < 193 then [17,23,37,31,139,389,93893,88721,19,647,4007] else (if r < 194 then [149,2203,397,1873,197,37,426691,210127,19] else [71,139,661,47,42017,61,193,47657,19]))) else (if r < 197 then (if r < 196 then [1931,47,829,6961,83,547] else [23,233,73,113,17,37]) else (if r < 198 then [47,17,23,173,3767,409,79,761] else (if r < 199 then [23,17,53,61,22441,3109,75407,46769,67,331] else [19,41,17,23,163,109])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [1427,6563,43,53,29,797] else [29,3187,79,7757,593,113,563,853]) else (if r < 203 then [31,199,433,127,2711,61,5903,37,683,107] else (if r < 204 then [17,173,23,103,3701,347,43,283,1621,19,29,71] else [17,43,347,29,67,151,19,88843,191,37,89]))) else (if r < 207 then (if r < 206 then [73,71,19,14639,887,3079,33479,839] else [53,19,23,7523,241,61,11987,41,359,31]) else (if r < 208 then [17,53,113,41,79,71,14783,101,83269,29,32621,809,1009,2243,31] else (if r < 209 then [53,29,373,3673,4073,27509,107] else [19,107,29,17,349,109,523,3433])))) else (if r < 215 then (if r < 212 then (if r < 211 then [17,23,197,67,47,269,263,2157709] else [23,4219,157,17,19]) else (if r < 213 then [1637,919,37,2383,99559] else (if r < 214 then [17,541,47,139,23,37,7741,13567,59,199,19,449,61] else [19,17,151,47,17791,73,577,53,79]))) else (if r < 217 then (if r < 216 then [17,257,191,311,1847,107,12289,37,151,47,503] else [547,17,419,283,167,139,569,163,823,23]) else (if r < 218 then [103,139,97,10993,23,163,67,151] else (if r < 219 then [1231,139,19,179,29,31,25733,1907,37] else [19,37,47,31,23,7393,107,112997,617])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [113,19,5197,137,631,11783] else [1429,17,53,4283,419,67,34883,131,41]) else (if r < 223 then [31,23,17,1303,47,73,223,10853,79,61] else (if r < 224 then [37,149,107,12329,23,42611,19,4073,283,5939,4289] else [97,439,29,71,617,1097,4943,29303,641]))) else (if r < 227 then (if r < 226 then [47,631,113,43,19,53,431,181] else [17,23,389,37,809,337,29959,19]) else (if r < 228 then [41,29,71,151,251,163,67,37,19] else (if r < 229 then [23,3529,233,53,47] else [29,41,43,269,58321,71,67,263])))) else (if r < 235 then (if r < 232 then (if r < 231 then [17,71,89,137,53,37,31] else [17,701,137,10289]) else (if r < 233 then [61,17,379,19,31] else (if r < 234 then [107,1153,1721,5821,149,17,41,26881,127,67,29,89] else [17,71,23,43,307,47,383,719,19,131,1721]))) else (if r < 237 then (if r < 236 then [23,43,653,31,97,379,541,101,269,139] else [419,43]) else (if r < 238 then [41,17,97,131,691,29,573163] else (if r < 239 then [23,4751,139,1783,2341,62143,19,73523] else [17,73,157,19,71,1693])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [89,73,23,109,31,431,227] else [17,19,89,29,109,53,210437,1213,32839,67]) else (if r < 243 then [1367,1381,109,67,17,16927,157,23] else (if r < 244 then [107,3943,29,89,397,19,443,98893] else [17,101,71,1237,271,41,19]))) else (if r < 247 then (if r < 246 then [23,17,29,109,3067,37,50839,74611,18719] else [17,163,727,23,179]) else (if r < 248 then [23,53,19,173,31,137,29,13441,100823] else (if r < 249 then [47,41,3779,9403,28559,2969,149,48121,107,907] else [17,137,751,19,157,29,2713,104891,44383,37,14071])))) else (if r < 255 then (if r < 252 then (if r < 251 then [211,30431,1601,31,2477,373,18913,61,43] else [19,17,1777,8521,3407,1823,31,4253,307,2297,1597,47]) else (if r < 253 then [37,19,23,101,31,4603,67,151,563,3061,907,317] else (if r < 254 then [23,967,619,17,29,12841,113] else [53,61,467,541,73,251]))) else (if r < 257 then (if r < 256 then [37,10369,29,19,409,31,179,43,1097,3413,53,1423237] else [41,47,19,35809]) else (if r < 258 then [23,71,59,73,383,269,29,211,193,6803,67] else (if r < 259 then [19,47,23,61,5741,43,31,367,7069,3041,2887,109,54493,29,17,227] else [29,53,17,23,43,47881])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [19,10223,1031,227,84533,23,31,17] else [173,47,59,29,74887]) else (if r < 263 then [17,31,83,3257,29,359,151,23,73,61,37,59,53,16561,89] else (if r < 264 then [17,719,23,2027,79,41,2753,743,103] else [37,31,419,25703,53,56671,83]))) else (if r < 267 then (if r < 266 then [97,701,17209,92957,37,59] else [37,17,7753,59,23,131,281,13003]) else (if r < 268 then [457,191,73,311,59,23,257,31,3323,1597] else (if r < 269 then [19,37,17,73,131,41,31,241,1367,181,103,2969] else [17,59,233,37])))) else (if r < 275 then (if r < 272 then (if r < 271 then [431,263,41,389,31,7001] else [19,223,409,1091,83911,107,9319,257,367]) else (if r < 273 then [17,23,19,29,47,6203,61,59,53,43,83] else (if r < 274 then [167,31,139,73,17,321721] else [29,11311,19219,37,41,23,5081]))) else (if r < 277 then (if r < 276 then [281,2069,101,37,17,19,31,859,23] else [37,41,1361,19,23,19319,3621721]) else (if r < 278 then [157,101,31,31643,211,9199,337,19] else (if r < 279 then [19,151,1279,211,59,17] else [17,19,43,47,397,59,89,631,4133,27361,167,82471,7411,661])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [23,17,839,43,863,117251,24169] else [23,1831,61,113,83,31]) else (if r < 283 then [103,163,19,37,97,7211,23,113,787,31,17] else (if r < 284 then [23,17,83,71,193357] else [19,199,1223,23,47,29,181,10589,157]))) else (if r < 287 then (if r < 286 then [17,137,41,101,59,337,67,109,199,151] else [269,23,499,97,41,107,149,461]) else (if r < 288 then [19,29,23,73,47,59,6299,95527,1553,17,43] else (if r < 289 then [3989,673,1321,31,23,67,19] else [31,29,277,17,2267,101,563,457,857,281,43,103])))) else (if r < 295 then (if r < 292 then (if r < 291 then [587,467,311,1709,53,2017,23,79,43] else [53,1997,20521,13789,17]) else (if r < 293 then [19,2531,5119,47,1229] else (if r < 294 then [137,19,67,23,1627] else [359,4451,1223,47,157,29,31,96233,29753,14887]))) else (if r < 297 then (if r < 296 then [17,277,43,199,421,37,23,1663,6449,53,19,233] else [277,157,31,19,349,71,1559,47,23,179,5521,17]) else (if r < 298 then [29,17,5897,1031,18181,53,103] else (if r < 299 then [443,19,3041,151,239,2445721] else [29,19,131,10211])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [67,19,1367,41,2797,5077,853,29,21407,173,9103,37] else [17,1879,103,22937,37,73,839,29,191,307,4259263]) else (if r < 303 then [17,2089,89,97,43,2297,2383,53,4583,13691] else (if r < 304 then [19,67,17,163,131,12791,593] else [19,113,937,7069,73,83,263,239,607,10667,211,5927,811,59,43]))) else (if r < 307 then (if r < 306 then [199,19,31,50647,23,383] else [367,2551,59,29,37]) else (if r < 308 then [53,17,1777,79,23,1031,29] else (if r < 309 then [23,227,59,53,5431,19,149,967,61] else [29,19,17,4099,21803,149,23,179])))) else (if r < 315 then (if r < 312 then (if r < 311 then [23,73,769,257,41,17,61,1439,97,53] else [29,37,41,67,19,23,7980811,27611]) else (if r < 313 then [23,17,31,67,79,113,19,43,673,59,101,6607,199] else (if r < 314 then [43,59,3257,2707,29,1123] else [131,839,31,83,17,37,107]))) else (if r < 317 then (if r < 316 then [23,127,167,389,37,109,27191,883,229,5309,373,19] else [19,41,113,3637,17,317,3407,31,4561,29,173,419,37,23]) else (if r < 318 then [23,19,307,31,8747,5009,181,251,1571,142433,37] else (if r < 319 then [17,3371,37,659,29,41,40883,172001,1153,101,89,47] else [17,2143,887,31,8221,613])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [113,31,41,19,72493,17,74887] else [331,157,3181,31,23,283,4507,79,77617,15217,29]) else (if r < 323 then [3271,83,67,149,3637,619,31] else (if r < 324 then [23,43,11903,19] else [17,41,131,144899,127]))) else (if r < 327 then (if r < 326 then [23,97,167,79,547,29,173,307,373,73,41] else [59,3089,313,79,29947,449,199,29]) else (if r < 328 then [521,19,41,30313,57457,2953,1039,1693,17,757] else (if r < 329 then [149,227,71,31,167,3881,79,4903,661] else [17,6761,2749,79,61,659,149])))) else (if r < 335 then (if r < 332 then (if r < 331 then [59,17,23,31,2113,1597,15581,20897,83] else [37,103,8783,101,191,1531,41,1597]) else (if r < 333 then [17,31,1279,152953,23,317,2977231] else (if r < 334 then [23,149,109,709,643,53,79,2897,157,31,59,37,29] else [23,29,43,17,7919,29959,22247,59]))) else (if r < 337 then (if r < 336 then [41,67,1283,59,47,199,71,5179,19,198571,2549] else [787,61,19,6551,1129,33601,2239,59,17,41,1259,569729,131,34019]) else (if r < 338 then [17,19,31,41,761,43,173,8171,97,331,37,38713] else (if r < 339 then [31,29,37,47,97,239,15271,149,829,41] else [227,23,59,1091,17,79,61417,84067,71,43])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [19,1801,37,59,16661,211,151] else [17,89,59,71,53,41,29,41491,19]) else (if r < 343 then [379,47,17167,2347,919,53] else (if r < 344 then [19,193,433,31,47,5813,23] else [29,23,16433,9007,56509,227,542071,22963,499507,17,733517]))) else (if r < 347 then (if r < 346 then [151,19,103,683,373,563,31,41] else [23,37,29,19,211,1523,43,151,103,71,30911]) else (if r < 348 then [29,1097,839,1373,12953,37,191,23,17,41,130483,308291,277,1193,53,129229,31] else (if r < 349 then [113,157,59,37,647,43189,47,233] else [1571,89,103,31,2957,71])))) else (if r < 355 then (if r < 352 then (if r < 351 then [31,61,4919,18691,229,55217,181,19,17] else [26489,5419,5821]) else (if r < 353 then [1153,29,67,25057,9241,19] else (if r < 354 then [67,29,1543,6569,31,43,61,47,449,19] else [19,127,751,29,349,283,17,23,211,7477,100669]))) else (if r < 357 then (if r < 356 then [17,149,19,29,6329,41,67,43,2129,647,229] else [17,31,41,163,19,129097,89,73061,251,20333]) else (if r < 358 then [229,163,19,23,15641] else (if r < 359 then [19,31,61,43,929,30113] else [23,17,251,4099,61,19,53,47,1759,31])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [107,23,29,67,101,17,43,26711,183761] else [83,19,17,2311,239,59,29,400429,2143]) else (if r < 363 then [7723,113,71,919,673,281,19,3463,31,2017] else (if r < 364 then [53,283,2423,59,19,47293,5011,37] else [23,2371,67,79,137,73]))) else (if r < 367 then (if r < 366 then [109,13007,197,89,2393,19,127,114217,23,53] else [23,53,2113,1493,41,4177,59,31,149,97,127,4507,239,455761]) else (if r < 368 then [17,19,5077,2081,257,160751,59] else (if r < 369 then [43,173,199,53,17,41,29] else [839,449,19,113,1249,17,23,41,43,1451,947])))) else (if r < 375 then (if r < 372 then (if r < 371 then [19,17,23,31,139,113,409,53,1303,89,1223,263,157483,73] else [23,17,293,887,131,157,257,53]) else (if r < 373 then [41,79,31,61,1039,17,109] else (if r < 374 then [97,593,3259,131,1021,181,61,6947,19] else [313,19,2467,71,41,127,157,659,29]))) else (if r < 377 then (if r < 376 then [89,1289,53,162263,103,2036831] else [23,29,307,15541,61,7283,41,2339,17]) else (if r < 378 then [71,17,127,3709,271,257,37,3448043] else (if r < 379 then [17,1847,46307,1571,809,1090711] else [17,41,29,5059,179,94781,167])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [43,61,23,103,37,19,31,109,17,163] else [23,3271,9749,5507,293,677,19,2293]) else (if r < 383 then [23,79,173,43,433,182603,31,211,1389587,2339] else (if r < 384 then [37,19,53,17,31,463,73,137,85819,1637,151] else [53,23,1237,109,27407,1303,182803,17]))) else (if r < 387 then (if r < 386 then [19,61,17,1009,109,431,3121,311,173,103,20641,257,233,127,61417] else [67,241,307,223,283,331,73,41,15461,43]) else (if r < 388 then [1559,2383,97,3917,163,89,631,5081,1399] else (if r < 389 then [101,19,23,1009,149,457,79,3457,17] else [863,17,2683,457,751,971,43,223,1019])))) else (if r < 395 then (if r < 392 then (if r < 391 then [71,17,1933,67,23,12227,79,31,101863,191,29] else [23,19,37,43,191,41,1381,17,107,1109,401,53,53549,29,47]) else (if r < 393 then [109,229,131,37,29,41,677,5153,2381,17,107] else (if r < 394 then [17,3919,23,15439,67] else [31,29,3527,8647,47,523,149,3709,73]))) else (if r < 397 then (if r < 396 then [47,307,41,5153,89,63901,414629] else [19,43,8693,127,229,13103]) else (if r < 398 then [17,113,23,4513,19,43] else (if r < 399 then [31,37,2833,26953,7963,23] else [17,43,523,191,23,29,313,89])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [131,31,17,1129,2819,37,7901] else [17,43,137,41,313,37,173,199,67,919,19]) else (if r < 403 then [41,59,43,1307,1877,601,47,163,53,4451,139] else (if r < 404 then [151,19,2423,17,257,3863] else [23,3547,37,31,619,43,17,241,311,59]))) else (if r < 407 then (if r < 406 then [19,29,463,43,593,821,17,1201,11471,229] else [19,887,89,41,317,31]) else (if r < 408 then [31,347,59,47,137,29,53,1301,23,33773,9829,24517] else (if r < 409 then [23,73,41,311,109,29,53309] else [47,2887,349,1151,149])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,59,19,5233,15217,23,9721,167,47] else [37,953,17,3209,19,29,61,11827,23,18587,251,41,53,1279661]) else (if r < 413 then [19,23,107,61,17,271,41,37,487,98887,47,29] else (if r < 414 then [43,17,71,2917,29] else [29,43,37,17,61,127,103,397,367,1087]))) else (if r < 417 then (if r < 416 then [29,379,39241,17,103] else [19,17,4261,1759,71,139,173,5393,577,283]) else (if r < 418 then [3733,449,89,389,863,269,93997,569263] else (if r < 419 then [19,71,239,3457,46771,191,41,569,31,92899,139,61] else [29,47,23,79,5749,22469,17,41])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [37,23,31,1061,2239,181,2339,17,1039] else [3529,151,41,547,47,29,977,137,211,2239,17,6659,173,37]) else (if r < 423 then [17,43,4621,29,37,36307,61,3229,223,23] else (if r < 424 then [17,19,173,37,31,227,131,457] else [29,17,467,23,419,31,1847,773,193,151]))) else (if r < 427 then (if r < 426 then [23,17,269,257,1019,59,2029,83,41,151,6637] else [31,223,109,17,47,34589,439,29,19,35081,53,83,401,145601]) else (if r < 428 then [19,109,3299,17,61,1429,577,43,499,787,7559] else (if r < 429 then [47,263,911,193,97,10369,5659,53,124529,23,17] else [43,29,31,571,23,83,2683,229,12253,17,133103])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,97,3671,977,31,619,331,1361,168071,491] else [19,71,29,17,181,41,149,1609]) else (if r < 433 then [37,23,193,4241,17,113,29] else (if r < 434 then [29,53,19,41] else [257,109,23,1009,31,191,41,733,294347]))) else (if r < 437 then (if r < 436 then [23,29,53,139,83,66491,6113,131,31] else [457,73,41,821,8761,4909,2281]) else (if r < 438 then [29,101,89,50683,331,953] else (if r < 439 then [41,83,307,269,53,17,23] else [47,13451,43,40253,17,19])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [39983,191,79,41351] else [71,17,647,557,29,23039,131]) else (if r < 443 then [23,101,577,97,61,29,2999,3037,31,4157,293,19,1607,60271] else (if r < 444 then [17,151,467,277,79,19,157] else [23,107,439,47,101,149,71,41,79]))) else (if r < 447 then (if r < 446 then [29,23,151,9199,233,239,9103] else [41,3061,383,179,10837,359,43]) else (if r < 448 then [1109,71,53,61,277,43,2293] else (if r < 449 then [23,1543,863,17093,31] else [43,23,37,1123,17,89,3929,691,47,1747,29,193])))) else (if r < 455 then (if r < 452 then (if r < 451 then [229,109,107,31,571,3539,67,137,149,23,17,2113,577,515843] else [109,19,173,29,7237,3181,6133]) else (if r < 453 then [17,31,463,1499,59,11971,19,587,457] else (if r < 454 then [149,12659,29,1583,19,2389,71] else [61,139,2791,19,9413,7561,2633,349,67]))) else (if r < 457 then (if r < 456 then [1327,19,967,73,113,43,18583,2003] else [17,127,43,491,61,487,11311,21269,541,3433,103,26627]) else (if r < 458 then [239,1979,9901,101,61,23,107,29,17] else (if r < 459 then [47,421,727,89,109537] else [23,163,311,971,17,157,34919,43,41,29,1967107])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [17,37,311,3673,331,5939,59,53,107,17033,701,71,67,79] else [157,137,41,33329,17,109,5659,10313]) else (if r < 463 then [241,17,4073,59,631,31,179,19,2351] else (if r < 464 then [29,31,103,1801,19,16699,163,17,89] else [19,59,23,37,937,55661]))) else (if r < 467 then (if r < 466 then [41,19,23,199,1021,8039,251] else [41,491,31,23,97,379,17,107,43,5039]) else (if r < 468 then [31,1447,151,71,29,1319,173,3217,73,821,313,17,79,19] else (if r < 469 then [937,239,181,373,3259,311] else [29,1069,179,7681,23,4861,83,41,31])))) else (if r < 475 then (if r < 472 then (if r < 471 then [19,29,17,197,2531,2333,168769,16901] else [23,241,251,1663,19,89,47,73,70663,131,283,503]) else (if r < 473 then [61,191,31,17,953,397,126757,2003,20759] else (if r < 474 then [17,31,79,29,43,559201] else [617,1279,71,17,173,2753,1667,67883,29,5059]))) else (if r < 477 then (if r < 476 then [17,19,89,149,269,967,251,37] else [23,31,41,17,383,3109,67,3449,157,14561,193,643,313]) else (if r < 478 then [17,881,977,283,31,47,19,67,2267,37] else (if r < 479 then [23,97,17,167,307,61,3313,37] else [67,61,71,1871,353,40093,17,53,179,1423])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [19,89,397,229,113,5171,17,2591] else [17,23,31,397,1217,1181,19,9161,104161]) else (if r < 483 then [59,47,17,103,41,53,9041,386731,23,149,83] else (if r < 484 then [41,79,29,571,17,10939,127,19,167,113,23,73] else [73,4973,3571,277,41,12479,23,199,29,2609,67429]))) else (if r < 487 then (if r < 486 then [163,61,47,19,15601,14753] else [37,17,19,21881,67,53,83,233,223,449]) else (if r < 488 then [59,12919,31,853,797,53,97,131,43,28979,479,47,1879,773057,113] else (if r < 489 then [19,23,17,439,223,379,353,42589,79,59,709,1877] else [877,15439,19,43,503,29,163,17])))) else (if r < 495 then (if r < 492 then (if r < 491 then [59,17,41,31,761,829,2153,43,23,743,113,484153,4831,242887] else [197,211,151,137,3931,101,29129,47]) else (if r < 493 then [59,4289,61,17,23,1367,1051,79] else (if r < 494 then [79,17,23,47,19,29,42689,883,2069] else [29,12823,443,7219,61,701,47,149,109,163,503,1544729]))) else (if r < 497 then (if r < 496 then [59,17,43,821,5821,23,37,3019,29,14401] else [17,31,1523,179,5087,89899,193,83063,929]) else (if r < 498 then [17,53,107,109,229,36947,24179,73,181,22721,19,99251] else (if r < 499 then [17,2113,199,107,61,29,2087,211,8669] else [17,19,31,41,43,659,1459,59,101,56081,137,331])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [29,17,37,19,307,109,67,1607,18517,131,2437,12923,43] else [19,59,193,1087,857,5867,199,1237,17,29,71]) else (if r < 503 then [31,107,23,2647,83,17,5827,1223,71,43,2741,947,7351,40543,58699,37] else [19,7001,811,541,263,2137,463,57179,31,107,101,443867])) else (if r < 506 then (if r < 505 then [17,23,827,587,881,3229,277,53,29,193,31,3923] else [17,223,941,23,5813,5569,7417,53,131,29,263]) else (if r < 507 then [127,41,19,349,1423,1103,389,6959,269,16061,347,1039,3583] else (if r < 508 then [31,23,29,3947,2161,2351,157,499,67] else []))))
private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else 
  let r := q%509
  tryFactors q (if r < 260 then (if r < 120 then (if r < 60 then (if r < 20 then divisors0 r else (if r < 40 then divisors1 r else divisors2 r)) else (if r < 80 then divisors3 r else (if r < 100 then divisors4 r else divisors5 r))) else (if r < 180 then (if r < 140 then divisors6 r else (if r < 160 then divisors7 r else divisors8 r)) else (if r < 220 then (if r < 200 then divisors9 r else divisors10 r) else (if r < 240 then divisors11 r else divisors12 r)))) else (if r < 380 then (if r < 320 then (if r < 280 then divisors13 r else (if r < 300 then divisors14 r else divisors15 r)) else (if r < 340 then divisors16 r else (if r < 360 then divisors17 r else divisors18 r))) else (if r < 440 then (if r < 400 then divisors19 r else (if r < 420 then divisors20 r else divisors21 r)) else (if r < 480 then (if r < 460 then divisors22 r else divisors23 r) else (if r < 500 then divisors24 r else divisors25 r)))))

/-- Reconstruct a search boundary from its increasing prime prefix. -/
private def follow : State → List ℕ → State
  | s,[] => s
  | s,p::ps => follow (advance s (p,cost p)) ps

/-- Expand small rational upper approximations. Zero denotes the common
fallback price. All expanded prices are checked independently by offerOK. -/
private def quoteOffer (s : State) (k h cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Offer :=
  let fallback := (2*unit+h-1)/h
  let denom := h*scale
  let expand := fun a => if a=0 then fallback else (a*unit+denom-1)/denom
  ⟨k,h,if cutoff=0 then h else cutoff,expand three,
    s.free.map fun p => (p,expand ((overrides.lookup p).getD 0))⟩

/-- Encode the audit ceiling by its small multiple of the standard bound. -/
private def quote (s : State) (start multiple cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Option Offer :=
  some (quoteOffer s (if start=0 then massCut s else start)
    (multiple*threshold s+1) cutoff scale three overrides)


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

private theorem replay (front : List State) (proved : proofsFor front) (pick : State → Option Offer) (s : State)
    (done : smartWalk witness pick (fun t => front.contains t) 25 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 25 s done C ha Q fit

private def state0 : State := follow initial [311,8191,31231,524287]
private def state1 : State := follow initial [311,8191,31231]
private def pick1 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2185 then (quote s 524287 12 0 4 261 [(37,116),(311,161),(8191,194),(31231,11)]) else none
private def state2 : State := follow initial [311,8191,37591,131071,499711,524287,1048447,2096893,2147483647]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3726 then (quote s 12883310591 2 0 2 18 [(37591,8),(131071,14),(9946247743,12)]) else none
private def state3 : State := follow initial [311,8191,37591,131071,499711,524287,1048447,2096893]
private def pick3 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1871 then (quote s 7390691327 2 0 2 8 [(311,14),(37591,11),(131071,11),(499711,7),(2096893,9)]) else none
private def state4 : State := follow initial [311,8191,37591,131071,499711,524287,1048447,4194271,4811647,33554167]
private def pick4 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2046 then (quote s 0 4 0 2 0 [(311,26),(499711,12),(1048447,43),(4811647,8),(3221219327,29)]) else none
private def state5 : State := follow initial [311,8191,37591,131071,499711,524287,1048573,4194271,4811647,33554167]
private def state6 : State := follow initial [311,8191,37591,131071,499711,524287]
private def pick6 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1030 then (quote s 0 2 0 2 7 [(311,7),(499711,13),(4194271,24)]) else none
private def state7 : State := follow initial [311,8191,37591,131071,524287,786431]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3154 then (quote s 4811647 12 0 2 0 [(61,220),(37591,27),(524287,105),(4194271,53)]) else none
private def state8 : State := follow initial [311,8191,37591,131071,524287,955391,1048447,1048573]
private def state9 : State := follow initial [311,8191,37591,131071,524287,955391]
private def pick9 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3023 then (quote s 1048573 2 0 2 0 [(61,7),(37591,12),(131071,13),(955391,15)]) else 
  if tag=3650 then (quote s 0 4 0 2 0 [(61,63),(524287,30),(4194271,15)]) else none
private def state10 : State := follow initial [311,8191,37591,131071]
private def pick10 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=515 then (quote s 955391 4 0 4 0 [(8191,147),(37591,32),(131071,37)]) else 
  if tag=243 then (quote s 0 2 0 4 0 [(8191,50),(37591,11),(131071,13),(955391,14)]) else 
  if tag=4081 then (quote s 2096893 2 0 2 10 [(61,8),(37591,13),(131071,14),(524287,9),(1048447,5)]) else 
  if tag=3099 then (quote s 4194271 2 0 2 10 [(61,12),(37591,20),(1048447,6),(1048573,8)]) else 
  if tag=3176 then (quote s 6291437 4 0 2 23 [(61,60),(311,6),(2096893,16),(4194271,15),(4811647,9)]) else none
private def state11 : State := follow initial [311,8191,37591]
private def pick11 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2927 then (quote s 0 12 0 2 0 [(8191,83),(37591,18),(227651,95),(524287,83)]) else 
  if tag=1430 then (quote s 0 4 0 2 36 [(311,15),(8191,27),(37591,6),(524287,27)]) else none
private def state12 : State := follow initial [311,8191,46027,131071,262111]
private def state13 : State := follow initial [311,8191,46027,131071]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=571 then (quote s 0 4 0 2 45 [(61,5),(8191,34),(131071,9),(524287,34)]) else 
  if tag=280 then (quote s 0 4 0 16 0 [(61,459),(195071,294),(4194271,110)]) else none
private def state14 : State := follow initial [311,8191,48767,131071,184111]
private def state15 : State := follow initial [311,8191,48767,131071,262111]
private def pick15 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2246 then (quote s 0 4 0 2 0 [(61,56),(1472893,38),(4194271,14)]) else none
private def state16 : State := follow initial [311,8191,48767]
private def pick16 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13515 then (quote s 0 2 0 4 0 [(37,21),(311,21),(8191,29),(48767,10),(524287,29)]) else 
  if tag=1467 then (quote s 0 4 0 2 0 [(48767,20),(131071,15),(736447,41),(1048447,29)]) else none
private def state17 : State := follow initial [311,8191]
private def pick17 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11818 then (quote s 262111 4 524286 2 16 [(61,26),(8191,12)]) else 
  if tag=1162 then (quote s 195071 2 524286 256 937 [(127,708),(311,708),(8191,2127),(72223,545)]) else 
  if tag=6059 then (quote s 195071 2 524286 2 6 [(8191,17),(75883,7)]) else 
  if tag=16094 then (quote s 195071 2 524286 4 15 [(61,19),(127,12),(311,12),(8191,35)]) else 
  if tag=10345 then (quote s 262111 2 524286 2 11 [(8191,7),(72223,6)]) else 
  if tag=8309 then (quote s 262111 4 524286 2 19 [(37,6),(127,6),(8191,14),(75883,23)]) else 
  if tag=5249 then (quote s 195071 4 524286 2 13 [(61,20),(8191,37)]) else 
  if tag=4881 then (quote s 0 2 524286 2 0 [(61,10),(8191,19)]) else 
  if tag=7746 then (quote s 524221 4 524286 2 23 [(311,10),(131071,5)]) else 
  if tag=512 then (quote s 0 12 524286 2 0 [(61,63),(8191,120),(131071,8)]) else 
  if tag=13243 then (quote s 0 2 0 2 15 [(75883,19),(524287,11)]) else 
  if tag=7284 then (quote s 0 4 0 2 33 [(75883,43),(131071,7),(524287,25)]) else none
private def state18 : State := follow initial [311]
private def state19 : State := follow initial [383,1523,15391,30781,131071,524287]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2365 then (quote s 4194271 4 0 2 0 [(61,33),(383,28),(1523,28),(524287,16)]) else 
  if tag=4020 then (quote s 4666471 2 0 4 0 [(61,44),(383,14),(1523,14),(524287,21),(4194271,11)]) else 
  if tag=80 then (quote s 0 2 0 2 0 [(61,14),(1523,18),(131071,7),(1568767,9)]) else none
private def state20 : State := follow initial [383,1523,15391,31231]
private def state21 : State := follow initial [383,1523]
private def state22 : State := follow initial [383,1531,9397,499711]
private def state23 : State := follow initial [383,1531,9397]
private def pick23 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=89 then (quote s 1910687 2 0 2 5 [(13,5),(61,8),(1531,20),(9397,13),(1048573,5)]) else none
private def state24 : State := follow initial [383,1531,14207,31231,131071,909247,4194271,33554167]
private def state25 : State := follow initial [383,1531,14207,48991]
private def state26 : State := follow initial [383,1531,14207]
private def state27 : State := follow initial [383,1531,15391,30781,131071,246247,499711,4194271,63963007]
private def pick27 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1323 then (quote s 0 2 0 4 19 [(127,28),(1531,38),(4194271,19)]) else none
private def state28 : State := follow initial [383,1531,15391,30781,131071,246247,524287,3135487,67108351,100335583]
private def pick28 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1903 then (quote s 805304831 2 2147483646 2 7 [(61,14),(127,5),(246247,7),(524287,8)]) else 
  if tag=1324 then (quote s 1512941567 2 2147483646 2 5 [(61,14),(127,7),(524287,5)]) else 
  if tag=2876 then (quote s 0 2 0 2 10 [(127,14),(524287,8),(100335583,6),(480674143,15)]) else none
private def state29 : State := follow initial [383,1531,15391,30781,131071,246247,524287,3135487]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=10 then (quote s 180252803 2 0 2 7 [(61,9),(127,6),(246247,9),(524287,6),(3135487,6),(67108351,16)]) else none
private def state30 : State := follow initial [383,1531,15391,30781,131071,246247,524287,4194271,16777183,33554167]
private def state31 : State := follow initial [383,1531,15391,30781,131071,246247,524287]
private def pick31 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1217 then (quote s 31981567 4 0 2 0 [(61,14),(127,26),(1531,11),(131071,38),(5909927,23)]) else 
  if tag=3410 then (quote s 18665951 2 0 2 10 [(127,11),(1531,6),(131071,16),(246247,5),(7995391,5),(16777183,5)]) else 
  if tag=475 then (quote s 49938431 2 0 4 21 [(127,14),(1531,17),(131071,42),(246247,12),(16777183,14)]) else none
private def state32 : State := follow initial [383,1531,15391,30781,131071,499711,524287]
private def pick32 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2464 then (quote s 33292033 4 0 2 0 [(127,13),(1531,13),(131071,37),(499711,39),(738743,14)]) else none
private def state33 : State := follow initial [383,1531,15391,30781,131071]
private def state34 : State := follow initial [383,1531,15391,30781]
private def state35 : State := follow initial [383,1531,15391,31231,131071]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1369 then (quote s 2001564703 4 2147483646 16 0 [(127,115),(492511,121),(749543,40),(1048573,227)]) else none
private def state36 : State := follow initial [383,1531,15391,31231]
private def pick36 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1543 then (quote s 492511 2 524286 2 10 []) else none
private def state37 : State := follow initial [383,1531,15391,48767]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3856 then (quote s 0 4 0 2 0 [(61,15),(48767,38),(123127,30),(131071,28)]) else none
private def state38 : State := follow initial [383,1531,15391,48991,123127]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1895 then (quote s 195071 4 524286 2 17 [(61,26),(48991,5)]) else 
  if tag=3342 then (quote s 0 4 0 2 0 [(48991,51),(123127,20),(131071,19),(499711,20)]) else none
private def state39 : State := follow initial [383,1531,18371,31231,73483,131071,524287,587863]
private def state40 : State := follow initial [383,1531,18371,37591]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=104 then (quote s 0 2 0 2 0 [(61,13),(524287,6),(2405791,21)]) else none
private def state41 : State := follow initial [383,1531]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=451 then (quote s 48991 2 131070 2 5 [(13,5),(37,5),(127,5),(1531,9)]) else 
  if tag=2520 then (quote s 492511 4 524286 2 19 [(61,28),(48991,5)]) else 
  if tag=5013 then (quote s 246271 4 524286 2 19 [(13,16),(15493,19),(48991,5)]) else 
  if tag=2827 then (quote s 0 12 524286 2 68 [(61,94),(48991,13),(131071,12)]) else none
private def state42 : State := follow initial [383,1663,6143]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1463 then (quote s 7995391 4 0 2 0 [(61,24),(383,31),(6143,30)]) else 
  if tag=3834 then (quote s 15990781 2 0 2 0 [(127,5),(383,16),(1663,8),(6143,16)]) else 
  if tag=282 then (quote s 0 4 0 2 0 [(127,8),(383,40),(1663,19),(6143,40)]) else none
private def state43 : State := follow initial [383,1663,7103,98047,131071]
private def state44 : State := follow initial [383,1663,7103]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1415 then (quote s 1048573 2 0 256 0 [(61,562),(127,926),(383,2861),(1663,1731),(131071,1070)]) else 
  if tag=2241 then (quote s 6758431 2 0 2 0 [(1663,10),(499711,9),(1568767,11),(4194271,16)]) else none
private def state45 : State := follow initial [383,1663,8191,31231,131071,1048447,2096893,25100287,50200573]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3841 then (quote s 2147483647 4 0 2 38 [(37,11),(127,33),(1663,8),(31231,8),(131071,10),(2096893,21),(50200573,20)]) else 
  if tag=551 then (quote s 2409627503 4 0 2 32 [(37,15),(127,45),(1663,11),(31231,11),(131071,13),(2096893,28),(50200573,7)]) else none
private def state46 : State := follow initial [383,1663,8191,31231,131071,1048447,2096893,25100287,54493183]
private def pick46 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2573 then (quote s 2030764543 4 2147483646 4 28 [(37,23),(127,39),(31231,10),(131071,12),(2096893,25),(54493183,19)]) else 
  if tag=16 then (quote s 0 2 0 2 0 [(37,13),(127,22),(31231,6),(131071,7),(54493183,11)]) else none
private def state47 : State := follow initial [383,1663,8191,31231,131071,1048447,2096893,25100287,67108351]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=377 then (quote s 653918207 4 2147483646 16 321 [(37,149),(127,118),(31231,118),(2096893,55),(67108351,120)]) else 
  if tag=1727 then (quote s 931135487 2 2147483646 2 9 [(127,9),(31231,11),(2096893,5)]) else none
private def state48 : State := follow initial [383,1663,8191,31231,131071,1048447,2096893]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2767 then (quote s 67108351 2 0 2 9 [(37,10),(127,8),(383,8),(1663,9),(131071,7)]) else 
  if tag=2050 then (quote s 163479551 2 0 4 40 [(37,23),(127,15),(1663,15),(31231,12),(131071,13),(2096893,14),(25100287,11)]) else 
  if tag=504 then (quote s 67108351 2 0 2 9 [(37,14),(127,11),(383,9),(31231,5),(131071,10),(54493183,6)]) else 
  if tag=2180 then (quote s 0 2 0 2 12 [(37,13),(127,10),(383,8),(1663,13),(31231,5),(67108351,7)]) else 
  if tag=978 then (quote s 163479551 2 0 2 12 [(127,7),(1663,11),(2096893,7),(67108351,14)]) else 
  if tag=1079 then (quote s 153976831 2 0 2 15 [(37,10),(127,6),(31231,7),(2096893,6),(54493183,7),(67108351,11)]) else none
private def state49 : State := follow initial [383,1663,8191,31231,131071,1048447,3405823,4194271]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=585 then (quote s 931135487 2 2147483646 2 11 [(127,7),(31231,7),(3405823,7),(4194271,7)]) else none
private def state50 : State := follow initial [383,1663,8191,31231,131071,1048447]
private def pick50 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15678 then (quote s 14435327 12 0 2 44 [(37,69),(127,53),(383,156),(31231,38),(131071,66),(1048447,21)]) else 
  if tag=6915 then (quote s 14435327 12 0 2 38 [(37,56),(127,36),(383,128),(1663,59),(31231,32),(1048447,17),(4194271,96)]) else 
  if tag=7981 then (quote s 0 12 0 2 0 [(37,31),(127,13),(383,159),(1663,74),(1048447,22),(4194271,119),(11992703,6)]) else 
  if tag=8983 then (quote s 0 4 0 2 0 [(383,45),(1663,21),(4194271,33)]) else none
private def state51 : State := follow initial [383,1663,8191,31231,131071]
private def pick51 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=4240 then (quote s 3405823 2 0 2 7 [(37,7),(127,8),(383,7),(1663,8),(31231,5),(131071,26)]) else 
  if tag=891 then (quote s 33292033 4 0 2 0 [(37,7),(127,6),(383,6),(1663,34),(8191,9),(131071,28),(749543,38)]) else 
  if tag=223 then (quote s 25100287 2 0 2 0 [(37,10),(127,8),(1663,14),(31231,10),(131071,15)]) else 
  if tag=15276 then (quote s 50200573 2 0 2 0 [(1663,23),(8191,6),(131071,19)]) else 
  if tag=8691 then (quote s 36977503 2 0 2 0 [(1663,16),(131071,13),(780287,5),(25100287,17)]) else 
  if tag=9063 then (quote s 33292033 12 0 4 0 [(37,163),(127,22),(1663,195),(8191,62),(31231,124),(131071,158),(25100287,211)]) else 
  if tag=12502 then (quote s 14435327 2 0 2 8 [(37,8),(127,7),(8191,7),(31231,7),(1568767,10),(4194271,15)]) else 
  if tag=11023 then (quote s 0 4 0 2 0 [(1663,33),(8191,9),(131071,27),(780287,9),(25100287,36)]) else none
private def state52 : State := follow initial [383,1663,8191,31231,195071,524287,1048447]
private def pick52 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2913 then (quote s 12484543 2 0 2 0 [(37,6),(383,16),(31231,6),(524287,24)]) else none
private def state53 : State := follow initial [383,1663,8191,31231,262111,524221,524287]
private def pick53 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4033 then (quote s 16777183 4 0 2 0 [(37,19),(383,55),(1663,26),(31231,19),(780287,7)]) else 
  if tag=2386 then (quote s 16777183 4 0 2 0 [(37,20),(127,5),(383,58),(1663,27),(31231,20)]) else 
  if tag=224 then (quote s 14435327 2 0 2 7 [(37,9),(127,7),(383,27),(31231,9)]) else none
private def state54 : State := follow initial [383,1663,8191,31231,262111,524287]
private def state55 : State := follow initial [383,1663,8191,31231,262111]
private def state56 : State := follow initial [383,1663,8191,31231]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3528 then (quote s 524287 4 0 2 41 [(37,10),(127,7),(383,26),(1663,13),(8191,31)]) else 
  if tag=1647 then (quote s 524287 4 0 2 0 [(37,12),(127,8),(383,33),(1663,16),(8191,38)]) else 
  if tag=534 then (quote s 906943 12 0 2 29 [(37,9),(127,28),(383,85),(1663,53),(8191,127),(31231,6),(524287,127)]) else 
  if tag=75 then (quote s 1048447 4 0 2 0 [(127,11),(383,35),(1663,22),(524287,52)]) else 
  if tag=3337 then (quote s 0 4 0 2 8 [(127,10),(1663,19),(8191,45),(524287,45)]) else 
  if tag=3812 then (quote s 1048573 2 0 2 0 [(127,7),(383,19),(1663,11),(1048447,14)]) else 
  if tag=2260 then (quote s 0 12 0 2 0 [(383,111),(1663,51),(524287,166),(1048447,83)]) else 
  if tag=2902 then (quote s 1048573 2 0 4 0 [(127,14),(383,41),(1663,25),(1048447,31)]) else 
  if tag=1964 then (quote s 0 4 0 16 0 [(127,108),(383,370),(1663,236),(1048447,277)]) else 
  if tag=1624 then (quote s 0 4 0 16 0 [(127,119),(383,405),(1663,258),(1048447,303)]) else none
private def state57 : State := follow initial [383,1663,8191,36767,131071,262111,524287,4194271]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3100 then (quote s 16777183 4 0 2 0 [(37,24),(61,29),(127,8),(1663,17),(36767,12),(262111,24),(4194271,28)]) else 
  if tag=3367 then (quote s 19396213 2 0 2 0 [(61,18),(127,5),(1663,11),(36767,8),(4194271,17)]) else 
  if tag=701 then (quote s 0 4 0 2 0 [(61,38),(127,10),(1663,22),(36767,14),(4194271,36)]) else 
  if tag=2313 then (quote s 0 4 2147483646 2 0 [(37,29),(262111,18),(6758431,15),(7995391,56)]) else none
private def state58 : State := follow initial [383,1663,8191,36767,131071,262111,524287]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3127 then (quote s 8971147 2 0 2 0 [(37,7),(61,13),(127,5),(1663,9),(131071,5),(262111,7),(524287,17)]) else 
  if tag=2056 then (quote s 16777183 4 0 2 0 [(37,28),(61,34),(127,13),(36767,13),(131071,20),(262111,28)]) else 
  if tag=596 then (quote s 0 12 0 2 0 [(37,55),(127,19),(1663,38),(131071,43),(262111,52),(524287,123),(7995391,129)]) else 
  if tag=3865 then (quote s 19396213 2 0 2 0 [(61,22),(127,8),(36767,9),(131071,13)]) else none
private def state59 : State := follow initial [383,1663,8191,36767,131071,262111]
private def state60 : State := follow initial [383,1663,8191,36767,131071,499711,524287,1048447,1048573,2096893,63963007]
private def pick60 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3307 then (quote s 2046816223 2 2147483646 2 0 [(127,8),(1048573,15)]) else 
  if tag=240 then (quote s 0 2 2147483646 16 0 [(127,63),(1663,35),(36767,35),(1048573,125)]) else none
private def state61 : State := follow initial [383,1663,8191,36767,131071,499711,524287,1048447,1048573,2096893]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2688 then (quote s 2147477503 2 2147483646 2 0 [(127,10),(1663,5),(36767,5)]) else 
  if tag=1038 then (quote s 0 2 0 2 0 [(37,14),(127,20),(36767,8),(131071,5),(499711,5),(1048573,7),(54493183,8)]) else none
private def state62 : State := follow initial [383,1663,8191,36767,131071]
private def pick62 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4012 then (quote s 524287 4 0 2 0 [(127,13),(1663,28),(8191,64),(131071,16)]) else 
  if tag=1384 then (quote s 1048447 12 0 2 0 [(37,21),(61,44),(127,48),(1663,81),(36767,10),(131071,52),(524287,208)]) else 
  if tag=288 then (quote s 1689607 4 0 2 0 [(37,10),(61,18),(127,13),(1663,28),(36767,6),(131071,23),(524287,6),(1048447,45)]) else 
  if tag=3391 then (quote s 2096893 4 0 2 0 [(37,13),(61,25),(127,18),(1663,38),(36767,7),(131071,31)]) else 
  if tag=4006 then (quote s 2293111 4 0 2 0 [(61,20),(127,11),(1663,47),(36767,8),(131071,38)]) else 
  if tag=2094 then (quote s 6758431 2 0 2 0 [(1663,12),(499711,10),(4194271,19)]) else none
private def state63 : State := follow initial [383,1663,8191,37591,75181,1048447]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=945 then (quote s 12984703 2 0 2 5 [(61,15),(383,18),(1663,9)]) else none
private def state64 : State := follow initial [383,1663,8191,37591,75181]
private def pick64 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3626 then (quote s 12984703 4 0 2 7 [(61,45),(1663,26),(8191,8),(1568767,28)]) else 
  if tag=1194 then (quote s 7995391 2 0 2 0 [(61,10),(383,9),(1663,7),(4811581,22)]) else 
  if tag=146 then (quote s 0 4 0 4 23 [(61,74),(383,95),(8191,9),(9623161,31)]) else none
private def state65 : State := follow initial [383,1663,8191,37591,79823,524287]
private def state66 : State := follow initial [383,1663,8191,37591,98047,499711,524287]
private def state67 : State := follow initial [383,1663,8191,37591,98047,524287,1048447,1048573]
private def state68 : State := follow initial [383,1663,8191,37591,98047,524287]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=4431 then (quote s 1048573 2 0 256 1205 [(61,948),(1663,2225),(37591,1575),(524287,1205)]) else 
  if tag=676 then (quote s 3405823 2 0 16 67 [(61,98),(37591,162),(98047,42),(524287,47),(1048447,58)]) else 
  if tag=2028 then (quote s 3405823 2 0 4 17 [(61,25),(37591,41),(98047,11),(1048573,15)]) else 
  if tag=2595 then (quote s 4811647 2 0 2 9 [(61,18),(1663,6),(37591,5),(98047,7),(524287,9),(2096893,6)]) else 
  if tag=3179 then (quote s 4811647 2 0 2 11 [(61,16),(37591,5),(98047,7),(524287,8),(1048447,9)]) else 
  if tag=9537 then (quote s 0 12 0 2 80 [(61,92),(37591,152),(98047,30),(1048573,37)]) else 
  if tag=3287 then (quote s 0 12 0 2 82 [(61,137),(1663,35),(98047,35),(524287,65),(2096893,36),(4811647,19)]) else 
  if tag=8395 then (quote s 0 4 0 2 30 [(61,37),(98047,16),(524287,18),(1048447,18),(4811647,6)]) else 
  if tag=14316 then (quote s 9412511 4 0 2 27 [(37591,18),(524287,30),(2096893,14),(7995391,31)]) else none
private def state69 : State := follow initial [383,1663,8191,37591,98047]
private def state70 : State := follow initial [383,1663,8191,37591,131071,196583]
private def state71 : State := follow initial [383,1663,8191,37591,131071,262111,374783]
private def pick71 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=387 then (quote s 23986111 2 0 2 0 [(383,24),(1663,11),(131071,9)]) else none
private def state72 : State := follow initial [383,1663,8191,37591,131071,262111,524221,1495231]
private def state73 : State := follow initial [383,1663,8191,37591,131071,262111,524221,1568767,4194271]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=940 then (quote s 14434943 4 0 2 0 [(61,37),(1663,17),(37591,14),(1568767,19),(4194271,28)]) else 
  if tag=2708 then (quote s 15990781 4 0 2 8 [(1663,29),(37591,6),(1568767,31),(4194271,47),(7995391,9)]) else 
  if tag=2958 then (quote s 0 4 0 2 0 [(61,34),(1663,20),(1568767,22),(4194271,32),(14434943,5)]) else none
private def state74 : State := follow initial [383,1663,8191,37591,131071,262111,524221,1568767]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1310 then (quote s 14434943 2 0 4 0 [(61,45),(37591,18),(131071,17),(1568767,23)]) else 
  if tag=2694 then (quote s 191389573 2 0 2 11 [(61,6),(37591,27),(524221,5),(1568767,7)]) else 
  if tag=3979 then (quote s 15990781 4 0 2 25 [(1663,25),(131071,20),(1568767,27),(4811647,22),(7995391,8)]) else 
  if tag=1073 then (quote s 383729771 2 2147483646 2 8 [(61,11),(524221,5),(3405823,5),(4811647,8),(50200543,5),(67108351,20)]) else 
  if tag=512 then (quote s 0 4 2147483646 2 0 [(7995391,38),(14434943,42),(67108351,18)]) else none
private def state75 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,4811647,54493183,200800771]
private def state76 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,4811647,54493183]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=295 then (quote s 602331077 4 2147483646 2 24 [(61,32),(383,12),(131071,12),(1048573,20)]) else none
private def state77 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,4811647,67108351,163053823,536866807]
private def state78 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,4811647,67108351]
private def pick78 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1450 then (quote s 2147483647 2 0 256 0 [(61,1744),(383,1025),(4811647,903),(67108351,841),(100650623,2633)]) else 
  if tag=3543 then (quote s 587020933 2 2147483646 2 0 [(61,9),(1048573,9),(489161471,10)]) else 
  if tag=2344 then (quote s 0 4 2147483646 2 0 [(61,25),(1048573,24),(653918207,20)]) else 
  if tag=1501 then (quote s 13615448981503 4 0 2 0 [(61,30),(383,27),(1663,28),(1048573,12),(4811647,15),(1610409967,20)]) else 
  if tag=2372 then (quote s 21424894200967 4 0 4 0 [(61,93),(383,58),(1663,55),(4811647,46),(1610409967,27)]) else none
private def state79 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,6291437,25100287]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=460 then (quote s 73377631 4 2147483646 2 0 [(61,8),(37591,47),(6291437,36),(67108351,27)]) else none
private def state80 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,6291437]
private def pick80 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3581 then (quote s 163053823 2 0 2 0 [(383,7),(37591,17),(262111,7),(6291437,13),(67108351,10)]) else none
private def state81 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391,14434943,54493183]
private def pick81 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=465 then (quote s 230959087 2 0 16 0 [(383,69),(262111,69),(7995391,214),(14434943,60)]) else none
private def state82 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391,14434943,67108351]
private def pick82 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3668 then (quote s 230959087 2 0 4 0 [(383,15),(262111,15),(7995391,46),(14434943,13),(67108351,22)]) else 
  if tag=136 then (quote s 230959087 12 2147483646 2 0 [(1048573,20),(7995391,164),(14434943,46),(67108351,78),(163053823,33)]) else 
  if tag=785 then (quote s 401554051 4 2147483646 4 0 [(1048573,17),(67108351,66),(230959087,77),(255852511,70)]) else none
private def state83 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391,15990781,25100287]
private def state84 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391,15990781,54493183,67108351]
private def state85 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391,25100287,50200573,54493183,67108351,255852511,307945471]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1074 then (quote s 0 4 2147483646 2 26 [(1048573,27),(50200573,22),(307945471,8)]) else none
private def state86 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391,25100287,50200573,54493183,67108351]
private def pick86 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1884 then (quote s 536866807 2 2147483646 2 12 [(1048573,8),(50200573,7),(67108351,9),(511705021,16)]) else 
  if tag=173 then (quote s 0 4 2147483646 2 17 [(1048573,19),(50200573,17),(511705021,40)]) else none
private def state87 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573,7995391]
private def pick87 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1554 then (quote s 67108351 4 0 4 0 [(383,62),(1663,29),(131071,32),(262111,19),(7995391,58),(14434943,64)]) else 
  if tag=2393 then (quote s 100650623 2 0 4 26 [(383,22),(1663,21),(37591,23),(131071,18),(262111,9),(15990781,17)]) else 
  if tag=961 then (quote s 200800771 2 0 2 12 [(383,8),(37591,19),(131071,7),(262111,8),(15990781,6),(54493183,6)]) else 
  if tag=486 then (quote s 163479551 4 2147483646 2 33 [(383,14),(1663,11),(37591,34),(262111,12),(1048573,5),(15990781,21),(67108351,20)]) else 
  if tag=3961 then (quote s 67108351 4 0 2 43 [(1663,18),(37591,22),(131071,7),(262111,24),(7995391,27)]) else 
  if tag=2907 then (quote s 95944691 2 0 4 33 [(37591,21),(262111,31),(7995391,25),(54493183,10)]) else 
  if tag=3532 then (quote s 100650623 2 0 4 20 [(37591,34),(131071,12),(7995391,41),(54493183,13)]) else 
  if tag=1569 then (quote s 163479551 2 0 2 8 [(1663,7),(37591,16),(7995391,19),(67108351,9)]) else 
  if tag=888 then (quote s 100650623 2 0 2 8 [(37591,15),(7995391,18),(54493183,7),(67108351,9)]) else 
  if tag=2723 then (quote s 0 4 2147483646 2 0 [(37591,39),(1048573,6),(7995391,47),(67108351,23),(100650623,8)]) else 
  if tag=962 then (quote s 0 4 2147483646 2 0 [(37591,37),(1048573,6),(7995391,44),(67108351,21),(100650623,7)]) else 
  if tag=3701 then (quote s 0 2 0 2 0 [(37591,17),(7995391,21),(67108351,10)]) else none
private def state88 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1048573]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3186 then (quote s 25100287 2 0 4 13 [(61,43),(383,13),(1663,26),(37591,10),(131071,21)]) else 
  if tag=1514 then (quote s 200800771 2 0 4 23 [(61,24),(383,16),(1663,16),(131071,25),(262111,16),(1048573,11),(4811647,11)]) else 
  if tag=2998 then (quote s 14434943 4 0 2 10 [(383,74),(37591,6),(131071,28),(262111,10)]) else 
  if tag=3477 then (quote s 0 12 0 4 69 [(383,385),(1663,177),(131071,144),(262111,28),(18344407,35)]) else 
  if tag=1501 then (quote s 31981567 2 0 2 5 [(61,6),(1663,16),(37591,6),(131071,13),(262111,5),(25100287,17)]) else 
  if tag=2855 then (quote s 0 4 0 2 0 [(1663,30),(131071,25),(25100287,33),(27516611,15)]) else 
  if tag=3146 then (quote s 0 4 0 2 11 [(1663,37),(37591,7),(131071,30),(262111,9),(25100287,40)]) else 
  if tag=3099 then (quote s 511701181 12 2147483646 2 0 [(1048573,53),(100650623,71),(163053823,87),(255850591,14)]) else none
private def state89 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1495231,3405823]
private def state90 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1495231,4194271,11961847]
private def state91 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1495231]
private def pick91 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1471 then (quote s 23923693 4 0 4 67 [(1663,64),(131071,52),(262111,12),(4811647,53),(16777183,16)]) else 
  if tag=3334 then (quote s 28869881 4 0 2 16 [(1663,43),(131071,35),(262111,7),(16777183,10),(23923693,12)]) else none
private def state92 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,3145721]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1205 then (quote s 12984703 12 0 16 0 [(61,1175),(1663,547),(37591,450),(131071,444),(1568767,594),(3145721,148)]) else none
private def state93 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,3405823,4811647]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3840 then (quote s 191865251 4 2147483646 4 42 [(61,51),(524287,25),(3405823,18),(4811647,29),(50200543,15),(67108351,87)]) else 
  if tag=1311 then (quote s 51539607551 2 0 2 13 [(262111,9),(524287,6),(1568767,20),(3405823,6),(536866807,7),(2147483647,9)]) else none
private def state94 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,3405823,7995391]
private def pick94 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1830 then (quote s 67108351 4 0 4 91 [(37591,41),(131071,13),(262111,33),(7995391,49),(16777183,57)]) else 
  if tag=2168 then (quote s 0 4 2147483646 2 0 [(7995391,42),(14434943,46),(67108351,20)]) else 
  if tag=1479 then (quote s 100650623 2 0 2 13 [(37591,16),(15990781,12),(67108351,9)]) else 
  if tag=2992 then (quote s 100663097 2 0 2 5 [(37591,15),(7995391,17),(67108351,9)]) else 
  if tag=1877 then (quote s 0 4 2147483646 2 0 [(37591,35),(7995391,42),(67108351,20),(100650623,7)]) else 
  if tag=18 then (quote s 0 4 2147483646 2 0 [(37591,35),(7995391,42),(67108351,20)]) else none
private def state95 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,4194271,4811647,16777183]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3905 then (quote s 326959103 2 2147483646 2 13 [(61,12),(1663,8),(1568767,7),(4811647,8),(33554167,11)]) else none
private def state96 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,4194271,4811647]
private def state97 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,4194271,7995391,14434943,16777183]
private def pick97 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=883 then (quote s 54493183 2 0 4 0 [(7995391,41),(14434943,45),(33554167,10)]) else 
  if tag=1674 then (quote s 0 12 2147483646 2 0 [(7995391,175),(14434943,194)]) else none
private def state98 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,4194271,7995391,15990781,16777183,33554167]
private def pick98 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1552 then (quote s 163479551 2 0 2 17 [(1663,6),(37591,16),(15990781,9),(33554167,10)]) else none
private def state99 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767,4194271,7995391]
private def pick99 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1490 then (quote s 16777183 12 0 2 33 [(1663,95),(37591,17),(262111,20),(1568767,103),(4194271,154),(7995391,21)]) else 
  if tag=1077 then (quote s 33554167 12 0 2 60 [(1663,139),(37591,25),(262111,16),(1568767,151),(7995391,30),(16777183,28)]) else 
  if tag=1008 then (quote s 0 4 0 2 42 [(37591,18),(262111,13),(7995391,22),(16777183,22),(33554167,12),(54493183,8)]) else none
private def state100 : State := follow initial [383,1663,8191,37591,131071,262111,524287,1568767]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=977 then (quote s 7995391 4 0 2 18 [(61,29),(1663,17),(37591,23),(131071,9),(524287,35),(1568767,12)]) else 
  if tag=2861 then (quote s 16777183 2 0 256 0 [(61,3155),(37591,1201),(131071,1191),(1568767,1592)]) else 
  if tag=1678 then (quote s 16777183 4 0 2 6 [(61,41),(1663,19),(37591,16),(262111,6),(1568767,21),(4194271,31)]) else 
  if tag=806 then (quote s 16777183 2 0 2 9 [(61,15),(1663,9),(131071,7),(1568767,10),(4811647,9)]) else 
  if tag=2414 then (quote s 14434943 4 0 2 0 [(1663,14),(131071,12),(524287,45),(1568767,16),(7995391,48)]) else 
  if tag=1047 then (quote s 191865251 2 2147483646 4 24 [(61,11),(37591,58),(524287,12),(1568767,13)]) else 
  if tag=3994 then (quote s 16777183 4 0 2 28 [(1663,28),(131071,22),(262111,8),(1568767,30),(4811647,24),(7995391,7)]) else 
  if tag=917 then (quote s 18344407 4 0 2 11 [(61,51),(37591,12),(131071,25),(262111,7),(1568767,33),(16777183,9)]) else 
  if tag=630 then (quote s 16777183 4 0 2 0 [(61,38),(1663,22),(1568767,24),(4194271,36),(14434943,6)]) else 
  if tag=658 then (quote s 18344407 12 0 2 28 [(61,120),(1663,70),(37591,27),(262111,11),(1568767,76),(4194271,114),(16777183,15)]) else 
  if tag=1121 then (quote s 0 4 0 2 21 [(61,36),(1663,21),(131071,17),(262111,5),(1568767,23),(4811647,19),(16777183,6)]) else 
  if tag=3221 then (quote s 28869881 4 0 2 12 [(1663,38),(131071,31),(262111,9),(1568767,42),(15990781,6)]) else 
  if tag=2376 then (quote s 28869881 4 0 2 14 [(1663,38),(131071,31),(262111,7),(1568767,41),(7995391,8),(16777183,9)]) else 
  if tag=1252 then (quote s 31981567 4 0 2 0 [(61,5),(1663,29),(1568767,32),(4194271,47),(14434943,7)]) else 
  if tag=519 then (quote s 0 2 0 2 6 [(131071,16),(262111,5),(1568767,21),(16777183,5),(18344407,5)]) else 
  if tag=2622 then (quote s 0 4 0 2 10 [(1663,27),(262111,5),(1568767,30),(4194271,44),(16777183,6),(18344407,7)]) else none
private def state101 : State := follow initial [383,1663,8191,37591,131071,262111,524287]
private def pick101 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=869 then (quote s 4194271 4 0 2 9 [(61,34),(383,11),(1663,9),(37591,57),(131071,5),(524287,17)]) else 
  if tag=6631 then (quote s 4811647 2 0 2 7 [(61,23),(383,8),(37591,7),(524287,11)]) else 
  if tag=16237 then (quote s 4811647 2 0 2 6 [(61,22),(383,7),(1663,6),(37591,6),(524287,11),(4194271,6)]) else 
  if tag=8628 then (quote s 7995391 2 0 2 9 [(61,9),(383,10),(37591,9),(524287,15),(4194271,8)]) else 
  if tag=4031 then (quote s 0 4 0 2 9 [(61,59),(383,19),(131071,7),(524287,28),(4811647,8)]) else 
  if tag=6370 then (quote s 0 4 0 2 8 [(61,54),(383,18),(1663,14),(524287,26),(4194271,13),(4811647,8)]) else 
  if tag=11413 then (quote s 7995391 4 0 2 0 [(61,34),(383,34),(37591,13),(3145721,5),(4194271,26)]) else 
  if tag=4329 then (quote s 7995391 2 0 2 0 [(61,16),(383,14),(1663,11),(4194271,11)]) else 
  if tag=14205 then (quote s 7995391 4 0 2 14 [(61,23),(383,29),(524287,43),(4194271,22),(4811647,12)]) else 
  if tag=9394 then (quote s 14434943 4 0 2 0 [(383,25),(524287,36),(4194271,18),(7995391,38)]) else 
  if tag=10261 then (quote s 15990781 2 0 2 0 [(383,20),(1663,9),(4194271,15)]) else 
  if tag=10807 then (quote s 16777183 2 0 2 9 [(383,20),(4194271,15),(4811647,9)]) else 
  if tag=2066 then (quote s 0 4 0 2 0 [(383,25),(524287,38),(4194271,19),(7995391,40)]) else 
  if tag=3433 then (quote s 0 4 0 2 0 [(383,49),(1663,23),(3145721,7),(4194271,37)]) else 
  if tag=11526 then (quote s 16777183 4 0 2 23 [(383,50),(262111,7),(4194271,37),(4811647,21)]) else 
  if tag=14949 then (quote s 0 4 0 2 23 [(383,49),(262111,6),(4194271,37),(4811647,20),(7995391,6),(16777183,7)]) else 
  if tag=9616 then (quote s 28869881 4 0 2 14 [(262111,7),(4194271,60),(15990781,6),(16777183,10),(25100287,40)]) else none
private def state102 : State := follow initial [383,1663,8191,37591,131071,262111]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=258 then (quote s 1568767 2 0 2 7 [(61,9),(383,7),(1663,14),(37591,10),(131071,12)]) else 
  if tag=1488 then (quote s 0 2 0 4 0 [(61,15),(1663,35),(37591,25),(131071,28)]) else 
  if tag=2438 then (quote s 14434943 2 0 2 5 [(131071,14),(262111,5),(499711,14),(1568767,18)]) else 
  if tag=2593 then (quote s 14434943 4 0 2 7 [(1663,25),(37591,5),(262111,7),(499711,21),(1568767,27),(4194271,40)]) else 
  if tag=704 then (quote s 0 2 0 256 1286 [(1663,1362),(131071,1106),(499711,1161),(1568767,1479),(4811647,1286)]) else 
  if tag=38 then (quote s 4811647 4 0 2 14 [(61,55),(383,18),(37591,17),(4194271,14)]) else 
  if tag=1511 then (quote s 0 2 0 2 8 [(383,17),(499711,7),(4194271,13),(4811647,8)]) else 
  if tag=90 then (quote s 7995391 2 0 2 6 [(61,11),(383,13),(4194271,10),(4811647,6)]) else 
  if tag=1637 then (quote s 33554167 4 0 2 0 [(1663,32),(499711,27),(1568767,35),(14434943,8)]) else 
  if tag=23 then (quote s 0 4 0 2 0 [(61,81),(1568767,13),(4194271,20)]) else 
  if tag=3046 then (quote s 15990781 2 0 2 8 [(383,18),(4194271,14),(4811647,8)]) else 
  if tag=3305 then (quote s 0 4 0 2 20 [(383,45),(4194271,34),(4811647,20)]) else none
private def state103 : State := follow initial [383,1663,8191,37591,131071,374783,524287,1048447,1048573]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1753 then (quote s 23986111 4 0 2 0 [(383,53),(1663,25),(131071,20)]) else 
  if tag=1631 then (quote s 0 12 0 2 0 [(383,195),(1663,90),(131071,73),(23986111,26)]) else none
private def state104 : State := follow initial [383,1663,8191,37591,131071,374783,524287,1048447,1568767]
private def pick104 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10919 then (quote s 16777183 2 0 16 0 [(1663,80),(131071,65),(374783,181),(1568767,87)]) else 
  if tag=206 then (quote s 16777183 4 0 2 0 [(1663,18),(374783,41),(1568767,20),(4194271,29)]) else 
  if tag=2511 then (quote s 0 4 0 2 0 [(1663,16),(524287,51),(1568767,17),(4194271,26),(5996527,5)]) else 
  if tag=11316 then (quote s 0 12 0 2 0 [(1663,77),(37591,14),(131071,63),(374783,175),(1568767,84)]) else 
  if tag=3556 then (quote s 0 12 0 2 0 [(1663,67),(374783,152),(1568767,73),(4194271,109)]) else none
private def state105 : State := follow initial [383,1663,8191,37591,131071,374783,524287,1048447]
private def pick105 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1978 then (quote s 5996527 12 0 2 0 [(383,93),(37591,8),(374783,97),(524287,139),(4194271,70)]) else 
  if tag=3121 then (quote s 5996527 4 0 2 0 [(383,29),(131071,11),(374783,30),(524287,43)]) else 
  if tag=3583 then (quote s 5996527 4 0 2 0 [(383,26),(1663,12),(374783,27),(524287,38),(4194271,19)]) else 
  if tag=392 then (quote s 0 12 0 2 0 [(383,54),(374783,225),(524287,81),(4194271,41)]) else 
  if tag=3528 then (quote s 16777183 2 0 2 0 [(383,20),(1663,10),(4194271,15)]) else 
  if tag=1281 then (quote s 0 4 0 2 0 [(383,50),(1663,23),(4194271,38),(5996527,7)]) else none
private def state106 : State := follow initial [383,1663,8191,37591,131071,374783,524287]
private def pick106 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3009 then (quote s 1568767 4 0 2 0 [(383,5),(1663,37),(37591,26),(131071,30),(374783,21),(524287,8)]) else 
  if tag=140 then (quote s 5996527 4 0 2 0 [(1663,18),(8191,5),(374783,41),(1568767,20),(4194271,29)]) else none
private def state107 : State := follow initial [383,1663,8191,37591,131071,499711,524287,786431,1048447,2096893]
private def pick107 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7436 then (quote s 16777183 2 0 2 0 [(383,22),(1663,10),(131071,8),(499711,9)]) else 
  if tag=10587 then (quote s 54493183 4 0 2 0 [(383,17),(1663,17),(37591,18),(499711,83)]) else 
  if tag=10511 then (quote s 54493183 4 0 2 0 [(383,14),(1663,9),(131071,53),(499711,55)]) else 
  if tag=8605 then (quote s 0 4 0 2 0 [(383,54),(1663,25),(37591,5),(131071,20),(499711,21)]) else none
private def state108 : State := follow initial [383,1663,8191,37591,131071,499711,524287,786431,1048447]
private def pick108 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13097 then (quote s 50200543 4 0 2 0 [(1663,43),(37591,8),(131071,35),(499711,37)]) else 
  if tag=7080 then (quote s 16777183 4 0 2 0 [(383,53),(37591,5),(499711,21),(4194271,40)]) else 
  if tag=1394 then (quote s 0 12 0 4 0 [(383,279),(131071,105),(499711,110),(524287,417)]) else 
  if tag=8075 then (quote s 16777183 2 0 2 0 [(383,20),(1663,9),(499711,8),(4194271,15)]) else 
  if tag=13741 then (quote s 0 12 0 2 0 [(1663,149),(37591,27),(131071,121),(499711,127)]) else 
  if tag=1187 then (quote s 0 4 0 2 0 [(383,48),(1663,22),(499711,19),(4194271,36)]) else 
  if tag=12379 then (quote s 0 12 0 16 0 [(37591,173),(499711,831),(4194271,1583),(25100287,1058)]) else none
private def state109 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1048573,1568767,4194271,6291437]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2198 then (quote s 0 2 0 2 0 [(1048447,15),(6291437,20),(127926013,8)]) else 
  if tag=38 then (quote s 20870876167 4 0 2 0 [(1663,15),(1048447,28),(1568767,12),(307945471,61),(402651967,12)]) else none
private def state110 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1048573,1568767]
private def pick110 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=298 then (quote s 14434943 2 0 2 0 [(131071,15),(499711,16),(1568767,20)]) else 
  if tag=2026 then (quote s 14434943 4 0 2 5 [(1663,27),(37591,5),(499711,23),(1568767,30),(4194271,44)]) else 
  if tag=217 then (quote s 6291437 4 0 2 23 [(1663,24),(131071,20),(499711,21),(1568767,26),(4811647,23)]) else 
  if tag=990 then (quote s 50200543 4 0 2 0 [(131071,46),(499711,49),(14434943,14)]) else 
  if tag=1429 then (quote s 33554167 4 0 2 0 [(1663,36),(499711,31),(1568767,39),(14434943,9)]) else 
  if tag=3720 then (quote s 68718952447 2 0 2 0 [(1048447,15),(1568767,10),(39417020287,26)]) else none
private def state111 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1048573,2096893,3405823,4194271,25100287,50200573,63963007]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3080 then (quote s 1204813751 12 2147483646 2 85 [(1048573,70),(2096893,10),(3405823,31),(4194271,28),(50200573,11),(63963007,74),(307945471,17)]) else none
private def state112 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1048573,2096893,3405823,4811647]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1830 then (quote s 0 4 2147483646 2 0 [(1048573,24),(28869881,28),(63963007,26)]) else none
private def state113 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1048573,2096893,4194271,4811647]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9270 then (quote s 28869881 4 0 2 6 [(383,5),(1663,35),(499711,30),(4194271,56)]) else 
  if tag=5050 then (quote s 33554167 12 0 2 24 [(1663,135),(499711,115),(25100287,146)]) else 
  if tag=6578 then (quote s 50200573 4 0 2 12 [(1663,59),(499711,50),(33554167,8)]) else 
  if tag=201 then (quote s 0 12 2147483646 2 0 [(1048573,67),(33554167,133),(63963007,70)]) else none
private def state114 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1048573]
private def pick114 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1451 then (quote s 12581357 4 0 4 69 [(383,79),(37591,69),(131071,30),(499711,31)]) else 
  if tag=635 then (quote s 12581357 12 0 2 88 [(383,102),(1663,47),(37591,89),(499711,40),(4194271,76)]) else 
  if tag=466 then (quote s 6291437 4 0 4 72 [(383,63),(1663,29),(131071,24),(499711,25),(2096893,53),(4811647,28)]) else 
  if tag=3421 then (quote s 0 12 0 2 0 [(383,210),(37591,18),(131071,79),(499711,83),(6291437,14)]) else 
  if tag=1928 then (quote s 0 2 0 2 0 [(383,23),(1663,11),(131071,9),(499711,9)]) else 
  if tag=1239 then (quote s 6291437 2 0 2 8 [(383,19),(499711,8),(4194271,14),(4811647,8)]) else 
  if tag=3616 then (quote s 0 2 0 2 0 [(383,24),(131071,9),(499711,10)]) else 
  if tag=2251 then (quote s 0 2 0 2 0 [(383,20),(1663,9),(499711,8),(4194271,15)]) else 
  if tag=1207 then (quote s 0 12 0 2 0 [(383,177),(499711,70),(4194271,132)]) else 
  if tag=594 then (quote s 0 12 0 2 0 [(383,177),(499711,70),(4194271,132),(6291437,11)]) else 
  if tag=996 then (quote s 33554167 2 0 2 0 [(1663,15),(499711,13),(25100287,16)]) else 
  if tag=3661 then (quote s 0 4 0 2 0 [(1663,36),(37591,7),(499711,31),(6291437,5),(25100287,39)]) else none
private def state115 : State := follow initial [383,1663,8191,37591,131071,499711,524287,1048447,1568767,2096893]
private def pick115 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1851 then (quote s 33554167 2 0 2 0 [(1663,16),(499711,14),(1568767,17),(3145721,5)]) else 
  if tag=3352 then (quote s 28869881 4 0 2 0 [(499711,26),(1568767,33),(4194271,50)]) else 
  if tag=535 then (quote s 0 4 0 2 0 [(499711,14),(524287,54),(1568767,18),(4194271,27)]) else 
  if tag=1412 then (quote s 33554167 2 0 2 6 [(499711,19),(1568767,24),(16777183,6)]) else 
  if tag=2768 then (quote s 50200543 12 2147483646 2 0 [(37591,53),(499711,253),(3145721,81),(33554167,16)]) else 
  if tag=1219 then (quote s 0 4 0 2 0 [(1663,38),(499711,33),(1568767,42),(3145721,11)]) else 
  if tag=3234 then (quote s 0 12 2147483646 2 56 [(499711,145),(1568767,184),(16777183,37),(33554167,24)]) else none
private def state116 : State := follow initial [383,1663,8191,37591,131071,499711,524287]
private def pick116 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5789 then (quote s 1568767 2 0 2 9 [(1663,16),(37591,12),(131071,13),(524287,9)]) else 
  if tag=12975 then (quote s 1568767 12 0 2 44 [(383,19),(1663,138),(37591,98),(131071,112),(499711,8),(1048573,32)]) else 
  if tag=14906 then (quote s 0 12 0 2 60 [(1663,120),(37591,85),(131071,97),(499711,7),(524287,70),(1568767,9)]) else 
  if tag=52 then (quote s 3405823 2 0 256 519 [(383,520),(37591,2710),(131071,3109),(524287,778),(2096893,519)]) else 
  if tag=6529 then (quote s 50200543 4 0 2 0 [(1663,43),(8191,11),(37591,8),(131071,35),(499711,37)]) else 
  if tag=4859 then (quote s 4811647 4 0 2 0 [(383,53),(37591,5),(499711,21),(4194271,40)]) else 
  if tag=7844 then (quote s 0 2 0 2 0 [(383,20),(1663,9),(499711,8),(4194271,15)]) else 
  if tag=8461 then (quote s 0 12 0 4 0 [(1663,297),(8191,75),(37591,53),(131071,241),(499711,253)]) else 
  if tag=445 then (quote s 0 4 0 2 0 [(499711,15),(524287,55),(1568767,19),(4194271,28)]) else none
private def state117 : State := follow initial [383,1663,8191,37591,131071,524287,786431,1048447,1048573,1568767,2096893]
private def pick117 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3867 then (quote s 4811647 12 0 2 0 [(61,256),(1663,58),(37591,31),(1568767,41),(4194271,61)]) else 
  if tag=111 then (quote s 12984703 4 0 2 0 [(61,39),(1663,23),(1568767,25),(4194271,37)]) else 
  if tag=1308 then (quote s 50200543 4 2147483646 2 0 [(37591,47),(1048573,7),(7995391,57),(33554167,14)]) else none
private def state118 : State := follow initial [383,1663,8191,37591,131071,524287,786431,1048447,1048573]
private def pick118 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3460 then (quote s 3405823 2 0 2 0 [(61,11),(37591,19),(131071,21)]) else 
  if tag=2073 then (quote s 3405823 12 0 2 0 [(61,90),(383,29),(1663,20),(37591,149),(131071,170)]) else 
  if tag=3478 then (quote s 0 4 0 2 0 [(61,90),(1568767,15),(4194271,22)]) else 
  if tag=2678 then (quote s 0 2 0 2 0 [(61,33),(383,11),(4194271,8)]) else none
private def state119 : State := follow initial [383,1663,8191,37591,131071]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2859 then (quote s 786431 2 0 2 0 [(383,14),(1663,7),(8191,20),(37591,5),(131071,5)]) else 
  if tag=3913 then (quote s 786431 12 0 2 7 [(383,113),(1663,52),(8191,168),(37591,37),(131071,42)]) else 
  if tag=2166 then (quote s 1048573 2 0 2 6 [(61,5),(383,21),(1663,10),(37591,7),(131071,8),(524287,6)]) else 
  if tag=2632 then (quote s 0 4 0 2 0 [(61,7),(383,33),(1663,15),(8191,49),(37591,11),(131071,13)]) else 
  if tag=2402 then (quote s 1568767 4 0 2 0 [(1663,23),(37591,17),(131071,19),(374783,13),(1048447,38)]) else 
  if tag=1178 then (quote s 1048573 4 0 2 0 [(61,11),(383,55),(1663,26),(37591,18),(131071,21),(524287,6)]) else 
  if tag=640 then (quote s 1568767 2 0 65536 231991 [(61,188127),(383,157240),(1663,380209),(37591,269123),(131071,308737),(524287,205823),(1048447,617544)]) else 
  if tag=3418 then (quote s 0 4 0 2 12 [(61,15),(383,51),(1663,24),(37591,17),(131071,19),(1048573,7)]) else 
  if tag=2287 then (quote s 1568767 12 0 2 0 [(383,13),(1663,95),(37591,67),(131071,77),(499711,6),(1048447,154)]) else 
  if tag=3723 then (quote s 2096893 2 0 2 0 [(61,8),(1663,17),(37591,12),(131071,14)]) else 
  if tag=710 then (quote s 1568767 2 0 2 0 [(61,8),(1663,17),(37591,12),(131071,14)]) else 
  if tag=2533 then (quote s 2096893 2 0 4 14 [(61,19),(383,14),(1663,31),(37591,22),(131071,25),(1048447,9),(1048573,9)]) else 
  if tag=2907 then (quote s 2096893 2 0 2 0 [(1663,15),(37591,11),(131071,12),(374783,9)]) else 
  if tag=3170 then (quote s 0 4 0 2 0 [(1663,24),(37591,17),(131071,20),(524287,5),(1048447,39)]) else 
  if tag=347 then (quote s 0 12 0 2 45 [(1663,76),(37591,54),(131071,61),(524287,37),(1048447,122),(1495231,22)]) else 
  if tag=2073 then (quote s 2096893 2 0 2 8 [(61,6),(1663,14),(37591,10),(131071,12),(524287,8)]) else 
  if tag=912 then (quote s 2096893 4 0 2 0 [(61,19),(1663,44),(37591,32),(131071,36),(524287,9)]) else 
  if tag=573 then (quote s 0 4 0 2 0 [(61,19),(1663,44),(37591,32),(131071,36)]) else 
  if tag=3503 then (quote s 2096893 2 0 16 41 [(1663,140),(37591,99),(131071,114),(1048447,35),(1048573,38),(1495231,40)]) else 
  if tag=1854 then (quote s 2096893 4 0 4 28 [(61,33),(1663,77),(37591,55),(131071,63),(1048447,15),(1048573,21)]) else 
  if tag=2298 then (quote s 0 4 0 2 0 [(61,18),(383,6),(1663,41),(37591,29),(131071,34),(524287,9)]) else 
  if tag=1171 then (quote s 2242847 2 0 2 5 [(61,8),(1663,18),(37591,13),(131071,15),(1048573,5)]) else 
  if tag=3981 then (quote s 0 4 0 2 0 [(1663,35),(37591,25),(131071,29),(374783,20)]) else 
  if tag=3143 then (quote s 0 4 0 2 17 [(61,14),(1663,33),(37591,23),(131071,26),(524287,19),(2096893,5)]) else 
  if tag=2212 then (quote s 3405823 4 0 2 0 [(61,25),(1663,7),(37591,40),(131071,46),(524287,12)]) else 
  if tag=1804 then (quote s 3405823 2 0 4 13 [(61,21),(37591,34),(131071,39),(1048573,13)]) else 
  if tag=2351 then (quote s 0 12 0 2 0 [(61,88),(37591,146),(131071,168),(524287,42),(1568767,14)]) else 
  if tag=1109 then (quote s 0 4 0 2 16 [(37591,37),(131071,42),(1048573,12),(1495231,15),(2096893,6)]) else 
  if tag=67 then (quote s 0 12 0 2 58 [(61,72),(37591,119),(131071,136),(1048573,33),(1568767,12),(2096893,16)]) else none
private def state120 : State := follow initial [383,1663,8191,37591]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1660 then (quote s 0 2 0 2 15 [(383,8),(8191,11),(524287,11)]) else 
  if tag=1988 then (quote s 0 2 0 16 167 [(383,84),(1663,39),(524287,125)]) else 
  if tag=136 then (quote s 0 2 0 16 138 [(383,70),(8191,104),(524287,104)]) else none
private def state121 : State := follow initial [383,1663,8191,48767,98047,131071,524287,3121087,4194271]
private def pick121 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3662 then (quote s 12984703 4 0 2 0 [(61,30),(1663,18),(8191,5),(524287,56),(4194271,28)]) else none
private def state122 : State := follow initial [383,1663,8191,48767,98047,131071,524287]
private def pick122 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3142 then (quote s 7255477 4 0 2 0 [(61,70),(1663,18),(131071,9),(524287,33)]) else 
  if tag=2390 then (quote s 7255477 4 0 2 0 [(61,61),(1663,16),(524287,29),(4194271,15)]) else 
  if tag=1450 then (quote s 0 4 0 16 0 [(1663,107),(524287,345),(4194271,173),(7995391,362)]) else none
private def state123 : State := follow initial [383,1663,8191,48767,98047,131071]
private def pick123 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1934 then (quote s 1048447 2 0 4 0 [(61,13),(1663,31),(48767,33),(131071,25)]) else 
  if tag=3833 then (quote s 3121087 4 0 2 0 [(37,11),(61,20),(1663,46),(98047,11),(131071,38)]) else 
  if tag=425 then (quote s 0 4 0 2 0 [(37,17),(61,30),(98047,17),(131071,56)]) else 
  if tag=1413 then (quote s 54493183 2 0 4 0 [(1663,15),(8191,15),(499711,51),(7255477,14)]) else none
private def state124 : State := follow initial [383,1663,8191,48767]
private def pick124 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10043 then (quote s 0 2 0 2 0 [(37,6),(383,11),(1663,5),(8191,14),(48767,5),(524287,14)]) else 
  if tag=3216 then (quote s 0 2 0 256 0 [(37,910),(383,2191),(1663,826),(48767,901),(131071,671),(524287,2682)]) else 
  if tag=11186 then (quote s 0 4 0 2 0 [(1663,13),(8191,43),(48767,15),(524287,43)]) else 
  if tag=16127 then (quote s 0 2 0 256 0 [(37,780),(383,1703),(1663,661),(8191,2148),(48767,722),(131071,537),(524287,2147)]) else 
  if tag=8519 then (quote s 1048573 12 0 2 0 [(383,125),(1663,58),(48767,63),(524287,12),(1048447,94)]) else 
  if tag=12571 then (quote s 906943 12 0 2 0 [(37,5),(383,116),(1663,54),(48767,59),(131071,44),(262111,5),(524287,174)]) else 
  if tag=11359 then (quote s 1048573 2 0 2 0 [(383,19),(1663,9),(48767,10),(131071,8)]) else 
  if tag=4177 then (quote s 1048573 12 0 2 0 [(383,182),(1663,84),(48767,92),(131071,68),(499711,5),(524287,17)]) else 
  if tag=4453 then (quote s 0 12 0 2 0 [(1663,61),(48767,67),(131071,50),(524287,198)]) else 
  if tag=940 then (quote s 0 2 0 16 0 [(61,37),(383,185),(1663,85),(48767,93),(131071,70)]) else none
private def state125 : State := follow initial [383,1663,8191,54167]
private def pick125 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=473 then (quote s 524287 2 0 4 0 [(127,12),(1663,20),(8191,51),(131071,13)]) else none
private def state126 : State := follow initial [383,1663,8191,72223,98047,131071,262111,524221,524287]
private def state127 : State := follow initial [383,1663,8191,72223,98047,131071]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2646 then (quote s 524287 2 0 2 20 [(127,5),(1663,5),(8191,15)]) else 
  if tag=2447 then (quote s 786431 2 0 4 0 [(127,11),(1663,15),(8191,41),(131071,11),(524287,41)]) else 
  if tag=590 then (quote s 1689607 4 0 2 0 [(127,9),(1663,35),(131071,28),(196583,38),(524287,7)]) else 
  if tag=2347 then (quote s 0 4 0 2 0 [(1663,14),(8191,44),(131071,11),(524287,44)]) else 
  if tag=3126 then (quote s 0 4 0 16 0 [(127,77),(1663,165),(8191,389),(131071,98),(524287,389)]) else 
  if tag=1978 then (quote s 0 2 0 2 5 [(127,11),(1663,24),(131071,14),(1048573,5)]) else 
  if tag=1555 then (quote s 1048573 2 0 2 0 [(127,7),(1663,13),(131071,8),(1048447,16)]) else 
  if tag=2605 then (quote s 0 4 0 2 0 [(127,17),(1663,35),(131071,21),(1048447,42)]) else none
private def state128 : State := follow initial [383,1663,8191,72223]
private def pick128 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3213 then (quote s 195071 2 524286 2 7 [(8191,18),(72223,5)]) else 
  if tag=3173 then (quote s 262111 4 524286 2 25 [(127,5),(1663,5),(8191,15),(72223,10)]) else 
  if tag=2353 then (quote s 262111 2 524286 2 12 [(383,5),(8191,7),(72223,6)]) else 
  if tag=1664 then (quote s 524221 2 524286 65536 378539 [(383,189763)]) else 
  if tag=3584 then (quote s 0 4 524286 16 211 [(127,41),(383,106),(1663,58),(131071,40)]) else none
private def state129 : State := follow initial [383,1663,8191,79823,98047,131071,262111]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1267 then (quote s 33292033 2 0 4 0 [(127,13),(98047,13),(131071,38),(499711,40)]) else none
private def state130 : State := follow initial [383,1663,8191]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12925 then (quote s 131071 2 524286 2 0 [(61,9),(8191,18)]) else 
  if tag=7959 then (quote s 195071 2 524286 2 6 [(61,10),(8191,18)]) else 
  if tag=7733 then (quote s 195071 2 524286 2 7 [(61,10),(8191,19)]) else 
  if tag=6934 then (quote s 262111 2 524286 16 0 [(37,33),(61,112),(127,33),(8191,54)]) else 
  if tag=2417 then (quote s 262111 2 524286 2 0 [(61,14),(383,5),(8191,7)]) else 
  if tag=2866 then (quote s 262111 2 524286 2 9 [(61,14),(8191,7)]) else 
  if tag=11671 then (quote s 0 2 524286 2 0 [(61,10),(8191,19)]) else 
  if tag=6896 then (quote s 0 2 524286 2 0 [(61,11),(8191,20)]) else 
  if tag=10228 then (quote s 499711 4 524286 2 21 [(37,10),(61,10),(127,10),(1663,6),(262111,32)]) else 
  if tag=14746 then (quote s 0 4 0 2 0 [(37,21),(61,22),(127,21),(8191,35),(131071,9),(524287,35)]) else 
  if tag=8298 then (quote s 0 4 524286 2 24 [(127,5),(1663,7),(131071,5),(262111,35)]) else none
private def state131 : State := follow initial [383,1663,9397,18793,524287]
private def pick131 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1554 then (quote s 9170983 4 0 2 0 [(61,28),(383,25),(1663,20),(524287,37)]) else 
  if tag=4024 then (quote s 15990781 4 0 2 0 [(383,35),(1663,16),(524287,52)]) else none
private def state132 : State := follow initial [383,1663,9397,31231]
private def state133 : State := follow initial [383,1663]
private def pick133 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1639 then (quote s 0 4 0 2 0 [(383,51),(1663,24),(131071,19)]) else 
  if tag=2392 then (quote s 0 12 0 2 0 [(1663,51),(524287,164),(1568767,55),(4194271,82)]) else none
private def state134 : State := follow initial [383,1951,6143,15391,98047,131071]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3229 then (quote s 25161727 4 0 2 0 [(127,15),(6143,24),(98047,10),(249727,15),(4194271,57)]) else none
private def state135 : State := follow initial [383,1951,6143,15391,123127,131071,249727,524287,1048573,1568767,1572607]
private def pick135 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3155 then (quote s 0 4 0 2 0 [(127,69),(1572607,29),(50200543,12),(127860223,18)]) else none
private def state136 : State := follow initial [383,1951,6143,15391]
private def pick136 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3686 then (quote s 524287 4 0 2 0 [(127,9),(383,37),(6143,37),(123127,15),(131071,14)]) else 
  if tag=3746 then (quote s 1572607 2 0 2 0 [(127,9),(383,7),(6143,11),(123127,15),(131071,14)]) else none
private def state137 : State := follow initial [383,1951,6143,15607,98047,131071]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2593 then (quote s 0 4 0 2 0 [(13,9),(37,8),(127,10),(6143,39),(15607,5),(98047,5),(131071,15),(524287,58)]) else 
  if tag=3197 then (quote s 1048573 4 0 2 0 [(13,13),(37,13),(127,16),(6143,63),(98047,7),(131071,23),(524287,6)]) else 
  if tag=2764 then (quote s 4194271 2 0 2 0 [(246271,28),(524287,14)]) else 
  if tag=2184 then (quote s 1572607 2 0 2 0 [(13,9),(37,9),(127,11),(6143,11),(98047,5),(131071,16)]) else 
  if tag=745 then (quote s 25161727 2 0 2 0 [(127,11),(6143,13),(98047,5),(131071,19)]) else none
private def state138 : State := follow initial [383,1951,6143,24571,37591,75181,131071,2405791,4194271,4811581]
private def pick138 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1137 then (quote s 109051903 4 2147483646 4 0 [(13,25),(1951,69),(4194271,16),(4811581,113)]) else none
private def state139 : State := follow initial [383,1951,6143,24571,37591,75181,131071]
private def pick139 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=93 then (quote s 67108351 2 0 2 0 [(13,21),(383,6),(131071,6),(4811581,15)]) else 
  if tag=2695 then (quote s 13631383 4 0 2 0 [(13,12),(383,51),(1951,8),(24571,7),(131071,19),(9623161,17)]) else none
private def state140 : State := follow initial [383,1951,6143,24571,37591,75181,249727,524287,786271]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2149 then (quote s 436206367 2 2147483646 4 0 [(249727,17),(786271,21),(1048573,16),(2405791,27)]) else none
private def state141 : State := follow initial [383,1951,6143,24571,37591,98047,131071,524287]
private def pick141 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1082 then (quote s 1048573 2 0 16 0 [(1951,136),(37591,113),(131071,130),(524287,33)]) else none
private def state142 : State := follow initial [383,1951,6143,24571,37591]
private def state143 : State := follow initial [383,1951,6143]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3553 then (quote s 246271 12 524286 2 0 [(13,16),(37,7),(127,9),(6143,34),(15607,112)]) else 
  if tag=1826 then (quote s 246271 4 524286 2 0 [(13,6),(37,6),(383,13),(6143,11),(15607,35)]) else none
private def state144 : State := follow initial [383,1951,7103,15607,28411,131071,499423]
private def pick144 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2144 then (quote s 13631383 12 0 2 0 [(13,36),(127,21),(383,99),(28411,17),(131071,54),(499423,39),(524287,147)]) else none
private def state145 : State := follow initial [383,1951,7103,15607,28411,131071]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1340 then (quote s 13631383 2 0 2 0 [(13,10),(127,6),(383,20),(15607,10),(131071,9)]) else 
  if tag=2530 then (quote s 6492511 4 0 2 0 [(13,17),(15607,14),(524287,46),(1568767,16),(4194271,23)]) else none
private def state146 : State := follow initial [383,1951,8191,9397,98047,131071,196583]
private def state147 : State := follow initial [383,1951,8191,9397,98047,131071,249727,1048447]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=358 then (quote s 0 4 0 16 0 [(13,167),(131071,271),(249727,143),(14433791,315)]) else none
private def state148 : State := follow initial [383,1951,8191,9397,98047,131071,262111]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1368 then (quote s 3995647 2 0 2 5 [(13,5),(9397,17),(98047,5),(131071,20)]) else none
private def state149 : State := follow initial [383,1951,8191,9397,98047,131071,524287,749183]
private def state150 : State := follow initial [383,1951,8191,9397,98047,131071,524287,786431,1048447,1048573,3995647,4194271,33554167]
private def state151 : State := follow initial [383,1951,8191,9397,98047,131071,524287,786431,1048447]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1483 then (quote s 0 2 0 2 0 [(13,14),(98047,14),(524287,17),(4194271,9)]) else none
private def state152 : State := follow initial [383,1951,8191,9397,98047,131071,524287]
private def pick152 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14435 then (quote s 1217423 2 0 2 11 [(13,8),(1951,11),(8191,5),(9397,12),(131071,11),(524287,7)]) else 
  if tag=199 then (quote s 1048573 2 0 2 0 [(1951,17),(9397,14),(131071,16)]) else 
  if tag=15421 then (quote s 1048573 4 0 2 21 [(1951,29),(9397,24),(98047,7),(131071,28),(524287,16),(851863,11)]) else 
  if tag=8450 then (quote s 2096893 2 0 16 77 [(1951,117),(9397,97),(131071,111),(524287,72),(1048447,37)]) else 
  if tag=8969 then (quote s 1465931 2 0 16 64 [(13,59),(1951,117),(8191,59),(9397,97),(131071,111),(1048573,37)]) else 
  if tag=8093 then (quote s 3995647 4 0 2 21 [(13,10),(9397,37),(98047,11),(131071,43),(1048447,8),(1048573,12)]) else 
  if tag=7866 then (quote s 3145721 2 0 2 0 [(1951,18),(9397,15),(131071,17),(524287,5)]) else 
  if tag=12384 then (quote s 4194271 2 0 16 85 [(13,50),(9397,201),(98047,55),(131071,36),(1048573,69),(2096893,38)]) else 
  if tag=5550 then (quote s 4194271 2 0 2 11 [(13,6),(9397,22),(98047,7),(1048447,6),(1048573,8)]) else 
  if tag=3741 then (quote s 0 4 0 2 0 [(13,8),(1951,37),(9397,31),(98047,7),(131071,36)]) else 
  if tag=5748 then (quote s 4811263 2 0 2 14 [(13,9),(9397,6),(98047,8),(131071,6),(1048573,10),(2096893,6)]) else 
  if tag=381 then (quote s 0 4 0 2 29 [(13,12),(9397,51),(98047,15),(1048447,10),(1048573,16),(4194271,8)]) else 
  if tag=14760 then (quote s 0 2 0 256 2238 [(13,1335),(98047,1276),(131071,865),(1048573,1516),(2096893,938)]) else 
  if tag=4378 then (quote s 6291437 2 0 2 13 [(13,13),(98047,15),(2096893,10),(4194271,8)]) else none
private def state153 : State := follow initial [383,1951,8191,9397,98047,131071]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11360 then (quote s 786431 2 0 4 14 [(13,14),(1951,16),(8191,49),(9397,14),(131071,13)]) else 
  if tag=4378 then (quote s 2555591 2 0 16 43 [(13,42),(9397,149),(98047,40),(131071,171)]) else 
  if tag=2761 then (quote s 0 4 0 2 0 [(13,10),(1951,17),(8191,69),(9397,14),(131071,16)]) else none
private def state154 : State := follow initial [383,1951,8191,9397,98047]
private def pick154 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3757 then (quote s 0 2 0 2 17 [(8191,13),(524287,13)]) else 
  if tag=2321 then (quote s 786431 2 0 16 53 [(13,34),(8191,152),(9397,33),(249727,53),(524287,150)]) else none
private def state155 : State := follow initial [383,1951,8191,9397,131071,225527,249727]
private def state156 : State := follow initial [383,1951,8191,9397,131071]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7766 then (quote s 262111 4 524286 4 47 [(13,10),(383,24),(1951,11),(8191,35),(9397,9),(131071,9)]) else 
  if tag=530 then (quote s 524287 2 0 2 16 [(383,8),(8191,12),(249727,5)]) else 
  if tag=12251 then (quote s 0 2 0 2 0 [(383,10),(8191,15),(524287,15)]) else 
  if tag=1207 then (quote s 786431 2 0 2 6 [(383,11),(8191,16),(249727,6),(524287,16)]) else 
  if tag=9375 then (quote s 0 2 0 2 21 [(13,5),(383,11),(1951,5),(524287,16)]) else 
  if tag=1724 then (quote s 786431 4 0 16 161 [(13,38),(383,268),(9397,89),(131071,101),(249727,122),(524287,401)]) else 
  if tag=9779 then (quote s 0 12 0 2 150 [(13,24),(383,75),(1951,37),(9397,34),(131071,28),(524287,112)]) else 
  if tag=8791 then (quote s 0 2 0 2 0 [(13,5),(383,12),(8191,18),(131071,5),(524287,18)]) else 
  if tag=13788 then (quote s 1498361 4 0 2 12 [(13,8),(383,64),(9397,21),(131071,24),(1048573,8)]) else 
  if tag=16013 then (quote s 0 2 0 2 0 [(9397,13),(131071,14),(955967,16)]) else none
private def state157 : State := follow initial [383,1951,8191,9397]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=540 then (quote s 249727 4 524286 2 14 [(383,7),(8191,42)]) else 
  if tag=203 then (quote s 0 4 524286 2 24 [(383,12),(249727,7)]) else none
private def state158 : State := follow initial [383,1951,8191,15391,16381,524287]
private def state159 : State := follow initial [383,1951,8191,15391,30781,48767,131071,524287,1048447]
private def pick159 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=730 then (quote s 0 4 0 2 0 [(383,32),(30781,9),(524287,47),(4194271,24)]) else none
private def state160 : State := follow initial [383,1951,8191,15391,30781,48767,131071]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=840 then (quote s 1568767 4 0 2 0 [(1951,20),(48767,25),(131071,19),(1048447,37)]) else none
private def state161 : State := follow initial [383,1951,8191,15391,30781,48767,246247]
private def pick161 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=413 then (quote s 0 4 0 2 0 [(383,41),(1951,16),(48767,21),(1048447,31)]) else none
private def state162 : State := follow initial [383,1951,8191,15391,30781,61561,98047,492487,524287]
private def pick162 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3556 then (quote s 2147477503 2 2147483646 2 0 [(127,7),(1951,8),(492487,8)]) else 
  if tag=326 then (quote s 0 4 2147483646 2 0 [(127,16),(1951,17),(492487,17),(1048447,8)]) else none
private def state163 : State := follow initial [383,1951,8191,15391,30781,61561,98047]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1238 then (quote s 1022757121 2 2147483646 4 0 [(127,14),(1951,15),(492487,15)]) else none
private def state164 : State := follow initial [383,1951,8191,15391,30781,61561,123121,131071,4194271,15759487]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2818 then (quote s 799014911 2 2147483646 2 8 [(127,5),(8191,6),(33554167,17),(50200573,7)]) else none
private def state165 : State := follow initial [383,1951,8191,15391,30781,61561,123121,131071,4194271]
private def state166 : State := follow initial [383,1951,8191,15391,30781,61561,123121,131071]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2063 then (quote s 7928863 2 0 4 10 [(127,11),(383,29),(8191,10),(123121,46),(131071,13)]) else 
  if tag=178 then (quote s 25100287 2 0 16 114 [(127,95),(123121,46),(131071,132),(3995647,57)]) else none
private def state167 : State := follow initial [383,1951,8191,15391,30781,61561,123121,246241,524287,1048447]
private def pick167 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2249 then (quote s 12581357 2 0 2 0 [(383,15),(524287,23)]) else none
private def state168 : State := follow initial [383,1951,8191,15391,30781,61561,123121,246241]
private def state169 : State := follow initial [383,1951,8191,15391,30781,61561,123121,249727,524287,1048447]
private def pick169 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1408 then (quote s 5909807 2 0 2 9 [(383,9),(123121,14),(524287,13),(2096893,9)]) else none
private def state170 : State := follow initial [383,1951,8191,15391,30781,61561,123121,249727]
private def state171 : State := follow initial [383,1951,8191,15391,30781,61561,123121,262111,524221]
private def pick171 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1146 then (quote s 7928863 12 0 2 34 [(127,20),(383,86),(1951,14),(123121,137),(524287,128)]) else 
  if tag=626 then (quote s 15759487 4 0 16 79 [(383,295),(123121,79),(524287,442)]) else none
private def state172 : State := follow initial [383,1951,8191,15391,30781,61561,123121,262111,524287]
private def state173 : State := follow initial [383,1951,8191,15391,30781,61561,123121]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1702 then (quote s 524287 4 0 2 41 [(127,5),(383,21),(1951,8),(8191,31)]) else none
private def state174 : State := follow initial [383,1951,8191,15391,30781,61561,131071,195071,524287,1048447]
private def state175 : State := follow initial [383,1951,8191,15391,30781,61561,131071,195071]
private def state176 : State := follow initial [383,1951,8191,15391,30781,61561,131071,196583,524287]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=224 then (quote s 2147483647 2 0 2 0 [(127,16),(200800771,11),(504307711,17)]) else 
  if tag=3762 then (quote s 2147483647 2 0 2 0 [(127,15),(200800771,10),(504307711,16)]) else 
  if tag=346 then (quote s 0 2 0 2 0 [(127,17),(200800771,11),(504307711,17)]) else 
  if tag=3050 then (quote s 2147483647 12 0 2 0 [(127,123),(3995647,6),(200800771,81),(504307711,129)]) else 
  if tag=4058 then (quote s 0 12 0 2 0 [(127,139),(3995647,6),(200800771,91),(504307711,145)]) else 
  if tag=3761 then (quote s 0 4 0 2 0 [(127,42),(200800771,28),(504307711,44)]) else none
private def state177 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,262111,1568767]
private def state178 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,492487]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3144 then (quote s 16777183 2 0 2 7 [(127,7),(383,19),(8191,6),(4194271,14)]) else 
  if tag=2311 then (quote s 0 4 0 2 19 [(127,17),(383,45),(8191,10),(249727,9),(4194271,34),(16777183,6)]) else none
private def state179 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,524287,780287]
private def state180 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,524287,1048447,1048573,1568767]
private def pick180 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1486 then (quote s 127860223 2 0 2 12 [(61561,14),(249727,6),(1048447,6),(67108351,9)]) else 
  if tag=2001 then (quote s 0 2 0 2 14 [(61561,19),(1048447,8),(67108351,12)]) else none
private def state181 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,524287,1048447,1048573,2096893,6291437,25100287]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2129 then (quote s 4261412863 2 0 2 0 [(127,8),(131071,8),(6291437,21),(127860223,9)]) else 
  if tag=728 then (quote s 0 4 0 2 0 [(131071,6),(6291437,64),(127860223,25),(532610821,24)]) else 
  if tag=3784 then (quote s 4261412863 4 0 2 0 [(127,21),(131071,22),(6291437,55),(127860223,22)]) else none
private def state182 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,524287,1048447,1048573]
private def pick182 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1451 then (quote s 12581357 4 0 2 16 [(127,19),(383,56),(131071,24),(249727,11)]) else 
  if tag=3373 then (quote s 4194271 4 0 16 0 [(127,64),(383,250),(131071,125),(249727,49),(2954927,530)]) else none
private def state183 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,524287,1048447]
private def pick183 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4053 then (quote s 12581357 4 0 16 84 [(127,84),(249727,66),(524287,497),(1568767,166),(4194271,249)]) else 
  if tag=2047 then (quote s 0 2 0 4 0 [(383,19),(524287,29),(2954927,41),(4194271,15)]) else none
private def state184 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727,524287]
private def pick184 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=307 then (quote s 4194271 2 0 2 0 [(127,6),(383,17),(131071,8),(524287,25)]) else none
private def state185 : State := follow initial [383,1951,8191,15391,30781,61561,131071,249727]
private def state186 : State := follow initial [383,1951,8191,15391,30781,61561,131071,262111,492487,524287]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15607 then (quote s 49938431 2 0 16 55 [(1951,45),(131071,142),(262111,48),(1568767,189)]) else 
  if tag=2225 then (quote s 16777183 2 0 2 7 [(127,6),(383,23),(3995647,6),(4194271,17)]) else 
  if tag=12803 then (quote s 0 12 0 2 74 [(127,33),(383,171),(262111,12),(492487,12),(3995647,19),(4194271,128),(16777183,18)]) else none
private def state187 : State := follow initial [383,1951,8191,15391,30781,61561,131071,262111,492487]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3336 then (quote s 5909843 2 0 2 6 [(127,6),(383,21),(3995647,5),(4194271,16)]) else none
private def state188 : State := follow initial [383,1951,8191,15391,30781,61561,131071,262111,524221,524287,1568767]
private def pick188 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=200 then (quote s 255721471 2 0 2 14 [(127,6),(1951,9),(61561,17),(524221,6),(524287,6),(1568767,6)]) else 
  if tag=2552 then (quote s 0 2 0 2 9 [(127,11),(1951,5),(131071,15),(1568767,17),(16777183,5)]) else 
  if tag=3957 then (quote s 399456401 12 2147483646 16 643 [(127,206),(61561,966),(524221,74),(524287,250),(1568767,167),(4194271,123),(255721471,953)]) else 
  if tag=374 then (quote s 0 4 2147483646 2 0 [(127,23),(131071,5),(524221,11),(504307711,18)]) else none
private def state189 : State := follow initial [383,1951,8191,15391,30781,61561,131071,262111,524221,524287]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5654 then (quote s 7928863 2 0 4 0 [(383,21),(524287,31),(2954927,44)]) else 
  if tag=7037 then (quote s 11819707 4 0 2 0 [(127,10),(383,38),(131071,20),(524287,56)]) else 
  if tag=11297 then (quote s 11819707 4 0 2 0 [(383,37),(524287,54),(4194271,27)]) else 
  if tag=6911 then (quote s 0 2 0 16 33 [(383,126),(524287,188),(3995647,33),(4194271,94)]) else none
private def state190 : State := follow initial [383,1951,8191,15391,30781,61561,131071,262111,524287]
private def pick190 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1187 then (quote s 2334767 2 0 2 13 [(383,5),(1951,15),(61561,8),(131071,14),(524287,9)]) else 
  if tag=3502 then (quote s 2954927 4 0 2 17 [(127,11),(383,10),(1951,44),(131071,42),(1048573,14)]) else none
private def state191 : State := follow initial [383,1951,8191,15391,30781,61561,131071,492487,524287,786431,1048447,1048573,1568767,2096893]
private def pick191 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3524 then (quote s 1073733343 2 2147483646 2 0 [(127,6),(1951,7),(492487,7),(1048573,12)]) else 
  if tag=2423 then (quote s 1073733343 4 2147483646 2 0 [(1951,17),(492487,18),(1048573,31)]) else 
  if tag=3831 then (quote s 0 4 2147483646 2 0 [(127,15),(1951,16),(492487,16),(1048573,28)]) else none
private def state192 : State := follow initial [383,1951,8191,15391,30781,61561,131071,492487,524287]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12581 then (quote s 1048573 2 0 2 7 [(127,5),(383,23),(1951,9),(131071,9),(524287,6)]) else 
  if tag=6315 then (quote s 1568767 4 0 2 20 [(127,10),(383,9),(1951,23),(131071,21),(492487,6),(524287,12),(1048447,42)]) else 
  if tag=2564 then (quote s 0 4 0 2 16 [(127,12),(383,57),(1951,23),(131071,21),(492487,6),(1048573,7)]) else 
  if tag=14103 then (quote s 2096893 2 0 2 10 [(127,8),(383,8),(1951,15),(131071,15),(492487,5),(1048447,5),(1048573,5)]) else 
  if tag=9854 then (quote s 0 12 0 2 61 [(127,21),(1951,81),(131071,77),(492487,17),(524287,42),(1048447,153),(1568767,7)]) else 
  if tag=11353 then (quote s 2096893 2 0 256 1062 [(127,633),(1951,2509),(131071,2391),(492487,635),(1048447,655),(1048573,797)]) else 
  if tag=10108 then (quote s 2334767 2 0 2 8 [(127,5),(383,5),(1951,19),(131071,18),(492487,6),(1048573,6)]) else 
  if tag=10359 then (quote s 3995647 2 0 16 86 [(127,52),(1951,52),(131071,195),(492487,53),(1048573,65),(2096893,33)]) else none
private def state193 : State := follow initial [383,1951,8191,15391,30781,61561,131071]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2603 then (quote s 524287 4 0 2 43 [(127,5),(383,22),(1951,9),(8191,33),(61561,6),(131071,9)]) else 
  if tag=620 then (quote s 0 4 0 2 0 [(383,32),(1951,13),(8191,47),(131071,12)]) else 
  if tag=1267 then (quote s 0 4 0 2 0 [(383,36),(1951,14),(8191,53),(131071,14)]) else 
  if tag=560 then (quote s 1048447 4 0 2 0 [(383,39),(1951,15),(131071,15),(524287,58)]) else 
  if tag=3612 then (quote s 1048573 2 0 2 6 [(383,19),(1951,8),(61561,5),(131071,7),(524287,5),(1048447,14)]) else 
  if tag=1867 then (quote s 1048573 4 0 2 0 [(383,42),(1951,17),(131071,16),(1048447,32)]) else 
  if tag=1749 then (quote s 1048573 4 0 2 0 [(127,5),(383,47),(1951,19),(131071,18),(524287,5),(1048447,35)]) else 
  if tag=405 then (quote s 0 4 0 2 16 [(127,7),(383,44),(1951,18),(61561,11),(131071,17),(1048447,33),(1048573,6)]) else 
  if tag=3891 then (quote s 0 12 0 2 0 [(383,161),(1951,64),(131071,61),(1048447,121)]) else none
private def state194 : State := follow initial [383,1951,8191,15391,30781,61561,195071]
private def pick194 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=25 then (quote s 0 4 0 2 0 [(383,24),(1951,10),(8191,35),(524287,35)]) else none
private def state195 : State := follow initial [383,1951,8191,15391,30781,61561,249727,262111]
private def pick195 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2355 then (quote s 786431 2 0 4 15 [(383,29),(249727,15),(524287,43)]) else none
private def state196 : State := follow initial [383,1951,8191,15391,30781,98047,131071,246247]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1259 then (quote s 524287 4 0 256 7206 [(8191,5406),(131071,1352),(249727,1892)]) else 
  if tag=213 then (quote s 0 4 0 2 48 [(1951,10),(8191,36),(131071,9),(524287,36)]) else 
  if tag=1267 then (quote s 0 4 0 2 20 [(127,11),(1951,42),(98047,9),(131071,40),(246247,9),(1048573,11)]) else 
  if tag=1512 then (quote s 1498361 2 0 2 6 [(131071,15),(246247,5),(1048447,29),(1048573,5)]) else none
private def state197 : State := follow initial [383,1951,8191,15391,30781,98047,131071]
private def pick197 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2992 then (quote s 262111 4 524286 2 26 [(1951,5),(8191,19),(131071,5)]) else 
  if tag=2570 then (quote s 0 4 0 2 47 [(8191,36),(131071,9),(249727,12),(524287,36)]) else 
  if tag=1221 then (quote s 0 4 0 2 59 [(1951,12),(131071,11),(524287,44)]) else none
private def state198 : State := follow initial [383,1951,8191,15391,30781]
private def pick198 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5940 then (quote s 246247 2 524286 16 41 [(1951,127),(8191,121)]) else 
  if tag=15658 then (quote s 492487 4 524286 2 21 [(383,11),(8191,16)]) else 
  if tag=5487 then (quote s 249727 4 524286 2 15 [(8191,44)]) else 
  if tag=5572 then (quote s 249727 2 524286 16 60 [(8191,178)]) else 
  if tag=14928 then (quote s 0 12 524286 2 35 [(383,18),(1951,109),(8191,104)]) else 
  if tag=3266 then (quote s 262111 2 524286 2 9 [(8191,7)]) else 
  if tag=14161 then (quote s 262111 2 524286 2 9 [(8191,7)]) else 
  if tag=15724 then (quote s 249727 12 524286 2 54 [(127,6),(383,27),(1951,11),(8191,160),(131071,10)]) else 
  if tag=11180 then (quote s 0 12 524286 2 53 [(127,6),(383,27),(8191,159),(131071,10),(249727,13)]) else 
  if tag=14773 then (quote s 262111 4 524286 16 185 [(8191,139),(249727,49)]) else 
  if tag=4395 then (quote s 0 12 0 256 0 [(383,10476),(8191,15675),(48767,5266),(524287,15673)]) else 
  if tag=13343 then (quote s 0 4 0 2 36 [(383,18),(8191,27),(61561,5),(249727,9),(524287,27)]) else 
  if tag=1457 then (quote s 262111 4 524286 2 22 [(383,11),(8191,17),(131071,5),(249727,6)]) else 
  if tag=1728 then (quote s 0 2 0 2 18 [(383,9),(524287,14)]) else 
  if tag=547 then (quote s 0 2 0 2 15 [(383,8),(8191,12),(524287,12)]) else 
  if tag=11944 then (quote s 0 4 524286 2 27 [(1951,6)]) else 
  if tag=779 then (quote s 0 4 524286 4 53 [(249727,14)]) else 
  if tag=15891 then (quote s 786431 4 0 2 13 [(127,5),(383,23),(8191,34),(249727,11),(524287,34)]) else 
  if tag=8205 then (quote s 0 4 0 2 44 [(127,5),(383,22),(1951,9),(524287,33)]) else 
  if tag=969 then (quote s 0 4 0 2 43 [(127,5),(383,22),(1951,9),(61561,6),(524287,33)]) else 
  if tag=12219 then (quote s 0 2 0 2 19 [(383,10),(249727,5),(524287,14)]) else 
  if tag=8291 then (quote s 0 4 0 2 0 [(383,24),(8191,36),(524287,36)]) else 
  if tag=11835 then (quote s 0 4 0 2 0 [(383,27),(8191,40),(524287,40)]) else 
  if tag=10350 then (quote s 0 4 0 2 45 [(127,5),(383,23),(131071,9),(249727,11),(524287,34)]) else none
private def state199 : State := follow initial [383,1951,8191,15391]
private def pick199 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2743 then (quote s 123127 2 131070 256 648 [(127,648),(1951,1012),(8191,964),(15391,513)]) else 
  if tag=1551 then (quote s 0 12 524286 2 0 [(1951,103),(8191,98),(15391,52),(131071,7)]) else 
  if tag=1097 then (quote s 249727 2 524286 2 0 [(8191,19),(15391,10)]) else 
  if tag=1169 then (quote s 0 4 524286 2 22 [(127,17),(1951,30),(8191,29)]) else 
  if tag=1936 then (quote s 0 4 524286 2 0 [(8191,44),(15391,24)]) else none
private def state200 : State := follow initial [383,1951,8191,15607,16381,405781,524287]
private def pick200 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1608 then (quote s 16777183 2 0 2 9 [(37,7),(383,16),(16381,12),(405781,12)]) else 
  if tag=2338 then (quote s 19477487 2 0 2 5 [(37,8),(127,5),(383,19),(16381,14),(405781,8)]) else none
private def state201 : State := follow initial [383,1951,8191,15607,16381,499423,524287,1568767]
private def pick201 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=31867 then (quote s 33548287 2 0 2 8 [(13,8),(37,5),(127,10),(16381,7),(499423,13),(1568767,17)]) else 
  if tag=29248 then (quote s 50200543 2 0 2 7 [(13,11),(37,5),(127,10),(16381,9),(499423,19),(16777183,6)]) else 
  if tag=23878 then (quote s 49938431 2 0 2 6 [(37,6),(127,6),(499423,15),(1568767,19)]) else 
  if tag=16589 then (quote s 0 4 0 2 19 [(13,18),(37,14),(127,21),(499423,31),(524287,5),(1568767,39)]) else 
  if tag=16 then (quote s 50200543 4 0 16 170 [(13,226),(37,150),(127,107),(499423,385),(16777183,112)]) else 
  if tag=25066 then (quote s 0 12 0 2 49 [(13,78),(37,44),(127,69),(16381,58),(499423,132),(16777183,36)]) else 
  if tag=6714 then (quote s 63926143 2 0 2 10 [(13,18),(37,8),(127,7),(499423,6),(16777183,10)]) else 
  if tag=15599 then (quote s 0 2 0 16 97 [(13,171),(37,65),(127,57),(16777183,89)]) else none
private def state202 : State := follow initial [383,1951,8191,15607,16381,499423,524287]
private def pick202 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1214 then (quote s 5110871 2 0 4 23 [(13,17),(37,21),(127,10),(383,29),(16381,13),(524287,23)]) else 
  if tag=3006 then (quote s 11986147 2 0 256 0 [(13,1176),(37,1176),(383,1477),(16381,1105),(524287,2209)]) else 
  if tag=1866 then (quote s 0 2 0 2 0 [(383,20),(16381,15),(499423,8)]) else 
  if tag=2229 then (quote s 15761407 2 0 2 0 [(383,14),(16381,11),(524287,21)]) else none
private def state203 : State := follow initial [383,1951,8191,15607,16381,524287]
private def state204 : State := follow initial [383,1951,8191,15607,16381]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3802 then (quote s 15761407 4 0 16 0 [(13,160),(37,100),(127,78),(383,419),(393143,33),(499423,165)]) else 
  if tag=2114 then (quote s 16777183 2 0 2 0 [(13,11),(37,6),(127,6),(383,20),(15607,9)]) else 
  if tag=2473 then (quote s 0 4 0 2 0 [(13,32),(37,11),(127,11),(383,50),(15607,18)]) else none
private def state205 : State := follow initial [383,1951,8191,15607,23087,92347,131071,499423]
private def pick205 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1743 then (quote s 33292033 4 0 2 0 [(127,15),(383,9),(8191,6),(92347,15),(131071,42),(499423,44)]) else 
  if tag=1154 then (quote s 4194271 2 0 2 0 [(127,6),(383,22),(131071,10),(499423,9)]) else none
private def state206 : State := follow initial [383,1951,8191,15607,23087,92347,131071,524287,1048447]
private def state207 : State := follow initial [383,1951,8191,15607,23087,92347]
private def pick207 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3422 then (quote s 0 2 0 16 0 [(383,85),(8191,127),(92347,45),(524287,127)]) else none
private def state208 : State := follow initial [383,1951,8191,15607,23087]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3585 then (quote s 131071 4 524286 4 0 [(383,13),(8191,77),(15607,40)]) else none
private def state209 : State := follow initial [383,1951,8191,15607,36767,37591,131071,524287]
private def pick209 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2429 then (quote s 2096893 4 0 4 0 [(13,33),(15607,27),(37591,81),(131071,92),(524287,23)]) else none
private def state210 : State := follow initial [383,1951,8191,15607,36767,37591,131071]
private def pick210 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4027 then (quote s 524287 2 0 16 0 [(13,42),(8191,235),(37591,49),(131071,57)]) else none
private def state211 : State := follow initial [383,1951,8191,15607,37591,59747,75181]
private def pick211 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3792 then (quote s 0 12 0 2 0 [(8191,89),(59747,98),(75181,39),(524287,89)]) else none
private def state212 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,196583,499423,2405791]
private def state213 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,196583,524287,2405791,3145327,4811581]
private def pick213 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1499 then (quote s 68718952447 2 0 2 0 [(13,8),(15607,6),(98047,11),(524287,10),(76985287,8),(1610407423,10)]) else 
  if tag=3634 then (quote s 0 2 0 4 0 [(13,20),(15607,13),(98047,27),(524287,23),(76985287,20),(1610407423,25)]) else none
private def state214 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,196583,524287,2405791,4194271,4811581]
private def state215 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,196583,524287,2405791]
private def state216 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,196583,524287]
private def pick216 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=608 then (quote s 6492511 4 0 2 0 [(13,25),(15607,8),(75181,41),(98047,14),(131071,14),(524287,24)]) else 
  if tag=1769 then (quote s 9623167 4 0 2 0 [(13,32),(15607,11),(98047,25),(524287,35),(4194271,18)]) else none
private def state217 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,499423,524221]
private def state218 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,499423,524287,4194271,16777183]
private def pick218 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=962 then (quote s 39416496127 2 0 2 20 [(13,5),(98047,10),(262111,10),(499423,6),(1073733343,5)]) else 
  if tag=3871 then (quote s 0 4 0 2 48 [(13,11),(98047,24),(262111,24),(499423,13),(1073733343,11)]) else none
private def state219 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,499423,524287,9623167]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3435 then (quote s 30590663 2 0 2 6 [(13,9),(131071,15),(262111,5),(499423,16),(16777183,5)]) else none
private def state220 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,499423,524287]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1813 then (quote s 33554167 4 0 16 154 [(13,260),(75181,101),(262111,128),(499423,443),(524287,58),(4194271,33)]) else 
  if tag=2166 then (quote s 0 4 0 2 0 [(13,17),(75181,8),(131071,27),(499423,28),(9412511,47)]) else 
  if tag=2159 then (quote s 0 2 0 2 7 [(131071,18),(262111,5),(499423,19),(16777183,6)]) else none
private def state221 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,524221,524287,4194271]
private def state222 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,524221,524287]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5544 then (quote s 10196887 4 0 16 125 [(13,283),(15607,96),(75181,41),(98047,93),(131071,184),(524287,361)]) else 
  if tag=7766 then (quote s 13631383 4 0 16 0 [(13,158),(15607,123),(131071,109),(524287,433),(9412511,193)]) else none
private def state223 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,524287,786431,2405791,4194271]
private def state224 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,524287,1048573,2405791]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=642 then (quote s 6492511 4 0 2 20 [(13,27),(15607,9),(98047,26),(131071,14),(4811581,45)]) else 
  if tag=2770 then (quote s 9623161 2 0 2 8 [(13,18),(15607,8),(98047,15),(4194271,10)]) else 
  if tag=322 then (quote s 0 2 0 2 0 [(13,10),(15607,9),(4194271,15),(9412511,13),(9623161,7)]) else none
private def state225 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111,524287]
private def pick225 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1354 then (quote s 4194271 2 0 2 0 [(13,14),(15607,10),(75181,16),(98047,7),(131071,6),(524287,9)]) else 
  if tag=1675 then (quote s 4194271 2 0 2 10 [(13,10),(15607,9),(75181,13),(98047,7),(131071,5),(1048573,9)]) else 
  if tag=10176 then (quote s 3145721 2 0 2 5 [(13,7),(15607,7),(98047,5),(131071,20),(524287,5),(2405791,18)]) else 
  if tag=12330 then (quote s 6492511 2 0 2 0 [(13,10),(75181,21),(98047,10),(524287,12),(4194271,6)]) else 
  if tag=2550 then (quote s 0 4 0 4 53 [(13,53),(15607,35),(75181,59),(98047,37),(1048573,37),(4194271,17)]) else 
  if tag=7651 then (quote s 0 4 0 2 0 [(13,17),(15607,11),(98047,8),(131071,43),(2405791,38)]) else none
private def state226 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,262111]
private def pick226 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1415 then (quote s 811561 4 0 2 8 [(75181,60),(98047,8),(131071,35)]) else 
  if tag=2885 then (quote s 786431 2 0 2 0 [(13,5),(15607,5),(75181,26),(131071,15)]) else 
  if tag=852 then (quote s 2996537 2 0 2 5 [(98047,5),(131071,19),(2405791,17)]) else 
  if tag=3937 then (quote s 0 4 0 2 0 [(13,10),(98047,8),(131071,42),(2405791,36),(2996537,15)]) else none
private def state227 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,405781,524287,786431]
private def state228 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,405781,524287,811561,1048447,2096893,2405791]
private def state229 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,405781,524287,811561,1048447]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2948 then (quote s 4194271 4 0 256 3363 [(98047,1813),(524287,2034),(1048447,2062),(2405791,7092)]) else none
private def state230 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,405781]
private def pick230 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3933 then (quote s 811561 4 0 2 0 [(8191,57),(75181,25),(131071,15)]) else 
  if tag=2279 then (quote s 0 4 0 2 0 [(8191,57),(75181,25),(131071,15)]) else 
  if tag=1048 then (quote s 1048573 4 0 2 19 [(75181,49),(98047,7),(131071,29),(524287,20)]) else 
  if tag=1765 then (quote s 2096893 2 0 16 68 [(75181,176),(131071,101),(524287,67),(1048447,34)]) else 
  if tag=153 then (quote s 0 2 0 2 5 [(75181,22),(131071,13),(1048573,5)]) else 
  if tag=2755 then (quote s 0 12 0 2 64 [(75181,160),(98047,14),(131071,92),(405781,10),(524287,59),(2096893,13)]) else 
  if tag=3773 then (quote s 2405791 4 0 2 23 [(75181,24),(98047,9),(131071,53),(405781,6),(1048573,13),(2096893,8)]) else 
  if tag=1852 then (quote s 4194271 2 0 2 12 [(98047,6),(1048447,6),(1048573,8),(2405791,23)]) else 
  if tag=353 then (quote s 0 4 0 256 4017 [(98047,1582),(405781,845),(1048447,1214),(1048573,1914),(2405791,6838),(4194271,981)]) else none
private def state231 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,499423,524287,786431,1048447,1048573]
private def pick231 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2862 then (quote s 33554167 2 0 2 0 [(13,15),(499423,25),(4811581,11)]) else none
private def state232 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071,499423,524287,786431]
private def pick232 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2466 then (quote s 1048573 12 0 2 0 [(75181,212),(131071,122),(499423,8),(524287,31)]) else 
  if tag=1522 then (quote s 2096893 4 0 2 0 [(13,10),(75181,70),(98047,8),(131071,40),(524287,10)]) else 
  if tag=2168 then (quote s 0 4 0 2 0 [(13,10),(75181,70),(98047,8),(131071,40)]) else 
  if tag=3115 then (quote s 4194271 4 0 2 0 [(13,19),(98047,12),(131071,12),(499423,5),(524287,19),(2405791,65)]) else 
  if tag=1792 then (quote s 9623161 2 0 2 0 [(13,14),(98047,14),(499423,5),(524287,17),(4194271,9)]) else none
private def state233 : State := follow initial [383,1951,8191,15607,37591,75181,98047,131071]
private def pick233 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1427 then (quote s 524287 2 0 16 182 [(8191,137),(75181,60),(131071,35)]) else 
  if tag=2000 then (quote s 524287 2 0 2 0 [(75181,18),(131071,11),(196583,14)]) else 
  if tag=3461 then (quote s 786431 2 0 2 0 [(13,5),(8191,24),(75181,10),(131071,6)]) else 
  if tag=2172 then (quote s 851863 12 0 4 61 [(13,42),(8191,298),(15607,20),(75181,130),(98047,20),(131071,75),(524287,298)]) else 
  if tag=3524 then (quote s 1048573 2 0 2 8 [(75181,17),(131071,10),(499423,6),(524287,7)]) else 
  if tag=877 then (quote s 0 4 0 2 0 [(13,9),(8191,63),(75181,26),(131071,15)]) else 
  if tag=3478 then (quote s 1048573 2 0 256 1297 [(75181,2580),(131071,1480),(499423,775),(524287,939),(851863,608)]) else 
  if tag=686 then (quote s 2096893 2 0 2 11 [(75181,21),(131071,12),(499423,7),(524287,8)]) else 
  if tag=2666 then (quote s 0 2 0 2 10 [(13,6),(8191,6),(75181,21),(131071,12),(499423,9)]) else 
  if tag=2146 then (quote s 1048573 2 0 2 0 [(75181,17),(131071,10),(1048447,20)]) else 
  if tag=886 then (quote s 2405791 2 0 2 14 [(75181,8),(131071,18),(499423,11),(1048447,5),(1048573,6)]) else 
  if tag=397 then (quote s 0 4 0 256 0 [(13,1146),(15607,981),(75181,5738),(98047,677),(131071,3292),(1048447,6583)]) else 
  if tag=120 then (quote s 0 12 0 2 85 [(13,22),(75181,148),(98047,18),(131071,85),(499423,34),(524287,57),(2096893,13)]) else 
  if tag=4 then (quote s 2996537 12 0 2 79 [(98047,29),(131071,129),(499423,9),(851863,28),(1048573,31),(2405791,113)]) else 
  if tag=1754 then (quote s 2996537 2 0 2 8 [(13,5),(75181,10),(98047,6),(131071,22),(1048573,7)]) else 
  if tag=2844 then (quote s 2996537 4 0 2 20 [(13,10),(98047,11),(131071,42),(1048447,9),(1048573,13),(2405791,37)]) else 
  if tag=1297 then (quote s 4194271 2 0 4 21 [(13,13),(98047,14),(131071,9),(1048573,18),(2096893,10),(2405791,50)]) else 
  if tag=1844 then (quote s 0 4 0 2 0 [(131071,49),(2405791,42),(2996537,17)]) else 
  if tag=2273 then (quote s 0 2 0 2 0 [(13,5),(75181,11),(98047,5),(131071,25),(2996537,9)]) else 
  if tag=1324 then (quote s 0 4 0 2 0 [(13,12),(98047,8),(131071,47),(2405791,41),(2996537,17)]) else 
  if tag=339 then (quote s 4194271 4 0 2 0 [(13,18),(98047,11),(131071,11),(2405791,60),(2996537,24)]) else 
  if tag=2135 then (quote s 6291437 2 0 2 9 [(13,9),(98047,11),(2096893,8),(4194271,6),(4811581,19)]) else none
private def state234 : State := follow initial [383,1951,8191,15607,37591,75181,98047]
private def pick234 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3074 then (quote s 499423 4 524286 2 21 [(8191,16),(75181,7)]) else 
  if tag=3171 then (quote s 0 4 0 2 29 [(8191,22),(75181,10),(405781,28),(524287,22)]) else 
  if tag=3570 then (quote s 0 2 0 2 16 [(8191,12),(75181,6),(524287,12)]) else none
private def state235 : State := follow initial [383,1951,8191,15607,37591,75181,131071]
private def pick235 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9208 then (quote s 499423 2 524286 2 11 [(383,6),(8191,8)]) else 
  if tag=16092 then (quote s 0 4 524286 2 23 [(383,12),(8191,17),(75181,8),(131071,5)]) else 
  if tag=1033 then (quote s 0 2 0 2 14 [(383,7),(8191,10),(75181,5),(405781,13),(524287,10)]) else 
  if tag=15495 then (quote s 0 12 0 2 110 [(383,55),(75181,36),(131071,21),(405781,106),(524287,82)]) else 
  if tag=14081 then (quote s 0 2 0 2 20 [(383,10),(75181,7),(524287,15)]) else 
  if tag=7068 then (quote s 786431 4 0 2 6 [(383,23),(75181,15),(131071,9),(405781,44),(524287,34)]) else 
  if tag=15205 then (quote s 0 4 0 2 48 [(13,6),(383,26),(75181,16),(131071,9),(499423,6),(524287,36)]) else 
  if tag=4063 then (quote s 0 4 0 2 0 [(383,33),(75181,22),(131071,13),(524287,49)]) else none
private def state236 : State := follow initial [383,1951,8191,15607,37591]
private def pick236 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3908 then (quote s 131071 4 524286 16 0 [(8191,262),(15607,138),(59747,72)]) else 
  if tag=271 then (quote s 238991 4 524286 2 13 [(13,5),(383,7),(8191,38),(15607,21),(75181,5)]) else 
  if tag=1303 then (quote s 131071 2 524286 2 6 [(8191,17),(15607,9)]) else 
  if tag=3977 then (quote s 0 2 524286 16 61 [(13,47),(383,47),(8191,140),(15607,74)]) else 
  if tag=995 then (quote s 262111 2 524286 2 9 [(8191,7),(15607,14)]) else 
  if tag=2671 then (quote s 499423 4 524286 2 21 [(262111,32)]) else none
private def state237 : State := follow initial [383,1951,8191,15607]
private def pick237 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3228 then (quote s 122173 2 131070 4 12 [(13,9),(37,9),(127,12),(8191,17),(15607,9)]) else 
  if tag=3905 then (quote s 0 4 524286 2 0 [(8191,40),(15607,21)]) else 
  if tag=1585 then (quote s 0 4 524286 2 0 [(13,19),(37,19),(8191,36),(15607,19)]) else 
  if tag=3517 then (quote s 0 2 524286 2 0 [(13,8),(37,8),(8191,15),(15607,8)]) else 
  if tag=973 then (quote s 0 2 524286 2 9 [(13,7),(37,7),(127,9),(8191,13),(15607,7)]) else 
  if tag=282 then (quote s 0 4 524286 2 0 [(8191,38),(15607,20)]) else 
  if tag=142 then (quote s 246271 2 524286 4 0 [(8191,41),(15607,22)]) else 
  if tag=337 then (quote s 499423 4 524286 2 0 [(39623,22),(262111,26)]) else 
  if tag=3983 then (quote s 0 4 524286 2 0 [(8191,42),(15607,22)]) else 
  if tag=2974 then (quote s 0 4 0 4 0 [(8191,57),(37591,13),(405781,73),(524287,57)]) else 
  if tag=1391 then (quote s 0 4 524286 2 0 [(39623,24),(262111,29)]) else none
private def state238 : State := follow initial [383,1951,8191,16381,23087,92347,131071,249727]
private def pick238 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2394 then (quote s 25100287 4 0 2 0 [(127,19),(383,9),(16381,49),(92347,9),(131071,31),(249727,13)]) else 
  if tag=2402 then (quote s 33548287 2 0 4 0 [(127,15),(16381,15),(131071,28),(249727,15),(1568767,38)]) else 
  if tag=1099 then (quote s 16777183 2 0 2 0 [(127,5),(16381,17),(249727,5),(1568767,12),(4194271,17)]) else 
  if tag=966 then (quote s 33548287 12 0 2 0 [(127,62),(16381,34),(92347,37),(131071,95),(249727,50),(25100287,127)]) else 
  if tag=2275 then (quote s 33548287 2 0 2 0 [(127,6),(16381,6),(249727,6),(1568767,15),(4194271,23)]) else none
private def state239 : State := follow initial [383,1951,8191,16381,36767,37591]
private def state240 : State := follow initial [383,1951,8191,16381,37591,59747,75181,131071,524287,955951]
private def pick240 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1924 then (quote s 0 12 0 2 0 [(16381,34),(524287,67),(2405791,233),(4194271,34)]) else 
  if tag=91 then (quote s 0 4 2147483646 2 0 [(1951,13),(16381,6),(131071,6),(955951,26),(1048573,24)]) else none
private def state241 : State := follow initial [383,1951,8191,16381,37591]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1781 then (quote s 1048573 2 0 256 0 [(1951,1556),(75181,2584),(131071,1483)]) else 
  if tag=3297 then (quote s 0 2 0 2 23 [(13,5),(1951,6),(75181,8),(131071,5),(524287,17)]) else 
  if tag=402 then (quote s 0 2 0 2 13 [(75181,16),(131071,10),(249727,13)]) else 
  if tag=477 then (quote s 0 12 0 2 0 [(13,33),(75181,215),(98047,19),(131071,124),(249727,5)]) else none
private def state242 : State := follow initial [383,1951,8191,16381]
private def pick242 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1214 then (quote s 98047 2 131070 4 11 [(13,11),(37,11),(127,13),(1951,17)]) else 
  if tag=3690 then (quote s 0 12 0 16 0 [(127,85),(383,859),(1951,337),(16381,41),(92347,456),(131071,322),(524287,1285)]) else none
private def state243 : State := follow initial [383,1951,8191]
private def pick243 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=964 then (quote s 0 4 524286 2 0 [(13,5),(8191,55),(56827,5)]) else none
private def state244 : State := follow initial [383,1951,9397,15607,18793,98047,131071,150343,524287]
private def pick244 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1314 then (quote s 6291437 2 0 2 8 [(13,15),(15607,10),(98047,10),(131071,6),(150343,7)]) else 
  if tag=1764 then (quote s 4194271 4 0 2 13 [(13,28),(15607,16),(98047,18),(131071,10),(524287,17),(1202743,30)]) else 
  if tag=3059 then (quote s 9412511 2 0 16 37 [(13,77),(15607,37),(98047,72),(524287,88),(1202743,153),(4194271,44)]) else none
private def state245 : State := follow initial [383,1951,9397,15607,18793,98047,131071,150343]
private def state246 : State := follow initial [383,1951,9397,15607,18793,98047]
private def state247 : State := follow initial [383,1951,9397,15607,18793]
private def pick247 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3551 then (quote s 238991 4 524286 2 16 [(13,13),(383,8),(15607,25),(18793,13)]) else 
  if tag=2537 then (quote s 0 2 0 2 16 [(383,8),(150343,10),(524287,12)]) else 
  if tag=3223 then (quote s 786431 4 0 2 5 [(383,18),(131071,7),(150343,23),(405781,33),(524287,26)]) else 
  if tag=2978 then (quote s 0 4 0 2 37 [(13,5),(383,20),(131071,7),(150343,24),(499423,5),(524287,28)]) else 
  if tag=3189 then (quote s 0 12 0 2 0 [(383,59),(131071,23),(150343,77),(405781,114),(524287,89)]) else none
private def state248 : State := follow initial [383,1951]
private def pick248 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3609 then (quote s 36767 2 131070 2 0 [(383,13),(1951,5),(18793,9)]) else none
private def state249 : State := follow initial [383,2297,6343]
private def state250 : State := follow initial [383,2297,8191,9187,16381,37591,131071,524287,1048573,33548287]
private def pick250 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=956 then (quote s 511703623 4 2147483646 2 0 [(61,28),(9187,12),(131071,12),(1048573,27)]) else none
private def state251 : State := follow initial [383,2297,8191,9187,16381,37591,131071,524287,1048573]
private def pick251 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3717 then (quote s 73377631 2 0 16 0 [(13,223),(61,48),(9187,41),(16381,41),(37591,79),(131071,48)]) else 
  if tag=3353 then (quote s 109051903 2 0 2 0 [(13,6),(61,6),(9187,8),(16381,8),(37591,15),(1048573,6),(67108351,9)]) else 
  if tag=2473 then (quote s 300984493 2 0 2 0 [(61,8),(16381,6),(37591,21),(1048573,7),(67108351,12)]) else none
private def state252 : State := follow initial [383,2297,8191,9187,16381,37591,131071]
private def pick252 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=609 then (quote s 4811647 2 0 2 0 [(61,24),(9187,5),(16381,6),(37591,5),(524287,12),(4194271,6)]) else 
  if tag=2039 then (quote s 0 2 0 2 0 [(13,7),(61,23),(9187,5),(16381,6),(131071,7),(524287,11)]) else 
  if tag=2641 then (quote s 7995391 2 0 2 0 [(61,9),(16381,8),(37591,5),(524287,16),(4194271,8)]) else 
  if tag=1704 then (quote s 7995391 2 0 2 0 [(61,9),(9187,6),(16381,8),(524287,16),(3909463,9),(4194271,8)]) else 
  if tag=1893 then (quote s 0 4 0 4 0 [(61,121),(16381,29),(131071,15),(524287,58)]) else 
  if tag=3812 then (quote s 0 12 0 2 0 [(13,16),(61,195),(9187,22),(16381,47),(524287,93),(4194271,47)]) else 
  if tag=2162 then (quote s 16777183 2 0 2 0 [(61,14),(16381,14),(4194271,14)]) else 
  if tag=2279 then (quote s 15990781 4 0 2 0 [(16381,20),(524287,40),(3909463,22),(4194271,20)]) else 
  if tag=2544 then (quote s 0 12 0 2 0 [(16381,72),(524287,144),(3909463,77),(4194271,72)]) else none
private def state253 : State := follow initial [383,2297,8191,9187]
private def pick253 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4067 then (quote s 131071 2 524286 2 0 [(61,7),(8191,13),(9187,12),(15391,7)]) else 
  if tag=2430 then (quote s 131071 2 524286 4 0 [(13,14),(37,14),(8191,26),(9187,23),(15493,9)]) else 
  if tag=1623 then (quote s 262111 12 524286 2 0 [(61,61),(127,7),(8191,29),(9187,103),(15391,61),(131071,8)]) else 
  if tag=3252 then (quote s 0 4 524286 4 0 [(13,36),(37,44),(61,40),(127,10),(9187,67)]) else 
  if tag=198 then (quote s 293983 4 524286 2 0 [(61,24),(15391,24),(262111,23)]) else 
  if tag=3219 then (quote s 293983 2 524286 2 0 [(13,8),(37,5),(9187,5),(15493,8),(262111,12)]) else 
  if tag=2081 then (quote s 492511 4 524286 2 0 [(61,28),(262111,27),(293983,6)]) else 
  if tag=1026 then (quote s 0 4 524286 2 0 [(13,16),(15493,19),(262111,26),(293983,6)]) else 
  if tag=1721 then (quote s 0 4 0 2 0 [(123127,17),(131071,16),(293983,28),(524287,63)]) else none
private def state254 : State := follow initial [383,2297,8191,9397,18793,31231,131071]
private def pick254 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3947 then (quote s 0 12 0 2 0 [(13,49),(2297,29),(8191,141),(31231,23),(131071,36),(524287,141)]) else none
private def state255 : State := follow initial [383,2297,8191,9397]
private def pick255 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3713 then (quote s 262111 4 524286 2 0 [(13,15),(8191,14),(18793,15)]) else 
  if tag=3583 then (quote s 0 2 0 256 0 [(13,872),(2297,871),(31231,513),(150343,2769),(1048447,1588)]) else none
private def state256 : State := follow initial [383,2297,8191,15391]
private def pick256 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3967 then (quote s 0 12 524286 16 0 [(8191,970),(15493,129),(61561,517),(131071,61)]) else 
  if tag=1326 then (quote s 0 4 0 2 0 [(8191,35),(15493,19),(131071,9),(524287,35)]) else none
private def state257 : State := follow initial [383,2297]
private def state258 : State := follow initial [383,2927]
private def pick258 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1125 then (quote s 0 4 131070 2 0 [(383,14),(2927,28),(15391,42)]) else none
private def state259 : State := follow initial [383,3301,4513,8191]
private def pick259 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1509 then (quote s 0 2 0 2 20 [(383,10),(26407,5),(524287,15)]) else none
private def state260 : State := follow initial [383,3301,6143,8191,16381,24571,26407,52813,98047,131071]
private def pick260 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3297 then (quote s 7995391 4 0 2 0 [(61,37),(16381,36),(24571,13),(52813,11),(131071,18)]) else none
private def state261 : State := follow initial [383,3301,6143,8191,16381,24571,26407]
private def pick261 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1957 then (quote s 131071 4 524286 2 0 [(37,6),(61,29),(383,11),(24571,19)]) else 
  if tag=3617 then (quote s 0 4 0 2 0 [(37,11),(61,5),(383,31),(24571,48),(131071,9),(524287,36)]) else none
private def state262 : State := follow initial [383,3301,6143,8191]
private def state263 : State := follow initial [383,3301,7103,8191,16381,26407]
private def state264 : State := follow initial [383,3301]
private def pick264 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3682 then (quote s 0 2 0 2 6 [(61,15),(383,7),(3301,18)]) else none
private def state265 : State := follow initial [383]
private def pick265 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=901 then (quote s 0 2 0 256 801 [(13,933),(37,1777),(61,1131),(127,1279),(8191,1753)]) else 
  if tag=3469 then (quote s 15493 2 0 2 8 [(61,11),(383,5),(3847,7),(8191,21)]) else 
  if tag=1107 then (quote s 15391 2 0 2 0 [(61,13),(127,7),(6143,13),(8191,19)]) else 
  if tag=2771 then (quote s 15493 4 131070 2 0 [(61,20),(383,7),(6143,26),(8191,38),(15391,21)]) else none
private def state266 : State := follow initial [443,1523,6091,6343,8191]
private def state267 : State := follow initial [443,1663,1951,524287]
private def state268 : State := follow initial [443,1663,2657,8191,131071,170047,524287,1048447,1048573]
private def state269 : State := follow initial [443,1663,2657,8191,131071,170047,524287]
private def pick269 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13389 then (quote s 1689607 2 0 2 0 [(61,9),(127,5),(1663,20),(131071,16)]) else 
  if tag=8076 then (quote s 3405823 12 0 2 0 [(61,87),(127,45),(1663,59),(131071,166),(524287,42)]) else 
  if tag=7847 then (quote s 3405823 4 0 2 0 [(61,29),(127,16),(1663,19),(131071,56)]) else 
  if tag=9158 then (quote s 4194271 12 0 2 0 [(61,227),(127,21),(131071,34),(524287,108)]) else 
  if tag=5105 then (quote s 6758431 12 0 2 0 [(61,204),(127,13),(1663,53),(524287,97),(4194271,49)]) else none
private def state270 : State := follow initial [443,1663,2657,8191,131071,170047]
private def pick270 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3919 then (quote s 16777183 2 0 2 0 [(127,8),(1663,14),(131071,15),(499711,12)]) else 
  if tag=83 then (quote s 33292033 4 0 2 0 [(1663,38),(8191,10),(131071,31),(499711,33)]) else none
private def state271 : State := follow initial [443,1663,2657,8191,131071,262111]
private def pick271 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5425 then (quote s 1048573 4 0 2 0 [(61,16),(127,23),(1663,50),(131071,30),(524287,8)]) else none
private def state272 : State := follow initial [443,1663,2657]
private def pick272 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1414 then (quote s 0 2 0 2 0 [(127,5),(1663,6),(8191,17),(131071,5),(524287,17)]) else 
  if tag=392 then (quote s 0 12 0 2 0 [(127,27),(1663,58),(8191,136),(131071,34),(524287,136)]) else 
  if tag=4005 then (quote s 0 2 0 2 0 [(127,5),(1663,6),(8191,16),(524287,16)]) else none
private def state273 : State := follow initial [443,1663,2927,8191,28351,131071,262111,524221,524287]
private def pick273 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1837 then (quote s 3405823 4 0 2 0 [(127,20),(1663,9),(2927,8),(28351,45),(131071,39),(524287,10)]) else none
private def state274 : State := follow initial [443,1663,6143,8191,15493,16381,24571,28351,56701,131071,524287]
private def pick274 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3729 then (quote s 0 4 0 2 0 [(1663,16),(16381,25),(524287,50),(4194271,25)]) else none
private def state275 : State := follow initial [443,1663]
private def pick275 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=2887 then (quote s 10631 4 131070 2 7 [(61,29),(127,14),(443,23),(1663,5),(8191,40)]) else 
  if tag=19275 then (quote s 0 4 524286 2 0 [(443,25),(8191,42)]) else 
  if tag=32201 then (quote s 0 2 0 4 0 [(127,10),(1663,13),(8191,37),(28351,11),(131071,10),(524287,37)]) else 
  if tag=9285 then (quote s 0 4 0 2 0 [(127,22),(1663,41),(2927,7),(28351,29),(131071,25)]) else 
  if tag=21227 then (quote s 786271 2 0 4 0 [(1663,18),(15493,30),(56701,33),(131071,15)]) else none
private def state276 : State := follow initial [443,1951,2657,8191,10627,131071,524287,1048447,1048573,2096893]
private def state277 : State := follow initial [443,1951,2657,8191,10627,131071,524287,1048447,1105207]
private def state278 : State := follow initial [443,1951,2657,8191,10627,131071,524287]
private def state279 : State := follow initial [443,1951,2657,8191,10627,131071]
private def state280 : State := follow initial [443,1951,2657,8191,10627]
private def pick280 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1235 then (quote s 0 12 0 2 0 [(13,55),(8191,116),(10627,55),(524287,116)]) else none
private def state281 : State := follow initial [443,1951,3301,6143,8191,131071,262111]
private def pick281 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3290 then (quote s 0 2 0 2 0 [(443,12),(1951,13),(3301,10),(6143,12),(4194271,9)]) else none
private def state282 : State := follow initial [443,1951,3301,6143,8191,131071]
private def pick282 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=442 then (quote s 0 4 0 2 0 [(1951,10),(6143,25),(8191,37),(131071,10),(524287,37)]) else 
  if tag=1840 then (quote s 1048573 4 0 2 0 [(1951,17),(6143,43),(131071,17),(524287,5),(1048447,33)]) else none
private def state283 : State := follow initial [443,1951,3301,6143]
private def state284 : State := follow initial [443,1951,3301,8191,15607,16381,26407,131071]
private def state285 : State := follow initial [443,1951,3301,8191,15607,26407,28351,52813,56701,499423]
private def state286 : State := follow initial [443,1951,3301,8191,15607,26407,28351,52813]
private def pick286 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3833 then (quote s 524287 12 0 2 144 [(8191,108),(56701,63)]) else 
  if tag=2323 then (quote s 340211 4 524286 4 29 [(15607,46),(28351,9),(262111,44)]) else none
private def state287 : State := follow initial [443,1951,3301,8191,15607]
private def pick287 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=907 then (quote s 453631 4 524286 2 18 [(15607,27),(26407,5)]) else 
  if tag=756 then (quote s 340211 4 524286 2 21 [(15607,24),(16381,10),(28351,5)]) else 
  if tag=42 then (quote s 131071 4 524286 2 12 [(8191,35),(15607,19),(56701,5)]) else 
  if tag=3990 then (quote s 499423 2 524286 2 10 [(8191,8),(56701,5)]) else 
  if tag=4088 then (quote s 524221 4 524286 2 26 [(26407,5),(56701,11),(131071,5)]) else 
  if tag=255 then (quote s 0 4 524286 2 22 [(8191,17),(26407,5),(56701,10),(131071,5)]) else 
  if tag=3986 then (quote s 0 2 0 2 20 [(26407,5),(56701,9),(524287,15)]) else 
  if tag=2802 then (quote s 0 2 0 2 20 [(26407,5),(56701,9),(524287,15)]) else 
  if tag=2918 then (quote s 0 4 0 16 415 [(26407,63),(56701,167),(131071,73),(499423,43),(524287,289)]) else none
private def state288 : State := follow initial [443,1951,3301,8191,16381,26407,28351,52813]
private def pick288 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1507 then (quote s 249727 2 524286 16 107 [(16381,51),(28351,52)]) else 
  if tag=690 then (quote s 0 4 0 2 47 [(1951,10),(56701,20),(524287,35)]) else none
private def state289 : State := follow initial [443,1951,3301,8191]
private def state290 : State := follow initial [443]
private def pick290 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=422 then (quote s 10631 2 0 2 0 [(443,10),(1951,17),(8191,17)]) else 
  if tag=3660 then (quote s 0 4 131070 2 0 [(443,20),(2927,12),(3301,21),(8191,34)]) else 
  if tag=2713 then (quote s 0 2 0 2 0 [(61,7),(443,8),(3301,9),(6143,9),(8191,13)]) else 
  if tag=1436 then (quote s 138163 4 524286 4 0 [(2657,87),(8191,57),(15607,30)]) else none
private def state291 : State := follow initial [487,761]
private def state292 : State := follow initial [487,887,6143,56767,131071,524287]
private def pick292 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2442 then (quote s 1572607 2 0 2 0 [(13,6),(127,6),(487,6),(6143,6),(56767,21),(131071,9)]) else none
private def state293 : State := follow initial [487,887,6143]
private def state294 : State := follow initial [487,887,8191,15583,131071,414881791]
private def state295 : State := follow initial [487,887,8191,15583,131071]
private def pick295 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14597 then (quote s 0 2 0 2 0 [(13,8),(127,13),(887,15),(131071,8)]) else 
  if tag=2434 then (quote s 0 4 0 2 0 [(13,17),(127,30),(887,34),(131071,20),(1610416127,20)]) else none
private def state296 : State := follow initial [487,887,8191,15583,262111,524221,524287]
private def pick296 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12423 then (quote s 2147483647 2 0 2 7 [(13,8),(127,13),(887,15),(524287,10)]) else 
  if tag=13840 then (quote s 3489654271 2 0 2 5 [(13,5),(127,17),(887,20),(524221,5)]) else none
private def state297 : State := follow initial [487,887,8191,15583,262111,524287]
private def state298 : State := follow initial [487,887,8191,15583,405157]
private def state299 : State := follow initial [487,887,8191,15583,524287]
private def pick299 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1044 then (quote s 1048447 2 0 2 0 [(887,7),(15583,13),(524287,24)]) else 
  if tag=2722 then (quote s 1048447 4 0 2 0 [(13,6),(887,18),(15583,35),(524287,62)]) else 
  if tag=1760 then (quote s 1048447 4 0 2 14 [(13,8),(8191,6),(15583,32),(524287,60),(908287,6)]) else 
  if tag=4050 then (quote s 1048573 2 0 2 5 [(887,9),(15583,16),(524287,5),(1048447,15)]) else 
  if tag=2073 then (quote s 1048573 4 0 2 0 [(13,7),(887,21),(15583,40),(524287,5),(1048447,35)]) else 
  if tag=3926 then (quote s 1048573 4 0 2 0 [(13,7),(887,23),(15583,45),(524287,5),(1048447,40)]) else 
  if tag=3158 then (quote s 1048573 4 0 2 18 [(13,9),(15583,41),(524287,11),(908287,7),(1048447,38)]) else 
  if tag=3942 then (quote s 0 4 0 2 14 [(13,9),(887,21),(15583,38),(1048447,36),(1048573,6)]) else none
private def state300 : State := follow initial [487,887,8191,15583]
private def pick300 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=505 then (quote s 786431 2 0 2 0 [(887,19),(8191,16),(15583,9)]) else 
  if tag=3639 then (quote s 0 4 0 2 0 [(13,6),(887,39),(8191,36),(15583,18)]) else 
  if tag=3865 then (quote s 851863 4 0 2 0 [(13,5),(887,45),(8191,39),(15583,21)]) else 
  if tag=2816 then (quote s 3633151 2 0 256 0 [(13,1158),(887,1158),(195071,2191),(524287,1630)]) else none
private def state301 : State := follow initial [487,887,8191,16381,131071,524287,908287,16777183,33548287]
private def pick301 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3585 then (quote s 109051903 4 2147483646 2 16 [(13,14),(127,11),(487,10),(908287,42),(16777183,6),(67108351,36)]) else none
private def state302 : State := follow initial [487,887,8191,16381,131071,524287,908287,16777183]
private def state303 : State := follow initial [487,887,8191,16381,131071,524287,908287]
private def pick303 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=505 then (quote s 47865281 4 0 256 2465 [(13,3103),(127,4311),(487,544),(16381,2558),(131071,5042),(524287,679),(908287,728)]) else none
private def state304 : State := follow initial [487,887,8191,16381,131071,524287,1048573,4194271,33548287]
private def pick304 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3430 then (quote s 53107859401 2 0 2 8 [(127,6),(487,14),(1048573,6),(4194271,21),(33548287,8)]) else none
private def state305 : State := follow initial [487,887,8191,16381,131071,524287,1048573,4194271,33554167,14881390591]
private def state306 : State := follow initial [487,887,8191,16381,131071,524287,1048573,4194271,33554167]
private def pick306 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1341 then (quote s 357087977471 4 0 256 5124 [(13,4070),(487,989),(887,603),(16381,2274),(1048573,2761),(8522758417,1553)]) else none
private def state307 : State := follow initial [487,887,8191,16381,131071,524287,1048573,4194271,66572383]
private def pick307 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1404 then (quote s 1395130367 2 2147483646 2 8 [(887,7),(1048573,12),(4194271,8)]) else none
private def state308 : State := follow initial [487,887,8191,16381,131071,524287,1048573,4194271]
private def state309 : State := follow initial [487,887,8191,16381,131071,524287,1048573]
private def pick309 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2139 then (quote s 21798911 2 0 2 7 [(13,9),(127,11),(887,7),(16381,18),(131071,11)]) else 
  if tag=1224 then (quote s 33292033 2 0 2 7 [(127,9),(16381,24),(131071,12)]) else none
private def state310 : State := follow initial [487,887,8191,16381,131071,524287]
private def pick310 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=646 then (quote s 12482321 2 0 2 0 [(16381,11),(524287,22),(4194271,11)]) else none
private def state311 : State := follow initial [487,887,8191,16381,131071]
private def state312 : State := follow initial [487,887,8191,16381]
private def pick312 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=679 then (quote s 524287 2 0 2 16 [(13,8),(487,8),(887,14)]) else 
  if tag=1501 then (quote s 0 4 0 4 0 [(13,42),(487,42),(887,75),(524287,65)]) else none
private def state313 : State := follow initial [487,887,8191,48767,50647,56767]
private def pick313 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2273 then (quote s 1048573 12 0 2 0 [(48767,72),(56767,123),(131071,54),(524287,14),(1048447,107)]) else none
private def state314 : State := follow initial [487,887,8191,50647]
private def pick314 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2164 then (quote s 195071 4 524286 16 134 [(8191,279),(56767,81),(101293,91)]) else 
  if tag=3402 then (quote s 195071 2 524286 4 17 [(8191,37),(56767,12)]) else 
  if tag=930 then (quote s 340601 4 524286 4 39 [(8191,29),(56767,17),(101293,38)]) else 
  if tag=1255 then (quote s 0 2 0 16 0 [(8191,99),(56767,57),(101293,128),(524287,99)]) else 
  if tag=3462 then (quote s 0 2 0 16 131 [(56767,57),(101293,127),(524287,98)]) else 
  if tag=530 then (quote s 0 12 0 2 118 [(56767,52),(101293,115),(131071,23),(524287,89)]) else none
private def state315 : State := follow initial [487,887,8191]
private def pick315 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2742 then (quote s 0 4 524286 4 0 [(8191,81),(39623,34),(56767,12)]) else 
  if tag=3645 then (quote s 0 2 0 2 0 [(887,12),(8191,11),(101293,14),(524287,11)]) else none
private def state316 : State := follow initial [487,1523,3847,6091,8191,15583]
private def state317 : State := follow initial [487,1523,3847,6143,8191,15583,24571]
private def pick317 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=73 then (quote s 524287 4 0 2 0 [(8191,35),(15583,19),(24571,47),(131071,9)]) else none
private def state318 : State := follow initial [487,1523,3847]
private def state319 : State := follow initial [487,1523,5843,6091,8191,15391,16381,30781,61561]
private def state320 : State := follow initial [487,1523,5843,6091]
private def state321 : State := follow initial [487,1523,6091,6143,8191,15391,15583,16381]
private def pick321 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=862 then (quote s 0 12 0 2 0 [(6143,107),(16381,81),(194911,108),(1994623,11),(3940063,6),(4194271,81)]) else none
private def state322 : State := follow initial [487,1523,6091,6143,8191,15391,15583,24571,30781,131071]
private def state323 : State := follow initial [487,1523,6091,6143,8191,15391,15583,24571,30781]
private def pick323 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2942 then (quote s 786271 4 0 2 0 [(8191,42),(15583,22),(524287,42)]) else 
  if tag=2730 then (quote s 0 12 0 2 0 [(6091,11),(8191,130),(15583,68),(524287,130)]) else none
private def state324 : State := follow initial [487,1523,6091,6143,8191,15391,15583,30781,61561]
private def pick324 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4062 then (quote s 0 4 524286 2 0 [(6143,7),(8191,40),(15583,6),(61561,22)]) else 
  if tag=2860 then (quote s 0 2 0 2 0 [(6143,9),(8191,14),(15583,7),(524287,14)]) else none
private def state325 : State := follow initial [487,1523,6091,6143,8191,15391,16381,24571,30781,131071,194911,524287]
private def state326 : State := follow initial [487,1523,6091,6143,8191,15391]
private def state327 : State := follow initial [487,1523,6091]
private def state328 : State := follow initial [487,1523]
private def pick328 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2245 then (quote s 9137 4 0 2 13 [(13,15),(37,21),(487,31),(1523,7),(8191,29)]) else 
  if tag=2542 then (quote s 0 4 0 4 0 [(13,33),(37,36),(487,67),(8191,64)]) else none
private def state329 : State := follow initial [487,1663,5843,6143,8191,9397,16381,23371,24571,131071,524287]
private def state330 : State := follow initial [487,1663,5843,6143,8191,9397,18793,23371,24571,131071,150343,524287,747871]
private def state331 : State := follow initial [487,1663,5843,6143,8191,9397,18793,23371,24571,131071,150343,524287]
private def state332 : State := follow initial [487,1663,5843,6143,8191,9397,18793,23371,24571,131071,150343]
private def pick332 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3259 then (quote s 0 12 0 2 0 [(1663,47),(8191,151),(131071,38),(150343,132)]) else none
private def state333 : State := follow initial [487,1663,5843,6143,8191,9397,18793,23371,24571]
private def pick333 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=289 then (quote s 524221 2 524286 16 0 [(23371,73),(24571,69)]) else 
  if tag=620 then (quote s 0 12 0 2 0 [(1663,24),(8191,76),(23371,107),(24571,102),(131071,19),(524287,76)]) else 
  if tag=4036 then (quote s 0 12 0 2 0 [(1663,20),(8191,62),(23371,87),(24571,83),(150343,54),(524287,62)]) else 
  if tag=1567 then (quote s 0 4 524286 4 0 [(1663,9),(23371,41),(24571,39)]) else none
private def state334 : State := follow initial [487,1663,5843,6143,8191,9397]
private def state335 : State := follow initial [487,1663]
private def pick335 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1032 then (quote s 8191 4 0 2 17 [(37,30),(127,20),(487,30),(6143,19)]) else 
  if tag=2059 then (quote s 9397 2 0 4 17 [(37,17),(487,31),(8191,30)]) else 
  if tag=1067 then (quote s 15583 2 0 2 5 [(37,5),(127,5),(487,5),(6143,14),(8191,21)]) else 
  if tag=1295 then (quote s 0 2 0 16 43 [(37,42),(127,42),(6143,127),(8191,190)]) else none
private def state336 : State := follow initial [487]
private def pick336 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=40 then (quote s 0 4 8190 4 23 [(13,15),(37,40),(127,19),(487,29),(6143,19)]) else 
  if tag=1384 then (quote s 0 2 0 2 0 [(487,13),(3301,8),(6143,8),(7103,7),(8191,12)]) else none
private def state337 : State := follow initial [761,887,1951,3547,8191,131071,249727,524287,1048447]
private def state338 : State := follow initial [761,887,1951,3547,8191,131071,249727]
private def state339 : State := follow initial [761,887,1951,3547,8191,131071,262111,524221,524287]
private def state340 : State := follow initial [761,887,1951,3547,8191,131071,262111]
private def state341 : State := follow initial [761,887,1951,3547,8191,131071,524287]
private def pick341 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=551 then (quote s 1048573 4 0 2 0 [(1951,15),(3547,32),(131071,14),(633151,46)]) else 
  if tag=91 then (quote s 1266301 4 0 4 0 [(1951,37),(3547,81),(131071,35),(524287,9),(1048447,70)]) else 
  if tag=2312 then (quote s 0 4 0 2 0 [(761,6),(1951,18),(3547,39),(131071,17),(1048447,34)]) else none
private def state342 : State := follow initial [761,887,1951,3547,8191]
private def pick342 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3571 then (quote s 524287 4 0 2 0 [(13,27),(761,25),(1951,9),(3547,18),(8191,33),(131071,8)]) else 
  if tag=14 then (quote s 0 4 0 2 0 [(13,22),(761,21),(3547,15),(8191,27),(524287,26)]) else 
  if tag=1698 then (quote s 0 4 0 2 0 [(13,26),(761,26),(1951,9),(3547,18),(524287,31)]) else none
private def state343 : State := follow initial [887,1523,1663,1951,3547,8191,16381,131071,524287,1816063]
private def pick343 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3218 then (quote s 99793051 4 2147483646 2 0 [(1523,12),(1951,62),(16381,7),(67108351,26)]) else none
private def state344 : State := follow initial [887,1523,1663,1951,3547,8191,16381,131071,524287]
private def pick344 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3258 then (quote s 0 4 0 2 0 [(1523,28),(1663,13),(1951,6),(16381,21),(524287,41),(4194271,21)]) else none
private def state345 : State := follow initial [887,1523,1663,1951,3547,8191]
private def state346 : State := follow initial [887]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state119,state290,state56,state257,state242,state247,state128,state145,state258,state65] := by
  have checked45 : impossible state45 := replay [] True.intro pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [] True.intro pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [] True.intro pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state45,state46,state47] ⟨checked45,checked46,checked47,True.intro⟩ pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state48,state49] ⟨checked48,checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state50] ⟨checked50,True.intro⟩ pick51 state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state53,state54] ⟨checked53,checked54,True.intro⟩ (fun _ => none) state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state51,state52,state55] ⟨checked51,checked52,checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro (fun _ => none) state65 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro (fun _ => none) state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state73] ⟨checked73,True.intro⟩ pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro (fun _ => none) state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state75] ⟨checked75,True.intro⟩ pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state79] ⟨checked79,True.intro⟩ pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro pick81 state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state85] ⟨checked85,True.intro⟩ pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state81,state82,state83,state84,state86] ⟨checked81,checked82,checked83,checked84,checked86,True.intro⟩ pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state76,state78,state80,state87] ⟨checked76,checked78,checked80,checked87,True.intro⟩ pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro (fun _ => none) state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro (fun _ => none) state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [state89,state90] ⟨checked89,checked90,True.intro⟩ pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [] True.intro pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [] True.intro pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state95] ⟨checked95,True.intro⟩ (fun _ => none) state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state97,state98] ⟨checked97,checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state92,state93,state94,state96,state99] ⟨checked92,checked93,checked94,checked96,checked99,True.intro⟩ pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state88,state91,state100] ⟨checked88,checked91,checked100,True.intro⟩ pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [state71,state72,state74,state101] ⟨checked71,checked72,checked74,checked101,True.intro⟩ pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state103,state104] ⟨checked103,checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [state105] ⟨checked105,True.intro⟩ pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [] True.intro pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [state107] ⟨checked107,True.intro⟩ pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [state109] ⟨checked109,True.intro⟩ pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [] True.intro pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state110,state111,state112,state113] ⟨checked110,checked111,checked112,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [state108,state114,state115] ⟨checked108,checked114,checked115,True.intro⟩ pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [] True.intro pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [state117] ⟨checked117,True.intro⟩ pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state70,state102,state106,state116,state118] ⟨checked70,checked102,checked106,checked116,checked118,True.intro⟩ pick119 state119 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro (fun _ => none) state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [state126] ⟨checked126,True.intro⟩ pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state127] ⟨checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [state144] ⟨checked144,True.intro⟩ pick145 state145 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [] True.intro (fun _ => none) state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [state240] ⟨checked240,True.intro⟩ pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [state238,state239,state241] ⟨checked238,checked239,checked241,True.intro⟩ pick242 state242 (by decide +kernel)
  have checked244 : impossible state244 := replay [] True.intro pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state244] ⟨checked244,True.intro⟩ (fun _ => none) state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [state245] ⟨checked245,True.intro⟩ (fun _ => none) state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state246] ⟨checked246,True.intro⟩ pick247 state247 (by decide +kernel)
  have checked249 : impossible state249 := replay [] True.intro (fun _ => none) state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state250] ⟨checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [state251] ⟨checked251,True.intro⟩ pick252 state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [state252] ⟨checked252,True.intro⟩ pick253 state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [] True.intro pick254 state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [state254] ⟨checked254,True.intro⟩ pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [] True.intro pick256 state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [state249,state253,state255,state256] ⟨checked249,checked253,checked255,checked256,True.intro⟩ (fun _ => none) state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [] True.intro pick258 state258 (by decide +kernel)
  have checked266 : impossible state266 := replay [] True.intro (fun _ => none) state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro (fun _ => none) state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [] True.intro (fun _ => none) state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [state268] ⟨checked268,True.intro⟩ pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state269] ⟨checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [state270,state271] ⟨checked270,checked271,True.intro⟩ pick272 state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro pick273 state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [] True.intro pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state267,state272,state273,state274] ⟨checked267,checked272,checked273,checked274,True.intro⟩ pick275 state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [] True.intro (fun _ => none) state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [] True.intro (fun _ => none) state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [state276,state277] ⟨checked276,checked277,True.intro⟩ (fun _ => none) state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [state278] ⟨checked278,True.intro⟩ (fun _ => none) state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [state279] ⟨checked279,True.intro⟩ pick280 state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [] True.intro pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state281] ⟨checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [state282] ⟨checked282,True.intro⟩ (fun _ => none) state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [] True.intro (fun _ => none) state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [] True.intro (fun _ => none) state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [state285] ⟨checked285,True.intro⟩ pick286 state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [state284,state286] ⟨checked284,checked286,True.intro⟩ pick287 state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [] True.intro pick288 state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [state287,state288] ⟨checked287,checked288,True.intro⟩ (fun _ => none) state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [state266,state275,state280,state283,state289] ⟨checked266,checked275,checked280,checked283,checked289,True.intro⟩ pick290 state290 (by decide +kernel)
  exact ⟨checked119,checked290,checked56,checked257,checked242,checked247,checked128,checked145,checked258,checked65,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state199,state41,state18,state143,state62,state69,state346,state64,state131,state129] := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state2] ⟨checked2,True.intro⟩ pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro (fun _ => none) state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state3,state4,state5] ⟨checked3,checked4,checked5,True.intro⟩ pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state8] ⟨checked8,True.intro⟩ pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state6,state7,state9] ⟨checked6,checked7,checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [state10] ⟨checked10,True.intro⟩ pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [state14,state15] ⟨checked14,checked15,True.intro⟩ pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [state1,state11,state13,state16] ⟨checked1,checked11,checked13,checked16,True.intro⟩ pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state17] ⟨checked17,True.intro⟩ (fun _ => none) state18 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro (fun _ => none) state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state22] ⟨checked22,True.intro⟩ pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [] True.intro (fun _ => none) state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro (fun _ => none) state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state24,state25] ⟨checked24,checked25,True.intro⟩ (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state28] ⟨checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [state29,state30] ⟨checked29,checked30,True.intro⟩ pick31 state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [state27,state31,state32] ⟨checked27,checked31,checked32,True.intro⟩ (fun _ => none) state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [state33] ⟨checked33,True.intro⟩ (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state35] ⟨checked35,True.intro⟩ pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro (fun _ => none) state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state23,state26,state34,state36,state37,state38,state39,state40] ⟨checked23,checked26,checked34,checked36,checked37,checked38,checked39,checked40,True.intro⟩ pick41 state41 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state57] ⟨checked57,True.intro⟩ pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58,True.intro⟩ (fun _ => none) state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro pick60 state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state60] ⟨checked60,True.intro⟩ pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state59,state61] ⟨checked59,checked61,True.intro⟩ pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [state63] ⟨checked63,True.intro⟩ pick64 state64 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro (fun _ => none) state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state67] ⟨checked67,True.intro⟩ pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state66,state68] ⟨checked66,checked68,True.intro⟩ (fun _ => none) state69 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro pick129 state129 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro pick131 state131 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state134,state135] ⟨checked134,checked135,True.intro⟩ pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [] True.intro pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [state138] ⟨checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [] True.intro pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [state139,state140,state141] ⟨checked139,checked140,checked141,True.intro⟩ (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state136,state137,state142] ⟨checked136,checked137,checked142,True.intro⟩ pick143 state143 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro (fun _ => none) state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [] True.intro pick159 state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [state159] ⟨checked159,True.intro⟩ pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state162] ⟨checked162,True.intro⟩ pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state164] ⟨checked164,True.intro⟩ (fun _ => none) state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [state165] ⟨checked165,True.intro⟩ pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state167] ⟨checked167,True.intro⟩ (fun _ => none) state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro pick169 state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [state169] ⟨checked169,True.intro⟩ (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro (fun _ => none) state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [state166,state168,state170,state171,state172] ⟨checked166,checked168,checked170,checked171,checked172,True.intro⟩ pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro (fun _ => none) state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state174] ⟨checked174,True.intro⟩ (fun _ => none) state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [] True.intro pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro (fun _ => none) state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [] True.intro (fun _ => none) state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [] True.intro pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state180,state181] ⟨checked180,checked181,True.intro⟩ pick182 state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [state182] ⟨checked182,True.intro⟩ pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [state179,state183] ⟨checked179,checked183,True.intro⟩ pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state177,state178,state184] ⟨checked177,checked178,checked184,True.intro⟩ (fun _ => none) state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state186] ⟨checked186,True.intro⟩ pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state191] ⟨checked191,True.intro⟩ pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [state175,state176,state185,state187,state189,state190,state192] ⟨checked175,checked176,checked185,checked187,checked189,checked190,checked192,True.intro⟩ pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [] True.intro pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state196] ⟨checked196,True.intro⟩ pick197 state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state160,state161,state163,state173,state193,state194,state195,state197] ⟨checked160,checked161,checked163,checked173,checked193,checked194,checked195,checked197,True.intro⟩ pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state158,state198] ⟨checked158,checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked343 : impossible state343 := replay [] True.intro pick343 state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [state343] ⟨checked343,True.intro⟩ pick344 state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [state344] ⟨checked344,True.intro⟩ (fun _ => none) state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [state345] ⟨checked345,True.intro⟩ (fun _ => none) state346 (by decide +kernel)
  exact ⟨checked199,checked41,checked18,checked143,checked62,checked69,checked346,checked64,checked131,checked129,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state336,state237,state157,state264,state342,state124,state21,state44,state42,state132,state125] := by
  have checked19 : impossible state19 := replay [] True.intro pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro (fun _ => none) state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state19,state20] ⟨checked19,checked20,True.intro⟩ (fun _ => none) state21 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro (fun _ => none) state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state43] ⟨checked43,True.intro⟩ pick44 state44 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state121] ⟨checked121,True.intro⟩ pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [state122] ⟨checked122,True.intro⟩ pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state123] ⟨checked123,True.intro⟩ pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro pick125 state125 (by decide +kernel)
  have checked132 : impossible state132 := replay [] True.intro (fun _ => none) state132 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro (fun _ => none) state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro (fun _ => none) state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro (fun _ => none) state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state150] ⟨checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [state149,state151] ⟨checked149,checked151,True.intro⟩ pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state146,state147,state148,state152] ⟨checked146,checked147,checked148,checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [state153] ⟨checked153,True.intro⟩ pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro (fun _ => none) state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [state155] ⟨checked155,True.intro⟩ pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state154,state156] ⟨checked154,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [state201] ⟨checked201,True.intro⟩ pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [] True.intro (fun _ => none) state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state200,state202,state203] ⟨checked200,checked202,checked203,True.intro⟩ pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro (fun _ => none) state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [state205,state206] ⟨checked205,checked206,True.intro⟩ pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state207] ⟨checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [state209] ⟨checked209,True.intro⟩ pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [] True.intro pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro (fun _ => none) state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state213,state214] ⟨checked213,checked214,True.intro⟩ (fun _ => none) state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state215] ⟨checked215,True.intro⟩ pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [] True.intro (fun _ => none) state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro pick218 state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [] True.intro pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [state218,state219] ⟨checked218,checked219,True.intro⟩ pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro (fun _ => none) state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state221] ⟨checked221,True.intro⟩ pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro (fun _ => none) state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state223,state224] ⟨checked223,checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [state217,state220,state222,state225] ⟨checked217,checked220,checked222,checked225,True.intro⟩ pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro (fun _ => none) state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [] True.intro (fun _ => none) state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [state228] ⟨checked228,True.intro⟩ pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state227,state229] ⟨checked227,checked229,True.intro⟩ pick230 state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [state231] ⟨checked231,True.intro⟩ pick232 state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state212,state216,state226,state230,state232] ⟨checked212,checked216,checked226,checked230,checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [state233] ⟨checked233,True.intro⟩ pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state211,state234,state235] ⟨checked211,checked234,checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [state204,state208,state210,state236] ⟨checked204,checked208,checked210,checked236,True.intro⟩ pick237 state237 (by decide +kernel)
  have checked259 : impossible state259 := replay [] True.intro pick259 state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro pick260 state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state261] ⟨checked261,True.intro⟩ (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [state259,state262,state263] ⟨checked259,checked262,checked263,True.intro⟩ pick264 state264 (by decide +kernel)
  have checked291 : impossible state291 := replay [] True.intro (fun _ => none) state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [] True.intro pick292 state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [state292] ⟨checked292,True.intro⟩ (fun _ => none) state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro (fun _ => none) state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [state294] ⟨checked294,True.intro⟩ pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [] True.intro pick296 state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [] True.intro (fun _ => none) state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [] True.intro (fun _ => none) state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [] True.intro pick299 state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [state295,state296,state297,state298,state299] ⟨checked295,checked296,checked297,checked298,checked299,True.intro⟩ pick300 state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [] True.intro pick301 state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [state301] ⟨checked301,True.intro⟩ (fun _ => none) state302 (by decide +kernel)
  have checked303 : impossible state303 := replay [state302] ⟨checked302,True.intro⟩ pick303 state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [] True.intro pick304 state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [] True.intro (fun _ => none) state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [state305] ⟨checked305,True.intro⟩ pick306 state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [] True.intro pick307 state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [state304,state306,state307] ⟨checked304,checked306,checked307,True.intro⟩ (fun _ => none) state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [state308] ⟨checked308,True.intro⟩ pick309 state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [state303,state309] ⟨checked303,checked309,True.intro⟩ pick310 state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [state310] ⟨checked310,True.intro⟩ (fun _ => none) state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [state311] ⟨checked311,True.intro⟩ pick312 state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [] True.intro pick313 state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [] True.intro pick314 state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [state300,state312,state313,state314] ⟨checked300,checked312,checked313,checked314,True.intro⟩ pick315 state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [] True.intro (fun _ => none) state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [] True.intro pick317 state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [state316,state317] ⟨checked316,checked317,True.intro⟩ (fun _ => none) state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [] True.intro (fun _ => none) state319 (by decide +kernel)
  have checked320 : impossible state320 := replay [state319] ⟨checked319,True.intro⟩ (fun _ => none) state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [] True.intro pick321 state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [] True.intro (fun _ => none) state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [state322] ⟨checked322,True.intro⟩ pick323 state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro pick324 state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [] True.intro (fun _ => none) state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [state321,state323,state324,state325] ⟨checked321,checked323,checked324,checked325,True.intro⟩ (fun _ => none) state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [state326] ⟨checked326,True.intro⟩ (fun _ => none) state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [state318,state320,state327] ⟨checked318,checked320,checked327,True.intro⟩ pick328 state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [] True.intro (fun _ => none) state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [] True.intro (fun _ => none) state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [state330] ⟨checked330,True.intro⟩ (fun _ => none) state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [state331] ⟨checked331,True.intro⟩ pick332 state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [state332] ⟨checked332,True.intro⟩ pick333 state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [state329,state333] ⟨checked329,checked333,True.intro⟩ (fun _ => none) state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [state334] ⟨checked334,True.intro⟩ pick335 state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [state291,state293,state315,state328,state335] ⟨checked291,checked293,checked315,checked328,checked335,True.intro⟩ pick336 state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [] True.intro (fun _ => none) state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [state337] ⟨checked337,True.intro⟩ (fun _ => none) state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [] True.intro (fun _ => none) state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [state339] ⟨checked339,True.intro⟩ (fun _ => none) state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [] True.intro pick341 state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [state338,state340,state341] ⟨checked338,checked340,checked341,True.intro⟩ pick342 state342 (by decide +kernel)
  exact ⟨checked336,checked237,checked157,checked264,checked342,checked124,checked21,checked44,checked42,checked132,checked125,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked119 : impossible state119 := @group0.1
  have checked290 : impossible state290 := @group0.2.1
  have checked56 : impossible state56 := @group0.2.2.1
  have checked257 : impossible state257 := @group0.2.2.2.1
  have checked242 : impossible state242 := @group0.2.2.2.2.1
  have checked247 : impossible state247 := @group0.2.2.2.2.2.1
  have checked128 : impossible state128 := @group0.2.2.2.2.2.2.1
  have checked145 : impossible state145 := @group0.2.2.2.2.2.2.2.1
  have checked258 : impossible state258 := @group0.2.2.2.2.2.2.2.2.1
  have checked65 : impossible state65 := @group0.2.2.2.2.2.2.2.2.2.1
  have checked199 : impossible state199 := @group1.1
  have checked41 : impossible state41 := @group1.2.1
  have checked18 : impossible state18 := @group1.2.2.1
  have checked143 : impossible state143 := @group1.2.2.2.1
  have checked62 : impossible state62 := @group1.2.2.2.2.1
  have checked69 : impossible state69 := @group1.2.2.2.2.2.1
  have checked346 : impossible state346 := @group1.2.2.2.2.2.2.1
  have checked64 : impossible state64 := @group1.2.2.2.2.2.2.2.1
  have checked131 : impossible state131 := @group1.2.2.2.2.2.2.2.2.1
  have checked129 : impossible state129 := @group1.2.2.2.2.2.2.2.2.2.1
  have checked336 : impossible state336 := @group2.1
  have checked237 : impossible state237 := @group2.2.1
  have checked157 : impossible state157 := @group2.2.2.1
  have checked264 : impossible state264 := @group2.2.2.2.1
  have checked342 : impossible state342 := @group2.2.2.2.2.1
  have checked124 : impossible state124 := @group2.2.2.2.2.2.1
  have checked21 : impossible state21 := @group2.2.2.2.2.2.2.1
  have checked44 : impossible state44 := @group2.2.2.2.2.2.2.2.1
  have checked42 : impossible state42 := @group2.2.2.2.2.2.2.2.2.1
  have checked132 : impossible state132 := @group2.2.2.2.2.2.2.2.2.2.1
  have checked125 : impossible state125 := @group2.2.2.2.2.2.2.2.2.2.2.1
  have checked120 : impossible state120 := replay [state64,state65,state69,state119] ⟨checked64,checked65,checked69,checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked130 : impossible state130 := replay [state56,state62,state120,state124,state125,state128,state129] ⟨checked56,checked62,checked120,checked124,checked125,checked128,checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked133 : impossible state133 := replay [state42,state44,state130,state131,state132] ⟨checked42,checked44,checked130,checked131,checked132,True.intro⟩ pick133 state133 (by decide +kernel)
  have checked243 : impossible state243 := replay [state157,state199,state237,state242] ⟨checked157,checked199,checked237,checked242,True.intro⟩ pick243 state243 (by decide +kernel)
  have checked248 : impossible state248 := replay [state143,state145,state243,state247] ⟨checked143,checked145,checked243,checked247,True.intro⟩ pick248 state248 (by decide +kernel)
  have checked265 : impossible state265 := replay [state21,state41,state133,state248,state257,state258,state264] ⟨checked21,checked41,checked133,checked248,checked257,checked258,checked264,True.intro⟩ pick265 state265 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state18,state265,state290,state336,state342,state346] ⟨checked18,checked265,checked290,checked336,checked342,checked346,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT61127F.Search

namespace OMA.SuppliersT61127F.Search
/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,61,127,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n73 : 73∉P) (n103 : 103∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n73,n103⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT61127F.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1.H3 := by
  intro a P
  exact @OMA.SuppliersT61127F.Search.branch_impossible a P
