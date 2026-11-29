import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT73127F.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,73,127,137,257,547}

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
  no61 : 61∉P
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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠61 ∧ q≠103)) && decide (¬9∣q+1) && !(properFactor q (factor q))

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
  have n61 : p≠61 := fun eq => C.no61 (eq ▸ pP)
  have n103 : p≠103 := fun eq => C.no103 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n61,n103]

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

def initial : State := ⟨3,[13,31,73,127],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · decide
      · exact False.elim (fixed 37 73 pr gt (by decide) (by decide) dv)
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

end OMA.SuppliersT73127F.Search

namespace OMA.SuppliersT73127F.Search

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

end OMA.SuppliersT73127F.Search


namespace OMA.SuppliersT73127F.Search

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

end OMA.SuppliersT73127F.Search


namespace OMA.SuppliersT73127F.Search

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

end OMA.SuppliersT73127F.Search

namespace OMA.SuppliersT73127F.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,19,89,29] else [23,251,43,17,8951]) else (if r < 3 then [193,23,197,1613,37,19,1847,17] else (if r < 4 then [31,41,67273,29,4842251] else [541,53,89,631,193,389,229,113,179,131]))) else (if r < 7 then (if r < 6 then [89,17,47,283,1511,131,659,211,136739,449] else [19,43,23,47,313,241,17]) else (if r < 8 then [17,23,5923,4987,653,251,163,61,147409,41,67,19,31] else (if r < 9 then [113,1361,61,181,23,349,607,17] else [59,199,61,37])))) else (if r < 15 then (if r < 12 then (if r < 11 then [733,101,1277,997,23,547] else [23,19,53,61,59,71,541,37,1171,4003,16139,29,15991,173]) else (if r < 13 then [137,19,113,406267,433,2579] else (if r < 14 then [41,409,3803,47,449,83,67] else [29,1549,31,601,10883,911,23,641,89]))) else (if r < 17 then (if r < 16 then [19,631,283,149,103,97] else [41,19,197,191,17,359,659,31,307,2387729]) else (if r < 18 then [17,37,491,41,107,29,8053,173,251,5531] else (if r < 19 then [41,17,31,389,55793,48781,39847,24533,29] else [43,37,367,17,109,16183,163,557])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [661,6481,17,137,19,283,17989,53,23,20809,29,14479,79,149] else [211,887,4903,179,607,17,41,74317,139]) else (if r < 23 then [59,149,199,2837,71,1019,137,401,118411,281] else (if r < 24 then [17,199,67,8647,4789] else [1193,17,1667,1607,23,1487,571,41,31,71]))) else (if r < 27 then (if r < 26 then [19,83,7873,337,20789,31,359,1583,53,38501] else [61,31,29,43,103,37,47,101,9043,17,97,311197,19]) else (if r < 28 then [17,23,19,347,113,557] else (if r < 29 then [37,53,23,9067] else [19,421,89,71,58537,101,1213,29,8273])))) else (if r < 35 then (if r < 32 then (if r < 31 then [31,41,19] else [37,293,23,4679,9851,79,47]) else (if r < 33 then [19,113,397,71,31,619,13463,53,17,127] else (if r < 34 then [19,31,23,14821,23201,1021,17,1283,107,113] else [277,191,173,19,313,241,51827,67,1423]))) else (if r < 37 then (if r < 36 then [19,17,1019,29,24137,1429,1277,270833,257] else [17,59,2297,67]) else (if r < 38 then [139,37,14723,353,17,6571,67,19,59,41,3511] else (if r < 39 then [19,31,379,1667,37,113,17,83,43] else [19,17,103,23,73,1806341,26459])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [41,89,71,173,43,29,109,59,1483,571,12907] else [17,181,19,107,4021,197,3967,43,269,23]) else (if r < 43 then [19583,1181,71,97,151] else (if r < 44 then [53,103,168409,109,47] else [149,19,103,127,151,43,50741,2753,1215649,17,116741]))) else (if r < 47 then (if r < 46 then [37,47,1291,101,1031,6131,653,1511,353,17] else [29,17,131,53,1223,13417,67,13367,524047,137,31]) else (if r < 48 then [71,79,31,1061,107,353,41,17,23,997] else (if r < 49 then [31,23,53,17,317,19,587,47,3911,1367,3001,58417,186481] else [23,379,1483,16223,17,2677,269,3923])))) else (if r < 55 then (if r < 52 then (if r < 51 then [163,67,419,23] else [547,71,127,23,19,17,37,773]) else (if r < 53 then [1699,23,127,12973,491] else (if r < 54 then [71,61,17359,7643,193,157,73613,23,73,271] else [29,227,1531,47,19,1567,457,2207,1789]))) else (if r < 57 then (if r < 56 then [47,593,3491,43,101,19,23,97,199] else [23,53,17,2087,37]) else (if r < 58 then [17,29,449,12269,16069,5261,37] else (if r < 59 then [23,271,47,127,37,41,19,149,61,109,1367] else [23,67,89,401,36037,139,19,29,491])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [31,53,71,47,16763,25189,1601,109,43,65141,83,17,19,26177,63533,2377,12757,421] else [107,601]) else (if r < 63 then [881,251,55381,5563,17] else (if r < 64 then [719,24337,95929,89,17] else [23,19,593,409,53,107,97,22861,31]))) else (if r < 67 then (if r < 66 then [31,1019,1621,89,233,23,81049,101,577007,353,5749,37,41] else [197,43,4817,3109,109,17,29,503,773,19,167,31]) else (if r < 68 then [29,1613,41,269,11489,2273,157877,233] else (if r < 69 then [17,1801,2237,3463,12437,109,83,179209,62171] else [173,17,53,29,5261,43,101,61,3067,1051,92791])))) else (if r < 75 then (if r < 72 then (if r < 71 then [17,101,19,67,61,1447,293,31] else [89,43,4789,1553,17,23,719,151]) else (if r < 73 then [19,29,113,139,23,17,1583,59,1301,80909,211,4861,33311] else (if r < 74 then [163,29,157,41,823,6079,59,193,383,239] else [83,73,29,223,41,353,677,17,485371,30871]))) else (if r < 77 then (if r < 76 then [11351,103,829,4219] else [37,1999,23,28627,53,575849,29,32027,586273]) else (if r < 78 then [29,31,1109,16763,19,57271,257,14639,23,17,3449] else (if r < 79 then [257,31,47,8171,41,67,97,73,3631,23,179] else [127,59,239,17923,41,42899,37,359,61,23])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [41,47,2551,613,661,19,319279,167,23] else [43,29,89,137,79,389,19,17,109,181,97,653,167]) else (if r < 83 then [37,32971,10889,19,157,4421] else (if r < 84 then [83,23,6793,173,991,29,293,121259] else [73,41,331,37,31,67]))) else (if r < 87 then (if r < 86 then [17,773,23,103,139,24077,50321,677,29,563,19,1427] else [17,23,43,709,19,367,41,97,29]) else (if r < 88 then [89,47,37,56821,3371] else (if r < 89 then [211,3779,43,1637,61,79,23,18041,47] else [31,2591,199,8599,197,23])))) else (if r < 95 then (if r < 92 then (if r < 91 then [1009,619,17,21803,113,59,23,37,101,29,218711,2081,73] else [23,373,89,9883,211,79,101]) else (if r < 93 then [59,19,17,4349,593,1013,83,137,37,3673,89,31,23,2027] else (if r < 94 then [37,43,23,4271,97,1993,41,19,17,281,67,61,8652781] else [41,47,6037,293,149,43,37,13159,29,5281,19,17,107]))) else (if r < 97 then (if r < 96 then [47,1741,53,17,18049,151,2129,23] else [1699,13063,971,227,17,167,79,109,31,1076443]) else (if r < 98 then [17,193,23,89983] else (if r < 99 then [19,101,941,31,1597,193,43,149,47,17] else [103,1871,449,1291,29,17,19,455263,2371])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [971,17,1117,227,29,73,71,41,47,31,411031,19,11321,36497,521,97] else [29,347,17,523,263,31]) else (if r < 103 then [211,761,37,421,17,31,103,43,59,491,179,47,457] else (if r < 104 then [23,367,19,31] else [19,3931,1523,113,23,67,131,293]))) else (if r < 107 then (if r < 106 then [17,29,181,83,487,37,499,191] else [29,31,17,157,53,4519,113,105019,147773]) else (if r < 108 then [23,1613,311,233,31,19,677,263,122839,37,29,163,131] else (if r < 109 then [101,109,1823,541,337,499,239,17,461,53,521,331,467,59,79] else [439,66403,89519,541,149,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [2837,199,17,53,821,43,479,19,725723] else [1867,37,1223,43,29,5653,757,1217]) else (if r < 113 then [239,1597,8803,17] else (if r < 114 then [349,103,19,2617,179,908893] else [17,19,233,313,9679,293,2411,24023]))) else (if r < 117 then (if r < 116 then [17,31,421,29,307,43,191,298247] else [41,23,19,17597,137,1873,29,37,433]) else (if r < 118 then [17,31,113,3527,547,111149,7817,84731,151,19,197,10889,1667] else (if r < 119 then [41,71,2203,89,339127,229,17,2437] else [83,2503,23,47,89,19,4093,643])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [97,53,691,4099,1129,2693,23,59,67,61,827,47,211,193373,19,1238921,17,29] else [43,89,1307,37,53,29,349,6997,71,17,16267,19]) else (if r < 123 then [709,23,1663,22447,17,41,12347] else (if r < 124 then [19,97,163,31] else [421,281,41,14557,389,601,30671,139]))) else (if r < 127 then (if r < 126 then [53,31,107,401161,19,43] else [61,4007,17,73,19,991,127,109,47,241781]) else (if r < 128 then [131,37,359,277,47,829949] else (if r < 129 then [23,157,137,83,67,37,2617,37273,41,59,241,631,1427] else [617,19,5741,37,97,197,131,73351,271,199,29])))) else (if r < 135 then (if r < 132 then (if r < 131 then [17,47,523,337,43,2383,37,41,53,83,191] else [67,17,101,1223,463,73,1181,19,71129,491]) else (if r < 133 then [19,17,29,887,227,37,173,45757,53,23] else (if r < 134 then [23,421,83,31,1979,37,97,313,19,59,167,263,137,503] else [691,97,421,751,28387,16451,487]))) else (if r < 137 then (if r < 136 then [137,19,223,1439,25801,166643,149,199931,73] else [73,1289,23,101,1601,9439,71]) else (if r < 138 then [157,389,1801,41,23509,59,28933,1987,23,113] else (if r < 139 then [17,479,823,1103,19,431,7823,79,18233,1831,109,811691] else [29,41,197,19,2087,1979,149867,5939])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [109,2213,211,1531,59] else [41,31,43,19,101,331691]) else (if r < 143 then [19,17,211,6473,397,1619,61,23] else (if r < 144 then [53,1283,421,19,1951,7529,743] else [29,19,173,59,653,97,41,151,569,31,109,17]))) else (if r < 147 then (if r < 146 then [463,151,139,148549,37,19,2011] else [17,239,71,23,271,43,53,449,13553,36097,461,13463]) else (if r < 148 then [31,5021,19,37,162143,17] else (if r < 149 then [23,547,89,223,17,13183,683,73,41,19,3181,3571,109,751,211,149] else [47,4339,29,23,79,127,271,19,17,401,163])))) else (if r < 155 then (if r < 152 then (if r < 151 then [19,29,197,53,1237,199,17,151,37,457,449] else [29,131,47,43,31,16927,27827,3049,2053,83,56957,41,5281,17,101]) else (if r < 153 then [281,709,59,7949,233] else (if r < 154 then [17,43,19,23,149,359,59,4861,247601] else [157,67,191,431,61,83,23,19,2273]))) else (if r < 157 then (if r < 156 then [37,79,41,313,211,31,17191,23] else [17,19,73,109,23,53,137,71,41,31]) else (if r < 158 then [19,59,97,1999,23,53,263,109,17,83,89] else (if r < 159 then [211,23,42839] else [47,61,17,37,79,16747,29,743,19,55793,87386921])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [19,34721,17,31,43] else [19,197,15683,39103,41,156631,223,157,47,2131,163]) else (if r < 163 then [233] else (if r < 164 then [23,41,37,73,7247,11587,31,1667] else [1051,1201,3229,19,733,101,47,97,23669,31,179,661,1901]))) else (if r < 167 then (if r < 166 then [23,6113,47,5413,17,5407,19,97,9349] else [683,7699,47,31,127]) else (if r < 168 then [1873,17,8941,839,8011,151] else (if r < 169 then [271,29,419,17,41,31,1511,113,47] else [43,19,59,149,37,67,119653,536147])))) else (if r < 175 then (if r < 172 then (if r < 171 then [31,263,29,19,6329,1249,103,151,97,43,53] else [97,17,29,47,3187,40813,223,4723]) else (if r < 173 then [17,79,97,101,86729,37,31,967,67] else (if r < 174 then [37,19,53,823,7019,17,617] else [23,6737,233,47,17,59]))) else (if r < 177 then (if r < 176 then [23,17,73,41,29,101,229,47591,223] else [1453,157,137,44699,10939,31,1259,12497,241,1511,19]) else (if r < 178 then [37,53,23,31,3691,35731,461,29,181,17] else (if r < 179 then [17,23,1867,2647,191,37,67,4111] else [499,23,373,47,17,61])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [3929,6199,79,61,19,71413,113,82207,17,784471] else [29,461,43,59,23,73,41,19,67567,139,401,17,13649]) else (if r < 183 then [19,1021,23,461,29,2837,262819] else (if r < 184 then [67,23,829,397,887,151,14447,37,149,31,491,59,223] else [23,109,101,41,19,809,89,853,31,24151]))) else (if r < 187 then (if r < 186 then [37,181,17,2239,229,1207903,172973,1109] else [1433,157,101,619,19,79]) else (if r < 188 then [977,1879,193,1597,139,40343,557,587677,431] else (if r < 189 then [587,83,863,79,251,53,173] else [59,313,29,37,19,239,17,23,157,103,43,155741])))) else (if r < 195 then (if r < 192 then (if r < 191 then [163,829,1657,41,5483,17,757] else [19,113,563,5701,3331,61,73,68699,23,419,12457,479]) else (if r < 193 then [17,23,31,2273,2683,29,37,22381,101,4007] else (if r < 194 then [17,59,397,197,19,53,31,23,395851,241,137] else [17,197,227,107,11971,19,7487,67,101749,389,31,23]))) else (if r < 197 then (if r < 196 then [23,167,19,31,89,101,47819,5333,1031,349,31883,24247,5557] else [233,29,503,43,19,83,47,73,23,113,71]) else (if r < 198 then [23,79,761,167,37] else (if r < 199 then [197,23,8219,3109,37,17,521] else [181,109,19,103])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [17,6563,89,67,11321,137,41,29,107] else [173,29,79,19,113,103,193,83,23,3602747,17,281]) else (if r < 203 then [23,863,29,61,593,37,1087,19] else (if r < 204 then [17,19,173,23,17627,9181,151,1129,10723,76379,14699,39119] else [19,3931,613,17,191,53]))) else (if r < 207 then (if r < 206 then [19,71,14639,6079,163,269,6131,3079,4909,33479,6547,29,449,839,353,323899,285457] else [19,29,251,23,37,43,653,17,14369,139,47]) else (if r < 208 then [17,113,67,71,19,101,229,8123] else (if r < 209 then [19,23,523,71,313,2659,8741,103,57947,17,199,107,251,75209,613] else [19,17,107,857,29,73,131,2269,43,229,41,139,4919])))) else (if r < 215 then (if r < 212 then (if r < 211 then [61,17,19,269,13799] else [241,67]) else (if r < 213 then [19,251,71,37,223,17,23,32363,61,19427,173] else (if r < 214 then [19,17,2659,7741,101,59] else [19,47,37,577,53,101,23,73,293]))) else (if r < 217 then (if r < 216 then [47,57329,71,523,37,151,223,277,17] else [17,43,547,137,29,7043,569,236507,37,3187,14957]) else (if r < 218 then [41,23,67,11549,113,43,103] else (if r < 219 then [29,23,89,47,127,109,59,41,1103,1907,191] else [19,17,997,47,31,683,23])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [113,2137,5197,107,275399,1447,1093,17,563,127] else [17,19,2617,34883,168937]) else (if r < 223 then [89,251,47,19,23,29,223,137,1169081] else (if r < 224 then [911,53,19,463,29] else [17,199,191,4451,1601,97,71,19]))) else (if r < 227 then (if r < 226 then [61,19] else [73,19,23,5801,18671,17,47387,43]) else (if r < 228 then [29,31,71,53,26597,23,179,89,223,73] else (if r < 229 then [109,17,233,29,53,151,47,43,353] else [17,29,19,43,209299,257,1307])))) else (if r < 235 then (if r < 232 then (if r < 231 then [19,17,71,4201,271,11057,29873,251,36013,1483] else [17,701,4903,167]) else (if r < 233 then [17,61,29,37,101,895861] else (if r < 234 then [5821,17,373,71,1019,29,1721749] else [17,461,193,607,31,67,719,383,397,149]))) else (if r < 237 then (if r < 236 then [31,101,571,29,71,347,139,757,1409,79,4271] else [43,31,23,29,4789,79,5641,103,42403]) else (if r < 238 then [17,97,131,283,1033,3463,109,71,19] else (if r < 239 then [137,31,5399,37,257,19,73523] else [31,1019,683,23,79,47,73,23509,2999,17,3371,107,184117])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [23,89,109,19753,3623] else [29,809,17,163,2767,89,19,2113,210437,32839,59,67,462131,337]) else (if r < 243 then [29,191,3881,10957,4643,853,47,15391,71,23,449,17] else (if r < 244 then [67,6971,769,109,181,17,29,79] else [19,2081,1877,401,71,29,17,449,37]))) else (if r < 247 then (if r < 246 then [23,157,109,17,2141,179,149,863,18719,29] else [17,53,1693,32569,14071,293,23]) else (if r < 248 then [37,29,739,47,41,31,3911] else (if r < 249 then [9403,8069,3539,37,1439,439] else [569,137,149,61,269,199,257,6221,19,53])))) else (if r < 255 then (if r < 252 then (if r < 251 then [19,31,23,199,607,59,1699,30431,37,47,17,373] else [37,79,1823,487,17,601,32423,19,67]) else (if r < 253 then [29,17,67,23,53] else (if r < 254 then [19,41,113,42331,83,15797,359,54767] else [1619,23,32479,467,328127,1609,379,113,151,181,739]))) else (if r < 257 then (if r < 256 then [29,23,10369,409,41,29473,7907] else [31,4297,43,41,29,151,1097,67,1759]) else (if r < 258 then [43,41,479,167,193,421,29,103,67,139,23,233,17,10061] else (if r < 259 then [461,19,199,101,47,3169,37] else [23,20399,3793,821,17])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [29,257,23,467,47,12823,233,17] else [173,83,41,37,5879,17,379,47,74887,11083]) else (if r < 263 then [37,331,4007,74713,73,59,370511,17] else (if r < 264 then [17,31,2027,19,2999,157,71,43,397,53,467,29] else [47,2309,73,29,17,269]))) else (if r < 267 then (if r < 266 then [61,163,19,47,59,17,53507,37,9109,1482541,181] else [23,181,239,13003,71,29]) else (if r < 268 then [5171,563,211,107,31,577,71,37,151,257,23,5741] else (if r < 269 then [37,73,349,1367,68683,41] else [97,6247,10937,2777])))) else (if r < 275 then (if r < 272 then (if r < 271 then [53,179,3469,27611,19,257,17,97] else [43,47,19,373,587,251,431,23,1301,149,73,367,2719,17]) else (if r < 273 then [41,29,55889,6203,31,14879] else (if r < 274 then [47,149,17,12799,173,9013,10211,219647,89,14009] else [47,19157,17,37,79,54167,4789,145121,150889,109,43,23]))) else (if r < 277 then (if r < 276 then [401,4637,43,557,38371,19,193,29] else [53,29,2917,19,173,33161,251,12011,83,5279,67,4093,1831]) else (if r < 278 then [157,317,167,101,107641,47,43,97,17,12022303] else (if r < 279 then [19,41,167,37,211,199,29,17,12049,31,89] else [17,19,47,127,23,20201,79,53,809,149,167])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [2549,536999,2719] else [19,61,499,2351,149,31,97,313]) else (if r < 283 then [163,73,17,359,1213] else (if r < 284 then [577,29,103,1759,647,31,17,1181] else [17,457,373,29,53,19,149]))) else (if r < 287 then (if r < 286 then [419,73,17,1459,23] else [103,137,23,1549]) else (if r < 288 then [23,47,163,103,19,14401,17,17351,241,727,1217977] else (if r < 289 then [43,19,1321,73,227,127703,23] else [883,17,31,79,359,397,167,131,37,193,197,5857])))) else (if r < 295 then (if r < 292 then (if r < 291 then [43,23,311,251,17551,547,563] else [17,89,41,13789,359,29,97,383,59]) else (if r < 293 then [2531,23,79,163,18191,31,523,10151] else (if r < 294 then [52561,227,29,239,1627,23] else [23,19,1223,157,397,8237,46141,31,409]))) else (if r < 297 then (if r < 296 then [379,9743,79,3343,97,37,3209,71,17,47,2268691,19] else [239,709,157,29,10139,349,47,179,43]) else (if r < 298 then [79,5813,59,41,23,19] else (if r < 299 then [17,19,17957,347,3041,151,274403,239,28027,31,463] else [17,23,29,31,1307,79,11243,4217,19,1801])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [227,1553,23,41,197,1181,29,21407,31,5503,653] else [19,103,839,191,137,31,1831]) else (if r < 303 then [17,31,43,2297,37,1217,111211,743,41,157,23,13691] else (if r < 304 then [59,29,17] else [19,43,263,1321,1123,17,139,239,3313,4603,10667,129263,8338021]))) else (if r < 307 then (if r < 306 then [19,199,167,50647,2297,103,983,173,1128557] else [37,47,41,1777,1033,2551,67,227,12241,59,149,31,5861,201673]) else (if r < 308 then [19,61,41,307,3083,1777,137,23,29,450707] else (if r < 309 then [227,1373,23,149,43,2203,797,4723,61,29,47] else [23,149,67,29,17])))) else (if r < 315 then (if r < 312 then (if r < 311 then [1483,17,23,2621,61,97,43] else [19,71,163,53,23,9413,3191,15823,1499]) else (if r < 313 then [23,41,67,113,19,1303,29,17] else (if r < 314 then [29,199,2707,19,23,769,2293,17,43,83] else [23,29,839,17,467,37,474049,139,31]))) else (if r < 317 then (if r < 316 then [19,167,37,313,109,23,373,269] else [17,113,311,199,109,1447,83,127]) else (if r < 318 then [19,101,127649] else (if r < 319 then [17,2683,113,101,47,67559,19,2861,41,547,163,10859,37,191497,267581,97,208991] else [17,839,373,53,757,29873,43,1777,6197])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [67,83,17,139,43,4133,66413,134503,74887,727] else [89,233]) else (if r < 323 then [19,577,31,769,3251,23,43159,409,41,17] else (if r < 324 then [19,599,4003,61,113,491,383] else [23,733,17,29,827,43,1019,22013,311,479,144899,127]))) else (if r < 327 then (if r < 326 then [29,97,887,103,661,37] else [19,41,23,29,17,479,89,37,53,1089383]) else (if r < 328 then [17,281,19,23,3257,71,1723,1039,37,83,5149013,379] else (if r < 329 then [29,227,487,4871,1327,139,79,4903,23] else [17,29,1801,137,6761,107,3769,6983])))) else (if r < 335 then (if r < 332 then (if r < 331 then [37,17,233,23,1597,359,59,20897,19] else [797,59,37,8783,17,191,31,811]) else (if r < 333 then [13037,827,31,17,55813] else (if r < 334 then [53,109,1213,14533,31,37,83,457] else [29,59]))) else (if r < 337 then (if r < 336 then [173,83,673,41,109,61,37,1613,17] else [59,227,787,23,41,79,33601,1747,31]) else (if r < 338 then [17,43,59,173,44621,311,618593] else (if r < 339 then [31,97,2111,89,5227,181,59] else [31,17,89,137,827,84067,277,19,439,593])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [29,19,53,17,211,151,499] else [19,31,37,41491,29]) else (if r < 343 then [59,3011,419] else (if r < 344 then [433,1019,1327,31,29,12211,941,47,3469,61,17] else [17,1447,29,16433,16301,61,251,542071,499507,71]))) else (if r < 347 then (if r < 346 then [71,67,268043,31,487,467,17682347] else [17,19,43,29,23,37,103,283]) else (if r < 348 then [23,1097,839,1297,191,24419,53,17,41] else (if r < 349 then [59,53,19,113,23,37,277,29,17] else [31,61,41023,2347,107,49531,71,11497,191,2028203])))) else (if r < 355 then (if r < 352 then (if r < 351 then [17,139,463,229,991,2203,61,29,150979] else [29,593,23,229,157,36871]) else (if r < 353 then [23,163,29,67,4703,9241,313,45191,19,181,59] else (if r < 354 then [19,773,3221,541,37,271,31,47,181] else [19,17,2677,9137,89,22787,647,41]))) else (if r < 357 then (if r < 356 then [41,43,6329,223,103,647,53881,733,17,79,37] else [151,2251,89,73061,37,20333]) else (if r < 358 then [17,41,541,31,59,7237,653,167,353,103,177761] else (if r < 359 then [61,29,461,127,47,929,17,379,19,31,101,23] else [23,97,17,349,251,19,43,373])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [17,103,131,31,7283,23] else [181,331,17,2311,83,59,617,29]) else (if r < 363 then [53,19,1987,47,661,71,311,491,3463,31,11689,37,307] else (if r < 364 then [19,1693,29,59,641,5011,22303,12612881] else [23,131,67,29,167,19,1381]))) else (if r < 367 then (if r < 366 then [1069,5059,67,19,127,17,7879,53,94253,257] else [19,47,41,1367,2113,43,79,17,71,23,4507,239,523,269,13183,67]) else (if r < 368 then [1109,109,23,9661,127,19,17,6091,8329,43] else (if r < 369 then [17,23,31,659,6481,29] else [17,19,1447,83,1453,31,23,1451,47,5125639])))) else (if r < 375 then (if r < 372 then (if r < 371 then [23,31,137,109,3797,47,37] else [887,53,193,23,149,997,1213027]) else (if r < 373 then [131,683,61,22147] else (if r < 374 then [97,13337,1951,251,31,439,181,53] else [313,19,71,17,643,23,39089,4297]))) else (if r < 377 then (if r < 376 then [673,8807,601,29,23,53,41,103,569] else [17,307,7583,61,29,149,131]) else (if r < 378 then [37,29,727,17,307,43,41,53,19,23,79,3448043] else (if r < 379 then [17,37,2713,317,89,29,1847,569,23] else [19,113,1291,5059,137,79,17,3919,89,43,107,23,179,283,5303,53,6067])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [31,41,47,317,5879,163] else [17,29,677,71,181,197,151,19,56453,997]) else (if r < 383 then [23,107,2621,19,58427,263,31,37,53] else (if r < 384 then [151,983,317,71] else [17,103,23,182803,101,52057,15161,449,927779]))) else (if r < 387 then (if r < 386 then [29,17,37,197,61,19,77153,10867,991] else [2179,23,29,1129,751,97,41,31,89,107]) else (if r < 388 then [17,1447,163,89,292661,1399,7673] else (if r < 389 then [31,577,877,293,23,38371,41,37,2143] else [61,27457,151,127,751,197])))) else (if r < 395 then (if r < 392 then (if r < 391 then [19,23,2801,89,53,4157] else [151,37,1381,67,29,1297,23,3697,31,1777]) else (if r < 393 then [71,131,37,227,41,19,17,81703,62141] else (if r < 394 then [17,1567,103,1823,139,67,1279,89,101,157] else [139,83,29,4657,59,79,17]))) else (if r < 397 then (if r < 396 then [19,127,47,101,5209,31,197] else [17,1613,19,73,23,7727,21481,51283,31,44887]) else (if r < 398 then [23,17,541,5431,43] else (if r < 399 then [23,37,8263,271,19,613,29,179,135647,17,853] else [43,569,14437,36979,307,89,521])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [229,19,17,293,641,67,7901,131,561083,163,31] else [313,37,23,179,17,138079,12197,12899,269]) else (if r < 403 then [1307,47,107,331,66499,17,5557] else (if r < 404 then [17,19,29,23,127,661,2741] else [23,151,17,47,31,43,12511,311,541,19]))) else (if r < 407 then (if r < 406 then [29,1619,17,1201,151,1783,46757,23,20789,37] else [23,89,4639,337,5119,54401,42643,31]) else (if r < 408 then [59,17,47,181,29,97,31,53,71,33773,317,107,19,109,3326593] else (if r < 409 then [17,37,67,2879,79,41,47,34283,1639879,4316483,8707,1217,43] else [17,19,59167,1151,23,827,31013,619])))) else (if r < 415 then (if r < 412 then (if r < 411 then [47,17,19,2591,977,193,1109,59,127] else [23,953,47,7349,251,17,53,29,59,182561]) else (if r < 413 then [107,7213,271,733,47,11003,89] else (if r < 414 then [53,317,3697,271,641,101,43,131,193] else [37,103,17,479,23,163,17579,139,1087,6780743]))) else (if r < 417 then (if r < 416 then [199,41,17,59,157,26723,37,10477,704303,1007519] else [17,241,61,179,4261,29,53,3011,139,173,45853,577,283]) else (if r < 418 then [17,53,1289,79,22717,863,19,269,47,2131,107,29] else (if r < 419 then [17,1019,19,29,97,3083,1987,1291,77237] else [29,17,41,347,1171,13451,19,227,3967,2687,89,1181])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [17,29,1061,307,19,41,184351,79,89] else [17,41,151,227,547,211,63599,173,61,37]) else (if r < 423 then [17,12547,37,36307,23,2689,181,41,607,4591,157,29,223,179951] else (if r < 424 then [67,41] else [53,4597,3511,113,83]))) else (if r < 427 then (if r < 426 then [41,59,17,953,23,37,173] else [17,19,31,34589,1033,47,21227,61,23,145601,83]) else (if r < 428 then [31,67,3299,23,373,7559,17,293,21017,271] else (if r < 429 then [89,389,3499,1973,43,401] else [17,41,29,191,43,53,12253,383,223,133103])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,41,1039,149,137,83,31,331,29,167] else [17,71,313,23,3209,179]) else (if r < 433 then [41,241,31,193,4241,367] else (if r < 434 then [31,241,127,613,227,59,79] else [17,107,71,31,23,350869]))) else (if r < 437 then (if r < 436 then [19,29,17,1709,47,83,6007,3259,347,44501,104849,43] else [41,457,73,53,401,19309,43,17,47,1307]) else (if r < 438 then [19,2999,47,1571,151,17,53] else (if r < 439 then [17,19,2063,13313,1223,17167,113,197] else [23,17,19,181,1847,47,40253,2677,20101,139])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [19,73,39983,2687,1951,29] else [17,647,557,109,479,353,271,71,347]) else (if r < 443 then [397,61,3037,193,29,19,60953,3511] else (if r < 444 then [29,2423,461,151,36919,277,19,103] else [23,853,19,8179,1373,331,268199]))) else (if r < 447 then (if r < 446 then [97,67,103787,33629,29,17] else [59,3467,47,40949,3203,163,97213,431,17]) else (if r < 448 then [19,71,523,53,107,433,2293,1933,716161] else (if r < 449 then [151,47,17,23,163,367] else [31,19,43,691,173,17,23,71])))) else (if r < 455 then (if r < 452 then (if r < 451 then [67,17,229,167,31,75289,752299] else [263,401,467,29,131,839,101]) else (if r < 453 then [223,73,1499,883,1009,47,59,26111,23,947,19,587] else (if r < 454 then [23,809,67,37,29,467,5003,479,19] else [23,73,25013,47,50047,113,17,43,41]))) else (if r < 457 then (if r < 456 then [23,19,967,71,541,17,73,89,18583,400651,94513,9784097] else [29,487,23,26627,41]) else (if r < 458 then [17,89,101,1979,41,24109,29,23,281,211,79,1718203,5416303] else (if r < 459 then [19,41,311,751,109537,199,1427] else [23,461,971,151,11813,73,210527,5351,17,29,1967107,89])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [37,89,907,613,2437,53,17,31] else [19,853,4643,59,263,17,293,27241,109,23,139,6481,317]) else (if r < 463 then [17,53,75013,2351,2087] else (if r < 464 then [53,19001,29,3089,31,17,41] else [23,17,2081,131,257]))) else (if r < 467 then (if r < 466 then [139,37,1063,43,19,34061,8039,61,47981,283] else [41,439,24239,9091,1451,19,9227,17,29,47]) else (if r < 468 then [19,1447,1307,71,1319,23,83,821,61,68281,127,31,193,1163] else (if r < 469 then [17,937,313,1019,2039,3259,569,311,67] else [41,1069,233,7681,8599,421,29,83,3821,99607])))) else (if r < 475 then (if r < 472 then (if r < 471 then [17,23,59,277,19,761,109] else [31,251,53,23,37,347,3251,26119,67,37447]) else (if r < 473 then [31,37,83,307,9419,35771,2693] else (if r < 474 then [17,821,61,31,619,559201] else [29,47,179,883,2221,17,199,41,2715617]))) else (if r < 477 then (if r < 476 then [229,107,269,71,29,563,17,101,1009,59] else [103,23,29,31,1361,15859,157,2153,3847,2677,37,107]) else (if r < 478 then [41,977,47,53,2267,2659,4549,37,193] else (if r < 479 then [1459,2411,83,73,3313,17,167873,37,3325937,107] else [17,23,107,179])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [17,107,47,229,1009,751] else [23,3823,149,59,17,37,313,97]) else (if r < 483 then [47,439,479] else (if r < 484 then [29,41,271,19,10939,23,113,97,37,409,163] else [73,761,487,1901,41,23933983]))) else (if r < 487 then (if r < 486 then [23,79,19,109,73,3863,317,647,101,233,379] else [59,137,17,23,107]) else (if r < 488 then [197,31,53,31391,17,223,97,19,1151,73,173] else (if r < 489 then [19,17,53,139,379,59,14813,101,56531,12437,113] else [23,4967,61,103,19,17,181])))) else (if r < 495 then (if r < 492 then (if r < 491 then [37,2129,761,43,10303,29,65581] else [53,113,5323,1619,43,3931,83]) else (if r < 493 then [83,29,179,1451,171427,316321,1381] else (if r < 494 then [59,17,271,293,83,23,593,307589] else [5087,1889,12823,3323,5741,1361,461,2749,1571,503]))) else (if r < 497 then (if r < 496 then [1867,7237,977,359,269,67] else [17,307,1487,53,89899,139,2237,23,165211,67,29]) else (if r < 498 then [229,17,467,307,67,50459,103,31,5347,2393] else (if r < 499 then [17,113,19,233,29,41,443] else [43,67,173,859,19,41,37])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [17,31,29,487,281,55819,73,47,23,37] else [17,19,683,857,277,1237,79,31,7741,1051,68207,11161]) else (if r < 503 then [17,31,907,9547,163,2357,5741,37] else [23,149,3797,73,29,443867,911])) else (if r < 506 then (if r < 505 then [19,3229,71,277,727,11083,101,6863,1663,193,23] else [17,29,23,149,43,449,131,41,179,1759,227,133649,263]) else (if r < 507 then [41,349,257,17,43,10891,79,37,317,16061,313] else (if r < 508 then [137,4027,157,53,233] else []))))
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
    (done : smartWalk witness pick (fun t => front.contains t) 29 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 29 s done C ha Q fit

private def state0 : State := follow initial [191,1487,8191,131071,388111,4194271,33554167]
private def state1 : State := follow initial [191,1487,8191,131071,524287,1048447,97452031]
private def pick1 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2023 then (quote s 3489654271 4 0 256 0 [(13,1050),(73,3702),(127,5333),(191,2516),(131071,1334),(524287,2320),(1048447,2646)]) else 
  if tag=3649 then (quote s 4261412863 2 0 4 0 [(13,13),(73,27),(127,16),(191,13),(131071,16),(524287,27),(1048447,31)]) else none
private def state2 : State := follow initial [191,1487,8191,131071,524287,1048447]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=816 then (quote s 3489654271 2 0 2 0 [(73,11),(1487,5),(524287,11),(1048447,13),(99356671,9)]) else 
  if tag=13476 then (quote s 0 2 0 2 0 [(73,12),(127,18),(191,9),(131071,5),(524287,8),(1048447,9)]) else 
  if tag=10330 then (quote s 3489634303 4 0 2 0 [(13,10),(1487,17),(131071,6),(1048447,49),(99356671,32)]) else 
  if tag=5657 then (quote s 12717653887 4 0 4 0 [(73,43),(1487,86),(131071,31),(99356671,19),(872413567,77)]) else 
  if tag=2448 then (quote s 24947720191 4 0 4 0 [(73,40),(1487,27),(131071,28),(1048447,27),(872413567,67),(12717653887,74)]) else 
  if tag=13907 then (quote s 0 4 0 2 0 [(73,12),(131071,16),(1048447,16),(872413567,39),(12717653887,43)]) else none
private def state3 : State := follow initial [191,1487,8191,131071,524287,1048573,97452031]
private def state4 : State := follow initial [191,1487,8191,131071,524287,1048573,99356671]
private def state5 : State := follow initial [191,1487,8191,131071,524287,1048573,194880271]
private def pick5 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3363 then (quote s 2147477503 2 2147483646 2 0 [(13,5),(73,5),(127,8),(191,6),(131071,5),(1048573,5)]) else none
private def state6 : State := follow initial [191,1487,8191,131071,524287,1048573]
private def state7 : State := follow initial [191,1487,8191,131071]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1277 then (quote s 4194271 4 0 16 0 [(13,129),(73,148),(127,79),(191,136),(1487,436),(131071,98),(524287,158)]) else 
  if tag=4878 then (quote s 6947263 2 0 2 0 [(13,8),(73,6),(127,8),(191,11),(1487,14),(524287,14),(4194271,7)]) else 
  if tag=8282 then (quote s 109051903 2 0 16 0 [(13,53),(1487,90),(8191,74),(388111,161),(4194271,37)]) else none
private def state8 : State := follow initial [191,1487,8191]
private def pick8 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3785 then (quote s 568033 2 0 16 0 [(13,36),(73,74),(127,36),(191,77),(8191,128),(524287,128)]) else 
  if tag=1970 then (quote s 776221 4 0 2 0 [(13,7),(1487,7),(8191,44),(388111,14),(524287,41)]) else 
  if tag=3172 then (quote s 2542591 2 0 2 0 [(13,6),(127,5),(191,8),(1487,25),(149503,5),(524287,10)]) else none
private def state9 : State := follow initial [191,1523,8191,63487,131071,524287]
private def pick9 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3380 then (quote s 24952831 4 0 2 0 [(13,21),(73,58),(191,18),(1523,5),(63487,8),(131071,33)]) else 
  if tag=3470 then (quote s 24952831 4 0 2 0 [(13,21),(73,58),(191,18),(1523,5),(63487,8),(131071,33)]) else 
  if tag=2936 then (quote s 0 2 0 2 0 [(73,9),(1523,13),(524287,19),(4194271,10)]) else 
  if tag=740 then (quote s 57110527 4 0 2 0 [(13,34),(73,15),(191,8),(1523,8),(63487,11),(131071,55)]) else 
  if tag=2037 then (quote s 38273023 4 0 2 0 [(13,28),(73,30),(191,24),(63487,11),(131071,45)]) else 
  if tag=1401 then (quote s 38273023 4 0 2 0 [(13,28),(73,30),(191,24),(8191,5),(63487,11),(131071,45)]) else none
private def state10 : State := follow initial [191,1523,8191,63487]
private def pick10 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3139 then (quote s 0 2 0 2 0 [(73,10),(191,10),(8191,16),(524287,16)]) else none
private def state11 : State := follow initial [191,1523,8191,131071,149503,253951,262111,524221,524287,4194271,8126431]
private def state12 : State := follow initial [191,1523,8191,131071,149503,253951,262111]
private def pick12 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3263 then (quote s 8126431 12 0 2 0 [(13,91),(1523,77),(131071,51),(149503,55),(253951,59),(524287,114)]) else 
  if tag=3011 then (quote s 16777183 4 0 2 0 [(13,12),(1523,49),(253951,38),(4194271,37)]) else none
private def state13 : State := follow initial [191,1523,8191,131071,149503]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1441 then (quote s 0 2 0 2 0 [(13,10),(31,10),(8191,16),(524287,16)]) else 
  if tag=540 then (quote s 0 4 0 2 0 [(13,11),(191,11),(8191,50),(131071,13),(253951,7),(524287,50)]) else none
private def state14 : State := follow initial [191,1523,8191,131071,223087]
private def state15 : State := follow initial [191,1523,8191,131071]
private def pick15 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1684 then (quote s 316783 2 524286 2 0 [(13,5),(31,5),(73,5),(191,5),(8191,8)]) else 
  if tag=472 then (quote s 507901 4 524286 2 0 [(13,5),(73,11),(191,11),(8191,19),(131071,5)]) else 
  if tag=1711 then (quote s 524221 2 524286 4 0 [(13,12),(31,12),(73,11),(191,11)]) else 
  if tag=2723 then (quote s 0 2 0 2 0 [(73,9),(191,9),(8191,14),(524287,14)]) else 
  if tag=359 then (quote s 0 4 0 2 0 [(73,21),(191,21),(8191,36),(131071,9),(524287,36)]) else none
private def state16 : State := follow initial [191,1523,8191]
private def pick16 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1181 then (quote s 253951 4 524286 4 0 [(13,36),(31,15),(73,11),(191,14),(1523,29),(8191,75)]) else 
  if tag=1013 then (quote s 316783 4 524286 2 0 [(8191,16),(253951,32)]) else 
  if tag=1824 then (quote s 316783 12 524286 2 0 [(13,9),(73,22),(191,26),(253951,82),(262111,79)]) else none
private def state17 : State := follow initial [191,1523]
private def state18 : State := follow initial [191,1663,6143,63487]
private def pick18 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=2014 then (quote s 524287 4 0 2 0 [(191,18),(1663,32),(6143,40),(131071,15)]) else 
  if tag=982 then (quote s 0 2 0 2 0 [(127,5),(191,7),(1663,8),(6143,12),(131071,5),(524287,18)]) else 
  if tag=2779 then (quote s 0 4 0 2 0 [(1663,17),(6143,36),(131071,14),(524287,54)]) else none
private def state19 : State := follow initial [191,1663,8191,13577]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1600 then (quote s 2096893 2 0 16 0 [(1663,104),(13577,102),(388111,114)]) else 
  if tag=359 then (quote s 0 2 0 16 0 [(1663,104),(13577,102),(388111,114)]) else 
  if tag=28 then (quote s 0 4 0 2 0 [(127,12),(191,14),(1663,35),(13577,18),(1048447,30)]) else 
  if tag=793 then (quote s 0 12 0 2 0 [(1663,96),(13577,94),(388111,105),(524287,20)]) else none
private def state20 : State := follow initial [191,1663,8191,16381,63487,388111,524287,3145721]
private def pick20 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1844 then (quote s 153064063 12 2147483646 2 0 [(73,64),(1663,46),(63487,6),(388111,121),(3145721,120)]) else none
private def state21 : State := follow initial [191,1663,8191,16381,63487,388111,524287]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=289 then (quote s 0 4 0 256 3405 [(73,3319),(1663,2331),(16381,3786),(388111,3414),(16777183,631)]) else none
private def state22 : State := follow initial [191,1663,8191,16381,63487,524287]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2377 then (quote s 1270531 2 0 2 9 [(73,8),(127,11),(1663,23),(524287,9)]) else none
private def state23 : State := follow initial [191,1663,8191,16381,63487]
private def state24 : State := follow initial [191,1663,8191,16381,74167,253951,524287,1048573,6291437,8126431]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3601 then (quote s 2403328933 4 0 2 0 [(6291437,54),(246679441,44)]) else none
private def state25 : State := follow initial [191,1663,8191,16381,74167,253951,524287,1048573]
private def pick25 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1589 then (quote s 12189647 2 0 2 0 [(191,5),(1663,9),(16381,15),(74167,5),(253951,15)]) else 
  if tag=3670 then (quote s 16252861 12 0 16 233 [(191,361),(1663,705),(16381,1145),(74167,318),(8126431,591)]) else 
  if tag=2781 then (quote s 33548287 2 0 2 6 [(191,12),(1663,23),(74167,10)]) else none
private def state26 : State := follow initial [191,1663,8191,16381,74167,253951,524287]
private def pick26 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=8645 then (quote s 8126431 4 0 2 17 [(16381,17),(253951,29),(524287,33),(1270531,14)]) else 
  if tag=9777 then (quote s 0 2 0 256 1657 [(191,902),(16381,571),(74167,1032),(253951,2355),(524287,1141)]) else 
  if tag=5523 then (quote s 8126431 4 0 2 0 [(16381,21),(253951,21),(524287,41),(1270531,17)]) else 
  if tag=4940 then (quote s 16252861 2 0 256 0 [(16381,1409),(524287,2817),(1270531,1163),(8126431,727)]) else 
  if tag=14741 then (quote s 0 4 0 2 6 [(16381,27),(524287,54),(1270531,24)]) else none
private def state27 : State := follow initial [191,1663,8191,16381,74167,253951]
private def state28 : State := follow initial [191,1663,8191,16381,79823,253951]
private def state29 : State := follow initial [191,1663,8191,16381,95231,131071,524287]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=428 then (quote s 6758431 2 0 2 0 [(73,8),(127,5),(191,5),(1663,6),(16381,9),(95231,5),(131071,5),(524287,18)]) else 
  if tag=3038 then (quote s 16777183 4 0 16 0 [(73,264),(127,119),(191,172),(16381,301),(95231,107),(131071,185)]) else 
  if tag=3211 then (quote s 16777183 4 0 2 0 [(73,28),(127,9),(191,18),(1663,20),(16381,31),(95231,11),(4194271,31)]) else 
  if tag=3508 then (quote s 0 2 0 2 0 [(73,10),(191,5),(16381,11),(95231,5),(131071,6),(524287,22)]) else 
  if tag=762 then (quote s 33548287 4 0 2 0 [(73,44),(127,14),(191,29),(16381,11),(95231,17),(131071,25)]) else 
  if tag=320 then (quote s 0 2 0 16 0 [(127,57),(191,69),(16381,150),(95231,69),(131071,94)]) else 
  if tag=703 then (quote s 33548287 12 0 2 0 [(73,101),(127,35),(191,72),(1663,71),(16381,24),(95231,35),(4194271,115)]) else 
  if tag=2648 then (quote s 33554167 2 0 2 0 [(73,20),(191,12),(1663,14),(95231,9)]) else 
  if tag=824 then (quote s 0 4 0 2 0 [(73,45),(127,9),(191,31),(1663,31),(95231,16)]) else none
private def state30 : State := follow initial [191,1663,8191,16381,95231]
private def state31 : State := follow initial [191,1663,8191,16381,131071,149503,195071]
private def state32 : State := follow initial [191,1663,8191,16381,131071,149503,253951,507901,3405823]
private def pick32 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3788 then (quote s 75090503 2 0 2 10 [(127,16),(191,10),(149503,12),(507901,9)]) else none
private def state33 : State := follow initial [191,1663,8191,16381,131071,149503,253951,507901,4194271]
private def pick33 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1937 then (quote s 33554167 12 0 2 60 [(127,99),(191,55),(1663,145),(16381,38),(149503,32),(507901,24)]) else 
  if tag=1701 then (quote s 49938431 12 2147483646 2 51 [(127,70),(191,67),(1663,192),(149503,41),(507901,30)]) else 
  if tag=442 then (quote s 54493183 4 0 2 18 [(127,35),(191,25),(1663,20),(16381,18),(149503,15),(507901,11),(33554167,7)]) else 
  if tag=1432 then (quote s 81314047 4 0 2 25 [(127,35),(191,18),(1663,15),(149503,21),(507901,15),(33554167,9)]) else 
  if tag=3925 then (quote s 66572383 2 0 4 24 [(127,28),(191,22),(16381,14),(149503,21),(507901,15),(33554167,11)]) else 
  if tag=1993 then (quote s 99356671 4 0 16 261 [(127,275),(149503,251),(507901,180),(33554167,95),(54493183,88)]) else 
  if tag=3327 then (quote s 129006853 2 0 4 20 [(127,17),(149503,22),(507901,11),(33554167,13),(81314047,36)]) else none
private def state34 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3047411]
private def pick34 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=821 then (quote s 54493183 12 2147483646 4 0 [(127,213),(191,147),(1663,107),(16381,97),(131071,307),(149503,51),(3047411,9)]) else none
private def state35 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3145721,32505727]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=759 then (quote s 67108351 2 0 2 0 [(127,13),(191,17),(1663,11),(149503,7),(3145721,11)]) else none
private def state36 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,8126431,229636607,2147483647,14696742847]
private def state37 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,8126431,260045791,2147483647,3221219327]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2815 then (quote s 68718952447 4 0 2 0 [(191,9),(131071,9),(149503,13),(260045791,73),(3221219327,48)]) else 
  if tag=959 then (quote s 133143444991 4 0 2 0 [(127,5),(191,8),(149503,11),(3405823,5),(260045791,16),(3221219327,41),(4294148101,62)]) else none
private def state38 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,8126431,260045791,2147483647]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3227 then (quote s 8522760703 4 0 16 136 [(127,234),(191,156),(16381,196),(131071,135),(149503,111),(3405823,39),(8321465311,401)]) else 
  if tag=3785 then (quote s 29240394751 4 0 2 71 [(191,15),(3405823,15),(260045791,24),(2147483647,8),(4294148101,23)]) else 
  if tag=2202 then (quote s 16642930621 4 0 2 38 [(191,31),(16381,5),(131071,25),(149503,28),(524287,5),(3405823,9),(2147483647,5),(8321465311,26)]) else 
  if tag=1672 then (quote s 16642930621 2 0 2 16 [(191,14),(149503,13),(3405823,5),(4294148101,6),(8321465311,12)]) else 
  if tag=2828 then (quote s 0 2 0 2 10 [(191,9),(149503,9),(8321465311,31)]) else 
  if tag=4036 then (quote s 0 12 0 2 235 [(3405823,13),(260045791,91),(2147483647,20),(4294148101,88)]) else none
private def state39 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,8126431,260045791]
private def pick39 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1242 then (quote s 4294148101 2 0 2 0 [(127,13),(191,7),(16381,8),(131071,10),(260045791,21)]) else 
  if tag=3593 then (quote s 29240394751 2 0 2 0 [(260045791,22),(4294148101,22)]) else 
  if tag=2867 then (quote s 0 12 0 2 0 [(191,30),(149503,30),(260045791,207),(3221219327,134),(4294148101,13)]) else 
  if tag=2135 then (quote s 10462688251 2 0 2 0 [(127,11),(191,7),(16381,9),(131071,7),(149503,6),(8321465311,18)]) else 
  if tag=1908 then (quote s 8522760703 4 0 2 0 [(127,19),(191,12),(16381,16),(131071,11),(149503,9),(3221219327,41),(8321465311,32)]) else none
private def state40 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,8126431]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=273 then (quote s 1307836031 2 2147483646 16 62 [(127,88),(16381,34),(131071,34),(524287,45),(3405823,49),(8126431,52)]) else 
  if tag=2967 then (quote s 0 2 2147483646 256 0 [(127,1528),(16381,578),(131071,578),(8126431,876)]) else none
private def state41 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,16777183,32505727]
private def state42 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823,16777183]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3538 then (quote s 67108351 4 0 4 84 [(127,62),(191,44),(16381,10),(131071,14),(149503,53),(253951,24),(16777183,37)]) else none
private def state43 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,3405823]
private def pick43 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1558 then (quote s 33548287 4 0 2 26 [(127,34),(191,15),(16381,16),(131071,41),(149503,15),(253951,12)]) else 
  if tag=1673 then (quote s 66572383 4 0 2 19 [(127,22),(191,21),(16381,10),(131071,54),(149503,19)]) else 
  if tag=3103 then (quote s 49938431 4 0 2 23 [(127,22),(191,16),(131071,54),(149503,19),(253951,14)]) else 
  if tag=2138 then (quote s 6241099231 2 0 2 0 [(131071,6),(99356671,29),(195034351,15)]) else none
private def state44 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,16777183,2147483647,137437872127,206158430111]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=771 then (quote s 1254122061823 12 0 2 0 [(127,5),(149503,78),(8126431,183),(16777183,78),(333062340607,73)]) else none
private def state45 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,16777183,2147483647,137437872127,266286891007]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2379 then (quote s 824633720831 2 0 16 84 [(127,53),(191,54),(1663,68),(16381,40),(149503,230),(16777183,47),(2147483647,54),(266286891007,34)]) else 
  if tag=523 then (quote s 1636382539013 4 0 2 46 [(127,5),(16381,5),(149503,25),(16777183,16),(2147483647,18),(266286891007,18),(333062340607,30)]) else 
  if tag=889 then (quote s 0 4 0 2 0 [(127,7),(191,12),(1663,18),(149503,69),(16777183,15),(266286891007,11),(824627232761,26)]) else 
  if tag=3776 then (quote s 1254122061823 4 0 2 0 [(149503,29),(16777183,29),(266286891007,34),(333062340607,27)]) else 
  if tag=1226 then (quote s 3298508931043 4 0 2 0 [(149503,29),(16777183,29),(266286891007,34),(333062340607,27)]) else 
  if tag=1116 then (quote s 1254122061823 4 0 2 0 [(149503,32),(16777183,32),(266286891007,37),(333062340607,30)]) else 
  if tag=667 then (quote s 2678443711583 4 0 2 39 [(1663,5),(149503,32),(16777183,21),(2147483647,22),(266286891007,23)]) else 
  if tag=968 then (quote s 2036723621887 4 0 2 0 [(149503,18),(16777183,18),(266286891007,21),(406890411007,14),(824627232761,53)]) else 
  if tag=2089 then (quote s 1998374043641 4 0 4 103 [(16381,9),(16777183,37),(2147483647,65),(266286891007,54),(333062340607,44)]) else 
  if tag=393 then (quote s 0 2 0 2 0 [(149503,9),(16777183,9),(266286891007,10),(333062340607,8),(1636382539013,13)]) else none
private def state46 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,16777183,2147483647,137437872127]
private def pick46 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3078 then (quote s 499502032607 4 0 2 52 [(127,8),(191,8),(1663,10),(16381,6),(149503,34),(8126431,40),(16777183,7),(2147483647,8)]) else 
  if tag=2853 then (quote s 824633720831 2 0 2 7 [(191,7),(8126431,30),(16777183,5),(2147483647,5)]) else 
  if tag=3789 then (quote s 824633720831 4 0 16 171 [(127,65),(16381,47),(149503,369),(8126431,435),(16777183,53),(2147483647,77),(333062340607,94)]) else 
  if tag=3439 then (quote s 824633720831 2 0 2 0 [(1663,6),(149503,20),(8126431,23)]) else 
  if tag=2529 then (quote s 467846316031 2 0 2 0 [(191,5),(1663,7),(149503,22),(8126431,25),(16777183,5)]) else 
  if tag=2 then (quote s 0 4 0 2 62 [(127,10),(16381,7),(8126431,48),(16777183,6),(2147483647,11)]) else 
  if tag=3603 then (quote s 1065147564031 4 0 2 0 [(8126431,77),(167403061247,31),(467846316031,22)]) else 
  if tag=2501 then (quote s 0 4 0 2 0 [(191,12),(8126431,70),(16777183,12),(824627232761,23)]) else 
  if tag=1643 then (quote s 0 12 0 2 0 [(149503,158),(8126431,185),(16777183,20),(333062340607,19),(824627232761,60)]) else 
  if tag=3134 then (quote s 824633720831 4 0 2 12 [(1663,13),(149503,48),(8126431,56),(16777183,7),(2147483647,8)]) else none
private def state47 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,16777183,2147483647]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=17468 then (quote s 334803488303 4 0 4 87 [(127,23),(191,54),(1663,12),(16381,40),(149503,55),(4194271,28),(8126431,45),(16777183,14),(2147483647,10)]) else 
  if tag=31100 then (quote s 406890411007 4 0 2 0 [(191,34),(149503,40),(4194271,21),(8126431,32),(16777183,6)]) else 
  if tag=20038 then (quote s 406890411007 2 0 2 0 [(191,15),(149503,18),(4194271,10),(8126431,15)]) else 
  if tag=10233 then (quote s 307624612223 2 0 4 43 [(191,16),(16381,20),(4194271,16),(8126431,25)]) else 
  if tag=13118 then (quote s 412241362943 2 0 2 19 [(191,15),(149503,18),(4194271,10)]) else 
  if tag=10935 then (quote s 0 2 0 2 23 [(127,5),(16381,10),(149503,11),(8126431,13),(16777183,5)]) else 
  if tag=29011 then (quote s 0 2 0 2 0 [(127,8),(191,14),(16381,8),(149503,16),(8126431,12)]) else 
  if tag=184 then (quote s 0 4 0 16 555 [(127,85),(16381,197),(149503,234),(4194271,35),(16777183,77),(2147483647,49),(266286891007,35),(333062340607,63)]) else none
private def state48 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,33554167,2147483647,204546202031]
private def state49 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,33554167,2147483647]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2230 then (quote s 467846316031 2 0 2 22 [(191,6),(1663,5),(149503,15),(8126431,17),(33548287,6),(33554167,5)]) else 
  if tag=3551 then (quote s 824633720831 2 0 2 6 [(191,9),(8126431,22),(33548287,7),(33554167,5)]) else 
  if tag=822 then (quote s 467846316031 12 0 2 199 [(127,19),(191,58),(1663,35),(149503,131),(524287,13),(33548287,46),(33554167,16),(2147483647,25),(266286891007,20)]) else 
  if tag=184 then (quote s 396309787007 4 0 256 7019 [(127,692),(149503,4615),(8126431,5434),(33554167,631),(2147483647,928),(333062340607,1158)]) else 
  if tag=3609 then (quote s 0 4 0 2 52 [(127,7),(1663,10),(149503,34),(8126431,40),(33554167,5),(2147483647,9)]) else 
  if tag=3260 then (quote s 3713530133503 12 0 2 0 [(127,58),(191,86),(149503,5),(524287,76),(33554167,67),(167403061247,94),(266286891007,118)]) else 
  if tag=222 then (quote s 824633720831 4 0 4 63 [(127,18),(149503,140),(33554167,15),(2147483647,27),(266286891007,21),(333062340607,33)]) else 
  if tag=3687 then (quote s 824633720831 2 0 256 1200 [(127,818),(1663,1135),(149503,3911),(33554167,593),(2147483647,980),(266286891007,576)]) else none
private def state50 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,33554167]
private def state51 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,54493183]
private def state52 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,65011447,81314047]
private def pick52 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2392 then (quote s 2147483647 4 0 2 29 [(127,29),(524287,17),(4194271,11),(33548287,10),(81314047,48)]) else none
private def state53 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,65011447]
private def pick53 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2192 then (quote s 1988987911 2 2147483646 2 6 [(524287,6),(4194271,5),(65011447,16)]) else 
  if tag=1285 then (quote s 653918207 2 2147483646 4 32 [(524287,17),(4194271,12),(65011447,19),(151895047,20)]) else 
  if tag=469 then (quote s 780137363 2 2147483646 2 11 [(524287,10),(4194271,6),(65011447,8),(161357563,13)]) else 
  if tag=3417 then (quote s 6975114247 4 0 2 0 [(4194271,5),(65011447,19),(99356671,48),(229636607,42)]) else 
  if tag=621 then (quote s 0 4 2147483646 2 15 [(524287,9),(4194271,7),(33548287,6),(65011447,32),(99356671,8)]) else none
private def state54 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33548287,81314047]
private def state55 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,54493183]
private def pick55 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=714 then (quote s 326959097 2 2147483646 2 14 [(127,7),(191,6),(16381,6),(524287,10),(33554167,14)]) else none
private def state56 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,65011447,81314047,1073733343]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1123 then (quote s 4261412863 4 0 2 0 [(127,19),(16381,19),(65011447,19),(2602049503,30),(3221219327,49)]) else none
private def state57 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,65011447,81314047]
private def state58 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,65011447,99356671]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3510 then (quote s 1988987911 2 2147483646 2 6 [(524287,6),(65011447,16)]) else 
  if tag=3862 then (quote s 6975114247 4 0 2 0 [(65011447,18),(99356671,47),(229636607,41)]) else 
  if tag=299 then (quote s 0 4 0 4 0 [(65011447,51),(99356671,132),(326959103,81)]) else none
private def state59 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,65011447]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2269 then (quote s 326959103 2 2147483646 2 12 [(127,6),(191,5),(1663,7),(16381,5),(524287,8),(33554167,11),(65011447,6)]) else 
  if tag=1014 then (quote s 1073733343 2 2147483646 2 0 [(127,7),(65011447,13),(114818303,15)]) else 
  if tag=4078 then (quote s 911370281 2 2147483646 2 6 [(191,6),(16381,6),(33554167,18),(65011447,10)]) else 
  if tag=3339 then (quote s 805304831 2 2147483646 2 0 [(33554167,16),(65011447,8),(161357563,13)]) else 
  if tag=3163 then (quote s 0 4 2147483646 2 0 [(33554167,40),(65011447,21),(653918207,17)]) else 
  if tag=2517 then (quote s 0 4 2147483646 2 0 [(127,15),(1663,5),(524287,5),(65011447,30),(114818303,34)]) else 
  if tag=2291 then (quote s 0 4 2147483646 2 0 [(33554167,32),(65011447,17),(161357563,27)]) else none
private def state60 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,66572383]
private def state61 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,81314047,151895047]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=513 then (quote s 412241362943 2 0 4 35 [(162628093,15),(260045791,54)]) else none
private def state62 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167,81314047]
private def pick62 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4026 then (quote s 229636607 2 2147483646 16 51 [(127,39),(524287,45),(8126431,274),(33554167,67)]) else 
  if tag=1135 then (quote s 1073733343 2 2147483646 16 0 [(127,50),(81314047,82),(114818303,116)]) else none
private def state63 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431,33554167]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=168 then (quote s 201325001 2 0 16 124 [(191,38),(1663,77),(149503,79),(8126431,179),(33554167,44)]) else none
private def state64 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,8126431]
private def pick64 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=28719 then (quote s 81314047 4 0 2 26 [(127,35),(191,25),(1663,20),(149503,26),(8126431,23)]) else 
  if tag=31456 then (quote s 10460775551 2 0 2 11 [(127,15),(191,10),(1663,8),(16381,11),(149503,7),(4194271,7),(8126431,6)]) else 
  if tag=32281 then (quote s 161357563 4 2147483646 2 44 [(127,6),(191,7),(1663,28),(149503,16),(524287,8),(8126431,45)]) else 
  if tag=28981 then (quote s 114818303 2 0 2 11 [(127,12),(149503,16),(8126431,17),(54493183,7)]) else 
  if tag=14549 then (quote s 81314047 2 0 4 37 [(1663,19),(149503,26),(8126431,28),(66572383,9)]) else 
  if tag=21561 then (quote s 114818303 4 0 2 15 [(127,17),(149503,28),(524287,5),(8126431,26),(81314047,42)]) else none
private def state65 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,12189647,16777183]
private def state66 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,16777183,32505727,33548287,33554167]
private def state67 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271,16777183,32505727]
private def pick67 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3339 then (quote s 54493183 4 0 4 51 [(127,76),(191,52),(1663,43),(16381,39),(149503,33),(16777183,26)]) else 
  if tag=2854 then (quote s 81314047 4 0 4 77 [(127,66),(191,48),(1663,37),(149503,49),(16777183,35)]) else 
  if tag=2053 then (quote s 99356671 2 0 2 19 [(127,9),(191,5),(1663,8),(149503,12),(16777183,10),(33554167,6)]) else 
  if tag=2935 then (quote s 66572383 2 0 4 31 [(127,28),(191,23),(16381,11),(149503,24),(16777183,19)]) else 
  if tag=1983 then (quote s 114818303 2 0 2 10 [(127,9),(149503,12),(33554167,7),(81314047,20)]) else none
private def state68 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4194271]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=9322 then (quote s 33548287 12 0 2 50 [(127,68),(191,39),(1663,106),(16381,29),(149503,25),(253951,19),(4194271,172)]) else 
  if tag=31365 then (quote s 54493183 2 0 2 0 [(127,15),(191,12),(1663,9),(16381,10),(149503,6),(12189647,9)]) else 
  if tag=22299 then (quote s 33554167 12 0 2 79 [(127,95),(191,57),(1663,157),(16381,41),(149503,36),(253951,16),(16777183,26)]) else 
  if tag=11846 then (quote s 33554167 2 0 4 19 [(127,28),(191,17),(1663,43),(16381,16),(149503,11)]) else 
  if tag=31930 then (quote s 33554167 2 0 2 12 [(127,12),(191,8),(1663,22),(149503,5),(253951,6)]) else 
  if tag=15493 then (quote s 805304831 2 2147483646 2 11 [(191,5),(253951,5),(524287,5),(4194271,9),(6758431,6)]) else 
  if tag=15263 then (quote s 54493183 2 0 16 0 [(127,103),(191,131),(1663,90),(149503,57),(12189647,93)]) else 
  if tag=31844 then (quote s 66572383 2 0 16 0 [(127,103),(191,131),(1663,90),(149503,57),(12189647,93)]) else 
  if tag=17802 then (quote s 54493183 2 0 2 14 [(127,11),(191,13),(1663,11),(149503,9),(253951,6),(16777183,8)]) else 
  if tag=8926 then (quote s 66572383 2 0 4 27 [(127,22),(191,27),(1663,21),(149503,17),(253951,12),(16777183,15),(33554167,10)]) else 
  if tag=28420 then (quote s 33554167 4 0 2 27 [(127,31),(191,20),(1663,53),(149503,13)]) else 
  if tag=25777 then (quote s 0 12 2147483646 2 66 [(127,107),(191,62),(1663,159),(16381,44),(149503,35),(524287,6),(33554167,14)]) else 
  if tag=2091 then (quote s 0 4 0 4 60 [(127,55),(191,40),(1663,105),(149503,25),(253951,21),(33554167,12)]) else 
  if tag=614 then (quote s 97517183 4 0 4 77 [(127,64),(191,47),(1663,34),(149503,46),(16777183,34),(33554167,18)]) else 
  if tag=7917 then (quote s 97517183 2 0 2 14 [(127,14),(191,11),(149503,12),(16777183,10)]) else 
  if tag=24257 then (quote s 66572383 4 0 2 38 [(127,29),(191,20),(16381,5),(149503,22),(253951,11),(16777183,16),(33554167,8),(54493183,8)]) else 
  if tag=6374 then (quote s 49938431 12 2147483646 2 55 [(127,68),(191,77),(1663,209),(149503,45),(524287,8),(33554167,17)]) else 
  if tag=20239 then (quote s 0 2 0 2 15 [(191,12),(1663,14),(149503,8),(253951,6),(16777183,8),(33554167,5)]) else 
  if tag=12498 then (quote s 1201448063 2 2147483646 2 8 [(191,6),(253951,6),(524287,6),(6758431,7)]) else 
  if tag=24637 then (quote s 114818303 2 0 2 10 [(127,9),(149503,12),(33554167,7),(81314047,20)]) else none
private def state69 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,4657343,8126431]
private def pick69 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=117 then (quote s 1743768583 4 2147483646 4 0 [(1663,27),(16381,13),(131071,13),(149503,27),(65011447,51),(298069951,45)]) else none
private def state70 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,6758431,8126431]
private def state71 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287,8126431]
private def pick71 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2830 then (quote s 16777183 2 0 2 6 [(127,8),(191,5),(1663,11),(16381,18),(131071,11),(8126431,10)]) else 
  if tag=2221 then (quote s 33292033 12 0 2 0 [(127,44),(1663,92),(16381,150),(131071,75),(149503,17),(8126431,77)]) else 
  if tag=1598 then (quote s 16777183 4 0 2 12 [(127,21),(191,11),(1663,28),(16381,45),(131071,25),(149503,7)]) else 
  if tag=1661 then (quote s 0 12 0 2 38 [(127,60),(191,30),(1663,82),(16381,132),(131071,74),(149503,19),(8126431,68),(16777183,15)]) else 
  if tag=3998 then (quote s 54493183 2 0 16 0 [(127,73),(16381,73),(131071,145),(8126431,149)]) else 
  if tag=2751 then (quote s 0 2 0 2 0 [(191,6),(1663,17),(131071,14),(8126431,14)]) else 
  if tag=2578 then (quote s 33548287 2 0 256 1096 [(127,1462),(191,852),(1663,2331),(16381,891),(131071,1893),(149503,554),(16777183,611)]) else 
  if tag=2666 then (quote s 0 4 0 2 0 [(127,24),(16381,19),(131071,42),(149503,10),(8126431,44)]) else 
  if tag=3574 then (quote s 49938431 2 0 16 53 [(127,49),(191,67),(1663,176),(131071,143),(149503,42),(16777183,43)]) else none
private def state72 : State := follow initial [191,1663,8191,16381,131071,149503,253951,524287]
private def pick72 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1203 then (quote s 12482321 4 0 2 8 [(127,12),(191,6),(1663,16),(16381,25),(131071,14),(253951,26),(524287,50)]) else 
  if tag=516 then (quote s 66572383 2 0 16 0 [(127,67),(191,89),(1663,64),(131071,184),(149503,41),(3145721,62)]) else 
  if tag=2812 then (quote s 18629371 12 0 2 0 [(1663,77),(16381,125),(131071,63),(253951,129),(4657343,15)]) else 
  if tag=2765 then (quote s 16777183 2 0 2 0 [(127,6),(1663,10),(16381,16),(131071,10),(253951,16)]) else 
  if tag=2800 then (quote s 0 4 0 2 0 [(127,11),(191,7),(1663,18),(16381,29),(131071,18),(524287,57),(12189647,5)]) else 
  if tag=2357 then (quote s 67108351 2 0 2 0 [(127,13),(191,16),(1663,11),(149503,7),(3145721,11)]) else 
  if tag=216 then (quote s 0 4 0 2 11 [(191,5),(16381,45),(131071,23),(149503,7),(253951,47),(6758431,5),(16777183,7)]) else 
  if tag=3221 then (quote s 0 4 0 2 0 [(127,15),(1663,23),(16381,38),(131071,24),(149503,5),(253951,39)]) else none
private def state73 : State := follow initial [191,1663,8191,16381,131071,149503,253951,786431,1270531]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2066 then (quote s 8126431 4 0 2 0 [(127,13),(16381,32),(131071,20),(253951,33),(1270531,27)]) else 
  if tag=2863 then (quote s 40656991 2 0 2 0 [(127,8),(16381,8),(131071,15),(8126431,16)]) else none
private def state74 : State := follow initial [191,1663,8191,16381,131071,149503,253951]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=20159 then (quote s 1689607 4 0 16 164 [(127,94),(191,78),(1663,336),(16381,33),(131071,263),(253951,210)]) else 
  if tag=30652 then (quote s 12189623 2 0 2 12 [(127,9),(1663,9),(16381,16),(131071,8),(507901,9)]) else 
  if tag=28540 then (quote s 8126431 4 0 2 0 [(16381,30),(131071,15),(253951,31),(780287,5),(1270531,25)]) else 
  if tag=104 then (quote s 0 2 0 2 0 [(127,7),(1663,11),(16381,17),(131071,11)]) else 
  if tag=3037 then (quote s 0 2 0 2 0 [(127,6),(1663,10),(16381,16),(131071,10),(12189623,11)]) else 
  if tag=17645 then (quote s 0 4 0 2 0 [(16381,17),(253951,69),(4194271,17)]) else 
  if tag=22087 then (quote s 0 4 0 2 0 [(127,5),(16381,19),(253951,75),(4194271,19)]) else 
  if tag=9637 then (quote s 16252861 2 0 256 0 [(1663,1205),(16381,1956),(4194271,1956),(8126431,1010)]) else none
private def state75 : State := follow initial [191,1663,8191,16381,131071,149503,388111,524287,776221,3405823]
private def pick75 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2205 then (quote s 32505793 4 0 2 22 [(31,16),(16381,48),(131071,24),(149503,7),(776221,22)]) else 
  if tag=289 then (quote s 37258607 2 0 2 13 [(31,11),(131071,17),(149503,5),(776221,12),(16777183,6)]) else 
  if tag=69 then (quote s 0 12 0 2 55 [(16381,152),(131071,76),(149503,21),(776221,83)]) else 
  if tag=1566 then (quote s 48758783 2 0 4 17 [(31,12),(131071,43),(149503,13),(776221,29),(16777183,13)]) else none
private def state76 : State := follow initial [191,1663,8191,16381,131071,149503,388111,524287,776221]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1763 then (quote s 8126401 2 0 2 7 [(31,9),(1663,6),(16381,12),(131071,5),(524287,20),(776221,5)]) else 
  if tag=3973 then (quote s 16777183 12 0 2 0 [(1663,96),(16381,155),(131071,78),(776221,53)]) else 
  if tag=20 then (quote s 32505793 12 0 2 52 [(31,37),(1663,69),(16381,112),(149503,14),(776221,49),(4194271,112)]) else 
  if tag=2924 then (quote s 16777183 12 0 2 0 [(1663,82),(776221,45),(4194271,132),(12187463,91)]) else 
  if tag=3613 then (quote s 33548287 12 0 2 71 [(31,42),(1663,90),(149503,18),(776221,62),(4194271,146),(16777183,14)]) else 
  if tag=1009 then (quote s 0 4 0 2 0 [(1663,25),(16381,40),(776221,14),(4194271,40)]) else 
  if tag=1668 then (quote s 0 4 0 4 20 [(1663,35),(16381,56),(149503,9),(524287,111),(776221,31)]) else 
  if tag=112 then (quote s 0 12 0 2 43 [(1663,71),(16381,115),(149503,14),(776221,61),(4194271,115)]) else 
  if tag=411 then (quote s 33554167 4 0 2 25 [(1663,40),(149503,9),(776221,33),(16777183,8)]) else 
  if tag=2186 then (quote s 33554167 2 0 4 27 [(31,19),(1663,36),(149503,9),(776221,26),(16777183,10)]) else 
  if tag=808 then (quote s 37258607 4 0 2 19 [(1663,51),(149503,10),(776221,28),(16777183,9),(33554167,6)]) else 
  if tag=334 then (quote s 0 4 0 256 4255 [(31,2653),(1663,5494),(149503,1097),(776221,3781),(16777183,988),(33554167,674)]) else none
private def state77 : State := follow initial [191,1663,8191,16381,131071,149503,388111,524287,1048573,3104887,3405823,6209773]
private def pick77 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2544 then (quote s 536866807 4 2147483646 2 37 [(31,15),(1048573,20),(3405823,15),(6209773,5),(67108351,18)]) else 
  if tag=2241 then (quote s 633483077 4 2147483646 2 28 [(31,16),(1048573,26),(3405823,16),(6209773,6),(33548287,5)]) else none
private def state78 : State := follow initial [191,1663,8191,16381,131071,149503,388111,524287,1048573,3104887,4194271,6209773]
private def pick78 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=281 then (quote s 48758783 4 0 2 23 [(31,16),(1663,76),(149503,14),(6209773,6),(33554167,7)]) else none
private def state79 : State := follow initial [191,1663,8191,16381,131071,149503,388111,524287,1048573,3104887]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1035 then (quote s 8126401 12 0 2 94 [(31,117),(16381,161),(131071,68),(149503,19)]) else 
  if tag=1680 then (quote s 16249951 12 0 2 76 [(31,72),(1663,66),(16381,107),(149503,13),(4194271,107)]) else 
  if tag=3223 then (quote s 8126401 2 0 2 10 [(31,13),(1663,9),(16381,17),(131071,7)]) else none
private def state80 : State := follow initial [191,1663,8191,16381,131071,149503,388111,524287]
private def pick80 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2159 then (quote s 4194271 12 0 2 0 [(31,125),(1663,35),(16381,71),(131071,108),(388111,10),(524287,112)]) else 
  if tag=122 then (quote s 16777183 4 0 2 0 [(31,19),(1663,22),(16381,35),(388111,6),(524287,18),(4194271,35)]) else 
  if tag=2395 then (quote s 6291437 4 0 2 21 [(31,41),(16381,22),(131071,34),(388111,12)]) else 
  if tag=2409 then (quote s 4194271 2 0 2 0 [(31,9),(16381,5),(131071,9),(524287,9),(3104887,23)]) else 
  if tag=1051 then (quote s 18629327 2 0 4 23 [(31,23),(16381,33),(4194271,33)]) else 
  if tag=2667 then (quote s 0 2 0 2 0 [(31,5),(16381,6),(524287,11),(3104887,28),(4194271,6)]) else none
private def state81 : State := follow initial [191,1663,8191,16381,131071,149503,393143,524287]
private def state82 : State := follow initial [191,1663,8191,16381,131071,149503]
private def pick82 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1199 then (quote s 786431 2 0 2 7 [(31,7),(1663,12),(131071,10),(388111,13)]) else 
  if tag=95 then (quote s 1136831 2 0 2 8 [(31,6),(127,9),(191,10),(1663,22),(131071,10),(524287,7)]) else 
  if tag=1801 then (quote s 0 4 0 2 0 [(31,8),(1663,35),(131071,29),(388111,39)]) else 
  if tag=1416 then (quote s 1048573 4 0 2 0 [(31,8),(127,22),(191,24),(1663,66),(131071,28),(524287,7)]) else 
  if tag=3094 then (quote s 1136831 12 0 2 56 [(31,47),(127,59),(191,68),(1663,177),(16381,12),(131071,74),(1048573,19)]) else none
private def state83 : State := follow initial [191,1663,8191,16381,131071,195071,223087,524287]
private def pick83 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=746 then (quote s 0 4 0 16 0 [(31,149),(16381,76),(131071,480),(195071,162),(223087,65),(524287,120)]) else none
private def state84 : State := follow initial [191,1663,8191,16381,131071,195071,253951,524287,892351,3405823,4194271]
private def pick84 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1973 then (quote s 12484543 12 0 2 0 [(16381,78),(253951,81),(524287,156),(892351,23),(4194271,78)]) else none
private def state85 : State := follow initial [191,1663,8191,16381,131071,195071,253951,524287,1048573,1270531,8126431,12484543,65011447,67108351,153064063]
private def state86 : State := follow initial [191,1663,8191,16381,131071,195071,253951,524287,1048573,1270531,8126431,12484543]
private def pick86 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3333 then (quote s 153064063 2 0 2 0 [(73,5),(1048573,5),(1270531,9),(8126431,22),(67108351,11)]) else 
  if tag=2989 then (quote s 612366631 2 2147483646 2 0 [(73,5),(1048573,7),(1270531,23),(12484543,5),(65011447,8)]) else 
  if tag=477 then (quote s 0 12 2147483646 2 0 [(1270531,186),(65011447,59)]) else 
  if tag=3049 then (quote s 1301023741 2 2147483646 2 0 [(73,7),(1048573,11),(12484543,7),(65011447,11),(650511871,5)]) else 
  if tag=1474 then (quote s 0 4 2147483646 2 0 [(73,14),(1048573,24),(12484543,14),(65011447,25),(1301023741,5)]) else none
private def state87 : State := follow initial [191,1663,8191,16381,131071,195071,253951,524287,1048573,1270531,8126431]
private def state88 : State := follow initial [191,1663,8191,16381,131071,195071,253951,524287,1048573]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4018 then (quote s 32505727 4 0 2 0 [(73,31),(16381,36),(131071,18),(1270531,30)]) else 
  if tag=1258 then (quote s 4194271 4 0 2 0 [(73,12),(16381,13),(131071,7),(195071,35),(253951,54)]) else 
  if tag=559 then (quote s 0 2 0 4 0 [(73,11),(16381,13),(195071,33),(253951,50),(4194271,13)]) else 
  if tag=200 then (quote s 8126431 4 0 2 0 [(73,17),(191,6),(16381,20),(195071,52),(253951,20),(4194271,20)]) else 
  if tag=2673 then (quote s 8126431 2 0 2 0 [(16381,9),(195071,22),(253951,9),(4194271,9)]) else 
  if tag=437 then (quote s 0 12 0 2 0 [(73,107),(16381,122),(131071,61),(1270531,100)]) else 
  if tag=923 then (quote s 12484543 4 0 2 0 [(73,23),(191,8),(16381,26),(4194271,26),(8126431,53)]) else 
  if tag=1546 then (quote s 16252861 2 0 16 0 [(73,114),(191,38),(16381,130),(4194271,130),(8126431,67)]) else 
  if tag=199 then (quote s 0 4 0 2 0 [(73,36),(191,12),(16381,41),(4194271,41)]) else none
private def state89 : State := follow initial [191,1663,8191,16381,131071,195071,253951]
private def pick89 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=13434 then (quote s 4194271 2 0 2 0 [(16381,5),(195071,14),(253951,21),(524287,10)]) else 
  if tag=19323 then (quote s 2541061 12 0 2 0 [(73,19),(16381,22),(131071,173),(195071,58),(253951,89),(524287,44),(1270531,18)]) else 
  if tag=1788 then (quote s 8126431 2 0 4 0 [(16381,16),(195071,41),(253951,16),(524287,31)]) else 
  if tag=18513 then (quote s 4194271 4 0 2 0 [(73,10),(16381,11),(131071,6),(195071,29),(253951,45),(524287,22)]) else 
  if tag=3150 then (quote s 8126431 2 0 2 0 [(1663,5),(16381,7),(195071,19),(253951,8),(524287,14),(4194271,7)]) else 
  if tag=5043 then (quote s 8126431 4 0 4 0 [(73,27),(16381,31),(195071,82),(253951,32),(524287,61),(4194271,31)]) else 
  if tag=1800 then (quote s 12484543 4 0 2 0 [(1663,11),(16381,18),(524287,35),(892351,6),(4194271,18),(8126431,36)]) else 
  if tag=16917 then (quote s 12484543 12 0 2 0 [(73,52),(16381,59),(524287,117),(4194271,59),(8126431,121)]) else 
  if tag=27513 then (quote s 16252861 4 0 256 0 [(73,2662),(16381,3037),(524287,6073),(4194271,3037),(8126431,1568)]) else 
  if tag=1442 then (quote s 0 4 0 2 0 [(1663,15),(16381,24),(524287,48),(892351,7),(4194271,24)]) else none
private def state90 : State := follow initial [191,1663,8191,16381,131071,223087,253951,507901,524287,3145721]
private def state91 : State := follow initial [191,1663,8191,16381,131071,223087,253951,507901,524287,3405823,4194271,16777183]
private def pick91 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=4383 then (quote s 66572383 4 0 2 30 [(127,16),(223087,42),(507901,22),(16777183,19)]) else 
  if tag=13964 then (quote s 799014911 2 2147483646 4 19 [(127,10),(507901,14),(3405823,14),(33554167,39)]) else 
  if tag=819 then (quote s 201325001 2 2147483646 4 27 [(3405823,9),(33554167,20),(66572383,27),(114220543,23)]) else none
private def state92 : State := follow initial [191,1663,8191,16381,131071,223087,253951,507901,524287]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=170 then (quote s 12482321 12 0 2 58 [(127,37),(16381,79),(131071,43),(223087,24),(507901,51),(524287,157)]) else 
  if tag=1403 then (quote s 12482321 4 0 16 136 [(127,68),(1663,112),(16381,182),(223087,54),(507901,114),(524287,363),(4194271,182)]) else 
  if tag=912 then (quote s 33554167 2 0 2 10 [(127,16),(16381,10),(223087,12),(507901,5)]) else 
  if tag=3219 then (quote s 16777183 2 0 2 0 [(127,6),(16381,16),(131071,10),(223087,5),(12189623,11)]) else 
  if tag=1310 then (quote s 16777183 2 0 2 0 [(1663,8),(16381,13),(4194271,13),(12189623,9)]) else 
  if tag=3944 then (quote s 0 4 0 2 25 [(127,42),(16381,21),(223087,29),(507901,14),(33554167,9)]) else 
  if tag=511 then (quote s 0 4 0 2 0 [(127,15),(16381,39),(131071,25),(223087,12),(12189623,27)]) else 
  if tag=1304 then (quote s 0 2 0 16 0 [(1663,76),(16381,124),(223087,37),(4194271,124),(12189623,85)]) else 
  if tag=184 then (quote s 49938431 2 0 2 8 [(127,9),(223087,21),(507901,10),(33554167,6)]) else 
  if tag=691 then (quote s 195033983 2 2147483646 2 8 [(524287,7),(67108351,20),(114220543,12)]) else none
private def state93 : State := follow initial [191,1663,8191,16381,131071,223087,253951,524287,780287,1048573,4194271]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1594 then (quote s 199753471 4 2147483646 2 0 [(1048573,20),(65011447,20),(114220543,46)]) else none
private def state94 : State := follow initial [191,1663,8191,16381,131071,223087,253951,524287,786431,1048573,4194271,8126431,33554167]
private def state95 : State := follow initial [191,1663,8191,16381,131071,223087,253951,524287,786431,1048573,4194271]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2335 then (quote s 33548287 12 0 2 0 [(127,44),(1663,108),(16381,44),(223087,52),(4194271,175)]) else none
private def state96 : State := follow initial [191,1663,8191,16381,131071,223087,253951,524287]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=9478 then (quote s 1689607 4 0 2 24 [(127,10),(1663,36),(131071,30),(223087,11),(253951,17),(524287,18)]) else 
  if tag=22371 then (quote s 3405823 4 0 4 0 [(127,35),(1663,36),(16381,15),(131071,113),(253951,59),(524287,29)]) else 
  if tag=3115 then (quote s 3405823 12 0 2 78 [(127,44),(1663,42),(16381,23),(131071,137),(223087,30),(253951,71),(1048573,38)]) else 
  if tag=30673 then (quote s 1689607 4 0 2 0 [(127,12),(1663,45),(16381,5),(131071,37),(253951,19),(524287,10)]) else 
  if tag=30640 then (quote s 3047411 2 0 4 25 [(131071,34),(223087,14),(253951,18),(524287,21)]) else 
  if tag=22550 then (quote s 0 12 0 2 0 [(16381,49),(223087,15),(253951,203),(524287,98),(4194271,49)]) else 
  if tag=25770 then (quote s 16252861 2 0 2 0 [(1663,10),(16381,16),(131071,8),(223087,5),(8126431,9)]) else 
  if tag=23924 then (quote s 16252861 2 0 2 0 [(127,7),(1663,11),(16381,18),(131071,11),(223087,6),(8126431,9)]) else 
  if tag=12237 then (quote s 0 2 0 4 35 [(16381,9),(223087,19),(253951,35),(1048573,21),(4194271,9)]) else 
  if tag=17453 then (quote s 0 4 0 2 0 [(127,17),(1663,27),(16381,44),(131071,28),(223087,13)]) else 
  if tag=16109 then (quote s 0 12 0 2 0 [(127,24),(16381,95),(4194271,95),(8126431,196)]) else none
private def state97 : State := follow initial [191,1663,8191,16381,131071,223087,253951]
private def state98 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,507901]
private def state99 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,524287,4194271,8126431,33548287,65011447]
private def pick99 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=4611 then (quote s 6441271103 2 0 2 7 [(388111,27),(65011447,11)]) else none
private def state100 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,524287,4194271,8126431,33554167,65011447]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=9006 then (quote s 794851327 4 2147483646 2 25 [(242797,11),(524287,18),(33554167,32),(65011447,17)]) else 
  if tag=7290 then (quote s 5966979023 2 0 2 7 [(388111,27),(65011447,11)]) else none
private def state101 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,524287,4194271,8126431,33554167]
private def state102 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,524287,4194271,16777183]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1598 then (quote s 0 4 0 2 35 [(242797,37),(253951,10),(388111,17),(16777183,15),(33554167,9)]) else none
private def state103 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,524287,4194271]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1666 then (quote s 65011447 2 0 2 0 [(242797,22),(388111,14),(8126431,11)]) else 
  if tag=1593 then (quote s 65011447 12 2147483646 2 0 [(388111,121),(8126431,92),(46617023,128)]) else none
private def state104 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111,524287]
private def pick104 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1335 then (quote s 12189647 12 0 2 61 [(16381,63),(131071,32),(242797,26),(253951,65),(388111,52),(524287,125)]) else 
  if tag=2375 then (quote s 16777183 4 0 2 29 [(16381,30),(131071,15),(242797,13),(388111,25),(8126431,16)]) else 
  if tag=302 then (quote s 18629327 2 0 2 7 [(16381,19),(131071,10),(242797,8),(8126431,10)]) else 
  if tag=1585 then (quote s 18629327 4 0 2 16 [(16381,51),(131071,26),(242797,21),(388111,9),(16777183,9)]) else none
private def state105 : State := follow initial [191,1663,8191,16381,131071,242797,253951,388111]
private def pick105 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=634 then (quote s 2913563 4 0 2 14 [(131071,27),(253951,23),(388111,36)]) else none
private def state106 : State := follow initial [191,1663,8191,16381,131071,242797,253951,393143]
private def state107 : State := follow initial [191,1663,8191,16381,131071,242797,253951,507901,524287,1048573,33548287]
private def state108 : State := follow initial [191,1663,8191,16381,131071,242797,253951,507901,524287,1048573]
private def pick108 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3658 then (quote s 75090503 2 0 2 6 [(127,13),(191,11),(242797,19),(507901,10)]) else none
private def state109 : State := follow initial [191,1663,8191,16381,131071,242797,253951]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1282 then (quote s 4657343 2 0 2 11 [(127,5),(191,8),(16381,6),(253951,22),(524287,11)]) else 
  if tag=2428 then (quote s 0 4 0 2 38 [(127,7),(191,10),(16381,5),(131071,38),(242797,17),(253951,27),(1048573,10)]) else 
  if tag=860 then (quote s 0 2 0 16 0 [(16381,43),(253951,176),(524287,86),(4657343,77)]) else 
  if tag=3797 then (quote s 0 4 0 2 0 [(16381,17),(242797,5),(253951,69),(4194271,17)]) else 
  if tag=1402 then (quote s 0 4 0 2 0 [(127,5),(16381,19),(242797,5),(253951,75),(4194271,19)]) else 
  if tag=2206 then (quote s 8126431 4 0 2 0 [(16381,16),(253951,17),(524287,32),(4194271,16),(4657343,29)]) else 
  if tag=4025 then (quote s 9388031 4 0 2 12 [(127,12),(16381,23),(524287,34),(4194271,17),(8126431,35)]) else 
  if tag=3431 then (quote s 16252861 2 0 2 0 [(127,5),(16381,17),(4194271,17),(8126431,9)]) else 
  if tag=3195 then (quote s 0 4 0 2 0 [(127,5),(16381,19),(524287,37),(4194271,19),(8126431,39)]) else 
  if tag=916 then (quote s 0 4 0 4 0 [(16381,52),(4194271,52),(4657343,93),(8126431,27)]) else none
private def state110 : State := follow initial [191,1663,8191,16381,131071,242797,388111,485593,524287,776221,1048573,33548287,67108351]
private def pick110 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=328 then (quote s 0 4 0 2 0 [(485593,13),(397425151,66),(1560281087,34)]) else 
  if tag=3589 then (quote s 3179401207 2 0 2 0 [(485593,10),(397425151,13),(1560281087,25)]) else none
private def state111 : State := follow initial [191,1663,8191,16381,131071,242797,388111,485593,524287,776221]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=504 then (quote s 99356287 4 2147483646 16 158 [(31,407),(131071,106),(776221,267),(1048573,50)]) else none
private def state112 : State := follow initial [191,1663,8191,16381,131071,242797,388111,485593,524287]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3191 then (quote s 3047423 4 0 2 19 [(31,8),(131071,30),(388111,41),(524287,22)]) else 
  if tag=271 then (quote s 6209773 2 0 2 0 [(31,8),(16381,12),(524287,19),(4194271,10)]) else 
  if tag=956 then (quote s 0 4 0 2 0 [(31,36),(16381,21),(131071,31),(524287,32)]) else none
private def state113 : State := follow initial [191,1663,8191,16381,131071,242797,388111]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2994 then (quote s 786431 4 0 4 33 [(31,16),(131071,32),(242797,13),(388111,43),(524287,127)]) else none
private def state114 : State := follow initial [191,1663,8191,16381,131071,253951,388111,393143,507901]
private def state115 : State := follow initial [191,1663,8191,16381,131071,253951,388111,393143,524287,776221,3405823,4194271]
private def state116 : State := follow initial [191,1663,8191,16381,131071,253951,388111,393143,524287,1048573]
private def pick116 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2053 then (quote s 6209773 4 0 2 0 [(73,16),(1663,12),(253951,75),(4194271,19)]) else 
  if tag=405 then (quote s 8126431 2 0 2 0 [(73,12),(1663,9),(253951,15),(4194271,14)]) else 
  if tag=2790 then (quote s 16252861 12 0 2 0 [(73,118),(1663,83),(4194271,135),(8126431,70)]) else none
private def state117 : State := follow initial [191,1663,8191,16381,131071,253951,388111,393143,524287]
private def pick117 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2828 then (quote s 3104887 4 0 2 0 [(73,19),(1663,43),(131071,35),(253951,18),(524287,9)]) else 
  if tag=3484 then (quote s 8126431 2 0 2 0 [(73,9),(1663,6),(253951,10),(524287,19),(4194271,10)]) else 
  if tag=3799 then (quote s 0 4 0 4 0 [(73,11),(131071,100),(253951,52),(524287,25),(3104887,68)]) else 
  if tag=1262 then (quote s 16252861 12 0 2 0 [(73,67),(1663,47),(524287,152),(776221,26),(4194271,76),(8126431,40)]) else none
private def state118 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,3405823,38273023,397425151]
private def state119 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,3405823,67108351,153064063,397425151]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1566 then (quote s 1307836031 12 2147483646 2 67 [(507901,37),(1048573,75),(3405823,24),(153064063,13),(397425151,51)]) else 
  if tag=2394 then (quote s 1560271871 12 2147483646 2 45 [(507901,10),(1048573,89),(3405823,28),(397425151,60)]) else none
private def state120 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,3405823,67108351]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1449 then (quote s 397425151 2 2147483646 256 1384 [(73,1085),(776221,999),(1048573,1235),(3405823,543),(67108351,2646)]) else 
  if tag=952 then (quote s 805300211 2 2147483646 2 8 [(507901,6),(1048573,9),(3405823,7),(153064063,15)]) else 
  if tag=800 then (quote s 1224512503 2 2147483646 4 22 [(507901,15),(1048573,23),(3405823,15)]) else none
private def state121 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,3405823]
private def state122 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271,24379247]
private def pick122 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2028 then (quote s 397425151 4 2147483646 2 0 [(1048573,17),(33554167,34),(153064063,30)]) else none
private def state123 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271,33548287,33554167,54493183,326959097,397425151]
private def state124 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271,33548287,33554167,54493183,397425151]
private def pick124 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=18633 then (quote s 2147477503 2 2147483646 4 0 [(73,9),(33548287,9),(33554167,9),(397425151,25)]) else 
  if tag=8079 then (quote s 0 2 0 2 7 [(73,7),(507901,5),(1048573,6),(33548287,8),(397425151,21)]) else 
  if tag=25134 then (quote s 0 2 0 4 0 [(73,17),(33548287,17),(397425151,51),(1560271871,26)]) else 
  if tag=5745 then (quote s 0 2 0 2 8 [(73,8),(507901,6),(33548287,10),(397425151,26)]) else 
  if tag=16552 then (quote s 0 2 0 2 0 [(73,8),(33548287,6),(33554167,7),(397425151,21),(1560271871,11)]) else 
  if tag=32405 then (quote s 0 12 0 2 0 [(73,64),(33548287,64),(397425151,197),(1560271871,101)]) else none
private def state125 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271,33548287,33554167,54493183]
private def pick125 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=19058 then (quote s 0 2 2147483646 4 19 [(507901,19),(1048573,27)]) else none
private def state126 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271,33548287]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3434 then (quote s 201325001 2 0 16 83 [(73,89),(1663,119),(776221,130),(1048573,42),(33554167,48)]) else 
  if tag=1541 then (quote s 326959103 2 2147483646 2 9 [(73,11),(1663,11),(1048573,9),(33554167,11)]) else none
private def state127 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271,33554167,38273023]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2287 then (quote s 0 4 2147483646 2 14 [(507901,14),(1048573,20),(33554167,39),(397425151,14)]) else none
private def state128 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221,1048573,4194271]
private def pick128 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=287 then (quote s 0 2 0 2 13 [(73,13),(1663,9),(16381,11),(507901,7),(33554167,9)]) else none
private def state129 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,776221]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=18807 then (quote s 12189623 4 0 4 47 [(73,52),(1663,37),(16381,60),(131071,30),(507901,35),(776221,33)]) else 
  if tag=2232 then (quote s 33548287 2 0 2 0 [(73,16),(1663,11),(131071,9),(776221,7),(12189623,13)]) else 
  if tag=25646 then (quote s 2147483647 2 0 2 0 [(73,7),(1663,5),(16381,8),(131071,8),(524287,7),(397425151,20)]) else 
  if tag=22592 then (quote s 38273023 2 0 2 0 [(1663,20),(131071,16),(776221,11)]) else 
  if tag=6809 then (quote s 0 4 0 2 0 [(73,36),(1663,26),(131071,21),(776221,14),(12189623,28)]) else 
  if tag=20330 then (quote s 0 4 0 2 0 [(73,15),(1663,13),(16381,20),(131071,20),(524287,20),(786431,6),(397425151,54)]) else none
private def state130 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,786431,1048573,3405823]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=17236 then (quote s 153064063 4 2147483646 2 0 [(73,29),(388111,52),(786431,21),(1048573,9),(67108351,20)]) else 
  if tag=9601 then (quote s 4898049901 4 0 2 0 [(73,30),(388111,69),(786431,30)]) else none
private def state131 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287,786431,1048573]
private def pick131 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1301 then (quote s 54493183 2 0 2 0 [(73,12),(1663,8),(388111,20),(786431,7)]) else none
private def state132 : State := follow initial [191,1663,8191,16381,131071,253951,388111,507901,524287]
private def pick132 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=19270 then (quote s 3104887 4 0 2 19 [(73,17),(1663,37),(131071,30),(507901,6),(524287,21)]) else 
  if tag=26701 then (quote s 3145721 4 0 2 6 [(73,19),(1663,42),(16381,5),(131071,35),(507901,6),(524287,9),(3104887,23)]) else 
  if tag=14448 then (quote s 0 4 0 16 0 [(73,155),(1663,352),(16381,36),(131071,286),(3104887,193)]) else 
  if tag=4539 then (quote s 6209773 2 0 2 0 [(73,10),(16381,11),(524287,22),(4194271,11)]) else 
  if tag=12319 then (quote s 16777183 2 0 2 0 [(73,16),(16381,18),(4194271,18)]) else none
private def state133 : State := follow initial [191,1663,8191,16381,131071,253951,393143]
private def state134 : State := follow initial [191,1663,8191,16381,131071,253951]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=51 then (quote s 524287 2 0 2 23 [(73,9),(127,5),(191,11),(1663,8),(131071,5)]) else 
  if tag=3161 then (quote s 892351 2 0 2 5 [(127,6),(191,8),(1663,13),(131071,6),(253951,5),(524287,24)]) else 
  if tag=3516 then (quote s 1048573 2 0 2 7 [(73,5),(1663,11),(131071,9),(253951,6),(388111,12),(524287,6)]) else 
  if tag=3997 then (quote s 892351 12 0 4 71 [(73,44),(127,79),(191,91),(1663,233),(16381,14),(131071,98),(507901,17),(524287,392)]) else 
  if tag=384 then (quote s 892351 2 0 2 0 [(191,9),(1663,13),(131071,7),(524287,27)]) else 
  if tag=283 then (quote s 892351 4 0 2 0 [(73,8),(127,12),(191,14),(1663,34),(131071,15),(253951,8),(524287,58)]) else 
  if tag=205 then (quote s 0 2 0 2 0 [(73,6),(1663,14),(131071,11),(388111,15)]) else 
  if tag=1101 then (quote s 1048573 2 0 2 9 [(73,7),(1663,15),(131071,12),(253951,8),(524287,8)]) else 
  if tag=3851 then (quote s 1048573 2 0 2 0 [(73,7),(1663,15),(131071,12),(253951,7),(388111,16)]) else 
  if tag=2102 then (quote s 1048573 2 0 2 0 [(73,6),(127,9),(191,11),(1663,25),(131071,11)]) else 
  if tag=639 then (quote s 0 2 0 2 7 [(73,6),(1663,14),(131071,11),(253951,9),(388111,15)]) else 
  if tag=2753 then (quote s 1048573 4 0 2 0 [(73,21),(1663,48),(16381,5),(131071,39),(253951,20),(524287,10)]) else 
  if tag=3200 then (quote s 0 12 0 2 62 [(73,56),(1663,123),(16381,13),(131071,100),(253951,76),(776221,6),(1048573,29)]) else 
  if tag=3148 then (quote s 3104887 2 0 2 0 [(73,9),(1663,21),(131071,17),(253951,9)]) else 
  if tag=3574 then (quote s 1270531 2 0 2 0 [(73,8),(127,12),(1663,25),(131071,15)]) else 
  if tag=2044 then (quote s 3405823 4 0 2 0 [(73,21),(1663,21),(16381,5),(131071,39),(253951,20),(3104887,26)]) else 
  if tag=950 then (quote s 0 12 0 2 0 [(73,52),(16381,59),(253951,242),(776221,20),(786431,5),(4194271,59)]) else 
  if tag=1441 then (quote s 0 4 0 2 0 [(16381,17),(253951,68),(776221,6),(4194271,17)]) else none
private def state135 : State := follow initial [191,1663,8191,16381,131071]
private def pick135 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=841 then (quote s 524287 2 0 2 16 [(31,7),(73,9),(127,7),(191,8),(1663,5)]) else 
  if tag=2849 then (quote s 574801 2 0 4 41 [(31,9),(73,17),(127,9),(191,20),(1663,14),(524287,31)]) else 
  if tag=1544 then (quote s 786431 2 0 4 19 [(127,12),(1663,18),(131071,12),(223087,19),(524287,47)]) else 
  if tag=3467 then (quote s 582167 4 0 16 470 [(31,102),(191,86),(131071,89),(242797,43),(524287,353)]) else 
  if tag=2842 then (quote s 0 4 0 2 40 [(191,10),(1663,15),(131071,8),(524287,30),(574801,27)]) else none
private def state136 : State := follow initial [191,1663,8191,16381,149503,253951,388111]
private def pick136 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2413 then (quote s 0 2 0 2 5 [(1663,17),(388111,19),(1048573,5)]) else none
private def state137 : State := follow initial [191,1663,8191,16381,149503]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2490 then (quote s 393143 4 524286 4 53 [(31,11),(127,11),(191,16),(1663,20)]) else 
  if tag=185 then (quote s 0 4 0 2 51 [(127,8),(191,10),(1663,22),(253951,6),(524287,38)]) else 
  if tag=2777 then (quote s 786431 2 0 2 5 [(127,6),(191,8),(1663,14),(524287,26)]) else none
private def state138 : State := follow initial [191,1663,8191,16381,242797,253951]
private def state139 : State := follow initial [191,1663,8191,16381]
private def pick139 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=2591 then (quote s 388111 2 524286 2 12 [(31,5),(73,5),(127,5),(16381,7)]) else 
  if tag=11486 then (quote s 393143 12 524286 2 62 [(31,15),(127,7),(191,13),(242797,97)]) else 
  if tag=26882 then (quote s 507901 2 524286 2 11 [(73,5),(191,5)]) else 
  if tag=4807 then (quote s 0 4 524286 2 26 [(1663,5),(16381,12),(388111,19)]) else 
  if tag=7876 then (quote s 8126401 2 0 2 0 [(31,12),(73,9),(127,10),(191,8),(16381,13),(131071,6)]) else 
  if tag=9092 then (quote s 0 4 524286 256 3194 [(73,1256),(127,631),(191,1560),(1663,1161)]) else 
  if tag=24649 then (quote s 0 2 0 16 93 [(31,55),(191,93),(1663,131),(74167,71)]) else 
  if tag=31100 then (quote s 33548287 4 0 2 0 [(31,6),(73,40),(127,13),(191,15),(16381,11),(79823,5),(4194271,46)]) else 
  if tag=20245 then (quote s 0 2 0 16 177 [(127,37),(1663,46),(223087,52),(524287,133)]) else none
private def state140 : State := follow initial [191,1663,8191,18541,63487,131071,262111]
private def state141 : State := follow initial [191,1663,8191,18541,63487,131071,524287,786431]
private def state142 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1048573,2096893,54493183]
private def pick142 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14051 then (quote s 679935551 2 2147483646 2 5 [(191,5),(18541,12),(1048573,14),(2096893,5)]) else 
  if tag=8085 then (quote s 2147483647 2 0 4 0 [(191,18),(18541,46),(1048573,17),(2096893,9),(326959097,21)]) else 
  if tag=12094 then (quote s 2147477503 2 2147483646 4 14 [(191,13),(1048573,13),(2096893,11),(607551487,11)]) else 
  if tag=10033 then (quote s 2147483647 2 0 4 0 [(191,11),(18541,55),(2096893,11),(326959097,26)]) else 
  if tag=700 then (quote s 0 12 0 2 0 [(191,85),(18541,184),(63487,5),(131071,7),(1048573,55),(2096893,35),(326959097,85)]) else 
  if tag=9328 then (quote s 0 2 0 2 0 [(191,10),(18541,25),(1048573,9),(2096893,5)]) else 
  if tag=7960 then (quote s 0 12 0 2 0 [(191,45),(18541,235),(63487,6),(131071,9),(2096893,45),(326959097,109)]) else none
private def state143 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1048573,2096893,67108351,151887871]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1670 then (quote s 20816396287 4 0 2 40 [(191,32),(1663,15),(63487,6),(1048573,22),(2096893,31),(151887871,7)]) else none
private def state144 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1048573,2096893,67108351]
private def pick144 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=758 then (quote s 607551487 4 2147483646 16 294 [(191,58),(1663,136),(18541,146),(1048573,131),(2096893,44),(67108351,169)]) else 
  if tag=2145 then (quote s 2147477503 4 2147483646 16 0 [(191,97),(1663,73),(18541,237),(1048573,84),(2096893,45),(195032063,47)]) else 
  if tag=465 then (quote s 679935551 2 2147483646 2 9 [(1663,9),(18541,14),(1048573,11)]) else 
  if tag=3950 then (quote s 2147477503 4 2147483646 2 0 [(191,12),(18541,29),(1048573,11),(2096893,6)]) else 
  if tag=1213 then (quote s 0 12 2147483646 2 0 [(18541,79),(1048573,90)]) else 
  if tag=179 then (quote s 0 2 2147483646 4 0 [(18541,21),(1048573,24),(653918207,20)]) else 
  if tag=2410 then (quote s 0 2 0 2 0 [(191,11),(18541,26),(1048573,10),(2096893,5)]) else none
private def state145 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1048573,2096893,81314047,151887871]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=628 then (quote s 402650111 2 2147483646 4 9 [(1048573,27),(2096893,9),(81314047,22)]) else 
  if tag=1598 then (quote s 0 12 0 2 0 [(131071,54),(303775741,95),(2602049503,177),(3220827647,72)]) else none
private def state146 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1048573]
private def pick146 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3765 then (quote s 54493183 4 0 2 16 [(191,23),(1663,28),(63487,9),(131071,60),(1048447,5),(2373247,5)]) else 
  if tag=2041 then (quote s 0 2 0 4 0 [(18541,57),(6291437,22),(67108351,17)]) else 
  if tag=311 then (quote s 607551487 2 2147483646 2 5 [(18541,11),(1048573,13),(2096893,5)]) else none
private def state147 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1270531,2096893]
private def state148 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1270531,2373247]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1010 then (quote s 195032063 2 0 2 9 [(524287,5),(1048447,9),(1270531,11),(4746493,12),(67108351,14)]) else none
private def state149 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1270531,2541061,4194271,33554167]
private def pick149 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3360 then (quote s 805304831 4 2147483646 4 16 [(18541,42),(524287,16),(1048447,12),(33554167,93)]) else none
private def state150 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,1270531]
private def pick150 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=557 then (quote s 6290681 4 0 2 18 [(18541,46),(63487,18),(131071,7),(524287,26),(1270531,11)]) else 
  if tag=3097 then (quote s 16777183 2 0 2 0 [(1270531,11),(4194271,14),(7119743,16)]) else 
  if tag=2172 then (quote s 12189503 4 0 2 6 [(524287,54),(1270531,24),(4194271,27)]) else 
  if tag=3439 then (quote s 0 4 0 2 0 [(1270531,28),(4194271,34),(7119743,40)]) else none
private def state151 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,2096893,2373247,4194271,4746493]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2047 then (quote s 291024407 2 2147483646 2 14 [(1663,14),(4746493,15),(33554167,9)]) else none
private def state152 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447,2096893,2373247]
private def state153 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048447]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1959 then (quote s 3405823 4 0 2 23 [(191,10),(1663,5),(18541,24),(63487,10),(131071,53),(524287,14),(1048447,13)]) else 
  if tag=820 then (quote s 4194271 2 0 2 11 [(191,7),(18541,18),(63487,6),(524287,10),(2096893,7)]) else 
  if tag=3864 then (quote s 4194271 2 0 2 14 [(191,7),(18541,15),(63487,6),(524287,9),(1048447,9)]) else 
  if tag=2263 then (quote s 9388031 4 0 2 27 [(18541,50),(63487,12),(131071,7),(524287,28),(2096893,19)]) else 
  if tag=3436 then (quote s 9388031 4 0 2 25 [(1663,8),(18541,46),(63487,12),(524287,26),(2096893,18),(4194271,13)]) else 
  if tag=3972 then (quote s 6290681 2 0 2 11 [(191,8),(18541,19),(63487,8),(524287,11),(4194271,6)]) else 
  if tag=3772 then (quote s 0 4 0 2 0 [(524287,57),(4194271,29),(7119743,34)]) else none
private def state154 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048573,1270531,2373247]
private def pick154 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2233 then (quote s 455663423 12 2147483646 4 101 [(8191,36),(1048573,103),(1270531,338),(4194271,64)]) else none
private def state155 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048573,1270531,2541061]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3619 then (quote s 1073733343 2 2147483646 16 61 [(8191,61),(18541,81),(1048573,92)]) else 
  if tag=1875 then (quote s 1610416127 4 2147483646 2 5 [(18541,24),(1048573,28)]) else 
  if tag=1528 then (quote s 0 4 2147483646 256 0 [(18541,3109),(1048573,3518),(1610416127,1173)]) else none
private def state156 : State := follow initial [191,1663,8191,18541,63487,131071,524287,1048573]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9040 then (quote s 3405823 4 0 2 23 [(191,10),(1663,5),(18541,24),(63487,10),(131071,53),(1048573,13)]) else 
  if tag=6211 then (quote s 0 2 0 2 0 [(1270531,11),(4194271,14),(7119743,16)]) else none
private def state157 : State := follow initial [191,1663,8191,18541,63487,131071]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2503 then (quote s 1048447 2 0 2 0 [(191,11),(1663,17),(18541,15),(131071,8)]) else 
  if tag=887 then (quote s 2373247 4 0 2 22 [(191,7),(1663,40),(18541,14),(63487,6),(131071,32),(524287,22)]) else 
  if tag=2582 then (quote s 1048447 12 0 4 0 [(191,145),(1663,303),(18541,240),(131071,136)]) else 
  if tag=3147 then (quote s 1905797 12 0 2 27 [(191,11),(1663,76),(18541,109),(63487,11),(131071,62),(1048447,123)]) else 
  if tag=419 then (quote s 2096893 12 0 2 0 [(1663,122),(18541,175),(131071,99)]) else 
  if tag=3352 then (quote s 3145721 12 0 2 33 [(191,19),(1663,142),(8191,9),(63487,18),(131071,116),(524287,29),(2373247,102)]) else 
  if tag=3496 then (quote s 2096893 12 0 4 56 [(18541,252),(63487,25),(131071,143),(1048447,40),(1270531,235)]) else 
  if tag=2766 then (quote s 3145721 4 0 2 10 [(18541,25),(63487,10),(131071,56),(524287,14)]) else none
private def state158 : State := follow initial [191,1663,8191,18541,79823,131071,253951,524287,1048447,2096893]
private def state159 : State := follow initial [191,1663,8191,18541,79823,131071,253951,524287]
private def pick159 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2130 then (quote s 4194271 4 0 2 0 [(18541,41),(131071,6),(253951,48),(524287,24)]) else 
  if tag=2037 then (quote s 8126431 12 0 2 0 [(18541,182),(79823,6),(253951,53),(524287,103),(4194271,52)]) else 
  if tag=3498 then (quote s 0 4 0 2 0 [(253951,35),(524287,17),(2373247,59),(4194271,9)]) else none
private def state160 : State := follow initial [191,1663,8191,18541,79823]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3720 then (quote s 0 12 0 2 0 [(31,10),(8191,147),(18541,65),(131071,37),(524287,147)]) else 
  if tag=6657 then (quote s 1048573 4 0 256 0 [(31,1249),(18541,8551),(131071,4838),(524287,1210)]) else 
  if tag=7925 then (quote s 0 12 0 2 0 [(18541,123),(131071,70),(253951,36),(1048447,139)]) else none
private def state161 : State := follow initial [191,1663,8191,18541,95231,131071,262111,524221,524287]
private def state162 : State := follow initial [191,1663,8191,18541]
private def pick162 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=677 then (quote s 253951 2 524286 2 7 [(31,5),(1663,5),(8191,18)]) else 
  if tag=15571 then (quote s 262111 2 524286 4 23 [(31,13),(1663,13),(8191,14)]) else 
  if tag=5583 then (quote s 0 4 0 2 37 [(191,10),(1663,14),(8191,28),(18541,13),(524287,28)]) else 
  if tag=12288 then (quote s 507901 4 524286 2 23 [(191,7),(1663,8),(8191,18),(18541,8),(131071,5)]) else 
  if tag=14900 then (quote s 0 4 0 2 0 [(191,12),(1663,19),(8191,36),(18541,16),(131071,9),(524287,36)]) else 
  if tag=1840 then (quote s 786431 2 0 2 0 [(191,8),(1663,11),(18541,10),(524287,23)]) else 
  if tag=9747 then (quote s 0 4 524286 2 19 [(191,6),(1663,6),(18541,7),(262111,28)]) else 
  if tag=978 then (quote s 524287 4 0 2 0 [(191,19),(1663,34),(18541,29),(131071,16)]) else 
  if tag=10547 then (quote s 1048573 4 0 2 0 [(191,21),(1663,39),(18541,32),(131071,18),(524287,5)]) else 
  if tag=4217 then (quote s 1048573 2 0 2 6 [(191,11),(1663,17),(18541,15),(524287,6)]) else 
  if tag=9309 then (quote s 0 4 0 2 0 [(191,18),(1663,33),(18541,27),(196583,21)]) else 
  if tag=1024 then (quote s 0 12 0 2 0 [(191,46),(1663,93),(18541,74),(524287,167)]) else 
  if tag=11047 then (quote s 0 2 0 2 17 [(191,6),(1663,6),(8191,13),(18541,6),(524287,13)]) else 
  if tag=11282 then (quote s 1270531 2 0 2 0 [(1663,15),(18541,21),(131071,12)]) else 
  if tag=1895 then (quote s 0 4 0 2 49 [(191,12),(1663,19),(18541,16),(131071,10),(524287,37)]) else 
  if tag=6981 then (quote s 0 4 0 2 48 [(191,12),(1663,19),(18541,16),(131071,9),(253951,6),(524287,36)]) else 
  if tag=13315 then (quote s 1048573 4 0 2 0 [(191,26),(1663,50),(18541,40),(524287,6)]) else 
  if tag=10725 then (quote s 0 4 0 2 10 [(191,24),(1663,45),(18541,37),(1048573,7)]) else 
  if tag=5812 then (quote s 786431 2 0 4 0 [(191,17),(1663,23),(18541,21),(131071,12),(524287,47)]) else 
  if tag=12066 then (quote s 0 12 0 2 0 [(191,48),(1663,97),(18541,77),(131071,44),(524287,175)]) else none
private def state163 : State := follow initial [191,1663,8191,36671,63487]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=484 then (quote s 149503 2 524286 2 0 [(73,10),(1663,10),(8191,18)]) else 
  if tag=705 then (quote s 149503 2 524286 2 0 [(73,9),(1663,9),(8191,16)]) else 
  if tag=2239 then (quote s 0 2 0 2 0 [(1663,5),(8191,16),(146683,14),(524287,16)]) else 
  if tag=4003 then (quote s 0 12 0 2 0 [(1663,52),(131071,42),(146683,149),(524287,167)]) else none
private def state164 : State := follow initial [191,1663,8191]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1260 then (quote s 95231 2 131070 2 5 [(31,7),(73,12),(127,5),(8191,7)]) else 
  if tag=3784 then (quote s 0 4 131070 16 0 [(31,117),(73,199),(127,39),(191,70),(8191,114)]) else 
  if tag=3162 then (quote s 131071 4 524286 2 0 [(31,22),(8191,21),(36671,38)]) else 
  if tag=276 then (quote s 0 2 524286 2 0 [(31,15),(127,5),(191,5),(8191,15)]) else 
  if tag=1315 then (quote s 146683 4 524286 2 0 [(31,25),(73,42),(1663,13),(8191,24)]) else 
  if tag=1951 then (quote s 0 2 524286 2 0 [(31,11),(73,19),(191,6),(1663,6),(8191,11)]) else 
  if tag=2660 then (quote s 0 2 524286 2 8 [(73,19),(127,8),(191,6),(1663,6),(8191,11)]) else 
  if tag=1601 then (quote s 146683 2 524286 2 0 [(31,16),(8191,15)]) else 
  if tag=771 then (quote s 0 12 524286 2 0 [(73,154),(191,35),(1663,47),(8191,88),(48767,8),(131071,6)]) else 
  if tag=1427 then (quote s 149503 2 524286 2 0 [(31,15),(73,8),(1663,8),(8191,14)]) else 
  if tag=3608 then (quote s 0 12 524286 2 0 [(31,115),(1663,9),(8191,111),(131071,7),(146683,25)]) else 
  if tag=1342 then (quote s 0 2 524286 2 0 [(31,18),(8191,17)]) else none
private def state165 : State := follow initial [191,1663,9343]
private def pick165 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2266 then (quote s 776221 12 0 2 0 [(1663,81),(11903,90),(131071,65),(388111,88)]) else 
  if tag=893 then (quote s 1270531 4 0 2 0 [(127,18),(1663,38),(11903,31),(131071,22),(524287,6)]) else 
  if tag=3707 then (quote s 1689607 4 0 4 0 [(127,20),(1663,78),(11903,87),(131071,63)]) else none
private def state166 : State := follow initial [191,1663]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1930 then (quote s 223087 2 524286 4 0 [(31,35),(73,18),(127,12),(191,12),(1663,18)]) else 
  if tag=662 then (quote s 0 2 524286 256 0 [(31,2728),(127,893),(191,893)]) else none
private def state167 : State := follow initial [191,3301,3967,6143,24571,26407]
private def state168 : State := follow initial [191,3301,3967,7933]
private def pick168 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1562 then (quote s 190391 2 524286 2 9 [(7933,7)]) else none
private def state169 : State := follow initial [191,3301,3967,8191,9343,126943,131071,524287]
private def pick169 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=253 then (quote s 3587711 2 0 16 91 [(191,46),(126943,54),(131071,206),(1048447,47),(1048573,62)]) else none
private def state170 : State := follow initial [191,3301,3967,8191,9343]
private def pick170 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10506 then (quote s 131071 12 524286 16 405 [(3301,62),(3967,146),(8191,1127),(9343,165)]) else 
  if tag=7322 then (quote s 0 2 0 2 17 [(3301,5),(8191,13),(9343,8),(524287,13)]) else 
  if tag=5829 then (quote s 0 4 0 2 39 [(3301,7),(3967,14),(8191,28),(9343,16),(131071,7),(524287,28)]) else 
  if tag=12941 then (quote s 896927 2 0 2 5 [(3967,15),(9343,5),(131071,7),(524287,28)]) else 
  if tag=14375 then (quote s 0 12 0 2 0 [(191,9),(3967,97),(131071,47),(524287,186),(896927,55)]) else none
private def state171 : State := follow initial [191,3301,3967,8191,16381,26407,52813,126943,524287]
private def pick171 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3803 then (quote s 33548287 2 0 2 8 [(73,19),(191,9),(52813,10),(126943,8)]) else none
private def state172 : State := follow initial [191,3301,3967,8191,16381,26407,52813,131071,524287,3145721]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=225 then (quote s 40349131 4 0 4 0 [(191,16),(52813,47),(131071,75),(3145721,25),(37067647,68)]) else none
private def state173 : State := follow initial [191,3301,3967,8191,16381,26407,52813,131071,524287,4194271,9388031,16777183]
private def state174 : State := follow initial [191,3301,3967,8191,16381,26407,52813,131071,524287,4194271,12123151,16777183]
private def pick174 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=27633 then (quote s 493484671 2 2147483646 256 660 [(52813,1502),(33554167,2567)]) else none
private def state175 : State := follow initial [191,3301,3967,8191,16381,26407,52813,131071,524287,4194271,16777183]
private def pick175 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=22123 then (quote s 33554167 4 0 16 108 [(73,449),(191,211),(3967,45),(16381,68),(52813,215),(16777183,86)]) else 
  if tag=5791 then (quote s 38273023 4 0 2 0 [(73,24),(191,33),(16381,9),(52813,34),(24373247,28)]) else 
  if tag=245 then (quote s 38273023 2 0 256 929 [(73,1569),(191,2089),(3967,589),(52813,2163),(16777183,853)]) else 
  if tag=4457 then (quote s 38273023 4 0 2 18 [(73,25),(191,33),(3967,7),(16381,11),(52813,34),(16777183,12),(33554167,7)]) else 
  if tag=13823 then (quote s 40349131 2 0 16 62 [(191,39),(52813,116),(16777183,62),(37067647,169)]) else 
  if tag=17678 then (quote s 40349131 4 0 4 42 [(191,27),(16381,15),(52813,58),(16777183,28),(33554167,16),(37067647,85)]) else none
private def state176 : State := follow initial [191,3301,3967,8191,16381,26407,52813,131071,524287,4194271]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2352 then (quote s 33548287 4 0 2 8 [(73,41),(191,20),(3967,6),(16381,8),(52813,19),(4194271,46)]) else 
  if tag=749 then (quote s 33554167 2 0 2 5 [(73,24),(191,11),(3967,5),(52813,12)]) else 
  if tag=240 then (quote s 33554167 12 0 2 0 [(73,164),(191,80),(52813,77),(24373247,65)]) else 
  if tag=3275 then (quote s 0 4 0 2 10 [(73,57),(191,27),(3967,9),(52813,27),(33554167,6)]) else none
private def state177 : State := follow initial [191,3301,3967,8191,16381,26407,52813]
private def pick177 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=223 then (quote s 12123151 4 0 65536 670416 [(73,612617),(191,284798),(3967,480993),(16381,698894),(52813,485722),(131071,349386),(524287,1397535)]) else 
  if tag=2343 then (quote s 0 4 0 2 0 [(73,23),(16381,26),(52813,8),(131071,13),(524287,51)]) else 
  if tag=367 then (quote s 16248823 2 0 2 0 [(73,11),(191,6),(16381,13),(52813,6),(4194271,13)]) else 
  if tag=1226 then (quote s 0 2 0 4 0 [(73,26),(191,13),(16381,30),(52813,13),(4194271,30)]) else none
private def state178 : State := follow initial [191,3301,3967,8191,16381,26407]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3191 then (quote s 0 2 0 2 18 [(73,8),(191,8),(26407,5),(524287,14)]) else none
private def state179 : State := follow initial [191,3301,3967,8191,16381]
private def state180 : State := follow initial [191,3301,3967,8191,23801,26407,52813,95203,131071,149503,524287,761623]
private def pick180 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3611 then (quote s 161396527 2 2147483646 4 0 [(191,22),(8191,9),(52813,35),(131071,9),(1048573,17)]) else none
private def state181 : State := follow initial [191,3301,3967,8191,23801,26407,52813,95203,131071]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1166 then (quote s 761623 2 0 2 0 [(73,9),(191,9),(8191,16),(524287,16)]) else 
  if tag=2394 then (quote s 0 4 0 2 0 [(73,22),(191,22),(8191,36),(131071,9),(524287,36)]) else none
private def state182 : State := follow initial [191,3301,3967,8191,23801,26407]
private def pick182 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3575 then (quote s 223087 4 524286 2 0 [(73,7),(191,7),(8191,46)]) else 
  if tag=1967 then (quote s 0 4 524286 2 0 [(8191,43),(95203,15)]) else none
private def state183 : State := follow initial [191,3301,3967,8191,26407,36671]
private def state184 : State := follow initial [191,3301,3967]
private def pick184 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15659 then (quote s 52813 2 131070 2 0 [(73,10),(3967,12),(8191,6)]) else 
  if tag=3982 then (quote s 126943 2 131070 4 0 [(73,25),(191,9),(8191,14)]) else 
  if tag=2128 then (quote s 0 4 131070 4 11 [(73,55),(191,19),(8191,31)]) else none
private def state185 : State := follow initial [191,3301,4583,8191,9343,26407,131071,253951,507901,524287]
private def state186 : State := follow initial [191,3301,4583,8191,9343,26407,131071,253951]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2239 then (quote s 0 4 0 2 0 [(4583,22),(26407,30),(253951,50),(4194271,13)]) else none
private def state187 : State := follow initial [191,3301,4583,8191,9343,26407]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=484 then (quote s 4194271 4 0 2 0 [(31,29),(4583,26),(26407,36),(131071,32)]) else none
private def state188 : State := follow initial [191,3301,4583,8191,16381,26407]
private def state189 : State := follow initial [191,3301,6143,8191,9343,16381,26407,131071,524287]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2096 then (quote s 4194271 4 0 2 0 [(31,31),(6143,19),(16381,20),(26407,36),(131071,28)]) else 
  if tag=3549 then (quote s 0 12 0 16 0 [(31,509),(16381,294),(26407,572),(131071,1843),(524287,461)]) else 
  if tag=1036 then (quote s 0 12 0 4 0 [(31,79),(191,15),(6143,175),(9343,15),(16381,192),(26407,325),(4194271,131)]) else none
private def state190 : State := follow initial [191,3301,6143,8191,9343,24571,26407,52813,131071,524287,786271,1048447,2096893,4194271,16777183,33554167]
private def pick190 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=10 then (quote s 645586111 4 2147483646 2 0 [(191,8),(52813,24),(786271,26),(33554167,38)]) else 
  if tag=1532 then (quote s 645586111 2 2147483646 2 0 [(52813,11),(786271,12),(33554167,18)]) else 
  if tag=953 then (quote s 0 2 2147483646 16 0 [(191,73),(52813,109),(786271,73),(33554167,110)]) else none
private def state191 : State := follow initial [191,3301,6143,8191,9343,24571,26407,52813,131071,524287,786271,1048447]
private def pick191 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1570 then (quote s 161396527 2 0 4 0 [(191,11),(9343,45),(52813,11),(48748801,36)]) else none
private def state192 : State := follow initial [191,3301,6143,8191,9343,24571,26407,52813]
private def state193 : State := follow initial [191,3301,6143,8191,9343,24571]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3755 then (quote s 131071 4 524286 2 0 [(31,32),(8191,31),(24571,11)]) else 
  if tag=634 then (quote s 253951 4 524286 2 0 [(8191,47),(24571,16)]) else 
  if tag=2686 then (quote s 262111 4 524286 2 0 [(8191,14),(24571,19),(253951,29)]) else none
private def state194 : State := follow initial [191,3301,6143,8191]
private def state195 : State := follow initial [191,3301]
private def pick195 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1775 then (quote s 13577 2 0 16 51 [(31,43),(73,46),(191,37),(3301,103),(8191,165)]) else 
  if tag=1626 then (quote s 0 2 524286 2 0 [(31,16),(8191,15)]) else none
private def state196 : State := follow initial [191,3967,4583,7591,8191,16381]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3472 then (quote s 0 2 0 4 0 [(127,24),(3967,18),(4583,31),(16381,17),(60727,14)]) else none
private def state197 : State := follow initial [191,3967,4583,7933,8191,16381,63463,131071,524287,16777183,18771967,33548287,67108351]
private def state198 : State := follow initial [191,3967,4583,7933,8191,16381,63463,131071,524287,16777183,18771967]
private def pick198 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2599 then (quote s 536866807 4 2147483646 2 0 [(13,26),(127,13),(16777183,8),(18771967,55),(38273023,13)]) else none
private def state199 : State := follow initial [191,3967,4583,7933,8191,16381,63463,131071,524287]
private def pick199 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2594 then (quote s 33548287 4 0 2 0 [(13,18),(73,52),(127,14),(16381,16),(131071,30)]) else none
private def state200 : State := follow initial [191,3967,4583,7933,8191,16381,73327,131071,524287,1015423,1048573]
private def pick200 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3192 then (quote s 13631383 4 0 4 0 [(13,27),(73,76),(127,33),(16381,87),(131071,55)]) else none
private def state201 : State := follow initial [191,3967,4583,7933,8191,16381]
private def pick201 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3095 then (quote s 8123383 12 0 2 0 [(13,31),(4583,177),(16381,99),(74167,6),(4194271,99)]) else none
private def state202 : State := follow initial [191,3967,4583,7933,8191,18541,63463,131071,262111,293311]
private def pick202 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3032 then (quote s 109051903 12 2147483646 2 0 [(13,14),(18541,160),(293311,162),(524287,14),(67108351,46)]) else none
private def state203 : State := follow initial [191,3967,4583,7933,8191,18541,63463,131071]
private def pick203 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11416 then (quote s 0 2 0 16 0 [(13,34),(8191,153),(18541,67),(131071,38),(524287,152)]) else 
  if tag=15506 then (quote s 1048573 4 0 2 0 [(18541,42),(131071,24),(524287,6),(1048447,48)]) else none
private def state204 : State := follow initial [191,3967,4583,7933,8191,18541]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13075 then (quote s 0 2 0 4 0 [(7933,31),(8191,30),(18541,13),(524287,30)]) else 
  if tag=7143 then (quote s 0 2 0 16 0 [(13,65),(7933,65),(18541,179),(131071,102)]) else 
  if tag=3690 then (quote s 0 12 0 2 0 [(13,17),(18541,211),(131071,119),(1015423,62)]) else none
private def state205 : State := follow initial [191,3967,4583,7933,8191,30367,60733]
private def state206 : State := follow initial [191,3967,4583,8191]
private def state207 : State := follow initial [191,3967,4583]
private def state208 : State := follow initial [191,3967,6143,7591,7933,8191,131071]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1313 then (quote s 25161727 4 0 2 0 [(127,25),(191,15),(6143,28),(7591,9),(131071,42),(1015423,5)]) else none
private def state209 : State := follow initial [191,3967,6143,7591,7933,8191,242911,388111]
private def state210 : State := follow initial [191,3967,6143,7591,7933,8191,262111]
private def state211 : State := follow initial [191,3967,6143,7591,7933,8191]
private def pick211 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2326 then (quote s 524287 12 0 2 0 [(127,20),(6143,81),(7933,125),(8191,121)]) else 
  if tag=450 then (quote s 776221 2 0 4 0 [(6143,19),(7933,30),(8191,29),(388111,10)]) else 
  if tag=22 then (quote s 0 12 0 2 0 [(127,17),(6143,67),(7933,103),(8191,100),(524287,100)]) else 
  if tag=2830 then (quote s 0 4 0 2 0 [(6143,23),(7933,35),(8191,34)]) else none
private def state212 : State := follow initial [191,3967,6143,7591,8191,16381,24571,60727,121453,131071,524287]
private def state213 : State := follow initial [191,3967,6143,7591,8191,16381,24571,60727]
private def pick213 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2189 then (quote s 131071 4 524286 2 0 [(127,19),(191,19),(3967,7),(24571,19)]) else 
  if tag=3285 then (quote s 6241033 2 0 2 0 [(127,9),(16381,8),(60727,9),(126943,17),(131071,5),(524287,16)]) else 
  if tag=3675 then (quote s 0 12 0 2 0 [(3967,92),(16381,6),(131071,45),(388111,61),(524287,178)]) else 
  if tag=503 then (quote s 16248703 4 0 2 0 [(16381,29),(524287,58),(4194271,29)]) else none
private def state214 : State := follow initial [191,3967,6143,7933,8191,9343,39727,131071]
private def state215 : State := follow initial [191,3967,6143,7933,8191,9343,63463,131071,262111,388111,524221,524287,1048573]
private def pick215 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=99 then (quote s 0 4 0 2 0 [(13,58),(9343,21),(388111,32),(1048573,8),(33554167,6)]) else 
  if tag=1912 then (quote s 0 4 2147483646 2 0 [(388111,47),(1048573,18),(33554167,35)]) else none
private def state216 : State := follow initial [191,3967,6143,7933,8191,9343,63463,131071,262111,388111]
private def pick216 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=387 then (quote s 776221 4 0 2 0 [(13,9),(6143,63),(131071,22),(388111,30)]) else 
  if tag=2598 then (quote s 1048573 12 0 2 0 [(13,28),(6143,209),(131071,72),(388111,97),(524287,18)]) else none
private def state217 : State := follow initial [191,3967,6143,7933,8191,9343]
private def pick217 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3891 then (quote s 262111 4 524286 2 0 [(127,20),(191,20),(6143,10),(8191,15)]) else 
  if tag=3486 then (quote s 0 4 524286 2 0 [(127,16),(191,16),(6143,8),(7933,12),(8191,45)]) else 
  if tag=626 then (quote s 388111 4 524286 2 0 [(13,5),(127,5),(191,5),(6143,12),(262111,36)]) else 
  if tag=3834 then (quote s 0 12 0 2 0 [(127,18),(6143,71),(7933,110),(8191,106),(524287,106)]) else 
  if tag=1918 then (quote s 524287 2 0 2 0 [(6143,11),(8191,16),(388111,21)]) else 
  if tag=1258 then (quote s 0 2 0 2 0 [(13,5),(127,5),(191,5),(6143,12),(8191,18),(131071,5),(524287,18)]) else 
  if tag=3558 then (quote s 0 12 0 2 0 [(13,53),(127,43),(191,50),(6143,117),(131071,44),(524287,175)]) else 
  if tag=1947 then (quote s 776221 12 0 16 0 [(13,171),(6143,758),(8191,1117),(131071,262),(388111,354),(524287,1046)]) else 
  if tag=2311 then (quote s 1261363 4 0 2 0 [(13,18),(127,15),(191,18),(6143,58),(131071,22),(524287,6)]) else 
  if tag=2967 then (quote s 1048447 2 0 16 0 [(13,33),(6143,143),(131071,54),(524287,214)]) else 
  if tag=2982 then (quote s 0 2 0 2 0 [(6143,11),(388111,21),(524287,16)]) else 
  if tag=854 then (quote s 1048573 2 0 2 0 [(13,5),(6143,22),(131071,9),(1048447,17)]) else 
  if tag=2523 then (quote s 0 4 0 2 0 [(13,9),(6143,58),(131071,21),(1048447,41)]) else none
private def state218 : State := follow initial [191,3967,6143,7933,8191,9931,63463,74167,131071,524287,1048447]
private def state219 : State := follow initial [191,3967,6143,7933,8191,9931,63463,74167]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=810 then (quote s 0 2 0 2 0 [(6143,9),(8191,13),(9931,11),(524287,13)]) else none
private def state220 : State := follow initial [191,3967,6143,7933,8191,9931]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1518 then (quote s 0 4 0 2 0 [(127,7),(6143,23),(8191,34),(9931,28),(131071,9),(524287,34)]) else 
  if tag=1305 then (quote s 1271167 4 0 2 0 [(127,17),(6143,59),(9931,20),(131071,22),(524287,6)]) else 
  if tag=2607 then (quote s 0 4 0 2 0 [(127,13),(6143,46),(9931,57),(131071,18)]) else 
  if tag=3726 then (quote s 1572607 2 0 2 0 [(127,12),(6143,11),(9931,14),(131071,15)]) else none
private def state221 : State := follow initial [191,3967,6143,7933,8191,16381,18541,63463,131071,524287,1048573,1572607,33548287]
private def pick221 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1406 then (quote s 436206367 4 2147483646 2 0 [(13,15),(191,11),(131071,10),(1048573,31),(1572607,11)]) else none
private def state222 : State := follow initial [191,3967,6143,7933,8191,16381,18541,63463,131071,524287,1048573,2373247,4746493]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2958 then (quote s 607551103 2 2147483646 2 0 [(13,5),(191,5),(131071,5),(1048573,14),(4746493,5)]) else 
  if tag=811 then (quote s 607551103 2 2147483646 2 0 [(13,5),(191,5),(131071,5),(1048573,14),(4746493,5)]) else none
private def state223 : State := follow initial [191,3967,6143,7933,8191,16381,18541,63463,131071,524287,1048573]
private def pick223 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1950 then (quote s 4194271 2 0 4 0 [(13,18),(6143,19),(16381,15),(18541,50),(131071,18)]) else 
  if tag=3433 then (quote s 13631383 4 0 2 0 [(13,16),(191,9),(6143,50),(16381,38),(131071,19)]) else 
  if tag=3479 then (quote s 9492991 2 0 2 0 [(6143,15),(16381,11),(4194271,11)]) else 
  if tag=1571 then (quote s 0 2 0 4 0 [(13,11),(191,10),(6143,39),(16381,29),(4194271,29)]) else 
  if tag=3990 then (quote s 607551487 4 2147483646 2 0 [(191,10),(18541,26),(1048573,30),(1572607,5)]) else 
  if tag=2878 then (quote s 0 12 2147483646 2 0 [(1048573,70),(33554167,140),(303775741,62)]) else 
  if tag=527 then (quote s 0 2 2147483646 2 0 [(191,5),(1048573,14),(303775741,13)]) else none
private def state224 : State := follow initial [191,3967,6143,7933,8191,16381,18541,63463,131071,524287,1572607]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2075 then (quote s 4746493 4 0 2 0 [(13,9),(16381,29),(524287,57),(4194271,29)]) else none
private def state225 : State := follow initial [191,3967,6143,7933,8191,16381,18541]
private def pick225 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1291 then (quote s 524287 12 0 256 0 [(13,6464),(191,5830),(6143,19876),(16381,932),(18541,13171),(131071,7453)]) else 
  if tag=886 then (quote s 0 12 0 2 0 [(6143,94),(16381,71),(524287,141),(4194271,71)]) else none
private def state226 : State := follow initial [191,3967,6143,7933,8191,16381,24571,63463,74167,131071,524287,786271,16777183]
private def state227 : State := follow initial [191,3967,6143,7933,8191,16381,24571,63463]
private def pick227 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3946 then (quote s 388111 2 524286 4 0 [(73,11),(191,11),(24571,25)]) else 
  if tag=543 then (quote s 0 4 524286 2 0 [(13,5),(127,21),(191,21),(24571,21)]) else 
  if tag=1105 then (quote s 0 12 0 2 0 [(13,47),(191,43),(16381,150),(74167,47),(1048573,6),(4194271,150)]) else 
  if tag=1710 then (quote s 607576063 2 2147483646 2 0 [(191,10),(74167,10),(786271,11),(13631383,10)]) else none
private def state228 : State := follow initial [191,3967,6143,7933,8191,16381,24571]
private def pick228 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1836 then (quote s 149503 4 524286 2 0 [(73,8),(7933,17),(24571,22)]) else none
private def state229 : State := follow initial [191,3967,6143,7933,8191]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=432 then (quote s 131071 4 524286 2 0 [(7933,10),(8191,39),(18541,5),(24571,13)]) else 
  if tag=1410 then (quote s 0 4 524286 2 0 [(8191,47),(18541,6),(24571,16)]) else 
  if tag=967 then (quote s 0 2 524286 4 0 [(127,14),(191,14),(8191,39),(24571,13)]) else 
  if tag=1200 then (quote s 0 2 0 2 0 [(7933,12),(8191,11),(18541,5),(24571,15),(524287,11)]) else 
  if tag=2522 then (quote s 0 4 0 4 0 [(7933,65),(18541,28),(24571,84),(131071,16),(524287,63)]) else 
  if tag=239 then (quote s 0 12 0 2 0 [(6143,209),(16381,10),(131071,79),(388111,106)]) else 
  if tag=3130 then (quote s 0 12 0 2 0 [(7933,153),(18541,66),(131071,37),(524287,148)]) else none
private def state230 : State := follow initial [191,3967,6143,7933]
private def state231 : State := follow initial [191,3967,6143,8191,9343,9931,19861,131071,524287,4194271,16777183]
private def pick231 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2164 then (quote s 0 4 2147483646 2 0 [(127,33),(19861,21),(100646911,6),(519962623,17)]) else none
private def state232 : State := follow initial [191,3967,6143,8191,9343,9931,19861,131071,524287]
private def state233 : State := follow initial [191,3967,6143,8191,9343,9931,19861,131071,1048447]
private def pick233 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=96 then (quote s 0 4 0 2 0 [(127,5),(6143,21),(19861,50),(2031103,32),(4194271,16)]) else 
  if tag=2040 then (quote s 0 4 0 2 0 [(127,16),(3967,15),(6143,20),(19861,49),(4194271,15)]) else none
private def state234 : State := follow initial [191,3967,6143,8191,9343,9931,19861]
private def pick234 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4089 then (quote s 0 4 0 2 0 [(127,6),(3967,18),(6143,23),(8191,35),(524287,35)]) else none
private def state235 : State := follow initial [191,3967,6143,8191,9343,9931,24571,126943,131071,524287,786271,1271167,16777183]
private def pick235 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3206 then (quote s 20824257793 4 0 2 0 [(127,16),(8191,19),(131071,67),(786271,45)]) else none
private def state236 : State := follow initial [191,3967,6143,8191,9343,9931,24571,126943,131071,524287,786271]
private def pick236 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2604 then (quote s 0 4 0 2 0 [(126943,48),(524287,46),(4194271,23),(5084671,19)]) else none
private def state237 : State := follow initial [191,3967,6143,8191,9343,9931,24571,126943,131071,524287,1048447,1048573,5084671,67108351,536866807]
private def state238 : State := follow initial [191,3967,6143,8191,9343,9931,24571,126943,131071,524287,1048447,2096893,4194271]
private def pick238 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2059 then (quote s 16248703 12 0 2 0 [(9343,13),(126943,15),(524287,224),(4194271,112),(5084671,93)]) else none
private def state239 : State := follow initial [191,3967,6143,8191,9343,9931,24571,126943,131071,524287]
private def pick239 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=816 then (quote s 1271167 2 0 16 0 [(127,85),(9931,155),(24571,49),(126943,38),(131071,144),(524287,36)]) else 
  if tag=1613 then (quote s 4194271 4 0 2 0 [(127,22),(9931,54),(24571,22),(126943,17),(131071,5),(524287,17)]) else 
  if tag=1170 then (quote s 0 12 2147483646 2 0 [(9343,52),(9931,49),(126943,62),(131071,237),(1048573,8)]) else 
  if tag=3660 then (quote s 6241033 2 0 2 0 [(127,5),(126943,20),(131071,6),(524287,20),(5084671,8)]) else 
  if tag=2979 then (quote s 2147483647 2 0 2 0 [(127,13),(126943,13),(1048447,6),(5084671,20)]) else 
  if tag=3908 then (quote s 2147483647 4 0 2 0 [(127,29),(9343,7),(126943,29),(1048447,15),(5084671,47)]) else 
  if tag=2988 then (quote s 0 4 0 2 0 [(127,32),(9343,7),(126943,32),(1048447,16),(5084671,51)]) else 
  if tag=3994 then (quote s 0 12 0 2 0 [(127,114),(9343,25),(126943,117),(1048447,57),(5084671,186)]) else none
private def state240 : State := follow initial [191,3967,6143,8191,9343,9931,24571,126943]
private def pick240 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3800 then (quote s 0 4 0 2 0 [(127,5),(8191,29),(9931,24),(24571,38),(524287,29)]) else 
  if tag=1137 then (quote s 1271167 4 0 2 0 [(127,14),(9931,25),(24571,8),(126943,6),(131071,23),(1048447,45)]) else 
  if tag=1206 then (quote s 0 4 0 2 0 [(127,33),(9343,8),(126943,34),(5084671,54)]) else none
private def state241 : State := follow initial [191,3967,6143,8191,9343]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3288 then (quote s 0 12 0 2 0 [(127,14),(3967,48),(8191,92),(9931,76),(24571,123),(131071,23),(524287,92)]) else 
  if tag=2981 then (quote s 786271 4 0 2 0 [(127,8),(3967,26),(9931,41),(24571,5),(131071,13),(524287,50)]) else 
  if tag=3587 then (quote s 1048573 4 0 2 0 [(127,11),(3967,37),(9931,59),(24571,6),(131071,18),(524287,5)]) else 
  if tag=1029 then (quote s 1048573 2 0 4 0 [(127,11),(3967,33),(9931,52),(131071,16)]) else 
  if tag=2846 then (quote s 1271167 4 0 2 0 [(127,13),(3967,53),(9931,30),(131071,26),(524287,7)]) else 
  if tag=1745 then (quote s 1271167 2 0 2 0 [(127,7),(3967,24),(9931,13),(131071,12)]) else 
  if tag=1329 then (quote s 0 4 0 2 0 [(127,11),(3967,40),(9931,64),(131071,20)]) else none
private def state242 : State := follow initial [191,3967,6143,8191,9931,16381,18541,24571,126943,524287]
private def state243 : State := follow initial [191,3967,6143,8191,9931,16381,18541,24571,131071,524287,786271,2031103,5084671]
private def state244 : State := follow initial [191,3967,6143,8191,9931,16381,18541,24571,131071,524287,786271]
private def pick244 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=2082 then (quote s 5084671 4 0 2 0 [(16381,16),(18541,57),(524287,32),(4194271,16)]) else 
  if tag=9010 then (quote s 16777183 12 0 2 0 [(3967,11),(16381,163),(131071,82),(5084671,134)]) else 
  if tag=7027 then (quote s 9492991 4 0 16 0 [(16381,202),(18541,45),(524287,403),(4194271,202),(5084671,166)]) else 
  if tag=23681 then (quote s 16777183 4 0 2 0 [(16381,37),(4194271,37),(5084671,30)]) else 
  if tag=14916 then (quote s 325419007 12 2147483646 2 0 [(9931,9),(524287,6),(786271,88),(33554167,131),(303775741,58)]) else none
private def state245 : State := follow initial [191,3967,6143,8191,9931,16381,18541,24571,131071,524287,1048573,2031103,4194271]
private def pick245 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3436 then (quote s 151887871 12 2147483646 2 0 [(18541,154),(24571,34),(1048573,44),(33554167,87),(81354733,9)]) else none
private def state246 : State := follow initial [191,3967,6143,8191,9931,16381,18541,24571,131071,524287,1048573]
private def pick246 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=130 then (quote s 0 12 0 2 0 [(16381,86),(131071,43),(2031103,178),(5084671,71)]) else 
  if tag=2478 then (quote s 607551487 4 2147483646 2 0 [(18541,25),(24571,15),(1048573,17),(33554167,34),(519962623,9)]) else none
private def state247 : State := follow initial [191,3967,6143,8191,9931,16381,18541,24571,131071]
private def pick247 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2691 then (quote s 1271167 2 0 2 0 [(3967,16),(9931,7),(18541,14),(131071,8)]) else 
  if tag=3310 then (quote s 2031103 12 0 2 0 [(9931,83),(16381,13),(18541,178),(131071,101),(524287,26)]) else 
  if tag=3469 then (quote s 2031103 2 0 2 0 [(9931,10),(18541,21),(131071,12)]) else 
  if tag=1457 then (quote s 0 4 0 2 0 [(9931,23),(18541,50),(131071,28),(2031103,8)]) else 
  if tag=2054 then (quote s 9492991 2 0 2 0 [(16381,9),(524287,17),(2031103,17),(4194271,9)]) else 
  if tag=1744 then (quote s 0 4 0 4 0 [(16381,41),(524287,81),(2031103,84),(4194271,41)]) else 
  if tag=1663 then (quote s 0 4 0 2 0 [(16381,18),(524287,36),(2031103,37),(4194271,18),(5084671,15)]) else none
private def state248 : State := follow initial [191,3967,6143,8191,9931,16381,19861,24571]
private def pick248 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3207 then (quote s 6241033 2 0 2 0 [(127,8),(3967,8),(16381,8),(19861,24),(4194271,8)]) else 
  if tag=1382 then (quote s 0 12 0 2 0 [(127,40),(16381,99),(131071,61),(149503,11),(2031103,204)]) else none
private def state249 : State := follow initial [191,3967,6143,8191,9931,16381]
private def pick249 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3697 then (quote s 0 2 0 256 0 [(3967,834),(9931,1332),(18541,714),(24571,2154),(524287,1615)]) else none
private def state250 : State := follow initial [191,3967,6143,8191,9931,18541,19861,24571,126943,131071]
private def pick250 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2504 then (quote s 524287 4 0 2 0 [(8191,37),(18541,16),(24571,49),(131071,10)]) else 
  if tag=1457 then (quote s 2373247 12 0 256 0 [(18541,9851),(19861,9196),(126943,5755),(131071,22295)]) else 
  if tag=1373 then (quote s 4194271 2 0 2 0 [(18541,15),(19861,14),(126943,9),(524287,9)]) else 
  if tag=1116 then (quote s 1048573 2 0 2 0 [(18541,16),(131071,9),(1048447,18)]) else 
  if tag=1780 then (quote s 0 4 0 2 0 [(18541,38),(19861,35),(126943,22),(524287,22),(4194271,11)]) else 
  if tag=2396 then (quote s 0 4 0 4 0 [(18541,83),(19861,20),(126943,12),(131071,47),(1048447,93)]) else 
  if tag=790 then (quote s 2373247 4 0 2 0 [(18541,26),(19861,24),(126943,15),(131071,57)]) else none
private def state251 : State := follow initial [191,3967,6143,8191,9931]
private def state252 : State := follow initial [191,3967,6143]
private def pick252 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3604 then (quote s 0 4 524286 2 0 [(127,14),(191,14),(3967,6),(7591,45),(24571,14)]) else 
  if tag=3404 then (quote s 242911 4 524286 2 0 [(127,20),(191,20),(24571,20)]) else none
private def state253 : State := follow initial [191,3967,7933,8191,9343,9931,19861]
private def pick253 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1291 then (quote s 195071 2 524286 2 10 [(8191,16),(19861,8),(63463,5)]) else 
  if tag=374 then (quote s 0 2 524286 4 27 [(127,15),(7933,12),(8191,29),(19861,15)]) else 
  if tag=3948 then (quote s 238331 12 524286 2 71 [(8191,142),(9343,21),(19861,5),(63463,28),(131071,9)]) else none
private def state254 : State := follow initial [191,3967,7933,8191,9343]
private def pick254 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4087 then (quote s 0 2 0 2 20 [(9343,9),(9931,12),(524287,15)]) else none
private def state255 : State := follow initial [191,3967,7933,8191]
private def pick255 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2677 then (quote s 18541 2 131070 4 21 [(13,23),(73,22),(127,13),(191,18),(7933,19)]) else none
private def state256 : State := follow initial [191,3967]
private def pick256 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2794 then (quote s 14897 2 0 16 63 [(13,45),(73,82),(127,63),(191,38),(3967,51),(8191,164)]) else 
  if tag=3455 then (quote s 48767 12 131070 4 49 [(127,33),(191,18),(7591,227),(7933,217),(16381,13)]) else none
private def state257 : State := follow initial [191,6143]
private def pick257 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3788 then (quote s 9931 2 0 2 0 [(13,5),(31,5),(73,8),(127,8),(6143,12),(8191,17)]) else none
private def state258 : State := follow initial [191]
private def pick258 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1152 then (quote s 8191 2 0 2 7 [(13,9),(31,7),(73,18),(127,5),(191,9)]) else 
  if tag=1667 then (quote s 9343 2 0 16 74 [(13,85),(31,69),(73,49),(127,46),(191,85),(8191,104)]) else none
private def state259 : State := follow initial [311,383,8191,16381,63487]
private def pick259 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1098 then (quote s 7157503 2 0 2 0 [(73,8),(127,5),(383,12),(16381,9),(131071,5),(524287,18)]) else 
  if tag=1027 then (quote s 16777183 12 0 2 0 [(73,83),(127,23),(311,19),(383,126),(16381,94),(63487,27),(4194271,94)]) else 
  if tag=1812 then (quote s 33548287 12 0 2 0 [(127,44),(311,33),(16381,40),(63487,38),(4194271,156),(7157503,91)]) else 
  if tag=4003 then (quote s 25100287 4 0 4 0 [(73,68),(127,21),(311,17),(383,13),(16381,78),(63487,21),(4194271,78)]) else 
  if tag=3195 then (quote s 33554167 2 0 2 0 [(73,21),(127,7),(311,5),(16381,6),(63487,6),(25100287,16)]) else 
  if tag=784 then (quote s 0 4 0 2 0 [(73,48),(127,15),(311,11),(16381,15),(63487,14),(25100287,37)]) else 
  if tag=1614 then (quote s 0 12 0 2 0 [(73,172),(127,32),(311,35),(63487,70),(25100287,131),(33554167,7)]) else none
private def state260 : State := follow initial [311,383,8191,16381,74167,131071,253951,1568767,8126431]
private def state261 : State := follow initial [311,383,8191,16381,98047]
private def pick261 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2949 then (quote s 33292033 12 0 2 0 [(73,133),(127,49),(311,5),(16381,152),(98047,17),(131071,76),(507901,18)]) else 
  if tag=3113 then (quote s 4194271 2 0 4 0 [(127,9),(16381,17),(131071,9),(253951,69)]) else 
  if tag=1484 then (quote s 8126431 2 0 2 0 [(16381,16),(253951,16),(4194271,16)]) else 
  if tag=218 then (quote s 33548287 4 0 2 0 [(127,17),(16381,12),(98047,10),(4194271,56),(8126431,29)]) else none
private def state262 : State := follow initial [311,383,8191,16381]
private def pick262 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1940 then (quote s 0 4 0 2 0 [(383,19),(16381,15),(253951,58),(4194271,15)]) else none
private def state263 : State := follow initial [311,383,8191,18541,47491,131071,524287]
private def state264 : State := follow initial [311,383,8191,18541,63487,131071,262111]
private def state265 : State := follow initial [311,383,8191,18541]
private def pick265 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8920 then (quote s 131071 2 524286 2 0 [(31,14),(383,5),(8191,13)]) else 
  if tag=7309 then (quote s 0 12 0 2 0 [(8191,145),(18541,64),(524287,145)]) else 
  if tag=11154 then (quote s 0 4 0 2 0 [(383,24),(8191,36),(18541,16),(131071,9),(524287,36)]) else 
  if tag=8196 then (quote s 1519711 2 0 4 0 [(18541,29),(131071,17),(1048447,33)]) else 
  if tag=14160 then (quote s 0 2 0 2 0 [(8191,19),(18541,9),(131071,5),(524287,19)]) else none
private def state266 : State := follow initial [311]
private def state267 : State := follow initial [383,743,1531,1663,2971,3061,8191,74167,95071,131071,524287,760567]
private def state268 : State := follow initial [383,743,1531,1663,2971,3061,8191,74167,95071]
private def pick268 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3857 then (quote s 0 4 0 2 0 [(1663,9),(8191,28),(95071,38),(524287,28)]) else 
  if tag=2074 then (quote s 0 4 2147483646 2 0 [(74167,29),(48676351,44),(67108351,32)]) else none
private def state269 : State := follow initial [383,743,1531,1663,2971,3061,8191,95071,131071,149503,262111]
private def pick269 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=336 then (quote s 524287 2 0 2 0 [(127,6),(1663,9),(95071,31),(131071,6)]) else 
  if tag=1805 then (quote s 760567 4 0 2 0 [(127,14),(1663,30),(131071,18),(524287,71)]) else none
private def state270 : State := follow initial [383,743,1531,1663,2971,3061,8191,95071]
private def pick270 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1664 then (quote s 242797 2 524286 4 0 [(8191,41),(95071,14)]) else 
  if tag=2546 then (quote s 262111 4 524286 2 0 [(127,5),(1663,6),(8191,17),(95071,23),(131071,5)]) else 
  if tag=2010 then (quote s 524287 2 0 2 0 [(127,5),(1663,5),(8191,14),(95071,19)]) else 
  if tag=3413 then (quote s 485593 4 524286 2 0 [(95071,18),(262111,26)]) else 
  if tag=346 then (quote s 760567 2 0 2 0 [(127,5),(1663,7),(8191,19),(131071,5),(524287,19)]) else 
  if tag=3838 then (quote s 0 2 0 2 0 [(8191,13),(95071,18),(524287,13)]) else 
  if tag=922 then (quote s 0 2 0 2 0 [(127,5),(1663,5),(95071,20),(524287,14)]) else 
  if tag=840 then (quote s 1048447 2 0 2 0 [(127,6),(1663,9),(131071,6),(524287,23),(760567,16)]) else 
  if tag=3407 then (quote s 0 4 0 2 0 [(8191,32),(95071,44),(131071,8),(524287,32)]) else 
  if tag=1671 then (quote s 0 2 0 2 0 [(127,5),(1663,6),(95071,24),(131071,5),(524287,17)]) else 
  if tag=1930 then (quote s 0 2 0 2 0 [(127,5),(1663,5),(95071,19),(524287,14)]) else 
  if tag=577 then (quote s 1048573 2 0 2 0 [(127,7),(1663,11),(131071,7),(760567,18),(1048447,13)]) else 
  if tag=3454 then (quote s 0 4 0 2 0 [(127,13),(1663,27),(131071,16),(760567,43),(1048447,31)]) else none
private def state271 : State := follow initial [383,743,1531,1663,2971,3061]
private def pick271 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2303 then (quote s 149503 2 524286 2 0 [(73,8),(1663,8),(2971,10),(8191,14)]) else 
  if tag=1856 then (quote s 242797 4 524286 2 0 [(2971,28),(8191,41)]) else 
  if tag=2249 then (quote s 0 2 524286 2 0 [(2971,12),(8191,18)]) else none
private def state272 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,11887,131071,262111,380383,524221]
private def state273 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,11887,131071,262111,380383,524287]
private def state274 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,11887,131071,262111,524221,524287]
private def state275 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,11887,131071]
private def pick275 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2207 then (quote s 524287 2 0 2 0 [(127,6),(1663,5),(6121,20),(8191,15)]) else 
  if tag=2330 then (quote s 783487 2 0 2 0 [(127,8),(1663,8),(6121,7),(8191,21),(131071,6),(380383,8)]) else 
  if tag=2123 then (quote s 783487 4 0 2 0 [(127,17),(1663,18),(6121,12),(8191,42),(131071,11),(524287,42)]) else 
  if tag=2100 then (quote s 1554733 4 0 4 0 [(127,38),(1663,83),(6121,17),(131071,49),(380383,67)]) else 
  if tag=116 then (quote s 1048573 2 0 2 0 [(127,13),(1663,13),(6121,10),(131071,9),(380383,12)]) else 
  if tag=1687 then (quote s 0 4 0 2 0 [(127,10),(1663,22),(8191,51),(131071,13),(380383,18)]) else 
  if tag=910 then (quote s 0 12 0 2 0 [(127,30),(1663,64),(8191,150),(131071,38),(524287,150)]) else 
  if tag=3520 then (quote s 1048573 2 0 2 0 [(127,9),(1663,19),(131071,11),(380383,16)]) else 
  if tag=450 then (quote s 1554733 12 0 2 0 [(127,47),(1663,103),(6121,21),(131071,61),(380383,83),(524287,16),(1048447,121)]) else 
  if tag=2787 then (quote s 0 4 0 2 0 [(127,32),(1663,35),(6121,23),(131071,21),(380383,28)]) else 
  if tag=2223 then (quote s 2096893 4 0 2 0 [(127,10),(1663,38),(131071,31),(380383,42),(524287,8)]) else 
  if tag=3699 then (quote s 0 12 0 2 0 [(127,71),(1663,155),(131071,91),(380383,125)]) else 
  if tag=438 then (quote s 2096893 2 0 2 0 [(127,5),(1663,17),(6121,5),(131071,14),(380383,19)]) else 
  if tag=1081 then (quote s 0 4 0 4 0 [(1663,54),(131071,44),(380383,60),(524287,11),(1048447,87)]) else 
  if tag=179 then (quote s 2096893 4 0 2 0 [(1663,39),(131071,32),(380383,43)]) else 
  if tag=2678 then (quote s 0 4 0 2 0 [(127,10),(1663,40),(6121,11),(131071,33),(380383,45)]) else none
private def state276 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,97927]
private def pick276 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=989 then (quote s 0 2 0 2 0 [(127,5),(1663,7),(8191,19),(524287,19)]) else none
private def state277 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,190207,262111,524287]
private def state278 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,190207,391711,524287,783421,3405823,4194271]
private def state279 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,190207,391711,524287,783421]
private def state280 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,190207,391711,524287,1048447,2096893]
private def state281 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,190207,391711]
private def pick281 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2126 then (quote s 1689607 4 0 2 0 [(127,12),(1663,47),(131071,39),(190207,27),(524287,10)]) else 
  if tag=3999 then (quote s 1048447 4 0 4 0 [(127,41),(1663,89),(131071,53),(190207,36),(783421,35)]) else 
  if tag=3173 then (quote s 1689607 4 0 2 0 [(127,8),(1663,29),(131071,24),(190207,16),(1048447,47)]) else 
  if tag=1329 then (quote s 3405823 4 0 2 0 [(127,13),(1663,13),(131071,41),(190207,29),(783421,28)]) else none
private def state282 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,190207]
private def pick282 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1038 then (quote s 524287 2 0 4 0 [(127,11),(1663,16),(8191,43),(12241,29),(131071,11)]) else 
  if tag=1322 then (quote s 1566847 4 0 2 0 [(127,26),(1663,39),(12241,16),(131071,26),(190207,18)]) else 
  if tag=533 then (quote s 1048573 2 0 2 0 [(127,9),(1663,13),(12241,23),(131071,9),(190207,6)]) else 
  if tag=2666 then (quote s 1689607 4 0 2 0 [(127,11),(1663,42),(131071,35),(190207,24)]) else 
  if tag=868 then (quote s 1566847 12 0 2 0 [(127,65),(1663,93),(12241,36),(131071,64),(190207,44),(524287,16),(1048447,127)]) else 
  if tag=2538 then (quote s 0 12 0 2 0 [(127,65),(1663,93),(12241,170),(131071,64),(190207,44)]) else 
  if tag=954 then (quote s 2096893 4 0 2 0 [(127,22),(1663,36),(12241,17),(131071,29),(190207,20)]) else 
  if tag=1156 then (quote s 1689607 4 0 2 0 [(127,8),(1663,32),(131071,26),(190207,18),(524287,7),(1048447,52)]) else 
  if tag=252 then (quote s 2096893 4 0 2 0 [(127,12),(1663,47),(131071,38),(190207,27)]) else 
  if tag=2637 then (quote s 0 12 0 2 0 [(127,85),(1663,130),(12241,58),(131071,106),(190207,73)]) else none
private def state283 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,262111,391711,524221,524287,783421,6267367]
private def pick283 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3766 then (quote s 1604445943 4 2147483646 2 0 [(127,25),(743,26),(524221,13)]) else 
  if tag=1380 then (quote s 0 4 2147483646 2 0 [(127,19),(743,19),(524221,10),(200555743,37)]) else 
  if tag=684 then (quote s 2147483647 4 0 2 0 [(127,47),(743,64),(524221,16)]) else none
private def state284 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241,131071,262111,391711]
private def pick284 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=211 then (quote s 1689607 2 0 2 0 [(127,5),(1663,20),(131071,16),(783421,11)]) else 
  if tag=2876 then (quote s 1689607 4 0 2 0 [(127,11),(1663,44),(131071,36),(524287,9),(783421,24)]) else none
private def state285 : State := follow initial [383,743,1531,1663,3061,6121,8191,9343,12241]
private def pick285 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1102 then (quote s 524287 2 0 2 0 [(127,5),(1663,5),(8191,15),(391711,21)]) else 
  if tag=1772 then (quote s 0 2 0 2 0 [(127,5),(1663,6),(8191,16),(12241,11),(524287,16)]) else 
  if tag=3424 then (quote s 0 4 0 2 0 [(127,13),(1663,20),(12241,35),(131071,13),(524287,51)]) else 
  if tag=487 then (quote s 783421 4 0 2 0 [(127,9),(1663,18),(8191,43),(131071,11),(524287,43)]) else 
  if tag=1875 then (quote s 0 4 0 2 0 [(127,7),(1663,12),(8191,29),(190207,5),(391711,39),(524287,29)]) else 
  if tag=763 then (quote s 1048573 4 0 2 0 [(127,19),(1663,28),(12241,50),(131071,19),(524287,5)]) else 
  if tag=2489 then (quote s 0 12 0 2 0 [(127,75),(1663,107),(12241,196),(131071,73)]) else 
  if tag=2600 then (quote s 0 12 0 2 0 [(127,36),(1663,78),(131071,46),(524287,182),(783421,31),(1048447,91)]) else 
  if tag=541 then (quote s 1048573 2 0 2 0 [(127,11),(1663,23),(190207,9),(783421,9)]) else 
  if tag=472 then (quote s 1689607 4 0 2 0 [(127,13),(1663,51),(190207,29),(783421,28)]) else none
private def state286 : State := follow initial [383,743,1531,1663,3061,6121,8191,11887,12241,74167,97927,131071]
private def pick286 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3701 then (quote s 0 4 0 2 0 [(1663,14),(8191,43),(131071,11),(380383,15),(524287,43)]) else 
  if tag=2487 then (quote s 0 4 0 2 0 [(74167,29),(97927,25),(524221,20),(3043063,45)]) else none
private def state287 : State := follow initial [383,743,1531,1663,3061,6121,8191,11887,12241]
private def pick287 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7344 then (quote s 131071 4 524286 2 0 [(8191,30),(11887,21),(12241,20)]) else 
  if tag=4346 then (quote s 149503 4 524286 2 0 [(73,17),(1663,17),(8191,31),(11887,22)]) else 
  if tag=4102 then (quote s 242797 2 524286 2 0 [(8191,16),(11887,11),(12241,11)]) else 
  if tag=1677 then (quote s 0 2 524286 2 0 [(8191,14),(11887,10),(12241,10)]) else 
  if tag=5102 then (quote s 380383 2 524286 2 0 [(8191,6),(12241,16)]) else 
  if tag=1672 then (quote s 242797 4 524286 2 0 [(8191,46),(11887,32)]) else 
  if tag=4054 then (quote s 0 4 524286 2 0 [(8191,39),(11887,27)]) else 
  if tag=5809 then (quote s 0 12 524286 2 0 [(127,8),(1663,12),(8191,118),(11887,82),(12241,79),(131071,8)]) else 
  if tag=4875 then (quote s 262111 2 524286 2 0 [(8191,5),(11887,12),(12241,11),(242797,9)]) else 
  if tag=2642 then (quote s 262111 12 524286 2 0 [(8191,37),(11887,100),(131071,10),(242797,78)]) else 
  if tag=7853 then (quote s 0 4 524286 2 0 [(1663,5),(8191,14),(12241,36),(380383,5)]) else 
  if tag=7601 then (quote s 380383 2 524286 2 0 [(12241,13),(242797,10),(262111,10)]) else 
  if tag=11921 then (quote s 0 4 524286 2 0 [(12241,28),(242797,22),(262111,21)]) else none
private def state288 : State := follow initial [383,743,1531,1663,3061,6121,8191,11887,16381,18541,131071]
private def state289 : State := follow initial [383,743,1531,1663,3061,6121,8191,11887,16381]
private def pick289 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3123 then (quote s 783487 12 0 2 0 [(1663,51),(6121,14),(16381,6),(18541,73),(380383,57),(524287,166)]) else 
  if tag=1539 then (quote s 1048573 2 0 2 0 [(127,13),(1663,14),(6121,10),(23773,12),(131071,9)]) else 
  if tag=1757 then (quote s 1048573 2 0 2 0 [(1663,12),(18541,18),(380383,14)]) else 
  if tag=972 then (quote s 1048573 2 0 16 0 [(127,74),(1663,154),(23773,127),(131071,92)]) else 
  if tag=2644 then (quote s 0 12 0 2 0 [(127,99),(1663,107),(6121,71),(16381,8),(23773,87),(131071,63)]) else 
  if tag=2747 then (quote s 1689607 4 0 2 0 [(127,10),(1663,40),(16381,5),(23773,45),(131071,33)]) else none
private def state290 : State := follow initial [383,743,1531,1663,3061,6121,8191,12241,16381,18541,131071,524287,1048573,2373247,4194271]
private def state291 : State := follow initial [383,743,1531,1663,3061,6121,8191,12241,16381,18541,131071,524287,1048573]
private def pick291 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1005 then (quote s 607551487 2 2147483646 256 0 [(743,1079),(18541,1383),(1048573,1565)]) else 
  if tag=3062 then (quote s 1073733343 2 2147483646 256 0 [(743,1078),(18541,1382),(1048573,1564)]) else 
  if tag=892 then (quote s 2147477503 4 2147483646 2 0 [(743,21),(1663,9),(18541,26)]) else 
  if tag=3521 then (quote s 0 4 2147483646 2 0 [(743,23),(1663,9),(18541,29)]) else none
private def state292 : State := follow initial [383,743,1531,1663,3061,6121,8191,12241,16381,18541,131071]
private def pick292 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3198 then (quote s 524287 4 0 2 0 [(1663,20),(12241,44),(18541,29),(131071,17)]) else 
  if tag=996 then (quote s 0 4 0 2 0 [(1663,15),(16381,25),(524287,49),(4194271,25)]) else none
private def state293 : State := follow initial [383,743,1531,1663,3061,6121,8191,12241,16381,18541,190207,391711,524287,783421]
private def state294 : State := follow initial [383,743,1531,1663,3061,6121,8191,12241,16381]
private def pick294 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=13390 then (quote s 0 12 0 2 0 [(1663,86),(16381,9),(18541,123),(190207,48),(783421,47)]) else 
  if tag=5380 then (quote s 0 12 0 2 0 [(1663,69),(12241,150),(16381,7),(18541,99),(190207,39)]) else 
  if tag=8320 then (quote s 1048573 2 0 2 0 [(127,10),(1663,22),(24481,5),(131071,13),(190207,9)]) else 
  if tag=23003 then (quote s 1689607 4 0 2 0 [(127,12),(1663,46),(16381,5),(24481,13),(131071,38),(190207,26)]) else none
private def state295 : State := follow initial [383,743,1531,1663,3061,6121,8191]
private def pick295 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1423 then (quote s 0 2 0 2 0 [(6121,15),(8191,12),(524287,12)]) else none
private def state296 : State := follow initial [383,743,1531,1663,3061,6121,9343,11887,12241,23773,131071]
private def pick296 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2076 then (quote s 0 12 0 2 0 [(127,37),(1663,54),(12241,97),(23773,50),(131071,37),(524287,145)]) else 
  if tag=2982 then (quote s 1048573 4 0 2 0 [(127,17),(1663,38),(23773,30),(131071,22),(524287,6)]) else 
  if tag=3905 then (quote s 3042943 4 0 4 0 [(127,23),(1663,90),(131071,74),(524287,19),(783421,49)]) else 
  if tag=1429 then (quote s 1689607 4 0 2 0 [(127,10),(1663,39),(23773,43),(131071,32)]) else none
private def state297 : State := follow initial [383,743,1531,1663,3061]
private def pick297 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2757 then (quote s 0 2 0 4 0 [(127,17),(1663,35),(131071,21),(380383,29)]) else none
private def state298 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,9343,26407,95071,131071,524287,760567]
private def pick298 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1840 then (quote s 0 2 0 4 0 [(26407,37),(524287,30),(760567,21),(4194271,15)]) else none
private def state299 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,9343,26407,95071]
private def pick299 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=122 then (quote s 0 2 0 2 0 [(6121,14),(8191,10),(95071,14),(524287,10)]) else 
  if tag=3404 then (quote s 783487 12 0 2 0 [(6121,15),(8191,171),(26407,14),(131071,43),(524287,171)]) else 
  if tag=3026 then (quote s 0 4 0 2 0 [(6121,38),(95071,39),(524287,29)]) else none
private def state300 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,9343]
private def pick300 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1689 then (quote s 131071 4 524286 2 0 [(6121,14),(8191,42)]) else 
  if tag=1661 then (quote s 131071 4 524286 16 0 [(2971,190),(6121,92),(8191,275)]) else 
  if tag=118 then (quote s 0 4 524286 2 0 [(6121,23),(8191,17),(131071,5)]) else none
private def state301 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,16381,95071,131071,391711]
private def state302 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,16381,95071,131071]
private def pick302 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1467 then (quote s 0 12 0 2 0 [(12241,79),(95071,163),(131071,30),(524287,118)]) else 
  if tag=1589 then (quote s 4194271 4 0 2 0 [(12241,10),(16381,28),(95071,20),(131071,14),(524287,56)]) else none
private def state303 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,23767,47533]
private def pick303 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2246 then (quote s 149503 4 524286 2 0 [(8191,35),(12241,23)]) else 
  if tag=534 then (quote s 262111 4 524286 2 0 [(8191,15),(12241,38)]) else 
  if tag=2484 then (quote s 0 2 0 2 0 [(8191,16),(12241,11),(524287,16)]) else 
  if tag=958 then (quote s 0 12 0 2 0 [(8191,168),(131071,42),(524287,168),(783421,28)]) else none
private def state304 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,24481,26407]
private def state305 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,97927,131071,524287,1048447]
private def pick305 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2114 then (quote s 108161023 2 0 2 0 [(73,8),(52813,8),(48676351,19),(67108351,14)]) else none
private def state306 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,97927,131071,524287,1048573]
private def pick306 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1032 then (quote s 108161023 2 0 2 0 [(73,8),(52813,7),(1048573,6),(48676351,18),(67108351,13)]) else 
  if tag=1450 then (quote s 778821613 2 2147483646 2 0 [(8191,5),(52813,13),(131071,5),(1048573,10)]) else 
  if tag=1268 then (quote s 0 4 2147483646 16 0 [(8191,97),(52813,239),(131071,97),(1048573,193),(778821613,67)]) else none
private def state307 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,97927]
private def pick307 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=395 then (quote s 0 4 0 2 0 [(8191,29),(95071,39),(524287,29)]) else 
  if tag=1281 then (quote s 0 12 0 2 0 [(73,134),(52813,48),(97927,102),(131071,77)]) else none
private def state308 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,131071,149503,391711]
private def state309 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,131071,149503]
private def state310 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,131071,262111,391711,524221,524287,760567]
private def state311 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,95071,131071]
private def pick311 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11739 then (quote s 524287 2 0 2 0 [(8191,12),(95071,16),(391711,16)]) else 
  if tag=9910 then (quote s 0 2 0 2 0 [(8191,13),(12241,9),(95071,17),(524287,13)]) else 
  if tag=1221 then (quote s 0 4 0 2 0 [(12241,25),(95071,51),(131071,10),(524287,37)]) else 
  if tag=1297 then (quote s 760567 4 0 2 0 [(8191,32),(131071,8),(391711,43),(524287,32)]) else 
  if tag=7960 then (quote s 783421 4 0 2 0 [(8191,38),(131071,10),(524287,38),(760567,26)]) else none
private def state312 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813,97927]
private def state313 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241,26407,52813]
private def pick313 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=710 then (quote s 149503 2 524286 2 0 [(2971,10),(8191,14),(12241,10)]) else 
  if tag=2747 then (quote s 262111 2 524286 4 0 [(8191,11),(12241,28),(95071,15)]) else 
  if tag=1962 then (quote s 262111 4 524286 2 0 [(2971,29),(8191,11),(12241,28)]) else 
  if tag=1307 then (quote s 391711 12 524286 2 0 [(8191,46),(12241,31),(95071,63)]) else 
  if tag=41 then (quote s 380287 4 524286 2 0 [(8191,15),(12241,39)]) else 
  if tag=890 then (quote s 380287 4 524286 2 0 [(12241,33),(262111,25)]) else 
  if tag=2309 then (quote s 380287 4 524286 2 0 [(12241,28),(262111,21)]) else 
  if tag=1076 then (quote s 524221 4 524286 4 0 [(95071,41),(391711,40)]) else 
  if tag=3207 then (quote s 0 12 524286 2 0 [(12241,95),(262111,71)]) else 
  if tag=3994 then (quote s 0 4 0 2 0 [(12241,20),(95071,41),(524287,30)]) else 
  if tag=3229 then (quote s 0 12 0 2 0 [(8191,77),(95071,105),(391711,102),(524287,77)]) else 
  if tag=1361 then (quote s 0 12 0 2 0 [(12241,76),(95071,157),(524287,114)]) else 
  if tag=1955 then (quote s 0 2 0 2 0 [(95071,16),(391711,16),(524287,12)]) else none
private def state314 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,12241]
private def pick314 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1183 then (quote s 149503 12 524286 2 0 [(12241,104),(95071,54)]) else 
  if tag=3366 then (quote s 149503 12 524286 2 0 [(2971,104),(12241,101),(131071,10)]) else 
  if tag=96 then (quote s 0 4 524286 2 0 [(2971,29),(12241,29)]) else 
  if tag=2955 then (quote s 0 4 524286 2 0 [(73,45),(8191,26),(12241,18)]) else 
  if tag=3946 then (quote s 0 4 524286 2 0 [(73,44),(2971,17),(8191,25)]) else 
  if tag=3902 then (quote s 0 4 524286 2 0 [(73,41),(2971,16),(8191,23),(12241,16)]) else 
  if tag=272 then (quote s 0 4 0 2 0 [(8191,40),(12241,27),(524287,40)]) else 
  if tag=2080 then (quote s 149503 2 524286 2 0 [(8191,16),(12241,11),(95071,6)]) else 
  if tag=15 then (quote s 149503 4 524286 2 0 [(8191,45),(95071,16)]) else 
  if tag=842 then (quote s 0 4 524286 2 0 [(8191,44),(95071,16)]) else 
  if tag=565 then (quote s 0 4 524286 256 0 [(8191,4924),(12241,3295),(95071,1697)]) else 
  if tag=3122 then (quote s 0 4 524286 2 0 [(2971,27),(8191,39)]) else 
  if tag=1180 then (quote s 0 4 0 2 0 [(12241,21),(95071,43),(524287,31)]) else 
  if tag=3674 then (quote s 262111 4 524286 2 0 [(8191,17),(95071,23),(131071,5)]) else 
  if tag=177 then (quote s 16777183 2 0 2 0 [(2971,10),(3301,10),(16381,12),(97927,8),(4194271,12)]) else 
  if tag=3938 then (quote s 0 4 0 2 0 [(2971,26),(3301,21),(16381,27),(97927,18),(4194271,27)]) else none
private def state315 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,16381,23767,26407,52813,131071,524287,4194271,16777183]
private def pick315 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3215 then (quote s 2147483647 2 0 2 0 [(73,9),(6121,18),(23767,13),(52813,10),(33548287,6)]) else 
  if tag=1141 then (quote s 2147483647 2 0 2 0 [(73,9),(6121,18),(23767,13),(52813,10),(33554167,6)]) else 
  if tag=3856 then (quote s 2147483647 2 0 16 0 [(73,98),(6121,185),(23767,69),(33548287,61)]) else 
  if tag=393 then (quote s 0 12 0 16 0 [(73,699),(6121,1161),(23767,894),(52813,590),(33548287,336)]) else 
  if tag=3531 then (quote s 2510413141 2 0 2 0 [(73,13),(6121,25),(23767,9),(33554167,8)]) else none
private def state316 : State := follow initial [383,743,1531,2971,3061,3301,6121,8191,16381,23767,26407]
private def pick316 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=906 then (quote s 0 4 0 2 0 [(73,40),(16381,45),(52813,14),(131071,23)]) else none
private def state317 : State := follow initial [383,743,1531,2971,3061,3301,6121,9343,12241]
private def state318 : State := follow initial [383,743,1531,2971,3061,3301,6121]
private def state319 : State := follow initial [383,743,1531,2971,3061]
private def pick319 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2795 then (quote s 8191 4 0 4 0 [(13,13),(73,81),(127,19),(2971,32),(6121,62)]) else 
  if tag=2342 then (quote s 0 2 0 16 0 [(73,173),(127,44),(2971,68),(8191,99)]) else 
  if tag=3358 then (quote s 9343 12 131070 2 0 [(73,14),(2971,85),(3301,77),(8191,124)]) else 
  if tag=1696 then (quote s 12241 2 0 2 0 [(13,5),(73,8),(127,8),(2971,12),(8191,17)]) else 
  if tag=1040 then (quote s 16381 2 0 4 0 [(13,11),(73,20),(127,17),(2971,28),(12241,27)]) else 
  if tag=1174 then (quote s 18541 2 0 2 0 [(13,7),(73,7),(2971,17),(12241,16)]) else none
private def state320 : State := follow initial [383,743,1531,3061]
private def pick320 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=360 then (quote s 6121 4 8190 2 0 [(13,5),(73,23),(127,6),(743,18)]) else 
  if tag=2857 then (quote s 0 4 0 2 0 [(73,36),(743,29),(3301,13),(8191,21)]) else 
  if tag=3537 then (quote s 0 4 0 4 0 [(13,11),(73,68),(127,16),(743,54),(6121,52),(8191,39)]) else 
  if tag=2401 then (quote s 11887 2 0 256 0 [(3301,1073),(6121,2314),(8191,1730)]) else 
  if tag=3855 then (quote s 0 4 0 2 0 [(743,31),(3301,14),(6121,31)]) else 
  if tag=3380 then (quote s 0 2 0 2 0 [(743,14),(6121,14),(8191,11)]) else none
private def state321 : State := follow initial [383,761,991,1531,7927,8191]
private def state322 : State := follow initial [383,761,991,1531]
private def state323 : State := follow initial [383,761,1531,1663,3061,3967,6121,9343,524287,1048573]
private def pick323 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1103 then (quote s 2147483647 4 0 2 0 [(761,37),(6121,37),(9343,8),(519962623,28)]) else none
private def state324 : State := follow initial [383,761,1531,1663,3061,3967,6121,12241,97927,126943,131071,524287,4194271,5062171]
private def state325 : State := follow initial [383,761,1531,1663,3061,3967,6121,12241,97927,126943,131071,524287]
private def pick325 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=450 then (quote s 16248703 4 0 4 0 [(73,54),(97927,41),(131071,31),(524287,122)]) else 
  if tag=2510 then (quote s 16777183 2 0 2 0 [(73,12),(761,9),(1663,13),(97927,9),(4194271,13)]) else 
  if tag=353 then (quote s 16777183 12 0 2 0 [(73,82),(761,58),(1663,97),(97927,63),(4194271,94)]) else 
  if tag=1155 then (quote s 0 12 0 2 0 [(73,82),(761,58),(1663,96),(97927,62),(126943,12),(4194271,93)]) else 
  if tag=1402 then (quote s 0 12 0 2 0 [(73,64),(97927,49),(131071,37),(524287,145),(5062171,60)]) else 
  if tag=3807 then (quote s 20248687 12 0 2 0 [(73,105),(761,24),(1663,74),(97927,80),(4194271,119)]) else none
private def state326 : State := follow initial [383,761,1531,1663,3061,3967,6121,12241,97927,131071,149503,524287]
private def state327 : State := follow initial [383,761,1531,1663,3061,3967,6121,12241,126943,131071,149503,391711,524287,783421]
private def pick327 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2817 then (quote s 67108351 4 0 2 0 [(761,36),(1663,36),(126943,22),(6267367,29)]) else 
  if tag=1283 then (quote s 0 2 2147483646 16 0 [(761,37),(524287,34),(16248703,54),(67108351,209),(200555743,70)]) else none
private def state328 : State := follow initial [383,761,1531,1663,3061,3967,6121,12241,126943,131071]
private def state329 : State := follow initial [383,761,1531,1663,3061,3967,6121,12241]
private def state330 : State := follow initial [383,761,1531,1663,3061,3967,7933,8191,63463]
private def state331 : State := follow initial [383,761,1531,1663,3061,3967,7933,8191]
private def pick331 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13447 then (quote s 262111 2 524286 2 0 [(7933,9),(8191,8)]) else 
  if tag=8209 then (quote s 0 12 524286 16 0 [(761,33),(1663,98),(7933,329),(8191,1272)]) else 
  if tag=10530 then (quote s 485593 4 524286 4 0 [(7933,38),(8191,37),(131071,10)]) else 
  if tag=15851 then (quote s 0 4 0 2 0 [(1663,11),(7933,36),(8191,35),(131071,9),(524287,35)]) else 
  if tag=13643 then (quote s 0 2 0 2 0 [(7933,16),(8191,15),(524287,15)]) else 
  if tag=12650 then (quote s 1048573 2 0 4 0 [(761,15),(1663,43),(131071,35),(524287,9),(1015423,18)]) else none
private def state332 : State := follow initial [383,761,1531,1663,3061,6121,8191,9343,12241,24481,131071]
private def pick332 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3825 then (quote s 5062171 4 0 2 0 [(31,28),(761,11),(1663,11),(24481,34),(131071,25),(524287,26)]) else 
  if tag=55 then (quote s 5062171 12 0 2 0 [(31,49),(761,43),(1663,49),(8191,9),(9343,6),(24481,147),(524287,110),(4194271,55)]) else none
private def state333 : State := follow initial [383,761,1531,1663,3061,6121,8191,9343,12241,24481,253951]
private def pick333 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3422 then (quote s 5062171 4 0 2 0 [(761,9),(1663,12),(24481,32),(253951,50)]) else none
private def state334 : State := follow initial [383,761,1531,1663,3061,6121,8191]
private def pick334 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3723 then (quote s 0 2 524286 2 0 [(31,14),(8191,13),(12241,9)]) else 
  if tag=3630 then (quote s 0 4 524286 2 0 [(8191,40),(12241,27)]) else 
  if tag=2339 then (quote s 0 2 524286 2 0 [(31,18),(8191,17)]) else none
private def state335 : State := follow initial [383,761,1531,1663,3061]
private def state336 : State := follow initial [383,761]
private def pick336 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3789 then (quote s 1663 4 8190 2 0 [(13,5),(73,23),(991,26)]) else 
  if tag=3644 then (quote s 3061 4 8190 2 0 [(31,39),(73,17)]) else 
  if tag=859 then (quote s 3967 12 8190 16 0 [(13,99),(31,76),(73,531),(3061,781)]) else 
  if tag=167 then (quote s 0 12 131070 2 0 [(13,20),(73,140),(3967,11),(6121,107),(8191,80)]) else 
  if tag=2772 then (quote s 9343 4 131070 2 0 [(13,10),(73,10),(6121,46),(7933,9),(8191,34)]) else none
private def state337 : State := follow initial [383,991,1523,1531,1663,3061,6121,131071,524287,2029567]
private def pick337 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2676 then (quote s 38273023 2 0 2 0 [(1663,18),(131071,15),(2029567,15)]) else none
private def state338 : State := follow initial [383,991,1523,1531,1663,3061,6121,131071,524287]
private def pick338 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2423 then (quote s 12535807 4 0 2 0 [(73,19),(1523,29),(1663,14),(524287,43),(4194271,22)]) else 
  if tag=943 then (quote s 16777183 2 0 4 0 [(73,24),(1523,36),(1663,17),(4194271,27)]) else 
  if tag=1926 then (quote s 0 4 0 16 0 [(73,227),(1523,347),(1663,159),(4194271,258)]) else none
private def state339 : State := follow initial [383,991,1523,1531,1663,3061,6121]
private def state340 : State := follow initial [383,991,1523,1531,1663,6091,7927,8191,16381,131071]
private def pick340 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3343 then (quote s 16777183 4 0 2 0 [(1663,21),(7927,6),(16381,33),(131071,17),(194911,45)]) else 
  if tag=1628 then (quote s 0 12 0 2 0 [(1663,77),(7927,20),(16381,125),(131071,63),(194911,168)]) else none
private def state341 : State := follow initial [383,991,1523,1531,1663,6091]
private def pick341 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2834 then (quote s 48991 2 131070 2 0 [(73,10),(1531,8),(6091,8),(8191,6)]) else 
  if tag=2989 then (quote s 0 2 524286 2 0 [(73,17),(1663,5),(6091,13),(8191,10)]) else none
private def state342 : State := follow initial [383,991,1523,1531,1663]
private def state343 : State := follow initial [383,991,1523,1531,3061,6091,6121,7591,8191,12241,16381,60727]
private def pick343 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=123 then (quote s 16777183 4 0 2 0 [(16381,28),(97927,19),(194911,38),(2029567,15),(4194271,28)]) else 
  if tag=1141 then (quote s 24948607 4 0 2 0 [(16381,35),(97927,23),(121453,5),(2029567,18),(4194271,35)]) else 
  if tag=4003 then (quote s 0 12 0 2 0 [(16381,122),(97927,82),(121453,17),(2029567,63),(4194271,122),(24948607,6)]) else none
private def state344 : State := follow initial [383,991,1523,1531,3061,6091,6121,7591,8191,12241,16381]
private def state345 : State := follow initial [383,991,1523,1531,3061,6091,6121,7591]
private def pick345 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3490 then (quote s 24481 2 131070 16 0 [(6091,42),(7591,133),(12241,82)]) else none
private def state346 : State := follow initial [383,991,1523,1531,3061,6091,6121,7927,8191,9343,12241,97927]
private def state347 : State := follow initial [383,991,1523,1531,3061,6091,6121,7927,8191,9343,12241,131071,391711]
private def state348 : State := follow initial [383,991,1523,1531,3061,6091,6121,7927,8191,9343,12241,131071,524287,1566847]
private def state349 : State := follow initial [383,991,1523,1531,3061,6091,6121,7927,8191,9343,12241]
private def pick349 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=662 then (quote s 633463 2 0 2 0 [(8191,17),(12241,12),(524287,17)]) else 
  if tag=1495 then (quote s 4194271 2 0 2 0 [(13,9),(6091,19),(131071,9),(524287,14)]) else 
  if tag=667 then (quote s 783421 4 0 2 0 [(13,8),(6091,5),(8191,52),(524287,48)]) else 
  if tag=98 then (quote s 0 4 0 2 0 [(8191,37),(12241,25),(524287,37)]) else none
private def state350 : State := follow initial [383,991,1523,1531,3061,6091,6121,7927,8191,12241,16381]
private def pick350 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3922 then (quote s 0 12 0 256 0 [(13,4936),(6091,8528),(7927,551),(16381,3171),(24481,8487),(131071,25361),(149503,3189)]) else 
  if tag=3014 then (quote s 4194271 12 0 2 0 [(13,48),(73,64),(7927,10),(16381,42),(24481,111),(131071,55),(194911,56),(524287,83)]) else 
  if tag=3505 then (quote s 14296903 4 0 2 0 [(13,7),(73,19),(7927,5),(16381,22),(194911,29),(524287,43),(4194271,22)]) else 
  if tag=3241 then (quote s 16777183 2 0 2 0 [(73,12),(16381,13),(194911,18),(4194271,13)]) else 
  if tag=992 then (quote s 0 12 0 2 0 [(13,21),(16381,68),(194911,91),(524287,135),(4194271,68),(14296903,20)]) else 
  if tag=4076 then (quote s 0 12 0 2 0 [(13,29),(73,81),(7927,18),(16381,92),(194911,124),(4194271,92)]) else none
private def state351 : State := follow initial [383,991,1523,1531,3061,6091,6121]
private def state352 : State := follow initial [383,991,1523,1531,3061]
private def pick352 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4055 then (quote s 9343 2 0 2 0 [(13,5),(73,5),(6121,22),(8191,16)]) else none
private def state353 : State := follow initial [383,991,1531,1663,3061,6121,6143,7927,8191,9343,12241,16381,391711,524287,783421]
private def state354 : State := follow initial [383,991,1531,1663,3061,6121,6143,7927,8191,9343,12241,16381,391711]
private def state355 : State := follow initial [383,991,1531,1663,3061,6121,6143,7927,8191,9343,12241,24571,97927,131071,262111]
private def pick355 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3298 then (quote s 786271 4 0 2 0 [(127,36),(1663,38),(7927,27),(24571,8),(131071,30)]) else 
  if tag=279 then (quote s 1689607 4 0 16 0 [(127,310),(1663,319),(7927,231),(24571,63),(131071,259),(524287,65)]) else 
  if tag=3665 then (quote s 0 12 0 2 0 [(1663,62),(7927,16),(9343,11),(97927,67),(524287,200),(4194271,100)]) else none
private def state356 : State := follow initial [383,991,1531,1663,3061,6121,6143,7927,8191,9343,12241]
private def pick356 (s : State) : Option Offer :=
  let tag := s.den%65521
  if tag=21395 then (quote s 524287 2 0 2 0 [(127,7),(1663,8),(6143,16),(7927,7),(12241,16)]) else 
  if tag=6909 then (quote s 131071 4 524286 4 0 [(8191,85),(12241,57),(24571,29)]) else 
  if tag=3798 then (quote s 391711 2 524286 2 0 [(8191,9),(12241,6),(24571,11)]) else 
  if tag=56207 then (quote s 1566847 4 0 2 0 [(127,28),(1663,25),(6143,53),(7927,14),(12241,9),(524287,5)]) else 
  if tag=29550 then (quote s 524287 2 0 16 0 [(127,43),(1663,50),(7927,39),(8191,147),(24571,196),(131071,37)]) else 
  if tag=37025 then (quote s 524221 4 524286 2 0 [(127,6),(1663,7),(7927,6),(12241,14),(24571,28),(131071,6)]) else 
  if tag=20296 then (quote s 1572607 2 0 2 0 [(127,18),(1663,16),(6143,9),(7927,10),(12241,7)]) else 
  if tag=10414 then (quote s 0 12 0 2 0 [(127,97),(1663,87),(6143,188),(7927,50),(16381,9),(524287,18)]) else 
  if tag=43837 then (quote s 786271 12 0 2 0 [(127,49),(1663,50),(7927,35),(8191,158),(24571,10),(131071,40),(524287,158)]) else 
  if tag=13968 then (quote s 0 4 524286 2 0 [(127,7),(1663,9),(6143,17),(7927,7),(131071,7)]) else 
  if tag=24251 then (quote s 0 2 0 2 0 [(8191,12),(24571,16),(391711,16),(524287,12)]) else 
  if tag=46651 then (quote s 1048447 4 0 2 0 [(127,19),(1663,22),(7927,17),(131071,17),(524287,66)]) else 
  if tag=25789 then (quote s 0 2 0 4 0 [(127,11),(1663,13),(7927,10),(24571,49),(524287,37)]) else 
  if tag=24584 then (quote s 524287 2 0 2 0 [(127,5),(1663,5),(24571,20),(391711,20)]) else 
  if tag=65088 then (quote s 0 4 0 2 0 [(127,10),(1663,11),(7927,9),(24571,44),(131071,9),(391711,44),(524287,33)]) else 
  if tag=65352 then (quote s 0 2 0 2 0 [(127,5),(1663,6),(7927,5),(12241,11),(24571,21),(524287,16)]) else 
  if tag=42572 then (quote s 783421 4 0 2 0 [(127,12),(1663,14),(7927,11),(24571,54),(131071,11),(524287,41)]) else 
  if tag=2102 then (quote s 1048573 4 0 2 0 [(127,24),(1663,27),(7927,20),(131071,21),(524287,6),(1048447,41)]) else 
  if tag=37308 then (quote s 0 12 0 16 0 [(127,350),(1663,358),(7927,251),(24571,1521),(131071,285),(524287,1140),(783421,191)]) else 
  if tag=39527 then (quote s 0 12 0 2 0 [(127,95),(1663,100),(7927,72),(97927,7),(131071,78),(1048447,156)]) else none
private def state357 : State := follow initial [383,991,1531,1663,3061,6121,6143,7927,8191,12241,16381,18541,24571,97927]
private def pick357 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=20767 then (quote s 0 2 0 2 0 [(1663,11),(16381,17),(97927,12),(131071,9)]) else none
private def state358 : State := follow initial [383,991,1531,1663,3061,6121,6143,7927,8191,12241]
private def pick358 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=568 then (quote s 131071 4 524286 2 0 [(1663,5),(12241,36),(18541,6),(24571,18)]) else 
  if tag=3504 then (quote s 149503 4 524286 2 0 [(73,29),(127,5),(1663,27),(7927,6),(24571,18)]) else 
  if tag=1123 then (quote s 0 4 0 2 0 [(1663,11),(12241,24),(18541,16),(24571,47),(131071,9),(524287,36)]) else 
  if tag=1168 then (quote s 786271 4 0 2 0 [(1663,20),(18541,28),(131071,16),(524287,64),(783421,11)]) else 
  if tag=2524 then (quote s 0 4 0 2 0 [(1663,20),(18541,28),(131071,16),(524287,64)]) else 
  if tag=1746 then (quote s 1048573 2 0 2 0 [(1663,14),(18541,19),(131071,11),(783421,8)]) else 
  if tag=1372 then (quote s 0 12 0 2 0 [(1663,108),(16381,11),(18541,155),(131071,88),(783421,59)]) else none
private def state359 : State := follow initial [383,991,1531,1663,3061,6121]
private def pick359 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7762 then (quote s 9343 2 0 2 0 [(73,7),(127,7),(6121,21),(6143,11)]) else 
  if tag=2323 then (quote s 8191 4 0 2 9 [(73,51),(127,12),(6121,39)]) else 
  if tag=14667 then (quote s 9343 4 131070 2 11 [(73,16),(127,13),(6121,44),(8191,33)]) else none
private def state360 : State := follow initial [383,991,1531]
private def pick360 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1486 then (quote s 3301 2 8190 2 12 [(73,8),(991,10)]) else 
  if tag=3139 then (quote s 6143 4 8190 256 739 [(73,3035),(127,765),(991,3577),(1531,806)]) else 
  if tag=1323 then (quote s 6121 4 8190 256 3731 [(13,540),(73,2481),(127,619),(991,2892)]) else 
  if tag=1872 then (quote s 0 4 8190 2 26 [(73,17),(991,20),(1531,5),(3301,6)]) else 
  if tag=2129 then (quote s 6143 4 8190 16 0 [(13,36),(73,178),(127,44),(991,204),(6121,133)]) else 
  if tag=1312 then (quote s 7927 4 8190 2 0 [(73,25),(127,7),(6121,19),(6143,10)]) else 
  if tag=2590 then (quote s 9343 2 0 2 0 [(3301,8),(6121,16),(6143,8),(8191,12)]) else 
  if tag=711 then (quote s 0 4 0 2 7 [(73,39),(3301,14),(6121,30),(8191,22)]) else 
  if tag=3648 then (quote s 0 2 0 2 0 [(73,19),(127,5),(6121,14),(6143,7),(8191,11)]) else 
  if tag=442 then (quote s 9343 4 0 2 0 [(3301,18),(6121,38),(6143,19),(8191,29)]) else 
  if tag=554 then (quote s 0 4 0 2 0 [(3301,17),(6121,37),(6143,19),(8191,28)]) else 
  if tag=592 then (quote s 16381 2 0 2 0 [(3301,14),(6143,15),(12241,15)]) else 
  if tag=1235 then (quote s 0 4 131070 2 0 [(3301,32),(6143,35),(12241,35)]) else none
private def state361 : State := follow initial [383,1523,1531,1663,3061]
private def pick361 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13796 then (quote s 6091 4 8190 2 0 [(73,21),(3061,31)]) else 
  if tag=3091 then (quote s 0 4 0 2 0 [(73,43),(6121,33),(8191,25)]) else 
  if tag=15412 then (quote s 0 2 0 16 0 [(73,150),(6121,115),(8191,86)]) else none
private def state362 : State := follow initial [383]
private def pick362 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2529 then (quote s 3301 2 8190 2 9 [(31,14),(73,6),(3061,9)]) else 
  if tag=3842 then (quote s 6091 4 8190 4 0 [(13,10),(73,45),(991,52),(1531,9)]) else 
  if tag=2389 then (quote s 0 2 8190 256 0 [(73,1118),(991,1318),(2297,1137)]) else 
  if tag=1249 then (quote s 0 12 8190 2 0 [(73,49),(127,13),(1531,148)]) else 
  if tag=154 then (quote s 3967 2 8190 2 0 [(73,7),(1523,11),(3061,11)]) else 
  if tag=2216 then (quote s 3967 2 8190 2 12 [(31,5),(73,8),(127,5),(3061,12)]) else 
  if tag=2602 then (quote s 0 2 8190 2 9 [(31,14),(73,6),(3061,9)]) else 
  if tag=4048 then (quote s 0 4 0 2 0 [(73,40),(127,10),(743,31),(1531,8),(8191,23)]) else 
  if tag=1061 then (quote s 6091 2 8190 2 0 [(73,8),(3061,12),(3967,10)]) else 
  if tag=3201 then (quote s 6121 2 8190 16 106 [(73,70),(3967,82)]) else 
  if tag=826 then (quote s 0 4 8190 2 0 [(73,22),(1531,5),(3967,26)]) else 
  if tag=3797 then (quote s 0 12 8190 2 0 [(13,11),(73,55),(3061,81),(3967,63)]) else 
  if tag=130 then (quote s 6143 2 8190 2 0 [(73,10),(3967,12),(6121,8)]) else 
  if tag=3582 then (quote s 0 4 8190 2 0 [(73,25),(127,7),(6121,19),(6143,10)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state82,state134,state109,state97,state266,state27,state137,state30,state138,state28,state83] := by
  have checked24 : impossible state24 := replay [] True.intro pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state24] ⟨checked24,True.intro⟩ pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state25] ⟨checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state26] ⟨checked26,True.intro⟩ (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state29] ⟨checked29,True.intro⟩ (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro (fun _ => none) state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state37] ⟨checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state38] ⟨checked38,True.intro⟩ pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state36,state39] ⟨checked36,checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro (fun _ => none) state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state41] ⟨checked41,True.intro⟩ pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state40,state42] ⟨checked40,checked42,True.intro⟩ pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state44,state45] ⟨checked44,checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state46] ⟨checked46,True.intro⟩ pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro (fun _ => none) state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state48] ⟨checked48,True.intro⟩ pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state49] ⟨checked49,True.intro⟩ (fun _ => none) state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state52] ⟨checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state56] ⟨checked56,True.intro⟩ (fun _ => none) state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state57,state58] ⟨checked57,checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [] True.intro pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state61] ⟨checked61,True.intro⟩ pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state55,state59,state60,state62] ⟨checked55,checked59,checked60,checked62,True.intro⟩ pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [state47,state50,state51,state53,state54,state63] ⟨checked47,checked50,checked51,checked53,checked54,checked63,True.intro⟩ pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro (fun _ => none) state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state66] ⟨checked66,True.intro⟩ pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state64,state65,state67] ⟨checked64,checked65,checked67,True.intro⟩ pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro pick69 state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro (fun _ => none) state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [state34,state35,state43,state68,state69,state70,state71] ⟨checked34,checked35,checked43,checked68,checked69,checked70,checked71,True.intro⟩ pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state32,state33,state72,state73] ⟨checked32,checked33,checked72,checked73,True.intro⟩ pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state75] ⟨checked75,True.intro⟩ pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro pick77 state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [state77,state78] ⟨checked77,checked78,True.intro⟩ pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state76,state79] ⟨checked76,checked79,True.intro⟩ pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state31,state74,state80,state81] ⟨checked31,checked74,checked80,checked81,True.intro⟩ pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro pick83 state83 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro (fun _ => none) state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state90,state91] ⟨checked90,checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro (fun _ => none) state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state94] ⟨checked94,True.intro⟩ pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state93,state95] ⟨checked93,checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [state92,state96] ⟨checked92,checked96,True.intro⟩ (fun _ => none) state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro (fun _ => none) state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [] True.intro pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state100] ⟨checked100,True.intro⟩ (fun _ => none) state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [state99,state101,state102] ⟨checked99,checked101,checked102,True.intro⟩ pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state103] ⟨checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state98,state104] ⟨checked98,checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [] True.intro (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [state107] ⟨checked107,True.intro⟩ pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state105,state106,state108] ⟨checked105,checked106,checked108,True.intro⟩ pick109 state109 (by decide +kernel)
  have checked114 : impossible state114 := replay [] True.intro (fun _ => none) state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro (fun _ => none) state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state115,state116] ⟨checked115,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro (fun _ => none) state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state119] ⟨checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state118,state120] ⟨checked118,checked120,True.intro⟩ (fun _ => none) state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro (fun _ => none) state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state123,state124] ⟨checked123,checked124,True.intro⟩ pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [state125] ⟨checked125,True.intro⟩ pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state122,state126,state127] ⟨checked122,checked126,checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [state121,state128] ⟨checked121,checked128,True.intro⟩ pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [] True.intro pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [state130] ⟨checked130,True.intro⟩ pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state129,state131] ⟨checked129,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [state114,state117,state132,state133] ⟨checked114,checked117,checked132,checked133,True.intro⟩ pick134 state134 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state136] ⟨checked136,True.intro⟩ pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro (fun _ => none) state138 (by decide +kernel)
  have checked259 : impossible state259 := replay [] True.intro pick259 state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro (fun _ => none) state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [] True.intro pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state259,state260,state261] ⟨checked259,checked260,checked261,True.intro⟩ pick262 state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro (fun _ => none) state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [state263,state264] ⟨checked263,checked264,True.intro⟩ pick265 state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [state262,state265] ⟨checked262,checked265,True.intro⟩ (fun _ => none) state266 (by decide +kernel)
  exact ⟨checked82,checked134,checked109,checked97,checked266,checked27,checked137,checked30,checked138,checked28,checked83,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state256,state319,state8,state352,state360,state271,state113,state18,state163,state165] := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [state1] ⟨checked1,True.intro⟩ pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state3,state4,state5] ⟨checked3,checked4,checked5,True.intro⟩ (fun _ => none) state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state0,state2,state6] ⟨checked0,checked2,checked6,True.intro⟩ pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state7] ⟨checked7,True.intro⟩ pick8 state8 (by decide +kernel)
  have checked18 : impossible state18 := replay [] True.intro pick18 state18 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state110] ⟨checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [state111] ⟨checked111,True.intro⟩ pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state112] ⟨checked112,True.intro⟩ pick113 state113 (by decide +kernel)
  have checked163 : impossible state163 := replay [] True.intro pick163 state163 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro pick165 state165 (by decide +kernel)
  have checked196 : impossible state196 := replay [] True.intro pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro (fun _ => none) state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state197] ⟨checked197,True.intro⟩ pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state198] ⟨checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [state199,state200] ⟨checked199,checked200,True.intro⟩ pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state202] ⟨checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state203] ⟨checked203,True.intro⟩ pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro (fun _ => none) state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro (fun _ => none) state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [state196,state201,state204,state205,state206] ⟨checked196,checked201,checked204,checked205,checked206,True.intro⟩ (fun _ => none) state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [] True.intro pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro (fun _ => none) state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro (fun _ => none) state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [state208,state209,state210] ⟨checked208,checked209,checked210,True.intro⟩ pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state212] ⟨checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro (fun _ => none) state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [] True.intro pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state215] ⟨checked215,True.intro⟩ pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state214,state216] ⟨checked214,checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state218] ⟨checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [state219] ⟨checked219,True.intro⟩ pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [] True.intro pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [state221,state222] ⟨checked221,checked222,True.intro⟩ pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state223,state224] ⟨checked223,checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro (fun _ => none) state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [state226] ⟨checked226,True.intro⟩ pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state227] ⟨checked227,True.intro⟩ pick228 state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [state217,state220,state225,state228] ⟨checked217,checked220,checked225,checked228,True.intro⟩ pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state229] ⟨checked229,True.intro⟩ (fun _ => none) state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [state231] ⟨checked231,True.intro⟩ (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [] True.intro pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [state232,state233] ⟨checked232,checked233,True.intro⟩ pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state235] ⟨checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [] True.intro (fun _ => none) state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [state236,state237,state238] ⟨checked236,checked237,checked238,True.intro⟩ pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [state239] ⟨checked239,True.intro⟩ pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [state234,state240] ⟨checked234,checked240,True.intro⟩ pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro (fun _ => none) state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro (fun _ => none) state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state243] ⟨checked243,True.intro⟩ pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [] True.intro pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [state245] ⟨checked245,True.intro⟩ pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state244,state246] ⟨checked244,checked246,True.intro⟩ pick247 state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [] True.intro pick248 state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state242,state247,state248] ⟨checked242,checked247,checked248,True.intro⟩ pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state249,state250] ⟨checked249,checked250,True.intro⟩ (fun _ => none) state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [state211,state213,state230,state241,state251] ⟨checked211,checked213,checked230,checked241,checked251,True.intro⟩ pick252 state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro pick253 state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [state253] ⟨checked253,True.intro⟩ pick254 state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [state254] ⟨checked254,True.intro⟩ pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [state207,state252,state255] ⟨checked207,checked252,checked255,True.intro⟩ pick256 state256 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro (fun _ => none) state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [state267] ⟨checked267,True.intro⟩ pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [] True.intro pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state269] ⟨checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [state268,state270] ⟨checked268,checked270,True.intro⟩ pick271 state271 (by decide +kernel)
  have checked298 : impossible state298 := replay [] True.intro pick298 state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [state298] ⟨checked298,True.intro⟩ pick299 state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [state299] ⟨checked299,True.intro⟩ pick300 state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [] True.intro (fun _ => none) state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [state301] ⟨checked301,True.intro⟩ pick302 state302 (by decide +kernel)
  have checked303 : impossible state303 := replay [] True.intro pick303 state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [] True.intro (fun _ => none) state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [] True.intro pick305 state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [] True.intro pick306 state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [state305,state306] ⟨checked305,checked306,True.intro⟩ pick307 state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [] True.intro (fun _ => none) state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [state308] ⟨checked308,True.intro⟩ (fun _ => none) state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [] True.intro (fun _ => none) state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [state309,state310] ⟨checked309,checked310,True.intro⟩ pick311 state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [] True.intro (fun _ => none) state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [state307,state311,state312] ⟨checked307,checked311,checked312,True.intro⟩ pick313 state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [state302,state303,state304,state313] ⟨checked302,checked303,checked304,checked313,True.intro⟩ pick314 state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [] True.intro pick315 state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [state315] ⟨checked315,True.intro⟩ pick316 state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [] True.intro (fun _ => none) state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [state300,state314,state316,state317] ⟨checked300,checked314,checked316,checked317,True.intro⟩ (fun _ => none) state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [state318] ⟨checked318,True.intro⟩ pick319 state319 (by decide +kernel)
  have checked343 : impossible state343 := replay [] True.intro pick343 state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [state343] ⟨checked343,True.intro⟩ (fun _ => none) state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [state344] ⟨checked344,True.intro⟩ pick345 state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [] True.intro (fun _ => none) state346 (by decide +kernel)
  have checked347 : impossible state347 := replay [] True.intro (fun _ => none) state347 (by decide +kernel)
  have checked348 : impossible state348 := replay [] True.intro (fun _ => none) state348 (by decide +kernel)
  have checked349 : impossible state349 := replay [state346,state347,state348] ⟨checked346,checked347,checked348,True.intro⟩ pick349 state349 (by decide +kernel)
  have checked350 : impossible state350 := replay [] True.intro pick350 state350 (by decide +kernel)
  have checked351 : impossible state351 := replay [state345,state349,state350] ⟨checked345,checked349,checked350,True.intro⟩ (fun _ => none) state351 (by decide +kernel)
  have checked352 : impossible state352 := replay [state351] ⟨checked351,True.intro⟩ pick352 state352 (by decide +kernel)
  have checked353 : impossible state353 := replay [] True.intro (fun _ => none) state353 (by decide +kernel)
  have checked354 : impossible state354 := replay [state353] ⟨checked353,True.intro⟩ (fun _ => none) state354 (by decide +kernel)
  have checked355 : impossible state355 := replay [] True.intro pick355 state355 (by decide +kernel)
  have checked356 : impossible state356 := replay [state354,state355] ⟨checked354,checked355,True.intro⟩ pick356 state356 (by decide +kernel)
  have checked357 : impossible state357 := replay [] True.intro pick357 state357 (by decide +kernel)
  have checked358 : impossible state358 := replay [state357] ⟨checked357,True.intro⟩ pick358 state358 (by decide +kernel)
  have checked359 : impossible state359 := replay [state356,state358] ⟨checked356,checked358,True.intro⟩ pick359 state359 (by decide +kernel)
  have checked360 : impossible state360 := replay [state359] ⟨checked359,True.intro⟩ pick360 state360 (by decide +kernel)
  exact ⟨checked256,checked319,checked8,checked352,checked360,checked271,checked113,checked18,checked163,checked165,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state195,state162,state297,state336,state17,state89,state342,state23,state19,state257,state320,state361] := by
  have checked9 : impossible state9 := replay [] True.intro pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro (fun _ => none) state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [state11] ⟨checked11,True.intro⟩ pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state13,state14] ⟨checked13,checked14,True.intro⟩ pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [state10,state15] ⟨checked10,checked15,True.intro⟩ pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [state16] ⟨checked16,True.intro⟩ (fun _ => none) state17 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state20] ⟨checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state21,state22] ⟨checked21,checked22,True.intro⟩ (fun _ => none) state23 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro (fun _ => none) state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state85] ⟨checked85,True.intro⟩ pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state86] ⟨checked86,True.intro⟩ (fun _ => none) state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state87] ⟨checked87,True.intro⟩ pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [state84,state88] ⟨checked84,checked88,True.intro⟩ pick89 state89 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro (fun _ => none) state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [] True.intro (fun _ => none) state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [state143] ⟨checked143,True.intro⟩ pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [state142,state144,state145] ⟨checked142,checked144,checked145,True.intro⟩ pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro (fun _ => none) state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [state147,state148,state149] ⟨checked147,checked148,checked149,True.intro⟩ pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [state151] ⟨checked151,True.intro⟩ (fun _ => none) state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state146,state150,state152] ⟨checked146,checked150,checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [state154,state155] ⟨checked154,checked155,True.intro⟩ pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state140,state141,state153,state156] ⟨checked140,checked141,checked153,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro (fun _ => none) state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state158] ⟨checked158,True.intro⟩ pick159 state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [state159] ⟨checked159,True.intro⟩ pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro (fun _ => none) state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [state157,state160,state161] ⟨checked157,checked160,checked161,True.intro⟩ pick162 state162 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro (fun _ => none) state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [] True.intro pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro pick169 state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [state169] ⟨checked169,True.intro⟩ pick170 state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro (fun _ => none) state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state173,state174,state175] ⟨checked173,checked174,checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [state171,state172,state176] ⟨checked171,checked172,checked176,True.intro⟩ pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [state177] ⟨checked177,True.intro⟩ pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state178] ⟨checked178,True.intro⟩ (fun _ => none) state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state181] ⟨checked181,True.intro⟩ pick182 state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro (fun _ => none) state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [state167,state168,state170,state179,state182,state183] ⟨checked167,checked168,checked170,checked179,checked182,checked183,True.intro⟩ pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [] True.intro (fun _ => none) state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state185] ⟨checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state186] ⟨checked186,True.intro⟩ pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro (fun _ => none) state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [] True.intro pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state190] ⟨checked190,True.intro⟩ pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state191] ⟨checked191,True.intro⟩ (fun _ => none) state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [state192] ⟨checked192,True.intro⟩ pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state189,state193] ⟨checked189,checked193,True.intro⟩ (fun _ => none) state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [state184,state187,state188,state194] ⟨checked184,checked187,checked188,checked194,True.intro⟩ pick195 state195 (by decide +kernel)
  have checked257 : impossible state257 := replay [] True.intro pick257 state257 (by decide +kernel)
  have checked272 : impossible state272 := replay [] True.intro (fun _ => none) state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro (fun _ => none) state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [] True.intro (fun _ => none) state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state272,state273,state274] ⟨checked272,checked273,checked274,True.intro⟩ pick275 state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [] True.intro pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [] True.intro (fun _ => none) state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [] True.intro (fun _ => none) state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [state278] ⟨checked278,True.intro⟩ (fun _ => none) state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [] True.intro (fun _ => none) state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [state279,state280] ⟨checked279,checked280,True.intro⟩ pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state277,state281] ⟨checked277,checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [] True.intro pick283 state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [state283] ⟨checked283,True.intro⟩ pick284 state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [state276,state282,state284] ⟨checked276,checked282,checked284,True.intro⟩ pick285 state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [] True.intro pick286 state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [state286] ⟨checked286,True.intro⟩ pick287 state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [] True.intro (fun _ => none) state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [state288] ⟨checked288,True.intro⟩ pick289 state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [] True.intro (fun _ => none) state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [state290] ⟨checked290,True.intro⟩ pick291 state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state291] ⟨checked291,True.intro⟩ pick292 state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [] True.intro (fun _ => none) state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [state292,state293] ⟨checked292,checked293,True.intro⟩ pick294 state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [state275,state285,state287,state289,state294] ⟨checked275,checked285,checked287,checked289,checked294,True.intro⟩ pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [] True.intro pick296 state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [state295,state296] ⟨checked295,checked296,True.intro⟩ pick297 state297 (by decide +kernel)
  have checked320 : impossible state320 := replay [] True.intro pick320 state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [] True.intro (fun _ => none) state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [state321] ⟨checked321,True.intro⟩ (fun _ => none) state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [] True.intro pick323 state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro (fun _ => none) state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [state324] ⟨checked324,True.intro⟩ pick325 state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [] True.intro (fun _ => none) state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [] True.intro pick327 state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [state327] ⟨checked327,True.intro⟩ (fun _ => none) state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [state325,state326,state328] ⟨checked325,checked326,checked328,True.intro⟩ (fun _ => none) state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [] True.intro (fun _ => none) state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [state330] ⟨checked330,True.intro⟩ pick331 state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [] True.intro pick332 state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [] True.intro pick333 state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [state332,state333] ⟨checked332,checked333,True.intro⟩ pick334 state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [state323,state329,state331,state334] ⟨checked323,checked329,checked331,checked334,True.intro⟩ (fun _ => none) state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [state322,state335] ⟨checked322,checked335,True.intro⟩ pick336 state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [] True.intro pick337 state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [state337] ⟨checked337,True.intro⟩ pick338 state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [state338] ⟨checked338,True.intro⟩ (fun _ => none) state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [] True.intro pick340 state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [state340] ⟨checked340,True.intro⟩ pick341 state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [state339,state341] ⟨checked339,checked341,True.intro⟩ (fun _ => none) state342 (by decide +kernel)
  have checked361 : impossible state361 := replay [] True.intro pick361 state361 (by decide +kernel)
  exact ⟨checked195,checked162,checked297,checked336,checked17,checked89,checked342,checked23,checked19,checked257,checked320,checked361,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked82 : impossible state82 := @group0.1
  have checked134 : impossible state134 := @group0.2.1
  have checked109 : impossible state109 := @group0.2.2.1
  have checked97 : impossible state97 := @group0.2.2.2.1
  have checked266 : impossible state266 := @group0.2.2.2.2.1
  have checked27 : impossible state27 := @group0.2.2.2.2.2.1
  have checked137 : impossible state137 := @group0.2.2.2.2.2.2.1
  have checked30 : impossible state30 := @group0.2.2.2.2.2.2.2.1
  have checked138 : impossible state138 := @group0.2.2.2.2.2.2.2.2.1
  have checked28 : impossible state28 := @group0.2.2.2.2.2.2.2.2.2.1
  have checked83 : impossible state83 := @group0.2.2.2.2.2.2.2.2.2.2.1
  have checked256 : impossible state256 := @group1.1
  have checked319 : impossible state319 := @group1.2.1
  have checked8 : impossible state8 := @group1.2.2.1
  have checked352 : impossible state352 := @group1.2.2.2.1
  have checked360 : impossible state360 := @group1.2.2.2.2.1
  have checked271 : impossible state271 := @group1.2.2.2.2.2.1
  have checked113 : impossible state113 := @group1.2.2.2.2.2.2.1
  have checked18 : impossible state18 := @group1.2.2.2.2.2.2.2.1
  have checked163 : impossible state163 := @group1.2.2.2.2.2.2.2.2.1
  have checked165 : impossible state165 := @group1.2.2.2.2.2.2.2.2.2.1
  have checked195 : impossible state195 := @group2.1
  have checked162 : impossible state162 := @group2.2.1
  have checked297 : impossible state297 := @group2.2.2.1
  have checked336 : impossible state336 := @group2.2.2.2.1
  have checked17 : impossible state17 := @group2.2.2.2.2.1
  have checked89 : impossible state89 := @group2.2.2.2.2.2.1
  have checked342 : impossible state342 := @group2.2.2.2.2.2.2.1
  have checked23 : impossible state23 := @group2.2.2.2.2.2.2.2.1
  have checked19 : impossible state19 := @group2.2.2.2.2.2.2.2.2.1
  have checked257 : impossible state257 := @group2.2.2.2.2.2.2.2.2.2.1
  have checked320 : impossible state320 := @group2.2.2.2.2.2.2.2.2.2.2.1
  have checked361 : impossible state361 := @group2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked135 : impossible state135 := replay [state82,state83,state89,state97,state109,state113,state134] ⟨checked82,checked83,checked89,checked97,checked109,checked113,checked134,True.intro⟩ pick135 state135 (by decide +kernel)
  have checked139 : impossible state139 := replay [state23,state27,state28,state30,state135,state137,state138] ⟨checked23,checked27,checked28,checked30,checked135,checked137,checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked164 : impossible state164 := replay [state19,state139,state162,state163] ⟨checked19,checked139,checked162,checked163,True.intro⟩ pick164 state164 (by decide +kernel)
  have checked166 : impossible state166 := replay [state18,state164,state165] ⟨checked18,checked164,checked165,True.intro⟩ pick166 state166 (by decide +kernel)
  have checked258 : impossible state258 := replay [state8,state17,state166,state195,state256,state257] ⟨checked8,checked17,checked166,checked195,checked256,checked257,True.intro⟩ pick258 state258 (by decide +kernel)
  have checked362 : impossible state362 := replay [state271,state297,state319,state320,state336,state342,state352,state360,state361] ⟨checked271,checked297,checked319,checked320,checked336,checked342,checked352,checked360,checked361,True.intro⟩ pick362 state362 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state258,state266,state362] ⟨checked258,checked266,checked362,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT73127F.Search

namespace OMA.SuppliersT73127F.Search
/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,73,127,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n61 : 61∉P) (n103 : 103∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n61,n103⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT73127F.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1.H4 := by
  intro a P
  exact @OMA.SuppliersT73127F.Search.branch_impossible a P
